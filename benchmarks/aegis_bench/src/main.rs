//! Aegis-bench v0 — banc ouvert maison.
//!
//! SPEC CPU 2017 est propriétaire : sans licence, aucun chiffre SPEC
//! publiable. Ce banc mesure le TEMPS RÉEL de kernels réels à licence
//! permissive (implémentations standard du domaine public) sur toute
//! archi où rustc existe — x86_64, ARM64, RISC-V — avec un protocole
//! publié et des sorties reproductibles (JSON versionné + Markdown).
//!
//! Protocole : pour chaque kernel, calibration du nombre d'itérations
//! (~5 ms/échantillon), préchauffage, puis `samples` échantillons
//! chronométrés (Instant). Statistiques : médiane, MAD, minimum —
//! robustes au bruit des runners partagés. Aucune dépendance externe :
//! std pur, un seul binaire, cross-platform.
//!
//! Le coût statique Aegis (IR) est un autre fichier : le temps réel ne
//! prédit pas la performance (leçon Minotaur/llvm-mca) — les deux
//! mesures sont complémentaires, jamais confondues.

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::time::Instant;

const SCHEMA: &str = "aegis_bench/1";
const SAMPLE_MS: u128 = 5;

// ── Entrées déterministes (LCG fixe — pas d'heure, pas d'aléa système) ──

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
}

// ── Kernels (implémentations standard du domaine public) ──

/// FNV-1a 64 bits — hachage de 256 octets.
fn fnv1a64(data: &[u8; 256]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in data {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// MurmurHash3 x64 finalizer, chaîne de 64 mélanges (bit-twiddling pur).
fn fmix64_chain(seed: u64) -> u64 {
    let mut k = seed;
    for _ in 0..64 {
        k ^= k >> 33;
        k = k.wrapping_mul(0xff51afd7ed558ccd);
        k ^= k >> 33;
        k = k.wrapping_mul(0xc4ceb9fe1a85ec53);
        k ^= k >> 33;
    }
    k
}

/// Speck64/128 — une ronde du chiffrement par blocs (RSA Labs).
fn speck_round(x: u64, y: u64, k: u64) -> u64 {
    let x = x.rotate_right(8).wrapping_add(y) ^ k;
    let y = y.rotate_left(3) ^ x;
    x ^ y
}

/// ChaCha20 — un double quart-de-tour sur l'état 4×u32.
fn chacha_quarter(s: &mut [u32; 4], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]) ^ s[d];
    s[d] = s[d].rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]) ^ s[b];
    s[b] = s[b].rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]) ^ s[d];
    s[d] = s[d].rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]) ^ s[b];
    s[b] = s[b].rotate_left(7);
}

/// CRC32 (IEEE 802.3) — table calculée une fois, boucle sur 256 octets.
fn crc32(data: &[u8; 256]) -> u32 {
    let mut crc: u32 = 0xffff_ffff;
    for &b in data {
        crc ^= b as u32;
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
    }
    !crc
}

/// Base64 — encodage de 192 octets (64 groupes de 3).
fn base64_encode(data: &[u8; 192]) -> u64 {
    const TBL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut acc: u64 = 0;
    let mut out = [0u8; 256];
    let mut n = 0;
    for chunk in data.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = *chunk.get(1).unwrap_or(&0) as u32;
        let b2 = *chunk.get(2).unwrap_or(&0) as u32;
        let v = (b0 << 16) | (b1 << 8) | b2;
        out[n] = TBL[(v >> 18) as usize & 63];
        out[n + 1] = TBL[(v >> 12) as usize & 63];
        out[n + 2] = TBL[(v >> 6) as usize & 63];
        out[n + 3] = TBL[v as usize & 63];
        n += 4;
        acc = acc.wrapping_add(out[n - 1] as u64);
    }
    acc ^ (out[0] as u64)
}

/// Lehmer64 — RNG multiply-high (u128), séquence de 32 pas.
fn lehmer64(state: &mut u128) -> u64 {
    let mut acc = 0u64;
    for _ in 0..32 {
        *state = (*state)
            .wrapping_mul(0xda942042e4dd58b5)
            .wrapping_add(1);
        acc = acc.wrapping_add((*state >> 64) as u64);
    }
    acc
}

/// xxHash64 — avalanche finale (mixeurs 64 bits standards).
fn xxh64_avalanche(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^= h >> 33;
    h
}

// ── Harnais de mesure ──

struct Kernel {
    name: &'static str,
    f: fn(&mut Lcg) -> u64,
}

const KERNELS: &[Kernel] = &[
    Kernel { name: "fnv1a64_256b", f: |r| fnv1a64(&fill(r)) },
    Kernel { name: "fmix64_chain", f: |r| fmix64_chain(r.next()) },
    Kernel { name: "speck64_round", f: |r| {
        let (a, b, c) = (r.next(), r.next(), r.next());
        speck_round(a, b, c)
    } },
    Kernel { name: "chacha20_quarter", f: |r| {
        let mut s = [
            r.next() as u32, (r.next() >> 32) as u32,
            r.next() as u32, (r.next() >> 32) as u32,
        ];
        for _ in 0..10 {
            chacha_quarter(&mut s, 0, 1, 2, 3);
        }
        s[0] as u64
    } },
    Kernel { name: "crc32_256b", f: |r| crc32(&fill(r)) as u64 },
    Kernel { name: "base64_192b", f: |r| base64_encode(&fill192(r)) },
    Kernel { name: "lehmer64_x32", f: |r| {
        let mut st = ((r.next() as u128) << 64) | r.next() as u128;
        lehmer64(&mut st)
    } },
    Kernel { name: "xxh64_avalanche", f: |r| xxh64_avalanche(r.next()) },
];

fn fill(r: &mut Lcg) -> [u8; 256] {
    let mut v = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        let x = r.next().to_le_bytes();
        v[i..i + 8].copy_from_slice(&x);
        i += 8;
    }
    v
}

fn fill192(r: &mut Lcg) -> [u8; 192] {
    let mut v = [0u8; 192];
    let mut i = 0;
    while i < 192 {
        let x = r.next().to_le_bytes();
        v[i..i + 8].copy_from_slice(&x);
        i += 8;
    }
    v
}

fn measure(k: &Kernel, samples: usize, warmup_ms: u128) -> Vec<f64> {
    let mut r = Lcg(0x9e3779b97f4a7c15);
    let warm_start = Instant::now();
    while warm_start.elapsed().as_millis() < warmup_ms {
        black_box((k.f)(black_box(&mut r)));
    }
    let mut iters = 1usize;
    loop {
        let t0 = Instant::now();
        for _ in 0..iters {
            black_box((k.f)(black_box(&mut r)));
        }
        if t0.elapsed().as_millis() >= SAMPLE_MS || iters >= (1 << 24) {
            break;
        }
        iters *= 2;
    }
    let mut out = Vec::with_capacity(samples);
    for _ in 0..samples {
        let t0 = Instant::now();
        let mut sink = 0u64;
        for _ in 0..iters {
            sink = sink.wrapping_add((k.f)(black_box(&mut r)));
        }
        black_box(sink);
        let dt = t0.elapsed();
        out.push(dt.as_secs_f64() * 1e9 / iters as f64);
    }
    out
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = v.len();
    if n % 2 == 1 {
        v[n / 2]
    } else {
        (v[n / 2 - 1] + v[n / 2]) / 2.0
    }
}

fn mad(v: &[f64], med: f64) -> f64 {
    let mut d: Vec<f64> = v.iter().map(|x| (x - med).abs()).collect();
    median(d.drain(..).collect())
}

fn fmt_ns(x: f64) -> String {
    if x >= 1_000_000.0 {
        format!("{:.2} ms", x / 1e6)
    } else if x >= 1_000.0 {
        format!("{:.2} µs", x / 1e3)
    } else {
        format!("{:.2} ns", x)
    }
}

fn main() {
    let mut samples = 200usize;
    let mut warmup_ms: u128 = 100;
    let mut filter = String::new();
    let mut json_out: Option<String> = None;
    let mut md_out: Option<String> = None;
    let mut args = env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--samples" => {
                samples = args.next().and_then(|v| v.parse().ok()).unwrap_or(200)
            }
            "--warmup-ms" => {
                warmup_ms = args
                    .next()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(100)
            }
            "--filter" => filter = args.next().unwrap_or_default(),
            "--json" => json_out = args.next(),
            "--md" => md_out = args.next(),
            other => {
                eprintln!("option inconnue : {other}");
                eprintln!(
                    "usage : aegis-bench [--samples N] [--warmup-ms MS] \
                     [--filter NOM] [--json FICHIER] [--md FICHIER]"
                );
                std::process::exit(2);
            }
        }
    }

    let target = option_env!("TARGET_ARCH").unwrap_or("?");
    let rustc_v = option_env!("RUSTC_VERSION").unwrap_or("rustc ?");

    let mut results: Vec<(String, f64, f64, f64, usize)> = Vec::new();
    for k in KERNELS {
        if !filter.is_empty() && !k.name.contains(&filter) {
            continue;
        }
        let v = measure(k, samples, warmup_ms);
        let med = median(v.clone());
        let d = mad(&v, med);
        let min = v.iter().cloned().fold(f64::INFINITY, f64::min);
        results.push((k.name.to_string(), med, d, min, v.len()));
        println!(
            "{:20} médiane {:>12}  MAD {:>10}  min {:>10}  ({} éch.)",
            k.name,
            fmt_ns(med),
            fmt_ns(d),
            fmt_ns(min),
            v.len()
        );
    }

    if let Some(path) = json_out {
        let mut j = String::new();
        writeln!(j, "{{").unwrap();
        writeln!(j, "  \"schema\": \"{SCHEMA}\",").unwrap();
        writeln!(j, "  \"target_arch\": \"{target}\",").unwrap();
        writeln!(j, "  \"rustc\": \"{rustc_v}\",").unwrap();
        writeln!(j, "  \"samples\": {samples},").unwrap();
        writeln!(j, "  \"warmup_ms\": {warmup_ms},").unwrap();
        writeln!(j, "  \"kernels\": [").unwrap();
        for (i, (name, med, d, min, _)) in results.iter().enumerate() {
            let comma = if i + 1 < results.len() { "," } else { "" };
            writeln!(
                j,
                "    {{\"name\": \"{name}\", \"median_ns\": {med:.3}, \
                 \"mad_ns\": {d:.3}, \"min_ns\": {min:.3}}}{comma}"
            )
            .unwrap();
        }
        writeln!(j, "  ]").unwrap();
        writeln!(j, "}}").unwrap();
        fs::write(&path, j).expect("écriture JSON");
        println!("JSON → {path}");
    }

    if let Some(path) = md_out {
        let mut m = String::new();
        writeln!(m, "# Aegis-bench v0 — temps réel (protocole publié)").unwrap();
        writeln!(m).unwrap();
        writeln!(
            m,
            "* archi : {target} ; rustc : {rustc_v} ; échantillons : \
             {samples} ; préchauffage : {warmup_ms} ms"
        )
        .unwrap();
        writeln!(
            m,
            "* médiane ± MAD et minimum — robustes au bruit des runners \
             partagés ; le coût statique Aegis (IR) est une autre mesure, \
             jamais confondue avec le temps réel."
        )
        .unwrap();
        writeln!(m).unwrap();
        writeln!(m, "| kernel | médiane | MAD | min |").unwrap();
        writeln!(m, "|---|---|---|---|").unwrap();
        for (name, med, d, min, _) in &results {
            writeln!(
                m,
                "| `{name}` | {} | {} | {} |",
                fmt_ns(*med),
                fmt_ns(*d),
                fmt_ns(*min)
            )
            .unwrap();
        }
        fs::write(&path, m).expect("écriture Markdown");
        println!("Markdown → {path}");
    }
}
