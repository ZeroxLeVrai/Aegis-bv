// Aegis-bv Omega — noyau TCB (SHA-256 + validation IR + coût + profondeur).
// Compilé à la volée par tcb_guard.py. JAMAIS une autorité : le Python de
// référence re-valide et désactive ce noyau au moindre désaccord.
// Protocole ligne : "V\t<w>\t<n>\t<consts|->\t<spec|->"  -> "R\tok\tcodes\tcost\tdepth\tsha"
//                 "B\t<count>" + count lignes V         -> count lignes R (ordre préservé)
//                 "P" -> "PONG" ; "Q" -> sortie.
use std::io::{self, BufRead, Write};

const K: [u32; 64] = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];

fn sha256(msg: &[u8]) -> String {
    let mut h: [u32; 8] = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                           0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    let mut data = msg.to_vec();
    let bits = (msg.len() as u64).wrapping_mul(8);
    data.push(0x80);
    while data.len() % 64 != 56 { data.push(0); }
    data.extend_from_slice(&bits.to_be_bytes());
    for chunk in data.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4*i],chunk[4*i+1],chunk[4*i+2],chunk[4*i+3]]);
        }
        for i in 16..64 {
            let a = w[i-15]; let b = w[i-2];
            let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
            let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let (mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut hh) =
            (h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        h[0]=h[0].wrapping_add(a); h[1]=h[1].wrapping_add(b);
        h[2]=h[2].wrapping_add(c); h[3]=h[3].wrapping_add(d);
        h[4]=h[4].wrapping_add(e); h[5]=h[5].wrapping_add(f);
        h[6]=h[6].wrapping_add(g); h[7]=h[7].wrapping_add(hh);
    }
    let mut s = String::with_capacity(64);
    for v in h.iter() { s.push_str(&format!("{:08x}", v)); }
    s
}

// kind: 0=binaire, 1=shift-const, 2=3 opérandes, 3=unaire
fn op_info(n: &str) -> Option<(u8, u32)> {
    Some(match n {
        "add"|"sub"|"xor"|"and"|"or" => (0,1),
        "mul" => (0,5), "mulhu" => (0,5),
        "udiv"|"urem" => (0,20),
        "shl"|"ashr"|"lshr"|"rotl"|"rotr" => (1,1),
        "icmpeq"|"icmpult"|"icmpslt" => (0,1),
        "select" => (2,1),
        "vadd32"|"vsub32"|"vxor128"|"vxor256"|"vxor512" => (0,1),
        "vshl32"|"vpshufb" => (1,1),
        "lut3" => (2,1), "pmaddwd" => (0,1), "vpmovmskb" => (3,1),
        _ => return None,
    })
}
fn is_simd(n: &str) -> bool {
    matches!(n, "vadd32"|"vsub32"|"vxor128"|"vshl32"|"vpshufb"|"vxor256"|"vxor512"
              |"lut3"|"pmaddwd"|"vpmovmskb")
}
fn simd_ok(n: &str, w: u32) -> bool {
    match n {
        "vadd32"|"vsub32"|"vshl32"|"lut3" => w==128||w==256||w==512,
        "vxor128" => w==128, "vxor256" => w==256, "vxor512" => w==512,
        "vpshufb"|"pmaddwd"|"vpmovmskb" => w==128,
        _ => false,
    }
}

struct Out { ok: bool, codes: Vec<&'static str>, cost: u64, depth: u64, sha: String }

fn process(width_s: &str, n_s: &str, consts_s: &str, spec_s: &str) -> Out {
    let mut o = Out { ok:false, codes:Vec::new(), cost:0, depth:0, sha:String::new() };
    let width: u32 = match width_s.parse() { Ok(v)=>v, Err(_)=>{ o.codes.push("width_invalid"); return o; } };
    if !matches!(width, 8|16|32|64|128|256|512) { o.codes.push("width_invalid"); return o; }
    let n: usize = match n_s.parse() { Ok(v)=>v, Err(_)=>{ o.codes.push("n_inputs_range"); return o; } };
    if n < 1 || n > 8 { o.codes.push("n_inputs_range"); return o; }
    let mask: u128 = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
    let mut consts: Vec<u128> = Vec::new();
    if consts_s != "-" && !consts_s.is_empty() {
        for tok in consts_s.split(',') {
            let v: u128 = match tok.parse::<u128>() {
                Ok(v) => v,
                Err(_) => match tok.parse::<i128>() {
                    Ok(v) if v < 0 => { o.codes.push("const_out_of_mask"); return o; }
                    _ => { o.codes.push("const_type"); return o; }
                }
            };
            if v > mask { o.codes.push("const_out_of_mask"); return o; }
            consts.push(v & mask);
        }
    }
    let consts_too_many = consts.len() > 1024;
    let mut prog: Vec<(String,[i64;3],u64,u8,u32)> = Vec::new();
    if spec_s == "-" || spec_s.is_empty() { o.codes.push("prog_empty"); return o; }
    for part in spec_s.split(';') {
        if part.is_empty() { continue; }
        let (name, rest) = match part.split_once(':') { Some(x)=>x, None=>{ o.codes.push("inst_arity"); return o; } };
        let f: Vec<&str> = rest.split(',').collect();
        if f.len() != 4 { o.codes.push("inst_arity"); return o; }
        let info = match op_info(name) { Some(i)=>i, None=>{ o.codes.push("op_unknown"); return o; } };
        let mut regs = [0i64;3];
        for k in 0..3 {
            regs[k] = match f[k].parse::<i64>() { Ok(v)=>v, Err(_)=>{ o.codes.push("reg_type"); return o; } };
            if regs[k] < 0 { o.codes.push("reg_negative"); return o; }
            if regs[k] > 65536 { o.codes.push("reg_out_of_range"); return o; }
        }
        let imm: u64 = match f[3].parse::<u64>() { Ok(v)=>v, Err(_)=>{ o.codes.push("imm_type"); return o; } };
        if name == "lut3" && imm > 255 { o.codes.push("lut3_imm_range"); return o; }
        if is_simd(name) && !simd_ok(name, width) { o.codes.push("simd_width_invalid"); return o; }
        prog.push((name.to_string(), regs, imm, info.0, info.1));
    }
    if prog.is_empty() { o.codes.push("prog_empty"); return o; }
    if prog.len() > 4096 { o.codes.push("prog_too_large"); return o; }
    if consts_too_many { o.codes.push("consts_too_large"); }
    let n_base = n + consts.len();
    if n_base + prog.len() > 8192 { o.codes.push("registers_too_large"); }
    if !o.codes.is_empty() { return o; }
    let mut depth = vec![0u64; n_base + prog.len()];
    let mut max_depth = 0u64;
    for (i, inst) in prog.iter().enumerate() {
        let (_name, regs, _imm, kind, cost) = inst;
        let refs: Vec<usize> = match kind {
            1 => vec![regs[0] as usize, regs[1] as usize],
            2 => vec![regs[0] as usize, regs[1] as usize, regs[2] as usize],
            3 => vec![regs[0] as usize],
            _ => vec![regs[0] as usize, regs[1] as usize],
        };
        let limit = n_base + i;
        for r in refs.iter() { if *r >= limit { o.codes.push("reg_forward"); return o; } }
        if *kind == 1 && !(regs[1] as usize >= n && (regs[1] as usize) < n_base) {
            o.codes.push("shift_const_reg"); return o;
        }
        let mut base = 0u64;
        for r in refs.iter() { if depth[*r] > base { base = depth[*r]; } }
        depth[n_base + i] = base + 1;
        if base + 1 > max_depth { max_depth = base + 1; }
        o.cost += *cost as u64;
    }
    if max_depth > 1024 { o.codes.push("depth_too_large"); return o; }
    let mut canon = format!("tcb1|w={}|n={}|c=", width, n);
    for (k, c) in consts.iter().enumerate() {
        if k > 0 { canon.push(','); }
        canon.push_str(&c.to_string());
    }
    canon.push('|');
    for (i, inst) in prog.iter().enumerate() {
        if i > 0 { canon.push(';'); }
        canon.push_str(&format!("{}:{},{},{},{}", inst.0, inst.1[0], inst.1[1], inst.1[2], inst.2));
    }
    o.sha = sha256(canon.as_bytes());
    o.depth = max_depth;
    o.ok = o.codes.is_empty();
    o
}

fn line_out(o: &Out) -> String {
    let codes = if o.codes.is_empty() { "-".to_string() } else { o.codes.join(",") };
    format!("R\t{}\t{}\t{}\t{}\t{}", if o.ok {1} else {0}, codes, o.cost, o.depth,
            if o.sha.is_empty() { "-" } else { &o.sha })
}

fn handle(line: &str) -> Option<String> {
    let f: Vec<&str> = line.split('\t').collect();
    if f.is_empty() { return None; }
    if f[0] == "P" { return Some("PONG".to_string()); }
    if f[0] == "Q" { return None; }
    if f[0] == "V" && f.len() == 5 {
        return Some(line_out(&process(f[1], f[2], f[3], f[4])));
    }
    Some("R\t0\trequest_invalid\t0\t0\t-".to_string())
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut lines = stdin.lock().lines();
    while let Some(Ok(line)) = lines.next() {
        let line = line.trim_end_matches('\r').to_string();
        if line.is_empty() { continue; }
        if line == "Q" { break; }
        let head: Vec<&str> = line.split('\t').collect();
        if head[0] == "B" && head.len() == 2 {
            let count: usize = head[1].parse().unwrap_or(0);
            let mut jobs: Vec<String> = Vec::with_capacity(count);
            for _ in 0..count {
                match lines.next() { Some(Ok(l)) => jobs.push(l), _ => break }
            }
            let results: Vec<String> = if jobs.len() > 1 {
                let nthreads = std::thread::available_parallelism()
                    .map(|v| v.get()).unwrap_or(1).min(jobs.len()).min(16);
                let chunk = (jobs.len() + nthreads - 1) / nthreads;
                let mut acc: Vec<Vec<String>> = Vec::new();
                std::thread::scope(|scope| {
                    let mut handles = Vec::new();
                    for part in jobs.chunks(chunk.max(1)) {
                        handles.push(scope.spawn(move || {
                            part.iter().map(|j| handle(j).unwrap_or_else(
                                || "R\t0\trequest_invalid\t0\t0\t-".to_string())).collect::<Vec<String>>()
                        }));
                    }
                    for h in handles { acc.push(h.join().unwrap_or_default()); }
                });
                acc.into_iter().flatten().collect()
            } else {
                jobs.iter().map(|j| handle(j).unwrap_or_else(
                    || "R\t0\trequest_invalid\t0\t0\t-".to_string())).collect()
            };
            for r in results { let _ = writeln!(out, "{}", r); }
            let _ = out.flush();
            continue;
        }
        if let Some(r) = handle(&line) { let _ = writeln!(out, "{}", r); }
        let _ = out.flush();
    }
}
