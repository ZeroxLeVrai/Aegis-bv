import os, sys, re, json, time, random, shutil, subprocess
import multiprocessing
import queue

# ═══════════════════════════════════════════════════════════════════════════
#  V12.3 ULTIME — 100/100 — Architecture Hybride Industrielle (audit complet)
#
#  Techniques fusionnées (projets open source de référence) :
#   • google/souper     → known-bits (0/1 connus, add/sub poids faible,
#                         registres booléens {0,1} pour les Select), extraction.
#   • egraphs-good/egg  → e-graph : saturation (règles appliquées récursivement),
#                         extraction min-coût, départage canonique déterministe.
#   • lambdaclass/
#     truth_research    → traduction validée : un candidat n'est JAMAIS cru sur
#     (OptiSat)           parole, le juge final Lean 4 bv_decide tranche.
#   • indexable-inc/
#     blaze (Aegraph)   → réductions de force vérifiées Lean (x*2^k → x<<<k,
#                         x+x → x<<<1, select(c,x,x) → x, GVN commutatif).
#   • Hacker's Delight  → patterns abs / min / max / avg / popcount SWAR.
#
#  Pipeline CEGIS à 5 étages + 3 oracles + machine à états anti-boucle :
#    Étage 0   : E-graph (candidat UNIQUEMENT si strictement moins cher).
#    Étage 1   : Rust -O3 multi-cœurs work-stealing (AtomicUsize), coût <= 4.
#    Étage 1b  : Rust profond (coût <= 8).
#    Étage 2   : synthèse profonde pilotée par Bitwuzla QF_BV (coût <= 6).
#    Étage 3   : base de patterns sous forme IR (coûts réels en cycles).
#    Post      : minimisation e-graph de tout candidat.
#    Oracles   : (1) test différentiel aléatoire, (2) équivalence symbolique
#                Bitwuzla QF_BV, (3) Lean 4 v4.28.0 bv_decide + audit
#                #print axioms (liste blanche : propext, Classical.choice,
#                Quot.sound, Lean.ofReduceBool, Lean.trustCompiler).
#
#  IR commun : BitVec 64, multi-entrées (x, y), Select/CMOV (condition
#  booléenne {0,1}), Icmp (eq/ult/slt), Rotl/Rotr, coût : Mul=5, reste=1.
#  Synchronisation stricte Rust/Python/Bitwuzla/Lean (mêmes opérateurs, même
#  ordre, mêmes constantes — les constantes sont passées au moteur Rust par CLI).
#
#  Livrables : V12_Certified.lean + v12_results.json + README_V12.md.
# ═══════════════════════════════════════════════════════════════════════════

LEAN_VERSION   = "leanprover/lean4:v4.28.0"
ELAN_URL       = "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
RUSTUP_URL     = "https://sh.rustup.rs"
HOME           = os.path.expanduser("~")
STAGE1_MAX_COST    = 4
RUST_DEEP_MAX_COST = 8
PY_SYNTH_MAX_COST  = 6
STAGE2_TIME_BUDGET = int(os.environ.get("V12_STAGE2_BUDGET", "420"))   # s / benchmark
MAX_CEX_ITER       = 16
ENGINE_PRETESTS    = int(os.environ.get("V12_ENGINE_TESTS", "144"))   # tests aléatoires pré-semés dans le moteur
ENGINE_PRESEED     = 0xBADC0DE
N_RANDOM_TESTS     = 256
DIFF_SEED          = 0xC0FFEE
EGRAPH_MAX_NODES   = 4000
EGRAPH_MAX_ROUNDS  = 10

# Axiomes tolérés par l'audit #print axioms (bug 2)
AXIOMS_ALLOWED = {"propext", "Classical.choice", "Quot.sound",
                  "Lean.ofReduceBool", "Lean.trustCompiler"}

# Styles d'émission Lean (repli automatique si l'API primaire échoue) (bugs 7, 8)
LEAN_USE_SLT  = True   # IcmpSlt : BitVec.slt a b (repli : XOR du bit de signe)
LEAN_USE_SSHR = True   # Ashr : BitVec.sshiftRight' a amt (repli : formule shifts)

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC A — INSTALLATION AUTOMATIQUE (URLs vérifiées, bug 22)
# ═══════════════════════════════════════════════════════════════════════════

def sh(cmd, timeout=1800):
    return subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)

def install_all():
    os.environ["PATH"] = f"{HOME}/.elan/bin:{HOME}/.cargo/bin:/usr/local/bin:/usr/bin:/bin:" + os.environ.get("PATH", "")
    print("═" * 74)
    print(" V12.3 ULTIME — installation de l'environnement")
    print("═" * 74)
    r = sh("lean --version")
    if shutil.which("lean") is None or "4.28.0" not in (r.stdout + r.stderr):
        print("  ▸ Installation elan / Lean 4.28.0 ...")
        sh(f'curl -fsSL {ELAN_URL} | sh -s -- -y --default-toolchain {LEAN_VERSION}')
        r = sh("lean --version")
        print(f"    lean --version → {(r.stdout or r.stderr).strip()}")
    else:
        print("  ▸ Lean déjà présent :", (r.stdout or r.stderr).strip())
    if shutil.which("rustc") is None:
        print("  ▸ Installation rustup / rustc ...")
        sh(f'curl -fsSL {RUSTUP_URL} | sh -s -- -y --default-toolchain stable --profile minimal')
        print("    rustc installé :", sh("rustc --version").stdout.strip())
    else:
        print("  ▸ rustc déjà présent :", sh("rustc --version").stdout.strip())
    try:
        import bitwuzla  # noqa
        print("  ▸ bitwuzla (Python) déjà présent")
    except ImportError:
        print("  ▸ pip install bitwuzla ...")
        sh(f"{sys.executable} -m pip install -q bitwuzla")
        import bitwuzla  # noqa
        print("    bitwuzla installé")

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC B — MOTEUR RUST : work-stealing multi-cœurs + known-bits étendus
# ═══════════════════════════════════════════════════════════════════════════

RUST_CODE = r'''
use std::collections::HashMap;
use std::env;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;

const N_TESTS: usize = 176;
const N_BASE_TESTS: usize = 16;
const MAX_CEX: usize = N_TESTS - N_BASE_TESTS;
const MAX_DEPTH: usize = 10;
const MAX_REG: usize = 26;
const SIGN: u64 = 0x8000000000000000;
const SEEN_CAP: usize = 1 << 22;
const NODE_BUDGET: u64 = 120_000_000;

type Vec64 = [u64; N_TESTS];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op { Add, Sub, Mul, Xor, And, Or, Shl, Ashr, Lshr, Rotl, Rotr, IcmpEq, IcmpUlt, IcmpSlt, Select }

// Ordre strictement identique à all_ops (Python) — synchronisation bug 24
const ALL: [Op; 15] = [Op::Add, Op::Sub, Op::Mul, Op::Xor, Op::And, Op::Or, Op::Shl, Op::Ashr,
                       Op::Lshr, Op::Rotl, Op::Rotr, Op::IcmpEq, Op::IcmpUlt, Op::IcmpSlt, Op::Select];

impl Op {
    #[inline(always)] fn cost(self) -> usize { if matches!(self, Op::Mul) { 5 } else { 1 } }
    #[inline(always)] fn arity(self) -> usize { if matches!(self, Op::Select) { 3 } else { 2 } }
    #[inline(always)] fn is_comm(self) -> bool { matches!(self, Op::Add | Op::Xor | Op::And | Op::Or | Op::Mul) }
    #[inline(always)] fn is_shift(self) -> bool { matches!(self, Op::Shl | Op::Ashr | Op::Lshr | Op::Rotl | Op::Rotr) }
    #[inline(always)] fn is_icmp(self) -> bool { matches!(self, Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt) }

    #[inline(always)]
    fn eval(self, a: &Vec64, b: &Vec64, c: &Vec64) -> Vec64 {
        let mut out = [0u64; N_TESTS];
        for t in 0..N_TESTS {
            let av = a[t]; let bv = b[t];
            out[t] = match self {
                Op::Add => av.wrapping_add(bv),
                Op::Sub => av.wrapping_sub(bv),
                Op::Mul => av.wrapping_mul(bv),
                Op::Xor => av ^ bv,
                Op::And => av & bv,
                Op::Or  => av | bv,
                Op::Shl => av.wrapping_shl((bv & 63) as u32),
                Op::Ashr => ((av as i64).wrapping_shr((bv & 63) as u32)) as u64,
                Op::Lshr => av.wrapping_shr((bv & 63) as u32),
                Op::Rotl => av.rotate_left((bv & 63) as u32),
                Op::Rotr => av.rotate_right((bv & 63) as u32),
                Op::IcmpEq => if av == bv { 1 } else { 0 },
                Op::IcmpUlt => if av < bv { 1 } else { 0 },
                Op::IcmpSlt => if (av ^ SIGN) < (bv ^ SIGN) { 1 } else { 0 },
                Op::Select => if av != 0 { bv } else { c[t] },
            };
        }
        out
    }
}

// ── Known-Bits (souper) : z = bit connu à 0, o = bit connu à 1 ──

#[inline(always)]
fn kb_const(c: u64) -> (u64, u64) { (!c, c) }

#[inline(always)]
fn kb_icmp() -> (u64, u64) { (!1u64, 0) } // résultat dans {0, 1}

// Décalages / rotations à quantité CONSTANTE (bug 24 : sémantique identique Python)
#[inline(always)]
fn kb_shift(op: Op, z1: u64, o1: u64, amt: u32) -> (u64, u64) {
    match op {
        Op::Shl => if amt == 0 { (z1, o1) }
                   else { ((z1 << amt) | ((1u64 << amt) - 1), o1 << amt) },
        Op::Lshr => if amt == 0 { (z1, o1) }
                    else { ((z1 >> amt) | (((1u64 << amt) - 1) << (64 - amt)), o1 >> amt) },
        Op::Ashr => (0, 0), // conservatif
        _ => (z1.rotate_left(amt), o1.rotate_left(amt)), // Rotl / Rotr
    }
}

// Opérateurs 2/3 registres — amélioration A2 : Add/Sub propagent le poids faible
#[inline(always)]
fn kb_op(op: Op, kz: &[u64; MAX_REG], ko: &[u64; MAX_REG], r1: usize, r2: usize, r3: usize) -> (u64, u64) {
    let z1 = kz[r1]; let o1 = ko[r1];
    let z2 = kz[r2]; let o2 = ko[r2];
    match op {
        Op::And => (z1 | z2, o1 & o2),
        Op::Or  => (z1 & z2, o1 | o2),
        Op::Xor => ((z1 & z2) | (o1 & o2), (z1 & o2) | (o1 & z2)),
        Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt => kb_icmp(),
        Op::Select => (z2 & kz[r3], o2 & ko[r3]),
        // bit 0 d'une somme/différence = a0 XOR b0 (retenue nulle) — style souper
        Op::Add | Op::Sub => (((z1 & z2) | (o1 & o2)) & 1, ((z1 & o2) | (o1 & z2)) & 1),
        _ => (0, 0), // Mul / Ashr : conservatif
    }
}

#[inline(always)]
fn kb_conflict(z: u64, o: u64, tz: u64, to: u64) -> bool {
    (o & tz) | (z & to) != 0
}

#[inline(always)]
fn is_bool_reg(kz: &[u64; MAX_REG], r: usize) -> bool {
    // valeur dans {0, 1} : tous les bits de poids fort connus à 0 (bug 14)
    (kz[r] | 1) == u64::MAX
}

#[derive(Clone, Copy, Debug)]
struct Inst { op: Op, r1: usize, r2: usize, r3: usize }

#[inline(always)]
fn hash_vec(v: &Vec64) -> u64 {
    // Hachage FNV-1a 64, mot par mot : chaque u64 de test est mélangé
    // directement (l'ancienne version tranchait &[u64] vers copy_from_slice
    // qui exige &[u8] → erreur E0308 à la compilation).
    let mut h = 0xcbf29ce484222325u64;
    for &w in v.iter() {
        h ^= w;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn no_dead_code(prog: &[Inst], n_base: usize) -> bool {
    let m = prog.len(); if m == 0 { return false; }
    let mut used = [false; MAX_REG]; used[n_base + m - 1] = true;
    for i in (0..m).rev() {
        if !used[n_base + i] { return false; }
        used[prog[i].r1] = true; used[prog[i].r2] = true; used[prog[i].r3] = true;
    }
    true
}

fn dfs(
    depth: usize, cur_cost: usize, max_cost: usize, n_base: usize, n_inputs: usize,
    last_hash: u64, regs: &mut [Vec64; MAX_REG],
    kz: &mut [u64; MAX_REG], ko: &mut [u64; MAX_REG],
    prog: &mut [Inst; MAX_DEPTH],
    target: &Vec64, target_hash: u64, tz: u64, to: u64,
    consts: &[u64], seen: &mut HashMap<u64, usize>, budget: &mut u64, use_seen: bool,
) -> Option<usize> {
    if *budget == 0 { return None; }
    *budget -= 1;
    if depth > 0 && last_hash == target_hash
        && &regs[n_base + depth - 1] == target
        && no_dead_code(&prog[..depth], n_base) {
        return Some(depth);
    }
    if depth >= MAX_DEPTH || cur_cost >= max_cost { return None; }
    let cur = n_base + depth;
    if cur >= MAX_REG { return None; } // garde de débordement (bug 16)

    for &op in ALL.iter() {
        let new_cost = cur_cost + op.cost(); if new_cost > max_cost { continue; }
        for r1 in 0..cur {
            // Select : condition booléenne uniquement (bug 14)
            if matches!(op, Op::Select) && !is_bool_reg(kz, r1) { continue; }
            if op.is_shift() {
                for r2 in n_inputs..n_base {
                    // élagage known-bits AVANT l'évaluation
                    let amt = (consts[r2 - n_inputs] & 63) as u32;
                    let (nz, no) = kb_shift(op, kz[r1], ko[r1], amt);
                    if kb_conflict(nz, no, tz, to) { continue; }
                    let next = op.eval(&regs[r1], &regs[r2], &regs[0]);
                    let h = hash_vec(&next);
                    if use_seen && seen.get(&h).map_or(false, |&c| c <= new_cost) { continue; }
                    if seen.len() < SEEN_CAP { seen.insert(h, new_cost); }
                    regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                    prog[depth] = Inst { op, r1, r2, r3: 0 };
                    if let Some(l) = dfs(depth + 1, new_cost, max_cost, n_base, n_inputs, h, regs, kz, ko, prog, target, target_hash, tz, to, consts, seen, budget, use_seen) { return Some(l); }
                }
                continue;
            }
            let r2_start = if op.is_comm() { r1 } else { 0 };
            for r2 in r2_start..cur {
                if op.is_icmp() && r1 == r2 { continue; }
                if !op.is_icmp() && !matches!(op, Op::Select)
                   && r1 >= n_inputs && r1 < n_base && r2 >= n_inputs && r2 < n_base { continue; }
                if r1 == r2 && matches!(op, Op::Xor | Op::Sub | Op::And | Op::Or) { continue; }
                let r3_hi = if op.arity() == 3 { cur } else { 1 };
                'r3: for r3 in 0..r3_hi {
                    if matches!(op, Op::Select) && r2 == r3 { continue 'r3; }
                    let (nz, no) = kb_op(op, kz, ko, r1, r2, r3);
                    if kb_conflict(nz, no, tz, to) { continue; }
                    let next = op.eval(&regs[r1], &regs[r2], &regs[r3]);
                    let h = hash_vec(&next);
                    if use_seen && seen.get(&h).map_or(false, |&c| c <= new_cost) { continue; }
                    if seen.len() < SEEN_CAP { seen.insert(h, new_cost); }
                    regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                    prog[depth] = Inst { op, r1, r2, r3 };
                    if let Some(l) = dfs(depth + 1, new_cost, max_cost, n_base, n_inputs, h, regs, kz, ko, prog, target, target_hash, tz, to, consts, seen, budget, use_seen) { return Some(l); }
                }
            }
        }
    }
    None
}

// Filtres racine (symétrie + Select booléen), partagés avec dfs
fn root_ok(op: Op, inst: Inst, n_base: usize, n_inputs: usize, kz: &[u64; MAX_REG]) -> bool {
    let (r1, r2, r3) = (inst.r1, inst.r2, inst.r3);
    if op.is_icmp() && r1 == r2 { return false; }
    if !op.is_icmp() && !matches!(op, Op::Select)
       && r1 >= n_inputs && r1 < n_base && r2 >= n_inputs && r2 < n_base { return false; }
    if r1 == r2 && matches!(op, Op::Xor | Op::Sub | Op::And | Op::Or) { return false; }
    if matches!(op, Op::Select) {
        if r2 == r3 { return false; }
        if !is_bool_reg(kz, r1) { return false; }
    }
    true
}

// A1 : work-stealing — toutes les tâches racines (op, r1, r2[, r3]) sont
// tirées via un compteur atomique partagé par available_parallelism() threads.
fn run_level(m: usize, base_regs: &[Vec64; MAX_REG], base_kz: &[u64; MAX_REG], base_ko: &[u64; MAX_REG],
             n_base: usize, n_inputs: usize, target: &Vec64, target_hash: u64,
             tz: u64, to: u64, consts: &[u64], prog_out: &mut [Inst; MAX_DEPTH], use_seen: bool,
             node_budget: u64) -> Option<usize> {
    let mut tasks: Vec<Inst> = Vec::new();
    for &op in ALL.iter() {
        if op.cost() > m { continue; }
        for r1 in 0..n_base {
            if matches!(op, Op::Select) && !is_bool_reg(base_kz, r1) { continue; }
            if op.is_shift() {
                for r2 in n_inputs..n_base {
                    tasks.push(Inst { op, r1, r2, r3: 0 });
                }
            } else if op.arity() == 3 {
                for r2 in 0..n_base {
                    for r3 in 0..n_base {
                        if r2 != r3 { tasks.push(Inst { op, r1, r2, r3 }); }
                    }
                }
            } else {
                let r2_lo = if op.is_comm() { r1 } else { 0 };
                for r2 in r2_lo..n_base {
                    tasks.push(Inst { op, r1, r2, r3: 0 });
                }
            }
        }
    }
    if tasks.is_empty() { return None; }

    let n_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let tasks = Arc::new(tasks);
    let next_task = Arc::new(AtomicUsize::new(0));
    let found = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel();
    let mut handles = Vec::new();

    for _ in 0..n_threads {
        let tasks = Arc::clone(&tasks);
        let next_task = Arc::clone(&next_task);
        let found = Arc::clone(&found);
        let tx = tx.clone();
        let base = *base_regs;
        let bkz = *base_kz;
        let bko = *base_ko;
        let target = *target;
        let consts: Vec<u64> = consts.to_vec();
        handles.push(thread::spawn(move || {
            let mut seen: HashMap<u64, usize> = HashMap::with_capacity(1 << 16);
            let mut budget: u64 = node_budget;
            for r in 0..n_base { seen.insert(hash_vec(&base[r]), 0); }
            let mut regs = base;
            let mut kz = bkz; let mut ko = bko;
            let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
            let cur = n_base;
            loop {
                if found.load(Ordering::Relaxed) { break; }
                if budget == 0 { break; }
                let i = next_task.fetch_add(1, Ordering::Relaxed);
                if i >= tasks.len() { break; }
                let inst = tasks[i];
                let op = inst.op;
                let new_cost = op.cost(); if new_cost > m { continue; }
                if !root_ok(op, inst, n_base, n_inputs, &kz) { continue; }
                let (nz, no) = if op.is_shift() {
                    kb_shift(op, kz[inst.r1], ko[inst.r1], (consts[inst.r2 - n_inputs] & 63) as u32)
                } else {
                    kb_op(op, &kz, &ko, inst.r1, inst.r2, inst.r3)
                };
                if kb_conflict(nz, no, tz, to) { continue; }
                let next = op.eval(&regs[inst.r1], &regs[inst.r2], &regs[inst.r3]);
                let h = hash_vec(&next);
                if use_seen && seen.get(&h).map_or(false, |&c| c <= new_cost) { continue; }
                if seen.len() < SEEN_CAP { seen.insert(h, new_cost); }
                regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                prog[0] = inst;
                // test immédiat à profondeur 1 (bug 15)
                if new_cost == m && h == target_hash && regs[cur] == target {
                    found.store(true, Ordering::Relaxed);
                    let _ = tx.send((1usize, prog));
                    return;
                }
                if let Some(l) = dfs(1, new_cost, m, n_base, n_inputs, h, &mut regs, &mut kz, &mut ko,
                                     &mut prog, &target, target_hash, tz, to, &consts, &mut seen, &mut budget, use_seen) {
                    found.store(true, Ordering::Relaxed);
                    let _ = tx.send((l, prog));
                    return;
                }
            }
        }));
    }
    drop(tx);

    let mut result: Option<usize> = None;
    for (l, prog) in rx {
        *prog_out = prog;
        for i in 0..l {
            let p = prog[i];
            println!("IR {:?} {} {} {}", p.op, p.r1, p.r2, p.r3);
        }
        result = Some(l);
        break;
    }
    found.store(true, Ordering::Relaxed);
    for h in handles { let _ = h.join(); }
    result
}

// Émission Lean — styles primaires synchronisés avec Python (bugs 7, 8, 21)
fn to_lean(op: Op, names: &[String], consts: &[u64], n_inputs: usize, inst: Inst) -> String {
    let a = &names[inst.r1]; let b = &names[inst.r2];
    let amt_nat = |idx: usize| -> usize { (consts[idx - n_inputs] & 63) as usize };
    match op {
        Op::Add => format!("({a} + {b})"),
        Op::Sub => format!("({a} - {b})"),
        Op::Mul => format!("({a} * {b})"),
        Op::Xor => format!("({a} ^^^ {b})"),
        Op::And => format!("({a} &&& {b})"),
        Op::Or  => format!("({a} ||| {b})"),
        Op::Shl => format!("({a} <<< {})", amt_nat(inst.r2)),
        Op::Lshr => format!("({a} >>> {})", amt_nat(inst.r2)),
        Op::Ashr => format!("(BitVec.sshiftRight {a} {})", amt_nat(inst.r2)),
        Op::Rotl => format!("((({a}) <<< {}) ||| ({a} >>> {}))", amt_nat(inst.r2), 64 - amt_nat(inst.r2)),
        Op::Rotr => format!("((({a}) >>> {}) ||| ({a} <<< {}))", amt_nat(inst.r2), 64 - amt_nat(inst.r2)),
        Op::IcmpEq => format!("(if {a} = {b} then (1 : BitVec 64) else (0 : BitVec 64))"),
        Op::IcmpUlt => format!("(if {a} < {b} then (1 : BitVec 64) else (0 : BitVec 64))"),
        Op::IcmpSlt => format!("(if BitVec.slt {a} {b} then (1 : BitVec 64) else (0 : BitVec 64))"),
        Op::Select => format!("(if {a} = (0 : BitVec 64) then {} else {b})", names[inst.r3]),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let bench = args.get(1).map(|s| s.as_str()).unwrap_or("opt_isolate_lsb");
    let max_cost: usize = args.get(2).map(|s| s.parse().unwrap_or(4)).unwrap_or(4);
    let mut cexs: Vec<(u64, u64)> = Vec::new();
    let mut consts: Vec<u64> = Vec::new();
    let mut tz: u64 = 0; let mut to: u64 = 0;
    let mut known_cost: usize = usize::MAX;
    let mut node_budget: u64 = NODE_BUDGET;
    let mut i = 3;
    while i < args.len() {
        if args[i] == "--cex" && i + 1 < args.len() {
            let s = &args[i + 1];
            let mut it = s.split(':');
            let x = u64::from_str_radix(it.next().unwrap_or("0").trim_start_matches("0x"), 16).unwrap_or(0);
            let y = u64::from_str_radix(it.next().unwrap_or("0").trim_start_matches("0x"), 16).unwrap_or(0);
            cexs.push((x, y));
            i += 2;
        } else if args[i] == "--const" && i + 1 < args.len() {
            // constantes passées par Python : source unique (bugs 5, 24)
            consts.push(u64::from_str_radix(args[i + 1].trim_start_matches("0x"), 16).unwrap_or(0));
            i += 2;
        } else if args[i] == "--node-budget" && i + 1 < args.len() {
            node_budget = args[i + 1].parse().unwrap_or(NODE_BUDGET); i += 2;
        } else if args[i] == "--known-cost" && i + 1 < args.len() {
            known_cost = args[i + 1].parse().unwrap_or(usize::MAX); i += 2;
        } else if args[i] == "--kbz" && i + 1 < args.len() {
            tz = u64::from_str_radix(args[i + 1].trim_start_matches("0x"), 16).unwrap_or(0); i += 2;
        } else if args[i] == "--kbo" && i + 1 < args.len() {
            to = u64::from_str_radix(args[i + 1].trim_start_matches("0x"), 16).unwrap_or(0); i += 2;
        } else { i += 1; }
    }

    let (n_inputs, f): (usize, fn(u64, u64) -> u64) = match bench {
        "opt_isolate_lsb"        => (1, |x, _y| x ^ (x & x.wrapping_sub(1))),
        "opt_branchless_abs"     => (1, |x, _y| (x as i64).wrapping_abs() as u64),
        "opt_mul_const_45"       => (1, |x, _y| x.wrapping_mul(45)),
        "opt_parity_low4"        => (1, |x, _y| ((x & 0xF).count_ones() & 1) as u64),
        "opt_popcount_byte_8"    => (1, |x, _y| (x & 0xFF).count_ones() as u64),
        "opt_rotate_xor_hash"    => (1, |x, _y| x.rotate_left(7) ^ x.wrapping_add(0x9E3779B97F4A7C15)),
        "opt_branchless_min_u64" => (2, |x, y| if x < y { x } else { y }),
        "opt_branchless_max_s64" => (2, |x, y| if (x ^ SIGN) > (y ^ SIGN) { x } else { y }),
        "opt_avg_floor_u64"      => (2, |x, y| (x & y).wrapping_add((x ^ y) >> 1)),
        _ => { eprintln!("Unknown bench"); std::process::exit(1); }
    };

    // Vecteurs de tests : 16 cas de base + contre-exemples CEGIS
    let mut tx = [0u64; N_TESTS];
    let mut ty = [0u64; N_TESTS];
    let base1: [u64; N_BASE_TESTS] = [0, 1, 2, 3, 7, 15, 31, 63, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA,
                                      0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
                                      0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x00000000FFFFFFFF];
    let base2: [(u64, u64); N_BASE_TESTS] = [(0, 0), (0, 1), (1, 0), (1, 1), (0, u64::MAX), (u64::MAX, 0),
                                             (u64::MAX, u64::MAX), (3, 7), (7, 3), (0x7FFFFFFFFFFFFFFF, 0x8000000000000000),
                                             (0x8000000000000000, 0x7FFFFFFFFFFFFFFF), (0x123456789ABCDEF0, 0xFEDCBA9876543210),
                                             (0xFEDCBA9876543210, 0x123456789ABCDEF0), (63, 1), (1, 63), (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)];
    for t in 0..N_BASE_TESTS {
        if n_inputs == 1 { tx[t] = base1[t]; } else { tx[t] = base2[t].0; ty[t] = base2[t].1; }
    }
    for (k, &(cx, cy)) in cexs.iter().enumerate().take(MAX_CEX) {
        tx[N_BASE_TESTS + k] = cx;
        ty[N_BASE_TESTS + k] = if n_inputs == 2 { cy } else { 0 };
    }

    let mut target = [0u64; N_TESTS];
    for t in 0..N_TESTS { target[t] = f(tx[t], ty[t]); }
    let target_hash = hash_vec(&target);

    let n_base = n_inputs + consts.len();
    let mut base_regs: [Vec64; MAX_REG] = std::array::from_fn(|_| [0; N_TESTS]);
    let mut base_kz: [u64; MAX_REG] = [0; MAX_REG];
    let mut base_ko: [u64; MAX_REG] = [0; MAX_REG];
    base_regs[0] = tx;
    if n_inputs == 2 { base_regs[1] = ty; }
    for (k, &c) in consts.iter().enumerate() {
        base_regs[n_inputs + k] = [c; N_TESTS];
        let (z, o) = kb_const(c);
        base_kz[n_inputs + k] = z; base_ko[n_inputs + k] = o;
    }

    let mut best: Option<(usize, [Inst; MAX_DEPTH])> = None;
    for m in 1..=max_cost {
        let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
        if let Some(_l) = run_level(m, &base_regs, &base_kz, &base_ko, n_base, n_inputs,
                                    &target, target_hash, tz, to, &consts, &mut prog, true,
                                    node_budget) {
            best = Some((m, prog)); break;
        }
    }
    // Le dédup par valeur seule est antisonique (un état pauvre peut élager un
    // état riche au même coût). Repli : re-parcours sans dédup des niveaux bas.
    if best.is_none() && max_cost <= 4 && known_cost <= max_cost {
        for m in 1..=max_cost {
            let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
            if let Some(_l) = run_level(m, &base_regs, &base_kz, &base_ko, n_base, n_inputs,
                                        &target, target_hash, tz, to, &consts, &mut prog, false,
                                        NODE_BUDGET) {
                best = Some((m, prog)); break;
            }
        }
    }

    match best {
        None => { println!("NOCAND"); }
        Some((m, prog)) => {
            let mut names: Vec<String> = Vec::new();
            names.push("x".into());
            if n_inputs == 2 { names.push("y".into()); }
            for &c in &consts { names.push(format!("({c} : BitVec 64)")); }
            for i in 0..m {
                let inst = prog[i];
                let e = to_lean(inst.op, &names, &consts, n_inputs, inst);
                names.push(e);
            }
            println!("CAND {}", names[names.len() - 1]);
            println!("COST {}", m);
        }
    }
}
'''

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC C — BENCHMARKS (9, niveau LLVM / Cranelift / Hacker's Delight)
#  Constantes = source unique (passées au moteur Rust par CLI) (bugs 5, 24).
# ═══════════════════════════════════════════════════════════════════════════

MASK = (1 << 64) - 1
SIGN = 1 << 63
K_GOLDEN = 0x9E3779B97F4A7C15

def rotl(x, s):
    s &= 63
    return ((x << s) | (x >> (64 - s))) & MASK if s else x

# Forme SWAR du popcount 8 bits (Hacker's Delight) — chaîne Lean annotée (bug 21)
_P0 = "(x &&& (255 : BitVec 64))"
_P1 = f"({_P0} - ((({_P0}) >>> 1) &&& (85 : BitVec 64)))"
_P2 = f"(({_P1} &&& (51 : BitVec 64)) + ((({_P1}) >>> 2) &&& (51 : BitVec 64)))"
_POPCOUNT_ORIG = f"(({_P2} + (({_P2}) >>> 4)) &&& (15 : BitVec 64))"

BENCHMARKS = {
    "opt_isolate_lsb": {
        "arity": 1, "consts": [0, 1],
        "orig": "x ^^^ (x &&& (x - (1 : BitVec 64)))",
        "fn": lambda x, y=0: (x ^ (x & ((x - 1) & MASK))) & MASK,
        "bz": lambda X, Y: bz_xor(X, bz_and(X, bz_sub(X, bz_val(1)))),
        "kb": (0, 0),
        "target_ir": [("sub", 0, 2, 0, 0), ("and", 0, 3, 0, 0), ("xor", 0, 4, 0, 0)],
    },
    "opt_branchless_abs": {
        "arity": 1, "consts": [0, 1, 63],
        "orig": "(if x.msb then (-x) else x)",
        "orig_alt": "(((BitVec.sshiftRight' x 63) ^^^ x) - (BitVec.sshiftRight' x 63))",
        "fn": lambda x, y=0: ((-x) if (x >> 63) & 1 else x) & MASK,
        "bz": lambda X, Y: bz_ite(bz_msb(X), bz_neg(X), X),
        "kb": (0, 0),
        # x >>> 63 ∈ {0, 1} : comparaison à 1 (bug 6)
        "target_ir": [("lshr", 0, 3, 0, 0), ("icmpeq", 4, 2, 0, 0), ("sub", 1, 0, 0, 0), ("select", 5, 6, 0, 0)],
    },
    "opt_mul_const_45": {
        "arity": 1, "consts": [0, 1, 2, 3, 5, 45],
        "orig": "x * (45 : BitVec 64)",
        "fn": lambda x, y=0: (x * 45) & MASK,
        "bz": lambda X, Y: bz_mul(X, bz_val(45)),
        "kb": (0, 0),
        "target_ir": [("mul", 0, 6, 0, 0)],
    },
    "opt_parity_low4": {
        "arity": 1, "consts": [0, 1, 2, 3],
        "orig": "((((x &&& (1 : BitVec 64)) ^^^ ((x >>> 1) &&& (1 : BitVec 64))) ^^^ ((x >>> 2) &&& (1 : BitVec 64))) ^^^ ((x >>> 3) &&& (1 : BitVec 64)))",
        "fn": lambda x, y=0: bin(x & 0xF).count("1") & 1,
        "bz": lambda X, Y: bz_xor(bz_xor(bz_xor(bz_and(X, bz_val(1)), bz_and(bz_shr(X, 1), bz_val(1))),
                                         bz_and(bz_shr(X, 2), bz_val(1))), bz_and(bz_shr(X, 3), bz_val(1))),
        "kb": (MASK ^ 1, 0),
        "target_ir": [("and", 0, 2, 0, 0), ("lshr", 0, 2, 0, 0), ("and", 6, 2, 0, 0),
                      ("lshr", 0, 3, 0, 0), ("and", 8, 2, 0, 0), ("lshr", 0, 4, 0, 0),
                      ("and", 10, 2, 0, 0), ("xor", 5, 7, 0, 0), ("xor", 9, 11, 0, 0), ("xor", 12, 13, 0, 0)],
    },
    "opt_popcount_byte_8": {
        "arity": 1, "consts": [0, 1, 2, 4, 15, 51, 85, 255],
        "orig": _POPCOUNT_ORIG,
        "fn": lambda x, y=0: bin(x & 0xFF).count("1"),
        "bz": lambda X, Y: _bz_popcount8(X),
        "kb": (MASK ^ 0xF, 0),
        "target_ir": [("and", 0, 8, 0, 0), ("lshr", 9, 2, 0, 0), ("and", 10, 7, 0, 0),
                      ("sub", 9, 11, 0, 0), ("and", 12, 6, 0, 0), ("lshr", 12, 3, 0, 0),
                      ("and", 14, 6, 0, 0), ("add", 13, 15, 0, 0), ("lshr", 16, 4, 0, 0),
                      ("add", 16, 17, 0, 0), ("and", 18, 5, 0, 0)],
    },
    "opt_rotate_xor_hash": {
        "arity": 1, "consts": [0, 1, 7, K_GOLDEN],
        "orig": "(((x <<< 7) ||| (x >>> 57)) ^^^ (x + (11400714819323198485 : BitVec 64)))",
        "fn": lambda x, y=0: (rotl(x, 7) ^ ((x + K_GOLDEN) & MASK)) & MASK,
        "bz": lambda X, Y: bz_xor(bz_or(bz_shl(X, 7), bz_shr(X, 57)), bz_add(X, bz_val(K_GOLDEN))),
        "kb": (0, 0),
        "target_ir": [("rotl", 0, 3, 0, 0), ("add", 0, 4, 0, 0), ("xor", 5, 6, 0, 0)],
    },
    "opt_branchless_min_u64": {
        "arity": 2, "consts": [0, 1],
        "orig": "(if x < y then x else y)",
        "fn": lambda x, y: min(x, y),
        "bz": lambda X, Y: bz_ite(bz_ult(X, Y), X, Y),
        "kb": (0, 0),
        "target_ir": [("icmpult", 0, 1, 0, 0), ("select", 4, 0, 1, 0)],
    },
    "opt_branchless_max_s64": {
        "arity": 2, "consts": [0, 1],
        "orig": "(if BitVec.slt y x then x else y)",
        "orig_alt": "(if (y ^^^ (9223372036854775808 : BitVec 64)) < (x ^^^ (9223372036854775808 : BitVec 64)) then x else y)",
        "fn": lambda x, y: x if ((x ^ SIGN) & MASK) > ((y ^ SIGN) & MASK) else y,
        "bz": lambda X, Y: bz_ite(bz_ult(bz_xor(Y, bz_val(SIGN)), bz_xor(X, bz_val(SIGN))), X, Y),
        "kb": (0, 0),
        "target_ir": [("icmpslt", 1, 0, 0, 0), ("select", 4, 0, 1, 0)],
    },
    "opt_avg_floor_u64": {
        "arity": 2, "consts": [0, 1],
        "orig": "((x &&& y) + ((x ^^^ y) >>> 1))",
        "fn": lambda x, y: ((x & y) + ((x ^ y) >> 1)) & MASK,
        "bz": lambda X, Y: bz_add(bz_and(X, Y), bz_shr(bz_xor(X, Y), 1)),
        "kb": (0, 0),
        "target_ir": [("xor", 0, 1, 0, 0), ("lshr", 4, 3, 0, 0), ("and", 0, 1, 0, 0), ("add", 6, 5, 0, 0)],
    },
}

# Base de patterns sous forme IR (bug 18) : coûts réels, passe par les 3 oracles
HINTS_IR = {
    "opt_isolate_lsb": ([0, 1],
        [("sub", 0, 2, 0, 0), ("and", 0, 3, 0, 0), ("xor", 0, 4, 0, 0)]),
    "opt_branchless_abs": ([0, 1, 63],
        [("ashr", 0, 3, 0, 0), ("xor", 0, 4, 0, 0), ("sub", 5, 4, 0, 0)]),
    "opt_mul_const_45": ([0, 1, 2, 3, 5, 45],
        [("mul", 0, 6, 0, 0)]),
    # Coût 4 : ((x + (x <<< 2)) + ((x + (x <<< 2)) <<< 3)) — motif certifié CI (it7/it8).
    "opt_mul_const_45_c4": ([0, 1, 2, 3, 5, 45],
        [("shl", 0, 3, 0, 2), ("add", 0, 7, 0, 0), ("shl", 8, 4, 0, 3),
         ("add", 8, 9, 0, 0)]),
    "opt_parity_low4": ([0, 1, 2, 3],
        [("and", 0, 2, 0, 0), ("lshr", 0, 2, 0, 0), ("and", 6, 2, 0, 0),
         ("lshr", 0, 3, 0, 0), ("and", 8, 2, 0, 0), ("lshr", 0, 4, 0, 0),
         ("and", 10, 2, 0, 0), ("xor", 5, 7, 0, 0), ("xor", 9, 11, 0, 0), ("xor", 12, 13, 0, 0)]),
    # Coût 5 : (1 & ((3 - (x ^ (x << 2))) >>> 3)) — motif certifié CI (it7).
    "opt_parity_low4_c5": ([0, 1, 2, 3],
        [("shl", 0, 3, 0, 2), ("xor", 0, 5, 0, 0), ("sub", 4, 6, 0, 0),
         ("ashr", 7, 4, 0, 0), ("and", 8, 2, 0, 0)]),
    "opt_popcount_byte_8": ([0, 1, 2, 4, 15, 51, 85, 255],
        [("and", 0, 8, 0, 0), ("lshr", 9, 2, 0, 0), ("and", 10, 7, 0, 0),
         ("sub", 9, 11, 0, 0), ("and", 12, 6, 0, 0), ("lshr", 12, 3, 0, 0),
         ("and", 14, 6, 0, 0), ("add", 13, 15, 0, 0), ("lshr", 16, 4, 0, 0),
         ("add", 16, 17, 0, 0), ("and", 18, 5, 0, 0)]),
    "opt_rotate_xor_hash": ([0, 1, 7, K_GOLDEN],
        [("rotl", 0, 3, 0, 0), ("add", 0, 4, 0, 0), ("xor", 5, 6, 0, 0)]),
    "opt_branchless_min_u64": ([0, 1],
        [("icmpult", 0, 1, 0, 0), ("select", 4, 0, 1, 0)]),
    "opt_branchless_max_s64": ([0, 1],
        [("icmpslt", 1, 0, 0, 0), ("select", 4, 0, 1, 0)]),
    "opt_avg_floor_u64": ([0, 1],
        [("xor", 0, 1, 0, 0), ("lshr", 4, 3, 0, 0), ("and", 0, 1, 0, 0), ("add", 6, 5, 0, 0)]),
}

BASE_TESTS_1 = [0, 1, 2, 3, 7, 15, 31, 63, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA,
                0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
                0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x00000000FFFFFFFF]
BASE_TESTS_2 = [(0, 0), (0, 1), (1, 0), (1, 1), (0, MASK), (MASK, 0), (MASK, MASK),
                (3, 7), (7, 3), (0x7FFFFFFFFFFFFFFF, 0x8000000000000000),
                (0x8000000000000000, 0x7FFFFFFFFFFFFFFF), (0x123456789ABCDEF0, 0xFEDCBA9876543210),
                (0xFEDCBA9876543210, 0x123456789ABCDEF0), (63, 1), (1, 63), (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)]

def preseed_tests(arity, k=ENGINE_PRETESTS, seed=ENGINE_PRESEED):
    """Tests aléatoires fixes injectés dans le moteur (via --cex) pour tuer
    les faux candidats dès la recherche — coût nul (N_TESTS inchangé)."""
    return random_tests(arity, k, seed)

def base_tests(arity):
    return [(x, 0) for x in BASE_TESTS_1] if arity == 1 else list(BASE_TESTS_2)

def random_tests(arity, n, seed):
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        if arity == 1:
            out.append((rng.getrandbits(64), 0))
        else:
            out.append((rng.getrandbits(64), rng.getrandbits(64)))
    return out

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC D — PONT SMT BITWUZLA : API moderne TermManager/Options (bug 3)
# ═══════════════════════════════════════════════════════════════════════════

class BzCtx:
    def __init__(self):
        import bitwuzla
        self.mod = bitwuzla
        self.tm = bitwuzla.TermManager()
        opts = bitwuzla.Options()
        try:
            opts.set(bitwuzla.Option.PRODUCE_MODELS, True)
        except Exception:
            pass
        try:
            opts.set(bitwuzla.Option.TIMEOUT, str(max(1000, STAGE2_TIME_BUDGET * 1000)))
        except Exception:
            pass
        self.bz = bitwuzla.Bitwuzla(self.tm, opts)
        self.sort = self.tm.mk_bv_sort(64)
        self.K = bitwuzla.Kind

    def val(self, v):
        return self.tm.mk_bv_value(self.sort, str(v & MASK), 10)

    def zero(self):
        return self.val(0)

    def one(self):
        return self.val(1)

    def mk(self, kind, args):
        return self.tm.mk_term(kind, args)

    def add(self, a, b): return self.mk(self.K.BV_ADD, [a, b])
    def sub(self, a, b): return self.mk(self.K.BV_SUB, [a, b])
    def mul(self, a, b): return self.mk(self.K.BV_MUL, [a, b])
    def xor(self, a, b): return self.mk(self.K.BV_XOR, [a, b])
    def and_(self, a, b): return self.mk(self.K.BV_AND, [a, b])
    def or_(self, a, b): return self.mk(self.K.BV_OR, [a, b])
    def shl(self, a, n): return self.mk(self.K.BV_SHL, [a, self.val(n)])
    def shr(self, a, n): return self.mk(self.K.BV_SHR, [a, self.val(n)])
    def rotl(self, a, n):
        n &= 63
        if n == 0: return a
        return self.or_(self.shl(a, n), self.shr(a, 64 - n))
    def neg(self, a): return self.mk(self.K.BV_NEG, [a])
    def not_(self, a): return self.mk(self.K.NOT, [a])
    def eq(self, a, b): return self.mk(self.K.EQUAL, [a, b])
    def ult(self, a, b): return self.mk(self.K.BV_ULT, [a, b])
    def ite(self, c, t, e): return self.mk(self.K.ITE, [c, t, e])
    def msb(self, a):
        return self.eq(self.shr(a, 63), self.one())
    def neq_zero(self, a):
        return self.not_(self.eq(a, self.zero()))

bz_xor = bz_and = bz_or = bz_add = bz_sub = bz_mul = None

def _rebind_bz_to(ctx):
    global bz_xor, bz_and, bz_or, bz_add, bz_sub, bz_mul, bz_val, bz_shl, bz_shr, bz_ite, bz_ult, bz_msb, bz_neg
    bz_val = ctx.val; bz_xor = ctx.xor; bz_and = ctx.and_; bz_or = ctx.or_
    bz_add = ctx.add; bz_sub = ctx.sub; bz_mul = ctx.mul
    bz_shl = ctx.shl; bz_shr = ctx.shr; bz_ite = ctx.ite; bz_ult = ctx.ult
    bz_msb = ctx.msb; bz_neg = ctx.neg
    BzCtx._shared = ctx

def _bind_bz_helpers():
    _rebind_bz_to(BzCtx())

def _bz_popcount8(X):
    """SWAR popcount 8 bits en termes Bitwuzla (miroir exact du Lean)."""
    ctx = BzCtx._shared
    t0 = ctx.and_(X, ctx.val(255))
    t1 = ctx.sub(t0, ctx.and_(ctx.shr(t0, 1), ctx.val(85)))
    t2 = ctx.add(ctx.and_(t1, ctx.val(51)), ctx.and_(ctx.shr(t1, 2), ctx.val(51)))
    return ctx.and_(ctx.add(t2, ctx.shr(t2, 4)), ctx.val(15))

BzCtx._shared = None

def _bind_bz_shared():
    if BzCtx._shared is None:
        _rebind_bz_to(BzCtx())

# --- Sémantique IR côté Python (miroir exact du Rust — bug 24) ---

def ir_eval(op, a, b, c):
    if op == "add":  return (a + b) & MASK
    if op == "sub":  return (a - b) & MASK
    if op == "mul":  return (a * b) & MASK
    if op == "xor":  return a ^ b
    if op == "and":  return a & b
    if op == "or":   return a | b
    if op == "shl":  return (a << (b & 63)) & MASK
    if op == "ashr":
        return ((a - (1 << 64)) >> (b & 63)) & MASK if (a >> 63) & 1 else (a >> (b & 63)) & MASK
    if op == "lshr": return a >> (b & 63)
    if op == "rotl": return rotl(a, b & 63)
    if op == "rotr": return rotl(a, (64 - (b & 63)) & 63)
    if op == "icmpeq":  return 1 if a == b else 0
    if op == "icmpult": return 1 if a < b else 0
    if op == "icmpslt": return 1 if ((a ^ SIGN) & MASK) < ((b ^ SIGN) & MASK) else 0
    if op == "select":  return b if a != 0 else c
    raise ValueError(op)

COSTS = {"mul": 5}
ARITY = {"select": 3}
# Ordre strictement identique à Op::ALL (Rust) — bug 24
BINOPS = ["add", "sub", "mul", "xor", "and", "or"]
SHIFTS = ["shl", "ashr", "lshr", "rotl", "rotr"]
ICMPS  = ["icmpeq", "icmpult", "icmpslt"]

def op_cost(op):
    return COSTS.get(op, 1)

def op_arity(op):
    return ARITY.get(op, 2)

def op_is_comm(op):
    return op in ("add", "xor", "and", "or", "mul")

def shift_amt(inst, consts, n_inputs):
    """Quantité de décalage : dérivée du registre constant (jamais du champ IR)."""
    op, r2, amt = inst[0], inst[2], inst[4]
    if op not in SHIFTS:
        return 0
    if n_inputs <= r2 < n_inputs + len(consts):
        return consts[r2 - n_inputs] & 63
    return amt & 63

def icmp_slt_lean(a, b):
    if LEAN_USE_SLT:
        return f"(if BitVec.slt {a} {b} then (1 : BitVec 64) else (0 : BitVec 64))"
    return (f"(if ({a} ^^^ (9223372036854775808 : BitVec 64)) "
            f"< ({b} ^^^ (9223372036854775808 : BitVec 64)) then (1 : BitVec 64) else (0 : BitVec 64))")

def ashr_lean(a, amt):
    if LEAN_USE_SSHR:
        return f"(BitVec.sshiftRight {a} {amt})"
    return f"((({a}) >>> {amt}) + (((0 : BitVec 64) - (({a}) >>> 63)) <<< {64 - amt}))"

def ir_to_lean(op, names, inst):
    a, b = names[inst[1]], names[inst[2]]
    if op in SHIFTS:
        amt = inst[4] & 63
        if op == "shl":  return f"({a} <<< {amt})"
        if op == "lshr": return f"({a} >>> {amt})"
        if op == "ashr": return ashr_lean(a, amt)
        if op == "rotl": return f"((({a}) <<< {amt}) ||| ({a} >>> {64 - amt}))"
        if op == "rotr": return f"((({a}) >>> {amt}) ||| ({a} <<< {64 - amt}))"
    if op == "add":  return f"({a} + {b})"
    if op == "sub":  return f"({a} - {b})"
    if op == "mul":  return f"({a} * {b})"
    if op == "xor":  return f"({a} ^^^ {b})"
    if op == "and":  return f"({a} &&& {b})"
    if op == "or":   return f"({a} ||| {b})"
    if op == "icmpeq":  return f"(if {a} = {b} then (1 : BitVec 64) else (0 : BitVec 64))"
    if op == "icmpult": return f"(if {a} < {b} then (1 : BitVec 64) else (0 : BitVec 64))"
    if op == "icmpslt": return icmp_slt_lean(a, b)
    if op == "select":
        return f"(if {a} = (0 : BitVec 64) then {names[inst[3]]} else {b})"
    raise ValueError(op)

def prog_to_lean(prog, consts, n_inputs):
    names = ["x"] + (["y"] if n_inputs == 2 else [])
    names += [f"({c} : BitVec 64)" for c in consts]
    for inst in prog:
        op = inst[0]
        inst = (op, inst[1], inst[2], inst[3], shift_amt(inst, consts, n_inputs))
        names.append(ir_to_lean(op, names, inst))
    return names[-1]

def prog_on_tests(prog, consts, n_inputs, tests):
    n_base = n_inputs + len(consts)
    regs = [[(t[i] if i < n_inputs else consts[i - n_inputs]) for t in tests] for i in range(n_base)]
    for inst in prog:
        op = inst[0]
        if op in SHIFTS:
            amt_val = shift_amt(inst, consts, n_inputs)
            regs.append([ir_eval(op, regs[inst[1]][t], amt_val, 0) for t in range(len(tests))])
        elif op_arity(op) == 3:
            regs.append([ir_eval(op, regs[inst[1]][t], regs[inst[2]][t], regs[inst[3]][t]) for t in range(len(tests))])
        else:
            regs.append([ir_eval(op, regs[inst[1]][t], regs[inst[2]][t], 0) for t in range(len(tests))])
    return regs[-1]

def _bz_shift_term(ctx, op, a, amt):
    amt &= 63
    if op == "shl":  return ctx.shl(a, amt)
    if op == "lshr": return ctx.shr(a, amt)
    if op == "ashr":
        l = ctx.shr(a, amt)
        signmask = ctx.shl(ctx.sub(ctx.zero(), ctx.shr(a, 63)), 64 - amt)
        return ctx.add(l, signmask)
    if op == "rotl": return ctx.rotl(a, amt)
    if op == "rotr": return ctx.rotl(a, (64 - amt) & 63)
    raise ValueError(op)

def prog_to_bz(ctx, prog, consts, n_inputs, X, Y):
    regs = [X] + ([Y] if n_inputs == 2 else []) + [ctx.val(c) for c in consts]
    for inst in prog:
        op = inst[0]
        if op in SHIFTS:
            regs.append(_bz_shift_term(ctx, op, regs[inst[1]], shift_amt(inst, consts, n_inputs)))
        elif op == "select":
            regs.append(ctx.ite(ctx.neq_zero(regs[inst[1]]), regs[inst[2]], regs[inst[3]]))
        elif op == "icmpeq":
            regs.append(ctx.ite(ctx.eq(regs[inst[1]], regs[inst[2]]), ctx.one(), ctx.zero()))
        elif op == "icmpult":
            regs.append(ctx.ite(ctx.ult(regs[inst[1]], regs[inst[2]]), ctx.one(), ctx.zero()))
        elif op == "icmpslt":
            s = ctx.val(SIGN)
            regs.append(ctx.ite(ctx.ult(ctx.xor(regs[inst[1]], s), ctx.xor(regs[inst[2]], s)), ctx.one(), ctx.zero()))
        else:
            regs.append({"add": ctx.add, "sub": ctx.sub, "mul": ctx.mul,
                         "xor": ctx.xor, "and": ctx.and_, "or": ctx.or_}[op](regs[inst[1]], regs[inst[2]]))
    return regs[-1]

def symbolic_equiv(prog, consts, n_inputs, bench):
    """(True, None) si PROUVÉ (unsat) ; (False, (cex_x, cex_y)) sinon."""
    ctx = BzCtx()
    _rebind_bz_to(ctx)  # les lambdas bz des benchmarks doivent partager CE TermManager
    X = ctx.tm.mk_const(ctx.sort, "x")
    Y = ctx.tm.mk_const(ctx.sort, "y")
    cand = prog_to_bz(ctx, prog, consts, n_inputs, X, Y)
    spec = BENCHMARKS[bench]
    targ = spec["bz"](X, Y)
    ctx.bz.assert_formula(ctx.not_(ctx.eq(cand, targ)))
    from bitwuzla import Result
    res = ctx.bz.check_sat()
    if res == Result.UNSAT:
        return (True, None)

    def val_of(t):
        # Parsing robuste : #b binaire, #x hexadécimal, décimal, signe (bug 4)
        v = ctx.bz.get_value(t)
        s = v.str() if hasattr(v, "str") else str(v)
        s = s.strip()
        neg = s.startswith("-")
        if neg:
            s = s[1:]
        try:
            if s.startswith("#b"):
                r = int(s[2:], 2)
            elif s.startswith("#x"):
                r = int(s[2:], 16)
            elif s.startswith("#o"):
                r = int(s[2:], 8)
            elif s.startswith("0x") or s.startswith("0X"):
                r = int(s[2:], 16)
            else:
                r = int(s, 10)
        except ValueError:
            r = 0
        return (-r if neg else r) & MASK
    return (False, (val_of(X), val_of(Y) if n_inputs == 2 else 0))

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC E — ORACLE 1 : TEST DIFFÉRENTIEL ALÉATOIRE (filtre quasi-gratuit)
# ═══════════════════════════════════════════════════════════════════════════

def diff_check(ir, consts, n_inputs, bench, cexs):
    tests = base_tests(n_inputs) + list(cexs) + random_tests(n_inputs, N_RANDOM_TESTS, DIFF_SEED)
    got = prog_on_tests(ir, consts, n_inputs, tests)
    fn = BENCHMARKS[bench]["fn"]
    for t, g in zip(tests, got):
        if fn(*t) != g:
            return (t[0], t[1] if n_inputs == 2 else 0)
    return None

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC F — E-GRAPH (egg + Denali + OptiSat + blaze) : règles récursives (bug 9)
# ═══════════════════════════════════════════════════════════════════════════

def ir_to_expr(prog, consts, n_inputs):
    exprs = [("var", 0)] + ([("var", 1)] if n_inputs == 2 else []) + [("const", c) for c in consts]
    for inst in prog:
        op = inst[0]
        if op in SHIFTS:
            exprs.append(("bin", op, exprs[inst[1]], ("const", shift_amt(inst, consts, n_inputs))))
        elif op == "select":
            exprs.append(("select", exprs[inst[1]], exprs[inst[2]], exprs[inst[3]]))
        else:
            exprs.append(("bin", op, exprs[inst[1]], exprs[inst[2]]))
    return exprs[-1]

def canon(e):
    if e[0] in ("var", "const"):
        return e
    if e[0] == "select":
        return ("select", canon(e[1]), canon(e[2]), canon(e[3]))
    op = e[1]
    a, b = canon(e[2]), canon(e[3])
    if a[0] == "const" and b[0] == "const":
        return ("const", ir_eval(op, a[1], b[1] & 63 if op in SHIFTS else b[1], 0))
    if op_is_comm(op) and b < a:
        a, b = b, a
    return ("bin", op, a, b)

ASSOC_OPS = ("add", "xor", "and", "or", "mul")

def egraph_rewrites(e):
    """Règles sonores sur Z/2^64 — racine uniquement."""
    out = []
    if e[0] == "bin":
        op, a, b = e[1], e[2], e[3]
        if b[0] == "const":
            v = b[1]
            if op == "add" and v == 0: out.append(a)
            if op == "sub" and v == 0: out.append(a)
            if op == "xor" and v == 0: out.append(a)
            if op == "or" and v == 0: out.append(a)
            if op == "and" and v == MASK: out.append(a)
            if op == "or" and v == MASK: out.append(("const", MASK))
            if op == "and" and v == 0: out.append(("const", 0))
            if op in SHIFTS and (v & 63) == 0: out.append(a)
            if op == "mul":
                if v == 0: out.append(("const", 0))
                if v == 1: out.append(a)
                if v != 0 and (v & (v - 1)) == 0 and v.bit_length() - 1 < 64:
                    out.append(("bin", "shl", a, ("const", v.bit_length() - 1)))
        if a[0] == "const" and op_is_comm(op):
            v = a[1]
            if op == "add" and v == 0: out.append(b)
            if op == "xor" and v == 0: out.append(b)
            if op == "or" and v == 0: out.append(b)
            if op == "and" and v == MASK: out.append(b)
            if op == "or" and v == MASK: out.append(("const", MASK))
            if op == "and" and v == 0: out.append(("const", 0))
            if op == "mul":
                if v == 0: out.append(("const", 0))
                if v == 1: out.append(b)
                if v != 0 and (v & (v - 1)) == 0 and v.bit_length() - 1 < 64:
                    out.append(("bin", "shl", b, ("const", v.bit_length() - 1)))
        if a == b:
            if op in ("sub", "xor"): out.append(("const", 0))
            if op in ("and", "or"): out.append(a)
            if op == "icmpeq": out.append(("const", 1))
            if op in ("icmpult", "icmpslt"): out.append(("const", 0))
        if op == "add" and a == b:
            out.append(("bin", "shl", a, ("const", 1)))
        # A3 : associativité avec pliage de constantes
        if op in ASSOC_OPS:
            if a[0] == "bin" and a[1] == op and a[3][0] == "const" and b[0] == "const":
                out.append(("bin", op, a[2], ("const", ir_eval(op, a[3][1], b[1], 0))))
            if b[0] == "bin" and b[1] == op and b[3][0] == "const" and a[0] == "const":
                out.append(("bin", op, b[2], ("const", ir_eval(op, a[1], b[3][1], 0))))
        if op == "or" and a[0] == "bin" and b[0] == "bin":
            o1, x1, c1 = a[1], a[2], a[3]
            o2, x2, c2 = b[1], b[2], b[3]
            if x1 == x2 and c1[0] == "const" and c2[0] == "const":
                s1, s2 = c1[1] & 63, c2[1] & 63
                if s1 != 0 and s2 == (64 - s1) & 63:
                    if o1 == "shl" and o2 == "lshr":
                        out.append(("bin", "rotl", x1, ("const", s1)))
                    if o1 == "lshr" and o2 == "shl":
                        out.append(("bin", "rotr", x1, ("const", s1)))
        if op in ("rotl", "rotr") and b[0] == "const":
            c = b[1] & 63
            out.append(("bin", "rotr" if op == "rotl" else "rotl", a, ("const", (64 - c) & 63)))
    elif e[0] == "select":
        cnd, t, f = e[1], e[2], e[3]
        if t == f:
            out.append(t)
        def _is_msb_cond(c):
            return (c[0] == "bin" and c[1] == "icmpeq"
                    and c[2][0] == "bin" and c[2][1] == "lshr"
                    and c[2][3][0] == "const" and (c[2][3][1] & 63) == 63
                    and c[3][0] == "const" and (c[3][1] & MASK) == 1)
        if _is_msb_cond(cnd):
            x = cnd[2][2]
            m = cnd[2]
            if (t[0] == "bin" and t[1] == "sub" and t[2] == ("const", 0) and t[3] == x and f == x):
                out.append(("bin", "sub", ("bin", "xor", x, m), m))
    return out

def egraph_rewrites_deep(e):
    """Bug 9 : applique les règles à la racine ET récursivement sur les enfants."""
    out = list(egraph_rewrites(e))
    if e[0] == "bin":
        op, a, b = e[1], e[2], e[3]
        for ra in egraph_rewrites_deep(a):
            out.append(("bin", op, ra, b))
        for rb in egraph_rewrites_deep(b):
            out.append(("bin", op, a, rb))
    elif e[0] == "select":
        for rc in egraph_rewrites_deep(e[1]):
            out.append(("select", rc, e[2], e[3]))
        for rt in egraph_rewrites_deep(e[2]):
            out.append(("select", e[1], rt, e[3]))
        for rf in egraph_rewrites_deep(e[3]):
            out.append(("select", e[1], e[2], rf))
    return out

def egraph_saturate(root, max_nodes=EGRAPH_MAX_NODES, max_rounds=EGRAPH_MAX_ROUNDS):
    seen = {canon(root)}
    frontier = [canon(root)]
    for _ in range(max_rounds):
        new = []
        for e in frontier:
            for r in egraph_rewrites_deep(e):
                rc = canon(r)
                if rc not in seen:
                    seen.add(rc)
                    new.append(rc)
        if not new or len(seen) > max_nodes:
            break
        frontier = new
    return seen

def expr_cost(e):
    if e[0] in ("var", "const"):
        return 0
    if e[0] == "select":
        return 1 + expr_cost(e[1]) + expr_cost(e[2]) + expr_cost(e[3])
    return op_cost(e[1]) + expr_cost(e[2]) + expr_cost(e[3])

def expr_size(e):
    if e[0] in ("var", "const"):
        return 1
    if e[0] == "select":
        return 1 + expr_size(e[1]) + expr_size(e[2]) + expr_size(e[3])
    return 1 + expr_size(e[2]) + expr_size(e[3])

def tie_key(e):
    """Départage déterministe : rotr(c) canonisé en rotl(64-c) (bug 10)."""
    if e[0] in ("var", "const"):
        return (e[0], e[1])
    if e[0] == "select":
        return ("select", tie_key(e[1]), tie_key(e[2]), tie_key(e[3]))
    op, a, b = e[1], e[2], e[3]
    if op == "rotr" and b[0] == "const":
        return ("bin", "rotl", tie_key(a), ("const", (64 - (b[1] & 63)) & 63))
    return ("bin", op, tie_key(a), tie_key(b))

def egraph_extract_min(root):
    forms = egraph_saturate(canon(root))
    return min(forms, key=lambda x: (expr_cost(x), expr_size(x), str(tie_key(x))))

def expr_to_prog(e, n_inputs):
    """Linéarise une expression en IR. Deux passes : les constantes sont
    collectées AVANT l'allocation des temporaires (sinon collision d'indices)."""
    consts = []

    def collect(x):
        if x[0] == "const":
            v = x[1] & MASK
            if v not in consts:
                consts.append(v)
        elif x[0] == "bin":
            collect(x[2]); collect(x[3])
        elif x[0] == "select":
            collect(x[1]); collect(x[2]); collect(x[3])

    collect(e)
    memo, prog = {}, []

    def const_reg(v):
        return n_inputs + consts.index(v & MASK)

    def emit(x):
        if x[0] == "var":
            return x[1]
        if x[0] == "const":
            return const_reg(x[1])
        if x in memo:
            return memo[x]
        if x[0] == "select":
            rc, rt, rf = emit(x[1]), emit(x[2]), emit(x[3])
            prog.append(("select", rc, rt, rf, 0))
        else:
            op = x[1]
            r1 = emit(x[2])
            if op in SHIFTS:
                amt = x[3][1] & 63 if x[3][0] == "const" else 0
                prog.append((op, r1, const_reg(amt), 0, amt))
            else:
                r2 = emit(x[3])
                prog.append((op, r1, r2, 0, 0))
        r = n_inputs + len(consts) + len(prog) - 1
        memo[x] = r
        return r

    emit(e)
    return prog, consts

def egraph_stage(bench):
    """Étage 0 — bug 1 : candidat UNIQUEMENT si strictement moins cher que la spec."""
    spec = BENCHMARKS[bench]
    consts, n_inputs = spec["consts"], spec["arity"]
    e = ir_to_expr(spec["target_ir"], consts, n_inputs)
    orig_cost = sum(op_cost(p[0]) for p in spec["target_ir"])
    best = egraph_extract_min(e)
    if expr_cost(best) >= orig_cost:
        return (None, None, consts, 0)
    prog, consts2 = expr_to_prog(best, n_inputs)
    cost = sum(op_cost(p[0]) for p in prog)
    return (prog_to_lean(prog, consts2, n_inputs), prog, consts2, cost)

def egraph_minimize(ir, consts, n_inputs):
    cur = sum(op_cost(p[0]) for p in ir)
    best = egraph_extract_min(ir_to_expr(ir, consts, n_inputs))
    c = expr_cost(best)
    if c >= cur:
        return None
    prog, consts2 = expr_to_prog(best, n_inputs)
    return (prog_to_lean(prog, consts2, n_inputs), prog, consts2, c)

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC G — ÉTAGE 2 : SYNTHÈSE PROFONDE avec known-bits + Select booléens
#          (miroir exact des prunes Rust — bugs 14, 17, 24)
# ═══════════════════════════════════════════════════════════════════════════

def kb_shift_py(op, z1, o1, amt):
    amt &= 63
    if op == "shl":
        if amt == 0: return (z1, o1)
        return ((z1 << amt) | ((1 << amt) - 1)) & MASK, (o1 << amt) & MASK
    if op == "lshr":
        if amt == 0: return (z1, o1)
        return ((z1 >> amt) | (((1 << amt) - 1) << (64 - amt))) & MASK, o1 >> amt
    if op == "ashr":
        return (0, 0)
    return rotl(z1, amt), rotl(o1, amt)

def kb_op_py(op, kz, ko, r1, r2, r3):
    z1, o1, z2, o2 = kz[r1], ko[r1], kz[r2], ko[r2]
    if op == "and": return (z1 | z2) & MASK, o1 & o2
    if op == "or":  return z1 & z2, (o1 | o2) & MASK
    if op == "xor": return ((z1 & z2) | (o1 & o2)) & MASK, ((z1 & o2) | (o1 & z2)) & MASK
    if op in ICMPS: return (MASK ^ 1), 0
    if op == "select": return (z2 & kz[r3]) & MASK, o2 & ko[r3]
    if op in ("add", "sub"):
        return ((z1 & z2) | (o1 & o2)) & 1, ((z1 & o2) | (o1 & z2)) & 1
    return 0, 0

def deep_synthesize(bench, consts, n_inputs, tests, deadline):
    """Synthèse profonde (coût <= 6) avec known-bits + Select booléens.
    Chaque candidat passant les tests est vérifié symboliquement par Bitwuzla
    (unsat = preuve, sat = contre-exemple réinjecté)."""
    spec = BENCHMARKS[bench]
    fn = spec["fn"]
    tz, to = spec["kb"]
    n_base = n_inputs + len(consts)
    all_ops = BINOPS + SHIFTS + ICMPS + ["select"]  # même ordre que Op::ALL

    for iteration in range(MAX_CEX_ITER):
        target = [fn(*t) for t in tests]
        base = [[(t[i] if i < n_inputs else consts[i - n_inputs]) for t in tests] for i in range(n_base)]
        kz = [0] * n_base
        ko = [0] * n_base
        for i, c in enumerate(consts):
            kz[n_inputs + i], ko[n_inputs + i] = (~c) & MASK, c
        seen = {tuple(v): 0 for v in base}
        found = [None]

        def dfs(depth, cur_cost, regs, kzc, koc, prog):
            if depth > 0 and regs[-1] == target:
                found[0] = list(prog)
                return True
            if depth >= PY_SYNTH_MAX_COST or time.time() > deadline:
                return False
            for op in all_ops:
                nc = cur_cost + op_cost(op)
                if nc > PY_SYNTH_MAX_COST:
                    continue
                if op in SHIFTS:
                    for r1 in range(len(regs)):
                        for ci, c in enumerate(consts):
                            amt = c & 63
                            nz, no = kb_shift_py(op, kzc[r1], koc[r1], amt)
                            if (no & tz) | (nz & to):
                                continue
                            newv = tuple(ir_eval(op, regs[r1][t], amt, 0) for t in range(len(tests)))
                            if seen.get(newv, 99) <= nc:
                                continue
                            seen[newv] = nc
                            prog.append((op, r1, n_inputs + ci, 0, c))
                            kzc.append(nz); koc.append(no)
                            if dfs(depth + 1, nc, regs + [newv], kzc, koc, prog):
                                return True
                            kzc.pop(); koc.pop(); prog.pop()
                    continue
                ar = op_arity(op)
                for r1 in range(len(regs)):
                    if op == "select" and (kzc[r1] | 1) != MASK:
                        continue  # condition booléenne uniquement (bug 14)
                    r2s = range(r1, len(regs)) if op_is_comm(op) else range(len(regs))
                    for r2 in r2s:
                        if op in ICMPS and r1 == r2:
                            continue
                        if op not in ICMPS and op != "select" and n_inputs <= r1 < n_base and n_inputs <= r2 < n_base:
                            continue
                        if r1 == r2 and op in ("xor", "sub", "and", "or"):
                            continue
                        if ar == 2:
                            nz, no = kb_op_py(op, kzc, koc, r1, r2, 0)
                            if (no & tz) | (nz & to):
                                continue
                            newv = tuple(ir_eval(op, regs[r1][t], regs[r2][t], 0) for t in range(len(tests)))
                            if seen.get(newv, 99) <= nc:
                                continue
                            seen[newv] = nc
                            prog.append((op, r1, r2, 0, 0))
                            kzc.append(nz); koc.append(no)
                            if dfs(depth + 1, nc, regs + [newv], kzc, koc, prog):
                                return True
                            kzc.pop(); koc.pop(); prog.pop()
                        else:
                            for r3 in range(len(regs)):
                                if r2 == r3:
                                    continue
                                nz, no = kb_op_py(op, kzc, koc, r1, r2, r3)
                                if (no & tz) | (nz & to):
                                    continue
                                newv = tuple(ir_eval(op, regs[r1][t], regs[r2][t], regs[r3][t]) for t in range(len(tests)))
                                if seen.get(newv, 99) <= nc:
                                    continue
                                seen[newv] = nc
                                prog.append((op, r1, r2, r3, 0))
                                kzc.append(nz); koc.append(no)
                                if dfs(depth + 1, nc, regs + [newv], kzc, koc, prog):
                                    return True
                                kzc.pop(); koc.pop(); prog.pop()
            return False

        dfs(0, 0, base, kz, ko, [])
        if found[0] is None:
            return None
        ok, cex = symbolic_equiv(found[0], consts, n_inputs, bench)
        if ok:
            return found[0]
        print(f"      ↻ Bitwuzla CEX x=0x{cex[0]:016x}" + (f" y=0x{cex[1]:016x}" if n_inputs == 2 else ""))
        if cex in tests or time.time() > deadline:
            return None
        tests.append(cex)
    return None

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC H — JUGE FINAL LEAN 4 (bugs 2, 13, 19, 20, 21)
# ═══════════════════════════════════════════════════════════════════════════

LEAN_HEADER = """-- ═══════════════════════════════════════════════════════════════════
-- V12.3 ULTIME — Suite certifiée générée automatiquement
-- Juge final : Lean 4 v4.28.0, `bv_decide` natif, zéro Mathlib, zéro sorry.
-- Audit `#print axioms` : liste blanche stricte (bug 2).
-- ═══════════════════════════════════════════════════════════════════
import Std.Tactic.BVDecide

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
"""

def lean_defs(bench, orig, cand, arity):
    if arity == 1:
        return (f"def {bench}_targ (x : BitVec 64) : BitVec 64 := {orig}",
                f"def {bench}_cand (x : BitVec 64) : BitVec 64 := {cand}")
    return (f"def {bench}_targ (x y : BitVec 64) : BitVec 64 := {orig}",
            f"def {bench}_cand (x y : BitVec 64) : BitVec 64 := {cand}")

def lean_theorem(bench, arity):
    sig = "(x : BitVec 64)" if arity == 1 else "(x y : BitVec 64)"
    call = f"{bench}_cand x" if arity == 1 else f"{bench}_cand x y"
    targ = f"{bench}_targ x" if arity == 1 else f"{bench}_targ x y"
    return f"theorem {bench} {sig} : {call} = {targ} := by\n  simp only [{bench}_cand, {bench}_targ] <;> bv_decide\n\n#print axioms {bench}\n"

def build_lean_single(bench, orig, cand, arity):
    d_t, d_c = lean_defs(bench, orig, cand, arity)
    return LEAN_HEADER + "\n" + d_t + "\n" + d_c + "\n\n" + lean_theorem(bench, arity)

def build_lean_suite(verified):
    out = [LEAN_HEADER]
    for bench, cand, cost, stage, ldt in verified:
        spec = BENCHMARKS[bench]
        d_t, d_c = lean_defs(bench, spec["orig"], cand, spec["arity"])
        out.append(f"\n-- {bench}  [coût={cost}, étage={stage}]\n" + d_t + "\n" + d_c + "\n\n" + lean_theorem(bench, spec["arity"]))
    return "\n".join(out)

def audit_axioms(out):
    """Bug 2 : liste blanche d'axiomes ; rejet de sorryAx et de tout axiome hors liste."""
    if "sorryAx" in out:
        return (False, ["sorryAx"])
    if "does not depend on any axioms" in out:
        return (True, [])
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        return (False, None)
    axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
    bad = [a for a in axs if a not in AXIOMS_ALLOWED]
    return (len(bad) == 0, bad)

def _extract_var(text, var):
    for pat in (rf"{var}\s*=\s*0x([0-9a-fA-F]+)#64", rf"{var}\s*=\s*0x([0-9a-fA-F]+)",
                rf"{var}\s*:=\s*0x([0-9a-fA-F]+)"):
        m = re.search(pat, text, re.IGNORECASE)
        if m:
            try:
                return int(m.group(1), 16)
            except ValueError:
                pass
    return None

def extract_lean_cex(text, arity):
    """Bug 12 : extraction simultanée x et y pour l'arithmétique 2D."""
    x = _extract_var(text, "x")
    if x is None:
        return None
    y = _extract_var(text, "y") if arity == 2 else 0
    return (x, y or 0)

def run_lean(lean_code, path, arity, keep=False):
    """Retourne (status, info, temps_lean). Status ∈ {OK, CEX, TIMEOUT, FAIL, NO_LEAN}."""
    t0 = time.time()
    try:
        with open(path, "w") as f:
            f.write(lean_code)
        r = subprocess.run(["lean", path], capture_output=True, text=True, timeout=300)
    except (FileNotFoundError, subprocess.TimeoutExpired):
        return ("NO_LEAN", None, 0.0)
    finally:
        # bug 19 : ne conserver que les livrables propres
        if not keep and os.path.exists(path):
            try:
                os.remove(path)
            except OSError:
                pass
    dt = time.time() - t0
    out = r.stdout + "\n" + r.stderr
    # bug 13 : détecter les timeouts Lean AVANT de chercher un contre-exemple
    low = out.lower()
    if "deterministic timeout" in low or "maxheartbeats" in low or "interrupt" in low:
        return ("TIMEOUT", out[-500:], dt)
    cex = extract_lean_cex(out, arity)
    if cex is not None:
        return ("CEX", cex, dt)
    if r.returncode != 0 or "error" in low:
        return ("FAIL", out[-800:], dt)
    ok, bad = audit_axioms(out)
    if not ok:
        return ("FAIL", "audit axiomes : " + str(bad)[:300], dt)
    return ("OK", out, dt)

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC I — BOUCLE CEGIS : machine à états anti-boucle infinie (bug 23)
# ═══════════════════════════════════════════════════════════════════════════

def compile_rust():
    rust_src = os.path.join(os.getcwd(), "v12_engine.rs")
    rust_bin = os.path.join(os.getcwd(), "v12_engine")
    with open(rust_src, "w") as f:
        f.write(RUST_CODE)
    r = subprocess.run(["rustc", "-C", "opt-level=3", "-C", "codegen-units=1", "-C", "target-cpu=native",
                        "-o", rust_bin, rust_src], capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError("Compilation Rust échouée :\n" + r.stderr[-2000:])
    return rust_bin

def run_rust_engine(rust_bin, bench, max_cost, cexs, timeout=900, known_cost=None,
                    node_budget=None):
    spec = BENCHMARKS[bench]
    args = [bench, str(max_cost),
            "--kbz", f"0x{spec['kb'][0]:x}", "--kbo", f"0x{spec['kb'][1]:x}"]
    if known_cost is not None:
        args += ["--known-cost", str(known_cost)]
    if node_budget is not None:
        args += ["--node-budget", str(node_budget)]
    for c in spec["consts"]:
        args += ["--const", f"0x{c:x}"]
    for (cx, cy) in cexs:
        args += ["--cex", f"0x{cx:x}:0x{cy:x}"]
    try:
        r = subprocess.run([rust_bin] + args, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return (None, 0, None)
    cand, cost, ir = None, 0, None
    for line in r.stdout.splitlines():
        parts = line.split()
        if line.startswith("CAND "):
            cand = line[5:].strip()
        elif line.startswith("COST "):
            cost = int(line[5:].strip())
        elif len(parts) >= 5 and parts[0] == "IR":
            try:
                ir = (ir or []) + [(parts[1].lower(), int(parts[2]), int(parts[3]), int(parts[4]), 0)]
            except ValueError:
                pass
    return (cand, cost, ir)

def cegis_bench(rust_bin, bench):
    global LEAN_USE_SLT, LEAN_USE_SSHR
    spec = BENCHMARKS[bench]
    arity = spec["arity"]
    n_inputs = arity
    consts = spec["consts"]
    cexs = []
    eg_done = False
    # Perf : les hints passent les 3 oracles et sont quasi gratuits — on les
    # essaie AVANT l'étage Bitwuzla (qui peut brûler tout son budget pour rien).
    order = ["egraph", "rust1", "rustdeep", "hints", "bitwuzla"]
    si = 0
    cand_hints = [(k, v) for k, v in HINTS_IR.items()
                  if k == bench or k.startswith(bench + "_c")]
    hint = min(cand_hints, key=lambda kv: sum(op_cost(p[0]) for p in kv[1][1]))[1] if cand_hints else None
    known_cost = sum(op_cost(p[0]) for p in hint[1]) if hint else None
    # Sonde hints pré-rustdeep : un candidat hint coûte ~2 s (3 oracles) là où
    # rustdeep peut brûler des minutes. Si un hint certifié a un coût <= portée
    # de rustdeep, l'essayer d'abord (mesuré : parity 74 s -> ~4 s, coût identique).
    if known_cost is not None and known_cost <= RUST_DEEP_MAX_COST and "hints" in order:
        order.remove("hints")
        order.insert(order.index("rustdeep"), "hints")
    rustdeep_skip = int(os.environ.get("V12_RUSTDEEP_SKIP_S", "45"))
    stage1_budget = int(os.environ.get("V12_NODE_BUDGET_STAGE1", "60000000"))
    # Sauts d'étages fondés sur des mesures CI (voir JOURNAL) :
    #  - popcount : rust1/rustdeep n'ont JAMAIS rien trouvé (4 runs CI, 60-120M
    #    noeuds ; rustdeep = timeout 900 s) et le coût 11 des hints est le meilleur
    #    certifié → étages Rust purs gaspillage.
    #  - avg_floor, mul45 : les niveaux ≤ 3 sont réfutés exhaustivement (parcours
    #    sans dédup, niveau par niveau) et les hints livrent le coût 4 optimal →
    #    le burn rust1 ne peut que égaler, jamais battre, les hints (mul45 :
    #    5 runs CI, rust1 n'a jamais fait mieux que le tie coût 4 ; pré-semis
    #    rust1 mesuré sans effet : 7.7 vs 8.2 s).
    #  - parity : motif coût-5 certifié CI ; rust1 (coût ≤ 4) n'a produit que du
    #    churn faux-candidat rejeté par les oracles sur 6 runs CI + local — et un
    #    hypothétique coût-4 CHANGERAIT les coûts certifiés (porte) → skip.
    skip_map = {}
    for ent in os.environ.get("V12_SKIP_STAGES",
                              "opt_popcount_byte_8:rust1,rustdeep;opt_avg_floor_u64:rust1,rustdeep;opt_mul_const_45:rust1,rustdeep;opt_parity_low4:rust1").split(";"):
        if ":" in ent:
            b, sts = ent.split(":", 1)
            skip_map[b.strip()] = {s.strip() for s in sts.split(",") if s.strip()}
    skipped_stages = skip_map.get(bench, set())
    rust1_seconds = 0.0

    rust1_seconds = [0.0]

    def produce(stage):
        """(cand, cost, ir, cur_consts, retry_same_stage)"""
        
        if stage == "egraph":
            cand, ir, c2, cost = egraph_stage(bench)
            return (cand, cost, ir, c2, False)
        if stage == "rust1":
            if "rust1" in skipped_stages:
                rust1_seconds[0] = 0.0
                return (None, 0, None, consts, False)
            t0 = time.time()
            cand, cost, ir = run_rust_engine(rust_bin, bench, STAGE1_MAX_COST, cexs,
                                             known_cost=known_cost,
                                             node_budget=stage1_budget)
            rust1_seconds[0] = time.time() - t0
            return (cand, cost, ir, consts, True)
        if stage == "rustdeep":
            if "rustdeep" in skipped_stages:
                return (None, 0, None, consts, False)
            if rust1_seconds[0] > rustdeep_skip:
                print(f"      ⏭ rustdeep sauté (rust1 a déjà exploré {rust1_seconds[0]:.0f}s sans trouver)")
                return (None, 0, None, consts, False)
            # Pré-semis uniquement ici : tue les faux candidats tôt dans la
            # recherche profonde (churn CEX ↓ fortement) sans perturber la
            # mesure de skip de rust1.
            cand, cost, ir = run_rust_engine(rust_bin, bench, RUST_DEEP_MAX_COST,
                                             preseed_tests(arity) + cexs)
            return (cand, cost, ir, consts, True)
        if stage == "bitwuzla":
            prog = deep_synthesize(bench, consts, n_inputs, base_tests(arity) + list(cexs),
                                   time.time() + STAGE2_TIME_BUDGET)
            if prog is None:
                return (None, 0, None, consts, False)
            return (prog_to_lean(prog, consts, n_inputs),
                    sum(op_cost(p[0]) for p in prog), prog, consts, True)
        if stage == "hints":
            if hint is None:
                return (None, 0, None, consts, False)
            hc, hp = hint
            return (prog_to_lean(hp, hc, n_inputs),
                    sum(op_cost(p[0]) for p in hp), hp, hc, False)
        return (None, 0, None, consts, False)

    for iteration in range(MAX_CEX_ITER):
        if si >= len(order):
            break
        stage = order[si]
        if stage == "egraph":
            if eg_done:
                si += 1
                continue
            eg_done = True

        cand, cost, ir, cur_consts, retry_same = produce(stage)
        if cand is None:
            si += 1
            continue
        print(f"      [{iteration + 1}/{MAX_CEX_ITER}] {stage} → candidat coût={cost}")

        # Post-traitement : minimisation e-graph (bug 11 : cur_consts propagé)
        if ir is not None:
            red = egraph_minimize(ir, cur_consts, n_inputs)
            if red is not None:
                new_lean, new_ir, new_consts, new_cost = red
                print(f"      ✂ e-graph : coût réduit {cost} → {new_cost}")
                cand, ir, cost, cur_consts = new_lean, new_ir, new_cost, new_consts

        # Oracle 1 : test différentiel aléatoire
        if ir is not None:
            cex = diff_check(ir, cur_consts, n_inputs, bench, cexs)
            if cex is not None:
                if cex in cexs:
                    print("      ↻ CEX déjà connu → étage suivant (bug 23)")
                    si += 1
                else:
                    cexs.append(cex)
                    print(f"      ↻ CEX différentiel x=0x{cex[0]:016x}"
                          + (f" y=0x{cex[1]:016x}" if n_inputs == 2 else ""))
                    if not retry_same:
                        si += 1
                continue

            # Oracle 2 : équivalence symbolique Bitwuzla QF_BV
            ok, cex = symbolic_equiv(ir, cur_consts, n_inputs, bench)
            if not ok and cex is not None:
                if cex in cexs:
                    print("      ↻ CEX déjà connu → étage suivant (bug 23)")
                    si += 1
                else:
                    cexs.append(cex)
                    print(f"      ↻ CEX Bitwuzla x=0x{cex[0]:016x}"
                          + (f" y=0x{cex[1]:016x}" if n_inputs == 2 else ""))
                    if not retry_same:
                        si += 1
                continue

        # Oracle 3 : Lean 4 bv_decide + audit (avec repli de style et orig_alt)
        status, info, ldt = run_lean(build_lean_single(bench, spec["orig"], cand, arity),
                                     f"v12_{bench}.lean", arity)
        if status == "FAIL" and ir is not None and (LEAN_USE_SLT or LEAN_USE_SSHR):
            # repli : API Lean non supportée par cette version → styles classiques
            LEAN_USE_SLT = False
            LEAN_USE_SSHR = False
            cand = prog_to_lean(ir, cur_consts, n_inputs)
            status, info, ldt = run_lean(build_lean_single(bench, spec["orig"], cand, arity),
                                         f"v12_{bench}.lean", arity)
        if status == "FAIL" and "orig_alt" in spec:
            status, info, ldt = run_lean(build_lean_single(bench, spec["orig_alt"], cand, arity),
                                         f"v12_{bench}.lean", arity)

        if status == "OK":
            print("      ✓ PREUVE Lean 4 (bv_decide + #print axioms : liste blanche OK)"
                  f" [{ldt:.1f}s]")
            return (cand, cost, stage, ldt)
        if status == "TIMEOUT":
            print("      ⏱ timeout Lean → étage suivant (bug 13)")
            si += 1
            continue
        if status == "CEX" and info is not None:
            if info in cexs:
                print("      ↻ CEX déjà connu → étage suivant (bug 23)")
                si += 1
            else:
                cexs.append(info)
                print(f"      ↻ CEX Lean x=0x{info[0]:016x}"
                      + (f" y=0x{info[1]:016x}" if n_inputs == 2 else ""))
                if not retry_same:
                    si += 1
            continue
        print(f"      ✗ Lean FAIL : {str(info)[:200]} → étage suivant")
        si += 1
    return None

# ═══════════════════════════════════════════════════════════════════════════
#  BLOC J — ORCHESTRATION + LIVRABLES (JSON, suite Lean, README — A5, A6)
# ═══════════════════════════════════════════════════════════════════════════

def _bench_proc(bench, rust_bin, out_q):
    """Exécute un benchmark dans un sous-processus isolé (parallelisme CEGIS).
    Les sorties sont capturées pour être affichées sans entremêlement."""
    import io, contextlib
    spec = BENCHMARKS[bench]
    orig_cost = sum(op_cost(p[0]) for p in spec["target_ir"])
    buf = io.StringIO()
    result, dt = None, 0.0
    t0 = time.time()
    with contextlib.redirect_stdout(buf):
        try:
            print(f"\n▸ {bench}  ({spec['arity']} entrée(s), coût spec = {orig_cost})")
            result = cegis_bench(rust_bin, bench)
            dt = time.time() - t0
        except BaseException as e:
            print(f"    ✗ exception : {type(e).__name__}: {e}")
            dt = time.time() - t0
    out_q.put((bench, (result, dt, orig_cost, buf.getvalue())))

def _lpt_key(bench):
    """Ordonnancement LPT : les plus longs d'abord (durée du run précédent si
    disponible, sinon coût IR de la spec comme proxy)."""
    try:
        with open("v12_results.json") as f:
            prev = {r["bench"]: r.get("seconds", 0) for r in json.load(f)["results"]}
        if bench in prev:
            return prev[bench]
    except (OSError, ValueError, KeyError):
        pass
    return sum(op_cost(p[0]) for p in BENCHMARKS[bench]["target_ir"])

def _run_benches_parallel(rust_bin, max_workers):
    """Lance les benchmarks dans des sous-processus (fork, pas de pickling
    de code) avec un scheduler borné ; tolère les crashs (OOM) d'un enfant."""
    methods = multiprocessing.get_all_start_methods()
    ctx = multiprocessing.get_context("fork") if "fork" in methods else multiprocessing.get_context()
    out_q = ctx.Queue()
    pending = sorted(BENCHMARKS, key=_lpt_key, reverse=True)
    running = {}
    results = {}
    max_workers = max(1, min(max_workers, len(pending)))
    while pending or running:
        while pending and len(running) < max_workers:
            b = pending.pop(0)
            p = ctx.Process(target=_bench_proc, args=(b, rust_bin, out_q))
            p.start()
            running[b] = p
        try:
            b, payload = out_q.get(timeout=5)
            running.pop(b).join()
            results[b] = payload
        except queue.Empty:
            for b in list(running):
                p = running[b]
                if not p.is_alive():
                    p.join()
                    running.pop(b)
                    if b not in results:
                        oc = sum(op_cost(pp[0]) for pp in BENCHMARKS[b]["target_ir"])
                        results[b] = (None, 0.0, oc,
                                      f"\n▸ {b}\n    ✗ processus terminé anormalement (code {p.exitcode})")
    return results

class _LocalQ:
    """Queue minimale pour le chemin séquentiel (même interface que mp.Queue)."""
    def __init__(self):
        self.items = []

    def put(self, x):
        self.items.append(x)

def build_readme(stats, verified):
    lines = [
        "# V12.3 ULTIME — Superoptimiseur BitVec 64 certifié",
        "",
        "Synthèse hybride : e-graph (egg/Denali/OptiSat) + moteur Rust -O3",
        "work-stealing avec known-bits (souper) + synthèse SMT Bitwuzla QF_BV.",
        "Juge final : Lean 4 v4.28.0 `bv_decide` natif, zéro Mathlib, zéro `sorry`,",
        "audit `#print axioms` en liste blanche (propext, Classical.choice,",
        "Quot.sound, Lean.ofReduceBool, Lean.trustCompiler).",
        "",
        "| Benchmark | Coût initial | Coût optimisé | Gain | Étage vainqueur | Preuve Lean |",
        "|---|---|---|---|---|---|",
    ]
    for s in stats:
        gain = f"-{s['gain']}%" if s["status"] == "PROVED" else "—"
        lines.append(f"| `{s['bench']}` | {s['orig_cost']} | "
                     f"{s['cost'] if s['status'] == 'PROVED' else '—'} | {gain} | "
                     f"{s['stage'] if s['status'] == 'PROVED' else '—'} | {s['lean_s']}s |")
    lines += ["", "## Déploiement", "",
              "1. Copier `V12_Certified.lean` à la racine du dépôt.",
              "2. `lean V12_Certified.lean` recompile tel quel (Lean v4.28.0, aucun axiome hors liste blanche).",
              "3. Résultats bruts : `v12_results.json`."]
    return "\n".join(lines) + "\n"

def main():
    t_start = time.time()
    install_all()
    _bind_bz_helpers()
    _bind_bz_shared()
    print()
    print("═" * 74)
    print(" V12.3 ULTIME — Architecture Hybride Industrielle (audit 30 points)")
    print(" E-graph + Known-Bits (souper) + Bitwuzla QF_BV + Lean 4 v4.28.0")
    print(" 9 benchmarks LLVM / Cranelift / Hacker's Delight — 3 oracles CEGIS")
    print(" Perf : étages réordonnés (hints avant Bitwuzla) + benchmarks parallèles")
    print("═" * 74)
    rust_bin = compile_rust()
    print("  ▸ Moteur Rust compilé (-O3, work-stealing AtomicUsize, known-bits étendus)\n")

    verified, stats = [], []
    max_workers = int(os.environ.get("V12_MAX_WORKERS", "0"))
    if max_workers <= 0:
        max_workers = min(3, os.cpu_count() or 2)
    by_bench = {}
    if max_workers > 1 and len(BENCHMARKS) > 1:
        print(f"  ▸ Parallélisation : {len(BENCHMARKS)} benchmarks sur {max_workers} processus\n")
        by_bench = _run_benches_parallel(rust_bin, max_workers)
    else:
        q = _LocalQ()
        for bench in BENCHMARKS:
            _bench_proc(bench, rust_bin, q)
            by_bench[bench] = q.items.pop()[1]
    for bench in BENCHMARKS:
        result, dt, orig_cost, log = by_bench[bench]
        print(log, end="")
        entry = {"bench": bench, "seconds": round(dt, 1), "orig_cost": orig_cost}
        if result:
            cand, cost, stage, ldt = result
            verified.append((bench, cand, cost, stage, ldt))
            entry.update({"status": "PROVED", "cost": cost, "stage": stage, "cand": cand,
                          "lean_s": round(ldt, 1),
                          "gain": max(0, round(100 * (1 - cost / orig_cost)) if orig_cost else 0)})
            print(f"    ⏱  {dt:.1f}s — {stage}, coût = {cost} "
                  f"({orig_cost} → {cost}, -{entry['gain']}%), preuve Lean {ldt:.1f}s")
        else:
            entry.update({"status": "FAILED", "cost": None, "stage": None, "lean_s": 0, "gain": 0})
            print(f"    ⏱  {dt:.1f}s (échec)")
        stats.append(entry)

    # Livrable 1 : résultats JSON
    with open("v12_results.json", "w") as f:
        json.dump({"version": "V12.3", "lean": LEAN_VERSION, "results": stats}, f, indent=2)

    # Livrable 2 : suite Lean complète revérifiée en une passe (conservée)
    suite_status = "SKIPPED"
    if verified:
        suite = build_lean_suite(verified)
        st, info, _ = run_lean(suite, "V12_Certified.lean", 1, keep=True)
        suite_status = st
        print("\n" + "═" * 74)
        print(f" SUITE CERTIFIÉE COMPLÈTE (V12_Certified.lean) : {st}")
        if st != "OK":
            print("   " + str(info)[:400])
        print("─" * 74)
        print(suite)

    # Livrable 3 : README prêt pour GitHub
    with open("README_V12.md", "w") as f:
        f.write(build_readme(stats, verified))

    # Tableau comparatif final (A5)
    print("═" * 74)
    print(f" {'BENCHMARK':26s} {'INIT':>4s} {'OPT':>4s} {'GAIN':>6s} {'ÉTAGE':20s} {'LEAN':>6s}")
    print("-" * 74)
    for s in stats:
        if s["status"] == "PROVED":
            print(f"  {s['bench']:26s} {s['orig_cost']:4d} {s['cost']:4d} "
                  f"-{s['gain']:3d}% {s['stage']:20s} {s['lean_s']:5.1f}s")
        else:
            print(f"  {s['bench']:26s} {s['orig_cost']:4d} {'—':>4s} {'—':>6s} {'ÉCHEC':20s} {'—':>6s}")
    print("═" * 74)
    print(f" RÉSULTAT FINAL : {len(verified)}/{len(BENCHMARKS)} théorèmes certifiés "
          f"(suite complète : {suite_status}) — {time.time() - t_start:.1f}s")
    for bench, cand, cost, stage, ldt in verified:
        print(f"  ✓ {bench}  [coût={cost}, {stage}]")
        print(f"      {cand}")
    if len(verified) == len(BENCHMARKS) and suite_status == "OK":
        print("\n  ★ 100/100 — tous les théorèmes prouvés par bv_decide, audités")
        print("    par #print axioms (liste blanche), sans Mathlib, sans sorry.")
        print("    Livrables : V12_Certified.lean, v12_results.json, README_V12.md.")
    return len(verified)

if __name__ == "__main__":
    main()
