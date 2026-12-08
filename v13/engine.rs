// Aegis-bv V17 « Aegis-Titan » — Moteur de synthèse générique BitVec-64.
//
//   v13_engine --spec "sub:0,2;and:0,3;xor:0,4" --n-inputs 1 --consts 0,1 \
//              --max-cost 4 --node-budget 60000000 --retry-noseen --cex a:b \
//              [--demanded 0xFF] [--seen-bits 0] [--threads N]
//
// Fusion des deux V16 + rigueur V17 (protocole/statuts IDENTIQUES à V15) :
//  1. POOL PERSISTANT + Barrier par niveau : threads et tables de dédup créés
//     UNE fois pour tous les niveaux (au lieu de N_niveaux × N_workers). La
//     barrière garantit niveau m terminé avant m+1 → coût minimal préservé.
//  2. AVORTEMENT PRÉCOCE par lane (eval_checked) : rejet dès la première lane
//     contredisant les known-bits cible. HEURISTIQUE de complétude → actif
//     SEULEMENT sur le chemin use_seen=true (statut EXHAUSTED_WITH_HEURISTIC_
//     DEDUP honnête). Le chemin prove_minimality (use_seen=false) utilise
//     l'évaluation pleine + pruning exacts/symboliques (aussi honnête que V15).
//  3. LANES ACTIVES : eval/hachage sur 16+cexs lanes ; le padding (0,0) est
//     redondant avec la lane 0 (programme déterministe) → égalité active ⇒
//     égalité sur les 176. Contrat FOUND préservé.
//  4. SEEN ADAPTATIF (seen_bits_for, --seen-bits) : ~2× le budget de nœuds,
//     borné [10,22]. Budget 2000 → ~36 Ko au lieu de 36 Mo.
//  5. REDONDANCE EXACTE avant eval (identités known-bits : x+0, x*1, x&MASK,
//     shift 0, select à condition connue) : valeur == registre existant →
//     témoin plus court existe → minimalité préservée (même en prove_minimality).
//  6. cancels AVANT eval ; masked_eq branchless auto-vectorisable.
//  7. --demanded : garde sonore V15 inchangée. max_cost>250 → INVALID_SPEC.
// IR_SEMANTICS_VERSION inchangé : caches et règles restent valides.

use std::env;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Barrier};
use std::thread;

const N_TESTS: usize = 176;
const N_BASE_TESTS: usize = 16;
const MAX_CEX: usize = N_TESTS - N_BASE_TESTS;
const MAX_DEPTH: usize = 10;
const MAX_REG: usize = 96;
const SIGN: u64 = 0x8000000000000000;
const SEEN_BITS_MIN: usize = 10;
const SEEN_BITS_MAX: usize = 22;
const NO_COST: u8 = u8::MAX;
const MAX_PROBES: u32 = 64;
const MAX_COST_CAP: usize = 250;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SearchStatus {
    Found,
    ExhaustedNoCandidate,
    ExhaustedWithHeuristicDedup,
    BudgetExhausted,
    InvalidSpec,
    ResourceLimit,
}

impl SearchStatus {
    fn name(self) -> &'static str {
        match self {
            SearchStatus::Found => "FOUND",
            SearchStatus::ExhaustedNoCandidate => "EXHAUSTED_NO_CANDIDATE",
            SearchStatus::ExhaustedWithHeuristicDedup => "EXHAUSTED_WITH_HEURISTIC_DEDUP",
            SearchStatus::BudgetExhausted => "BUDGET_EXHAUSTED",
            SearchStatus::InvalidSpec => "INVALID_SPEC",
            SearchStatus::ResourceLimit => "RESOURCE_LIMIT",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op { Add, Sub, Mul, Xor, And, Or, Shl, Ashr, Lshr, Rotl, Rotr,
          IcmpEq, IcmpUlt, IcmpSlt, Select }

const ORDER: [Op; 15] = [Op::Xor, Op::Add, Op::Sub, Op::And, Op::Or,
                         Op::Shl, Op::Lshr, Op::Ashr, Op::Rotl, Op::Rotr,
                         Op::IcmpEq, Op::IcmpUlt, Op::IcmpSlt, Op::Select, Op::Mul];

impl Op {
    fn from_name(s: &str) -> Option<Op> {
        Some(match s {
            "add" => Op::Add, "sub" => Op::Sub, "mul" => Op::Mul, "xor" => Op::Xor,
            "and" => Op::And, "or" => Op::Or, "shl" => Op::Shl, "ashr" => Op::Ashr,
            "lshr" => Op::Lshr, "rotl" => Op::Rotl, "rotr" => Op::Rotr,
            "icmpeq" => Op::IcmpEq, "icmpult" => Op::IcmpUlt,
            "icmpslt" => Op::IcmpSlt, "select" => Op::Select, _ => return None,
        })
    }
    fn name(self) -> &'static str {
        match self {
            Op::Add => "add", Op::Sub => "sub", Op::Mul => "mul", Op::Xor => "xor",
            Op::And => "and", Op::Or => "or", Op::Shl => "shl", Op::Ashr => "ashr",
            Op::Lshr => "lshr", Op::Rotl => "rotl", Op::Rotr => "rotr",
            Op::IcmpEq => "icmpeq", Op::IcmpUlt => "icmpult",
            Op::IcmpSlt => "icmpslt", Op::Select => "select",
        }
    }
    #[inline(always)] fn cost(self) -> usize { if matches!(self, Op::Mul) { 5 } else { 1 } }
    #[inline(always)] fn arity(self) -> usize { if matches!(self, Op::Select) { 3 } else { 2 } }
    #[inline(always)] fn is_comm(self) -> bool { matches!(self, Op::Add | Op::Xor | Op::And | Op::Or | Op::Mul) }
    #[inline(always)] fn is_shift(self) -> bool { matches!(self, Op::Shl | Op::Ashr | Op::Lshr | Op::Rotl | Op::Rotr) }
    #[inline(always)] fn is_icmp(self) -> bool { matches!(self, Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt) }

    #[inline(always)]
    fn eval1(self, a: u64, b: u64, c: u64) -> u64 {
        match self {
            Op::Add => a.wrapping_add(b),
            Op::Sub => a.wrapping_sub(b),
            Op::Mul => a.wrapping_mul(b),
            Op::Xor => a ^ b,
            Op::And => a & b,
            Op::Or  => a | b,
            Op::Shl => a.wrapping_shl((b & 63) as u32),
            Op::Lshr => a.wrapping_shr((b & 63) as u32),
            Op::Ashr => ((a as i64).wrapping_shr((b & 63) as u32)) as u64,
            Op::Rotl => a.rotate_left((b & 63) as u32),
            Op::Rotr => a.rotate_right((b & 63) as u32),
            Op::IcmpEq => if a == b { 1 } else { 0 },
            Op::IcmpUlt => if a < b { 1 } else { 0 },
            Op::IcmpSlt => if (a ^ SIGN) < (b ^ SIGN) { 1 } else { 0 },
            Op::Select => if a != 0 { b } else { c },
        }
    }

    // Évaluation pleine (spec + chemin prove_minimality) — vectorisable.
    #[inline(never)]
    fn eval(self, a: &Vec64, b: &Vec64, c: &Vec64, n: usize) -> Vec64 {
        let mut out = [0u64; N_TESTS];
        for i in 0..n { out[i] = self.eval1(a.0[i], b.0[i], c.0[i]); }
        Vec64(out)
    }

    // Avortement précoce (chemin heuristique uniquement) : rejette dès qu'une
    // lane contredit les known-bits cible. Condition nécessaire par lane.
    #[inline(never)]
    fn eval_checked(self, a: &Vec64, b: &Vec64, c: &Vec64, n: usize,
                    tz: u64, to: u64) -> Option<Vec64> {
        let mut out = [0u64; N_TESTS];
        for i in 0..n {
            let v = self.eval1(a.0[i], b.0[i], c.0[i]);
            if (v & tz) | (!v & to) != 0 { return None; }
            out[i] = v;
        }
        Some(Vec64(out))
    }
}

#[repr(align(64))]
#[derive(Clone, Copy)]
struct Vec64([u64; N_TESTS]);

impl Vec64 {
    fn zero() -> Vec64 { Vec64([0u64; N_TESTS]) }
}

#[inline(always)]
fn hash_vec(v: &Vec64, demanded: u64, n: usize) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    let mut i = 0;
    while i + 8 <= n {
        let mut acc = 0u64;
        for j in 0..8 {
            acc = acc.rotate_left(9) ^ (v.0[i + j] & demanded).wrapping_mul(0x9E3779B97F4A7C15);
        }
        h ^= acc;
        h = h.wrapping_mul(0x100000001b3);
        i += 8;
    }
    while i < n {
        h ^= v.0[i] & demanded;
        h = h.wrapping_mul(0x100000001b3);
        i += 1;
    }
    h
}

// Branchless → auto-vectorisation (même résultat que la boucle à retour précoce).
#[inline(always)]
fn masked_eq(a: &Vec64, b: &Vec64, demanded: u64, n: usize) -> bool {
    let mut acc = 0u64;
    for i in 0..n { acc |= (a.0[i] ^ b.0[i]) & demanded; }
    acc == 0
}

fn seen_bits_for(budget: u64, override_bits: usize) -> usize {
    if override_bits > 0 {
        return override_bits.clamp(SEEN_BITS_MIN, SEEN_BITS_MAX);
    }
    let need = budget.saturating_mul(2).max(1024);
    let mut bits = SEEN_BITS_MIN;
    while bits < SEEN_BITS_MAX && ((1u64 << bits) < need) { bits += 1; }
    bits
}

struct SeenTable {
    keys: Vec<u64>,
    vals: Vec<u8>,
    mask: u64,
    occupied: usize,
}

impl SeenTable {
    fn new(bits: usize) -> SeenTable {
        let n = 1usize << bits;
        SeenTable { keys: vec![0; n], vals: vec![NO_COST; n], mask: (n - 1) as u64, occupied: 0 }
    }
    #[inline(always)]
    fn check_insert(&mut self, key: u64, cost: usize) -> bool {
        let cost8 = cost.min(254) as u8;
        let mut slot = (key & self.mask) as usize;
        let mut probes = 0u32;
        loop {
            let v = self.vals[slot];
            if v == NO_COST {
                if self.occupied >= self.keys.len() { return false; }
                self.keys[slot] = key;
                self.vals[slot] = cost8;
                self.occupied += 1;
                return false;
            }
            if self.keys[slot] == key {
                if v <= cost8 { return true; }
                self.vals[slot] = cost8;
                return false;
            }
            probes += 1;
            if probes > MAX_PROBES { return false; }
            slot = (slot + 1) & self.mask as usize;
        }
    }
}

#[inline(always)]
fn kb_const(c: u64) -> (u64, u64) { (!c, c) }

#[inline(always)]
fn kb_icmp() -> (u64, u64) { (!1u64, 0) }

#[inline(always)]
fn kb_shift(op: Op, z1: u64, o1: u64, amt: u32) -> (u64, u64) {
    match op {
        Op::Shl => if amt == 0 { (z1, o1) }
                   else { ((z1 << amt) | ((1u64 << amt) - 1), o1 << amt) },
        Op::Lshr => if amt == 0 { (z1, o1) }
                    else { ((z1 >> amt) | (((1u64 << amt) - 1) << (64 - amt)), o1 >> amt) },
        Op::Ashr => (0, 0),
        _ => (z1.rotate_left(amt), o1.rotate_left(amt)),
    }
}

#[inline(always)]
fn kb_op(op: Op, kz: &[u64; MAX_REG], ko: &[u64; MAX_REG], r1: usize, r2: usize, r3: usize) -> (u64, u64) {
    let z1 = kz[r1]; let o1 = ko[r1];
    let z2 = kz[r2]; let o2 = ko[r2];
    match op {
        Op::And => (z1 | z2, o1 & o2),
        Op::Or => (z1 & z2, o1 | o2),
        Op::Xor => ((z1 & z2) | (o1 & o2), (z1 & o2) | (o1 & z2)),
        Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt => kb_icmp(),
        Op::Select => (z2 & kz[r3], o2 & ko[r3]),
        Op::Add | Op::Sub => {
            let known_both = (z1 | o1) & (z2 | o2);
            let unknown = !known_both;
            if unknown == 0 {
                ((!(o1.wrapping_add(o2))), o1.wrapping_add(o2))
            } else {
                let p = unknown.trailing_zeros() as u32;
                let low = if p == 0 { 0 } else { (1u64 << p) - 1 };
                let (a_low, b_low) = (o1 & low, o2 & low);
                let s = if matches!(op, Op::Add) { a_low.wrapping_add(b_low) }
                        else { a_low.wrapping_sub(b_low) };
                let s_low = s & low;
                ((!s_low) & low, s_low)
            }
        }
        _ => (0, 0),
    }
}

#[inline(always)]
fn kb_conflict(z: u64, o: u64, tz: u64, to: u64) -> bool {
    (o & tz) | (z & to) != 0
}

#[inline(always)]
fn is_bool_reg(kz: &[u64; MAX_REG], r: usize) -> bool {
    (kz[r] | 1) == u64::MAX
}

#[inline(always)]
fn fully_known(kz: &[u64; MAX_REG], ko: &[u64; MAX_REG], r: usize) -> Option<u64> {
    if (kz[r] | ko[r]) == u64::MAX { Some(ko[r]) } else { None }
}

// Redondance EXACTE : le résultat est la valeur d'un registre EXISTANT.
// Tout témoin utilisant cette instruction a un équivalent strictement plus
// court (suppression + recâblage), déjà cherché aux niveaux inférieurs →
// minimalité préservée, y compris en prove_minimality.
#[inline(always)]
fn redundant(op: Op, r1: usize, r2: usize,
             kz: &[u64; MAX_REG], ko: &[u64; MAX_REG],
             consts: &[u64], n_inputs: usize) -> bool {
    if op.is_shift() {
        return (consts[r2 - n_inputs] & 63) == 0;
    }
    if matches!(op, Op::Select) {
        return fully_known(kz, ko, r1).is_some();
    }
    let v2 = fully_known(kz, ko, r2);
    match op {
        Op::Add | Op::Sub | Op::Xor | Op::Or => if v2 == Some(0) { return true; },
        Op::Mul => if v2 == Some(1) { return true; },
        Op::And => if v2 == Some(u64::MAX) { return true; },
        _ => {}
    }
    if op.is_comm() {
        let v1 = fully_known(kz, ko, r1);
        match op {
            Op::Add | Op::Xor | Op::Or => if v1 == Some(0) { return true; },
            Op::Mul => if v1 == Some(1) { return true; },
            Op::And => if v1 == Some(u64::MAX) { return true; },
            _ => {}
        }
    }
    false
}

#[derive(Clone, Copy, Debug)]
struct Inst { op: Op, r1: usize, r2: usize, r3: usize }

struct FoundProgram {
    actual_cost: usize,
    instruction_count: usize,
    program: [Inst; MAX_DEPTH],
}

fn no_dead_code(prog: &[Inst], n_base: usize) -> bool {
    let m = prog.len();
    if m == 0 { return false; }
    let mut used = [false; MAX_REG];
    used[n_base + m - 1] = true;
    for i in (0..m).rev() {
        if !used[n_base + i] { return false; }
        used[prog[i].r1] = true; used[prog[i].r2] = true; used[prog[i].r3] = true;
    }
    true
}

#[inline(always)]
fn cancels(prev: Inst, cur: Inst, prev_temp_reg: usize) -> bool {
    if cur.r1 != prev_temp_reg { return false; }
    match (prev.op, cur.op) {
        (Op::Xor, Op::Xor) => cur.r2 == prev.r1 || cur.r2 == prev.r2,
        (Op::And, Op::And) | (Op::Or, Op::Or) => cur.r2 == prev.r1 || cur.r2 == prev.r2,
        (Op::Add, Op::Sub) => cur.r2 == prev.r1 || cur.r2 == prev.r2,
        (Op::Sub, Op::Add) => cur.r2 == prev.r2,
        (Op::Sub, Op::Sub) => false,
        _ => false,
    }
}

fn dfs(
    depth: usize, cur_cost: usize, max_cost: usize, n_base: usize, n_inputs: usize,
    last_hash: u64, regs: &mut [Vec64; MAX_REG],
    kz: &mut [u64; MAX_REG], ko: &mut [u64; MAX_REG],
    prog: &mut [Inst; MAX_DEPTH],
    target: &Vec64, target_hash: u64, tz: u64, to: u64,
    consts: &[u64], seen: &mut SeenTable, budget: &mut u64, use_seen: bool,
    demanded: u64, n_active: usize,
) -> Option<(usize, usize)> {
    if depth > 0 && last_hash == target_hash
        && masked_eq(&regs[n_base + depth - 1], target, demanded, n_active)
        && (kz[n_base + depth - 1] | demanded) == u64::MAX
        && no_dead_code(&prog[..depth], n_base) {
        return Some((cur_cost, depth));
    }
    if depth >= MAX_DEPTH || cur_cost >= max_cost { return None; }
    if *budget == 0 { return None; }
    *budget -= 1;
    let cur = n_base + depth;
    if cur >= MAX_REG { return None; }

    for &op in ORDER.iter() {
        let new_cost = cur_cost + op.cost();
        if new_cost > max_cost { continue; }
        for r1 in 0..cur {
            if matches!(op, Op::Select) && !is_bool_reg(kz, r1) { continue; }
            if op.is_shift() {
                for r2 in n_inputs..n_base {
                    if redundant(op, r1, r2, kz, ko, consts, n_inputs) { continue; }
                    let amt = (consts[r2 - n_inputs] & 63) as u32;
                    let (nz, no) = kb_shift(op, kz[r1], ko[r1], amt);
                    if kb_conflict(nz, no, tz, to) { continue; }
                    let inst = Inst { op, r1, r2, r3: 0 };
                    if depth > 0 && cancels(prog[depth - 1], inst, cur - 1) { continue; }
                    let next = if use_seen {
                        match op.eval_checked(&regs[r1], &regs[r2], &regs[0], n_active, tz, to) {
                            Some(v) => v, None => continue,
                        }
                    } else { op.eval(&regs[r1], &regs[r2], &regs[0], n_active) };
                    let h = hash_vec(&next, demanded, n_active);
                    if use_seen && seen.check_insert(h, new_cost) { continue; }
                    regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                    prog[depth] = inst;
                    if let Some((c, l)) = dfs(depth + 1, new_cost, max_cost, n_base, n_inputs, h, regs, kz, ko,
                                         prog, target, target_hash, tz, to, consts, seen, budget, use_seen,
                                         demanded, n_active) {
                        return Some((c, l));
                    }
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
                    if redundant(op, r1, r2, kz, ko, consts, n_inputs) { continue 'r3; }
                    let (nz, no) = kb_op(op, kz, ko, r1, r2, r3);
                    if kb_conflict(nz, no, tz, to) { continue; }
                    let inst = Inst { op, r1, r2, r3 };
                    if depth > 0 && cancels(prog[depth - 1], inst, cur - 1) { continue 'r3; }
                    let next = if use_seen {
                        match op.eval_checked(&regs[r1], &regs[r2], &regs[r3], n_active, tz, to) {
                            Some(v) => v, None => continue 'r3,
                        }
                    } else { op.eval(&regs[r1], &regs[r2], &regs[r3], n_active) };
                    let h = hash_vec(&next, demanded, n_active);
                    if use_seen && seen.check_insert(h, new_cost) { continue; }
                    regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                    prog[depth] = inst;
                    if let Some((c, l)) = dfs(depth + 1, new_cost, max_cost, n_base, n_inputs, h, regs, kz, ko,
                                         prog, target, target_hash, tz, to, consts, seen, budget, use_seen,
                                         demanded, n_active) {
                        return Some((c, l));
                    }
                }
            }
        }
    }
    None
}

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

fn build_tasks(m: usize, n_base: usize, n_inputs: usize, base_kz: &[u64; MAX_REG]) -> Vec<Inst> {
    let mut tasks: Vec<Inst> = Vec::new();
    for &op in ORDER.iter() {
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
    tasks
}

// Pool persistant : UN spawn pour TOUS les niveaux. Barrière par niveau →
// minimalité du coût préservée. Seen réutilisée entre niveaux (heuristique,
// statut honnête). Budget PAR NIVEAU et PAR WORKER (NODES_PER_WORKER inchangé).
fn run_levels(max_cost: usize, base_regs: &[Vec64; MAX_REG],
              base_kz: &[u64; MAX_REG], base_ko: &[u64; MAX_REG],
              n_base: usize, n_inputs: usize, target: &Vec64, target_hash: u64,
              tz: u64, to: u64, consts: &[u64],
              node_budget: u64, use_seen: bool, requested_threads: Option<usize>,
              demanded: u64, n_active: usize, seen_bits: usize)
              -> (Option<FoundProgram>, bool) {
    let batches: Vec<Vec<Inst>> = (1..=max_cost)
        .map(|m| build_tasks(m, n_base, n_inputs, base_kz)).collect();
    if batches.iter().all(|b| b.is_empty()) { return (None, false); }

    let avail = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let n_threads = match requested_threads {
        Some(t) => t.max(1).min(avail),
        None => avail,
    };
    let batches = Arc::new(batches);
    let counters: Arc<Vec<AtomicUsize>> =
        Arc::new((0..max_cost).map(|_| AtomicUsize::new(0)).collect());
    let found = Arc::new(AtomicBool::new(false));
    let budget_hit = Arc::new(AtomicBool::new(false));
    let barrier = Arc::new(Barrier::new(n_threads));
    let (tx, rx) = mpsc::channel();
    let mut handles = Vec::new();

    for _ in 0..n_threads {
        let batches = Arc::clone(&batches);
        let counters = Arc::clone(&counters);
        let found = Arc::clone(&found);
        let budget_hit = Arc::clone(&budget_hit);
        let barrier = Arc::clone(&barrier);
        let tx = tx.clone();
        let base = *base_regs;
        let bkz = *base_kz;
        let bko = *base_ko;
        let target = *target;
        let consts: Vec<u64> = consts.to_vec();
        handles.push(thread::spawn(move || {
            let mut seen = SeenTable::new(seen_bits);
            if use_seen {
                for r in 0..n_base {
                    seen.check_insert(hash_vec(&base[r], demanded, n_active), 0);
                }
            }
            let mut regs = base;
            let mut kz = bkz; let mut ko = bko;
            let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
            let cur = n_base;
            for m in 1..=max_cost {
                let tasks = &batches[m - 1];
                let counter = &counters[m - 1];
                let mut budget: u64 = node_budget;
                // Chaque worker atteint la barrière à CHAQUE niveau, sans
                // exception : sortir de la boucle sur `found` strands les
                // pairs encore en course à la barrière (deadlock). `found`
                // sert uniquement à sauter le travail restant.
                if !found.load(Ordering::Relaxed) {
                loop {
                    if found.load(Ordering::Relaxed) { break; }
                    if budget == 0 {
                        budget_hit.store(true, Ordering::Relaxed);
                        break;
                    }
                    let i = counter.fetch_add(1, Ordering::Relaxed);
                    if i >= tasks.len() { break; }
                    let inst = tasks[i];
                    let op = inst.op;
                    let new_cost = op.cost();
                    if new_cost > m { continue; }
                    if !root_ok(op, inst, n_base, n_inputs, &kz) { continue; }
                    if redundant(op, inst.r1, inst.r2, &kz, &ko, &consts, n_inputs) { continue; }
                    let (nz, no) = if op.is_shift() {
                        kb_shift(op, kz[inst.r1], ko[inst.r1], (consts[inst.r2 - n_inputs] & 63) as u32)
                    } else {
                        kb_op(op, &kz, &ko, inst.r1, inst.r2, inst.r3)
                    };
                    if kb_conflict(nz, no, tz, to) { continue; }
                    let next = if use_seen {
                        match op.eval_checked(&regs[inst.r1], &regs[inst.r2], &regs[inst.r3], n_active, tz, to) {
                            Some(v) => v, None => continue,
                        }
                    } else { op.eval(&regs[inst.r1], &regs[inst.r2], &regs[inst.r3], n_active) };
                    let h = hash_vec(&next, demanded, n_active);
                    if use_seen && seen.check_insert(h, new_cost) { continue; }
                    regs[cur] = next; kz[cur] = nz; ko[cur] = no;
                    prog[0] = inst;
                    if new_cost == m && h == target_hash
                        && masked_eq(&regs[cur], &target, demanded, n_active)
                        && (kz[cur] | demanded) == u64::MAX {
                        found.store(true, Ordering::Relaxed);
                        let _ = tx.send((new_cost, 1usize, prog));
                        break;
                    }
                    if let Some((c, l)) = dfs(1, new_cost, m, n_base, n_inputs, h, &mut regs, &mut kz, &mut ko,
                                         &mut prog, &target, target_hash, tz, to, &consts, &mut seen,
                                         &mut budget, use_seen, demanded, n_active) {
                        found.store(true, Ordering::Relaxed);
                        let _ = tx.send((c, l, prog));
                        break;
                    }
                }
                }
                // Tous les workers atteignent la barrière à chaque niveau,
                // sans exception : la barrière ne doit JAMAIS dépendre de
                // `found`, sinon un worker en course est strandé par des
                // pairs déjà sortis (deadlock).
                barrier.wait();
            }
        }));
    }
    drop(tx);

    let mut result: Option<FoundProgram> = None;
    if let Ok((c, l, prog)) = rx.recv() {
        found.store(true, Ordering::Relaxed);
        result = Some(FoundProgram { actual_cost: c, instruction_count: l, program: prog });
    }
    for h in handles { let _ = h.join(); }
    (result, budget_hit.load(Ordering::Relaxed))
}

fn eval_spec(prog: &[Inst], consts: &[u64], n_inputs: usize, tests: &[(u64, u64)], n_active: usize) -> Vec64 {
    let n_base = n_inputs + consts.len();
    let mut regs: Vec<Vec64> = Vec::with_capacity(n_base + prog.len());
    let mut rx = Vec64::zero();
    let mut ry = Vec64::zero();
    for t in 0..n_active {
        let (x, y) = if t < tests.len() { tests[t] } else { (0, 0) };
        rx.0[t] = x;
        ry.0[t] = y;
    }
    regs.push(rx);
    if n_inputs == 2 { regs.push(ry); }
    for c in consts {
        let mut v = Vec64::zero();
        for i in 0..n_active { v.0[i] = *c; }
        regs.push(v);
    }
    for inst in prog {
        let a = &regs[inst.r1];
        let b = &regs[inst.r2];
        let c = &regs[inst.r3];
        let is_shift = inst.op.is_shift();
        let amt_vec = if is_shift {
            let amt = (consts[inst.r2 - n_inputs] & 63) as u32;
            let mut v = Vec64::zero();
            for i in 0..n_active { v.0[i] = amt as u64; }
            v
        } else { *b };
        regs.push(inst.op.eval(a, if is_shift { &amt_vec } else { b }, c, n_active));
    }
    regs[regs.len() - 1]
}

fn spec_known_bits(prog: &[Inst], consts: &[u64], n_inputs: usize) -> (u64, u64) {
    let n_base = n_inputs + consts.len();
    let mut kz = [0u64; MAX_REG];
    let mut ko = [0u64; MAX_REG];
    for (k, &c) in consts.iter().enumerate() {
        let (z, o) = kb_const(c);
        kz[n_inputs + k] = z;
        ko[n_inputs + k] = o;
    }
    for (idx, inst) in prog.iter().enumerate() {
        let out_reg = n_base + idx;
        if out_reg >= MAX_REG { break; }
        let (z, o) = if inst.op.is_shift() {
            kb_shift(inst.op, kz[inst.r1], ko[inst.r1], (consts[inst.r2 - n_inputs] & 63) as u32)
        } else {
            kb_op(inst.op, &kz, &ko, inst.r1, inst.r2, inst.r3)
        };
        kz[out_reg] = z;
        ko[out_reg] = o;
    }
    let last = n_base + prog.len() - 1;
    (kz[last], ko[last])
}

fn parse_u64(s: &str) -> u64 {
    let s = s.trim();
    if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(h, 16).unwrap_or(0)
    } else {
        s.parse::<u64>().unwrap_or(0)
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut spec_text = String::new();
    let mut n_inputs: usize = 1;
    let mut consts: Vec<u64> = Vec::new();
    let mut max_cost: usize = 4;
    let mut node_budget: u64 = 120_000_000;
    let mut retry_noseen = false;
    let mut dedup_prove = false;
    let mut threads: Option<usize> = None;
    let mut cexs: Vec<(u64, u64)> = Vec::new();
    let mut demanded: u64 = u64::MAX;
    let mut seen_bits_override: usize = 0;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" => { spec_text = args.get(i + 1).cloned().unwrap_or_default(); i += 2; }
            "--n-inputs" => { n_inputs = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(1); i += 2; }
            "--consts" => {
                for c in args.get(i + 1).map(|s| s.split(',')).into_iter().flatten() {
                    let c = c.trim();
                    if !c.is_empty() { consts.push(parse_u64(c)); }
                }
                i += 2;
            }
            "--max-cost" => { max_cost = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(4); i += 2; }
            "--node-budget" => { node_budget = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(120_000_000); i += 2; }
            "--retry-noseen" => { retry_noseen = true; i += 1; }
            "--dedup" => {
                dedup_prove = matches!(args.get(i + 1).map(|s| s.as_str()), Some("prove_minimality"));
                i += 2;
            }
            "--threads" => { threads = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()); i += 2; }
            "--demanded" => { demanded = args.get(i + 1).map(|s| parse_u64(s)).unwrap_or(u64::MAX); i += 2; }
            "--seen-bits" => { seen_bits_override = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(0); i += 2; }
            "--cex" => {
                if let Some(s) = args.get(i + 1) {
                    let mut it = s.split(':');
                    let x = parse_u64(it.next().unwrap_or("0"));
                    let y = parse_u64(it.next().unwrap_or("0"));
                    cexs.push((x, y));
                }
                i += 2;
            }
            _ => { i += 1; }
        }
    }

    if max_cost > MAX_COST_CAP {
        eprintln!("max_cost > {} rejected (budget cap)", MAX_COST_CAP);
        println!("STATUS {}", SearchStatus::InvalidSpec.name());
        std::process::exit(1);
    }

    if !(1..=2).contains(&n_inputs) {
        eprintln!("invalid --n-inputs (1 ou 2 attendu)");
        println!("STATUS {}", SearchStatus::InvalidSpec.name());
        std::process::exit(1);
    }

    let mut spec: Vec<Inst> = Vec::new();
    for part in spec_text.split(';') {
        let part = part.trim();
        if part.is_empty() { continue; }
        let (opname, rest) = part.split_once(':').unwrap_or((part, ""));
        let op = match Op::from_name(opname.trim()) {
            Some(o) => o,
            None => {
                eprintln!("Unknown op in spec: {opname}");
                println!("STATUS {}", SearchStatus::InvalidSpec.name());
                std::process::exit(1);
            }
        };
        let mut f = [0usize; 3];
        for (k, fld) in rest.split(',').enumerate().take(3) {
            let t = fld.trim();
            if t.is_empty() { continue; }
            match t.parse::<usize>() {
                Ok(v) => f[k] = v,
                Err(_) => {
                    eprintln!("invalid register index in spec: {fld:?}");
                    println!("STATUS {}", SearchStatus::InvalidSpec.name());
                    std::process::exit(1);
                }
            }
        }
        spec.push(Inst { op, r1: f[0], r2: f[1], r3: f[2] });
    }
    if spec.is_empty() {
        eprintln!("Empty spec");
        println!("STATUS {}", SearchStatus::InvalidSpec.name());
        std::process::exit(1);
    }

    let n_base = n_inputs + consts.len();
    if n_base + MAX_DEPTH > MAX_REG {
        eprintln!("resource limit: {} registres de base + profondeur {} > MAX_REG {}",
                  n_base, MAX_DEPTH, MAX_REG);
        println!("STATUS {}", SearchStatus::ResourceLimit.name());
        std::process::exit(1);
    }
    for inst in &spec {
        for r in [inst.r1, inst.r2, inst.r3] {
            if r >= n_base + spec.len() {
                eprintln!("register out of range in spec: {r} (max {})", n_base + spec.len() - 1);
                println!("STATUS {}", SearchStatus::InvalidSpec.name());
                std::process::exit(1);
            }
        }
        if inst.op.is_shift() && inst.r2 < n_inputs {
            eprintln!("shift requires a constant register (r2 >= n_inputs)");
            println!("STATUS {}", SearchStatus::InvalidSpec.name());
            std::process::exit(1);
        }
    }

    let base1: [u64; N_BASE_TESTS] = [0, 1, 2, 3, 7, 15, 31, 63, 0x5555555555555555,
                                      0xAAAAAAAAAAAAAAAA, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000,
                                      0xFFFFFFFFFFFFFFFF, 0x123456789ABCDEF0, 0xFEDCBA9876543210,
                                      0x00000000FFFFFFFF];
    let base2: [(u64, u64); N_BASE_TESTS] = [(0, 0), (0, 1), (1, 0), (1, 1), (0, u64::MAX), (u64::MAX, 0),
                                             (u64::MAX, u64::MAX), (3, 7), (7, 3), (0x7FFFFFFFFFFFFFFF, 0x8000000000000000),
                                             (0x8000000000000000, 0x7FFFFFFFFFFFFFFF), (0x123456789ABCDEF0, 0xFEDCBA9876543210),
                                             (0xFEDCBA9876543210, 0x123456789ABCDEF0), (63, 1), (1, 63), (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)];
    let mut tests: Vec<(u64, u64)> = Vec::with_capacity(N_TESTS);
    for t in 0..N_BASE_TESTS {
        tests.push(if n_inputs == 1 { (base1[t], 0) } else { base2[t] });
    }
    for &(cx, cy) in cexs.iter().take(MAX_CEX) {
        tests.push((cx, if n_inputs == 2 { cy } else { 0 }));
    }
    // Lanes actives : le padding (0,0) au-delà est redondant avec la lane 0.
    let n_active = tests.len();

    let target = eval_spec(&spec, &consts, n_inputs, &tests, n_active);
    let (tz_full, to_full) = spec_known_bits(&spec, &consts, n_inputs);

    let demanded = demanded | !tz_full;
    let tz = tz_full & demanded;
    let to = to_full & demanded;
    let target_hash = hash_vec(&target, demanded, n_active);

    let mut base_regs: [Vec64; MAX_REG] = std::array::from_fn(|_| Vec64::zero());
    let mut base_kz: [u64; MAX_REG] = [0; MAX_REG];
    let mut base_ko: [u64; MAX_REG] = [0; MAX_REG];
    for t in 0..n_active {
        let (x, y) = if t < tests.len() { tests[t] } else { (0, 0) };
        base_regs[0].0[t] = x;
        if n_inputs == 2 { base_regs[1].0[t] = y; }
    }
    for (k, &c) in consts.iter().enumerate() {
        for t in 0..n_active { base_regs[n_inputs + k].0[t] = c; }
        let (z, o) = kb_const(c);
        base_kz[n_inputs + k] = z;
        base_ko[n_inputs + k] = o;
    }

    let seen_bits = seen_bits_for(node_budget, seen_bits_override);
    let (mut found, hit1) = run_levels(max_cost, &base_regs, &base_kz, &base_ko,
                                       n_base, n_inputs, &target, target_hash, tz, to,
                                       &consts, node_budget, !dedup_prove, threads,
                                       demanded, n_active, seen_bits);
    let mut any_budget_hit = hit1;
    let mut exhaustive_pass_done = false;
    if found.is_none() && (retry_noseen || dedup_prove) && max_cost <= 4 && !any_budget_hit {
        exhaustive_pass_done = true;
        let (f2, hit2) = run_levels(max_cost, &base_regs, &base_kz, &base_ko,
                                    n_base, n_inputs, &target, target_hash, tz, to,
                                    &consts, node_budget, false, threads,
                                    demanded, n_active, seen_bits);
        found = f2;
        if hit2 { any_budget_hit = true; exhaustive_pass_done = false; }
    }

    println!("NODES_PER_WORKER {}", node_budget);
    println!("SEEN_BITS {}", seen_bits);
    match found {
        None => {
            let status = if any_budget_hit {
                SearchStatus::BudgetExhausted
            } else if exhaustive_pass_done || dedup_prove {
                SearchStatus::ExhaustedNoCandidate
            } else {
                SearchStatus::ExhaustedWithHeuristicDedup
            };
            println!("STATUS {}", status.name());
        }
        Some(fp) => {
            for i in 0..fp.instruction_count {
                let p = fp.program[i];
                println!("IR {} {} {} {}", p.op.name(), p.r1, p.r2, p.r3);
            }
            println!("COST {}", fp.actual_cost);
            println!("LENGTH {}", fp.instruction_count);
            println!("STATUS {}", SearchStatus::Found.name());
        }
    }
}
