// Aegis-bv — Moteur de synthèse générique BitVec multi-largeur.
//
//   aegis_engine --spec "sub:0,2;and:0,3;xor:0,4" --n-inputs 1 --consts 0,1 \
//                --max-cost 4 --node-budget 60000000 --retry-noseen --cex a:b \
//                [--demanded 0xFF] [--seen-bits 0] [--threads N] \
//                [--tablebase 0|1] [--waves 0|1] [--pairs 0|1]
//
// PARTIE A — 8 armes (A8 côté engine.py) :
//  A1 ENDGAME TABLEBASE : index valeur→programme (coûts 1-2) sur les registres
//     de BASE ; les niveaux 1-2 deviennent O(1). RIGUEUR : un suffixe base-only
//     à profondeur>0 laisserait le préfixe MORT → la table ne remplace QUE les
//     niveaux 1-2. Plafonnée (n_base<=12, <=1M entrées) ; repli DFS si tronquée.
//  A2 ÉQUIVALENCE OBSERVATIONNELLE : nouveau registre == registre antérieur
//     (Vec64 PLEIN, non masqué) → coupe. Exact : le témoin recâblé est plus
//     court, déjà cherché aux niveaux inférieurs. Actif aussi en prove_minimality.
//  A3 DEUX VAGUES : noyau {xor,add,sub,and,or,shl,lshr} puis 15 opérateurs.
//     Si vague 1 trouve coût c, vague 2 re-cherche à cap c-1 (minimalité tenue).
//     Désactivé en prove_minimality (sinon ExhaustedNoCandidate serait mensonger).
//  A4 NIBBLE PRUNING : dernière instruction, opérateurs causaux bas → rejet si
//     (v1&0xF)!=(t1&0xF) avant les 16 lanes.
//  A5 WORK-STEALING GRANULAIRE : file sur les DEUX premières instructions
//     (depth 0+1) quand l'estimation est sous plafond → tous les cœurs occupés.
//  A6 ORBITES & FRONTIÈRE :
//     (i) cible symétrique x/y → r1<=r2 au depth 0 pour les non-commutatifs,
//         RESTREINT à {r1,r2}=={0,1} + chemin heuristique (cf. rigueur : l'orbite
//         x↔y ne canonise pas sub(0,x) vs sub(0,y)).
//     (ii) frontière : condition nécessaire EXACTE v0==target0 (masquée) pour
//         TOUS les opérateurs. « Add avec opérande non nul en 0 » n'est PAS
//         invalide (a+(-a)=0) : formulation du cahier des charges anti-complète.
//  + V18 : 16 lanes L1, coupe registre mort, ordre canonique indépendant,
//    neutres/absorbants SONORES (and avec 1 n'est PAS neutre), cancels étendu,
//    seen partagée lock-free, known-bits Mul (zéros de queue), garde demanded.
//
// Coupes exactes : aucun faux négatif sur témoins minimaux. La seen partagée
// reste une dédup HEURISTIQUE (statut EXHAUSTED_WITH_HEURISTIC_DEDUP honnête).
// Protocole et statuts inchangés ; IR_SEMANTICS_VERSION inchangé.

use std::collections::HashMap;
use std::env;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Barrier};
use std::thread;
// V21.2b : modules inclus (kb_ext = raffinement known-bits sonore ;
// engine_word = chemin multi-largeur monomorphisé 8/16/32/128).
include!("kb_ext.rs");
include!("engine_word.rs");

const N_TESTS: usize = 176;
const N_BASE_TESTS: usize = 16;
const MAX_CEX: usize = N_TESTS - N_BASE_TESTS;
const MAX_DEPTH: usize = 10;
const MAX_REG: usize = 96;
const SIGN: u64 = 0x8000000000000000;
const SEEN_BITS_MIN: usize = 10;
// V24.1 : plafond relevé de 22 à 30 — AtomicSeenTable jusqu'à 1 milliard de
// slots (8 Go de RAM) pour les profils max/extreme. La garde `need` ci-dessous
// borne l'allocation à 2× le budget de nœuds : un petit budget n'alloue
// JAMAIS la table complète.
const SEEN_BITS_MAX: usize = 30;
const MAX_PROBES: u32 = 64;
const MAX_COST_CAP: usize = 250;
const EMPTY: u64 = u64::MAX;
const TB_MAX_BASE: usize = 12;
const TB_MAX_ENTRIES: usize = 1_000_000;
const PAIRS_CAP: usize = 300_000;
const EQUIV_CONFIRM_MAX: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SearchStatus {
    Found, ExhaustedNoCandidate, ExhaustedWithHeuristicDedup,
    BudgetExhausted, InvalidSpec, ResourceLimit,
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
          IcmpEq, IcmpUlt, IcmpSlt, Select,
          // 0.4.9 : conversions de largeur — évaluation seule (b = k, la
          // largeur source) ; jamais dans ORDER_* : l'espace de recherche
          // n'émet pas de cast, il conserve l'IR de la spec intact.
          Zext, Sext, Trunc }

const ORDER_FULL: [Op; 15] = [
    Op::Xor, Op::Add, Op::Sub, Op::And, Op::Or, Op::Shl, Op::Lshr, Op::Ashr,
    Op::Rotl, Op::Rotr, Op::IcmpEq, Op::IcmpUlt, Op::IcmpSlt, Op::Select, Op::Mul];
const ORDER_CORE: [Op; 7] = [
    Op::Xor, Op::Add, Op::Sub, Op::And, Op::Or, Op::Shl, Op::Lshr];

impl Op {
    fn from_name(s: &str) -> Option<Op> {
        Some(match s {
            "add" => Op::Add, "sub" => Op::Sub, "mul" => Op::Mul, "xor" => Op::Xor,
            "and" => Op::And, "or" => Op::Or, "shl" => Op::Shl, "ashr" => Op::Ashr,
            "lshr" => Op::Lshr, "rotl" => Op::Rotl, "rotr" => Op::Rotr,
            "icmpeq" => Op::IcmpEq, "icmpult" => Op::IcmpUlt,
            "icmpslt" => Op::IcmpSlt, "select" => Op::Select,
            "zext" => Op::Zext, "sext" => Op::Sext, "trunc" => Op::Trunc,
            _ => return None,
        })
    }
    fn name(self) -> &'static str {
        match self {
            Op::Add => "add", Op::Sub => "sub", Op::Mul => "mul", Op::Xor => "xor",
            Op::And => "and", Op::Or => "or", Op::Shl => "shl", Op::Ashr => "ashr",
            Op::Lshr => "lshr", Op::Rotl => "rotl", Op::Rotr => "rotr",
            Op::IcmpEq => "icmpeq", Op::IcmpUlt => "icmpult",
            Op::IcmpSlt => "icmpslt", Op::Select => "select",
            Op::Zext => "zext", Op::Sext => "sext", Op::Trunc => "trunc",
        }
    }
    #[inline(always)] fn cost(self) -> usize { if matches!(self, Op::Mul) { 5 } else { 1 } }
    #[inline(always)] fn arity(self) -> usize { if matches!(self, Op::Select) { 3 } else { 2 } }
    #[inline(always)] fn is_comm(self) -> bool { matches!(self, Op::Add | Op::Xor | Op::And | Op::Or | Op::Mul) }
    #[inline(always)] fn is_shift(self) -> bool { matches!(self, Op::Shl | Op::Ashr | Op::Lshr | Op::Rotl | Op::Rotr) }
    #[inline(always)] fn is_icmp(self) -> bool { matches!(self, Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt) }
    // A4 : les 4 bits bas du résultat ne dépendent que des bits bas des opérandes.
    #[inline(always)] fn low_causal(self) -> bool {
        matches!(self, Op::Add | Op::Sub | Op::Mul | Op::Xor | Op::And | Op::Or | Op::Shl)
    }

    #[inline(always)]
    fn eval1(self, a: u64, b: u64, c: u64) -> u64 {
        match self {
            Op::Add => a.wrapping_add(b), Op::Sub => a.wrapping_sub(b),
            Op::Mul => a.wrapping_mul(b), Op::Xor => a ^ b, Op::And => a & b, Op::Or => a | b,
            Op::Shl => a.wrapping_shl((b & 63) as u32),
            Op::Lshr => a.wrapping_shr((b & 63) as u32),
            Op::Ashr => ((a as i64).wrapping_shr((b & 63) as u32)) as u64,
            Op::Rotl => a.rotate_left((b & 63) as u32),
            Op::Rotr => a.rotate_right((b & 63) as u32),
            Op::IcmpEq => if a == b { 1 } else { 0 },
            Op::IcmpUlt => if a < b { 1 } else { 0 },
            Op::IcmpSlt => if (a ^ SIGN) < (b ^ SIGN) { 1 } else { 0 },
            Op::Select => if a != 0 { b } else { c },
            Op::Zext | Op::Trunc => {
                if b == 0 { 0 } else if b >= 64 { a } else { a & ((1u64 << b) - 1) }
            }
            Op::Sext => {
                if b == 0 { 0 } else if b >= 64 { a }
                else { let sh = (64 - b) as u32; (((a << sh) as i64) >> sh) as u64 }
            }
        }
    }

    #[inline(always)]
    fn eval16(self, a: &Vec64, b: &Vec64, c: &Vec64) -> [u64; N_BASE_TESTS] {
        // Boucles spécialisées par opérateur : sans le dispatch eval1 par
        // lane, rustc vectorise (target-cpu=native) — sémantique identique.
        let mut out = [0u64; N_BASE_TESTS];
        match self {
            Op::Add => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].wrapping_add(b.0[i]); } }
            Op::Sub => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].wrapping_sub(b.0[i]); } }
            Op::Mul => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].wrapping_mul(b.0[i]); } }
            Op::Xor => { for i in 0..N_BASE_TESTS { out[i] = a.0[i] ^ b.0[i]; } }
            Op::And => { for i in 0..N_BASE_TESTS { out[i] = a.0[i] & b.0[i]; } }
            Op::Or => { for i in 0..N_BASE_TESTS { out[i] = a.0[i] | b.0[i]; } }
            Op::Shl => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].wrapping_shl((b.0[i] & 63) as u32); } }
            Op::Lshr => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].wrapping_shr((b.0[i] & 63) as u32); } }
            Op::Ashr => { for i in 0..N_BASE_TESTS { out[i] = ((a.0[i] as i64).wrapping_shr((b.0[i] & 63) as u32)) as u64; } }
            Op::Rotl => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].rotate_left((b.0[i] & 63) as u32); } }
            Op::Rotr => { for i in 0..N_BASE_TESTS { out[i] = a.0[i].rotate_right((b.0[i] & 63) as u32); } }
            Op::IcmpEq => { for i in 0..N_BASE_TESTS { out[i] = if a.0[i] == b.0[i] { 1 } else { 0 }; } }
            Op::IcmpUlt => { for i in 0..N_BASE_TESTS { out[i] = if a.0[i] < b.0[i] { 1 } else { 0 }; } }
            Op::IcmpSlt => { for i in 0..N_BASE_TESTS { out[i] = if (a.0[i] ^ SIGN) < (b.0[i] ^ SIGN) { 1 } else { 0 }; } }
            Op::Select => { for i in 0..N_BASE_TESTS { out[i] = if a.0[i] != 0 { b.0[i] } else { c.0[i] }; } }
            Op::Zext | Op::Trunc => {
                for i in 0..N_BASE_TESTS { let k = b.0[i];
                    out[i] = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                             else { a.0[i] & ((1u64 << k) - 1) }; }
            }
            Op::Sext => {
                for i in 0..N_BASE_TESTS { let k = b.0[i];
                    out[i] = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                             else { let sh = (64 - k) as u32;
                                    (((a.0[i] << sh) as i64) >> sh) as u64 }; }
            }
        }
        out
    }

    #[inline(never)]
    fn eval(self, a: &Vec64, b: &Vec64, c: &Vec64, n: usize) -> Vec64 {
        // Miroir EXACT de eval1 par lane, mais une boucle branche-libre par
        // opérateur : le dispatch par lane empêchait toute vectorisation.
        let mut out = [0u64; N_TESTS];
        match self {
            Op::Add => { for i in 0..n { out[i] = a.0[i].wrapping_add(b.0[i]); } }
            Op::Sub => { for i in 0..n { out[i] = a.0[i].wrapping_sub(b.0[i]); } }
            Op::Mul => { for i in 0..n { out[i] = a.0[i].wrapping_mul(b.0[i]); } }
            Op::Xor => { for i in 0..n { out[i] = a.0[i] ^ b.0[i]; } }
            Op::And => { for i in 0..n { out[i] = a.0[i] & b.0[i]; } }
            Op::Or => { for i in 0..n { out[i] = a.0[i] | b.0[i]; } }
            Op::Shl => { for i in 0..n { out[i] = a.0[i].wrapping_shl((b.0[i] & 63) as u32); } }
            Op::Lshr => { for i in 0..n { out[i] = a.0[i].wrapping_shr((b.0[i] & 63) as u32); } }
            Op::Ashr => { for i in 0..n { out[i] = ((a.0[i] as i64).wrapping_shr((b.0[i] & 63) as u32)) as u64; } }
            Op::Rotl => { for i in 0..n { out[i] = a.0[i].rotate_left((b.0[i] & 63) as u32); } }
            Op::Rotr => { for i in 0..n { out[i] = a.0[i].rotate_right((b.0[i] & 63) as u32); } }
            Op::IcmpEq => { for i in 0..n { out[i] = if a.0[i] == b.0[i] { 1 } else { 0 }; } }
            Op::IcmpUlt => { for i in 0..n { out[i] = if a.0[i] < b.0[i] { 1 } else { 0 }; } }
            Op::IcmpSlt => { for i in 0..n { out[i] = if (a.0[i] ^ SIGN) < (b.0[i] ^ SIGN) { 1 } else { 0 }; } }
            Op::Select => { for i in 0..n { out[i] = if a.0[i] != 0 { b.0[i] } else { c.0[i] }; } }
            Op::Zext | Op::Trunc => {
                for i in 0..n { let k = b.0[i];
                    out[i] = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                             else { a.0[i] & ((1u64 << k) - 1) }; }
            }
            Op::Sext => {
                for i in 0..n { let k = b.0[i];
                    out[i] = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                             else { let sh = (64 - k) as u32;
                                    (((a.0[i] << sh) as i64) >> sh) as u64 }; }
            }
        }
        Vec64(out)
    }

    #[inline(never)]
    fn eval_checked(self, a: &Vec64, b: &Vec64, c: &Vec64, n: usize,
                    tz: u64, to: u64) -> Option<Vec64> {
        // Idem eval + garde known-bits par lane (retour None = coupe sonore).
        let mut out = [0u64; N_TESTS];
        match self {
            Op::Add => {
                for i in 0..n { let v = a.0[i].wrapping_add(b.0[i]);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Sub => {
                for i in 0..n { let v = a.0[i].wrapping_sub(b.0[i]);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Mul => {
                for i in 0..n { let v = a.0[i].wrapping_mul(b.0[i]);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Xor => {
                for i in 0..n { let v = a.0[i] ^ b.0[i];
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::And => {
                for i in 0..n { let v = a.0[i] & b.0[i];
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Or => {
                for i in 0..n { let v = a.0[i] | b.0[i];
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Shl => {
                for i in 0..n { let v = a.0[i].wrapping_shl((b.0[i] & 63) as u32);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Lshr => {
                for i in 0..n { let v = a.0[i].wrapping_shr((b.0[i] & 63) as u32);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Ashr => {
                for i in 0..n { let v = ((a.0[i] as i64).wrapping_shr((b.0[i] & 63) as u32)) as u64;
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Rotl => {
                for i in 0..n { let v = a.0[i].rotate_left((b.0[i] & 63) as u32);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Rotr => {
                for i in 0..n { let v = a.0[i].rotate_right((b.0[i] & 63) as u32);
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::IcmpEq => {
                for i in 0..n { let v = if a.0[i] == b.0[i] { 1 } else { 0 };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::IcmpUlt => {
                for i in 0..n { let v = if a.0[i] < b.0[i] { 1 } else { 0 };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::IcmpSlt => {
                for i in 0..n { let v = if (a.0[i] ^ SIGN) < (b.0[i] ^ SIGN) { 1 } else { 0 };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Select => {
                for i in 0..n { let v = if a.0[i] != 0 { b.0[i] } else { c.0[i] };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Zext | Op::Trunc => {
                for i in 0..n { let k = b.0[i];
                    let v = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                            else { a.0[i] & ((1u64 << k) - 1) };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
            Op::Sext => {
                for i in 0..n { let k = b.0[i];
                    let v = if k == 0 { 0 } else if k >= 64 { a.0[i] }
                            else { let sh = (64 - k) as u32;
                                   (((a.0[i] << sh) as i64) >> sh) as u64 };
                    if (v & tz) | (!v & to) != 0 { return None; } out[i] = v; }
            }
        }
        Some(Vec64(out))
    }
}

#[repr(align(64))]
#[derive(Clone, Copy)]
struct Vec64([u64; N_TESTS]);
impl Vec64 { fn zero() -> Vec64 { Vec64([0u64; N_TESTS]) } }

#[inline(always)]
fn hash_vec(v: &Vec64, demanded: u64, n: usize) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    let mut i = 0;
    while i + 8 <= n {
        let mut acc = 0u64;
        for j in 0..8 {
            acc = acc.rotate_left(9) ^ (v.0[i + j] & demanded).wrapping_mul(0x9E3779B97F4A7C15);
        }
        h ^= acc; h = h.wrapping_mul(0x100000001b3); i += 8;
    }
    while i < n { h ^= v.0[i] & demanded; h = h.wrapping_mul(0x100000001b3); i += 1; }
    h
}

// Deux empreintes (masquée + pleine) en UNE passe : try_step hachait chaque
// vecteur DEUX fois quand demanded != u64::MAX. Sorties bit-à-bit identiques
// à deux appels hash_vec(demanded) et hash_vec(u64::MAX).
#[inline(always)]
fn hash_vec_dual(v: &Vec64, demanded: u64, n: usize) -> (u64, u64) {
    let mut h = 0xcbf29ce484222325u64;
    let mut hk = 0xcbf29ce484222325u64;
    let mut i = 0;
    while i + 8 <= n {
        let mut acc = 0u64;
        let mut acck = 0u64;
        for j in 0..8 {
            let x = v.0[i + j];
            acc = acc.rotate_left(9) ^ (x & demanded).wrapping_mul(0x9E3779B97F4A7C15);
            acck = acck.rotate_left(9) ^ x.wrapping_mul(0x9E3779B97F4A7C15);
        }
        h ^= acc; h = h.wrapping_mul(0x100000001b3);
        hk ^= acck; hk = hk.wrapping_mul(0x100000001b3);
        i += 8;
    }
    while i < n {
        let x = v.0[i];
        h ^= x & demanded; h = h.wrapping_mul(0x100000001b3);
        hk ^= x; hk = hk.wrapping_mul(0x100000001b3);
        i += 1;
    }
    (h, hk)
}

#[inline(always)]
fn hash_vec16(v: &Vec64, demanded: u64) -> u64 { hash_vec(v, demanded, N_BASE_TESTS) }

#[inline(always)]
fn masked_eq(a: &Vec64, b: &Vec64, demanded: u64, n: usize) -> bool {
    let mut acc = 0u64;
    for i in 0..n { acc |= (a.0[i] ^ b.0[i]) & demanded; }
    acc == 0
}

#[inline(always)]
fn masked_eq16(a: &[u64; N_BASE_TESTS], b: &Vec64, demanded: u64) -> bool {
    let mut acc = 0u64;
    for i in 0..N_BASE_TESTS { acc |= (a[i] ^ b.0[i]) & demanded; }
    acc == 0
}

fn seen_bits_for(budget: u64, override_bits: usize) -> usize {
    if override_bits > 0 { return override_bits.clamp(SEEN_BITS_MIN, SEEN_BITS_MAX); }
    // V24.1 : besoin = 2× le budget de nœuds — la table ne dépasse JAMAIS
    // cette borne, donc une recherche à petit budget n'alloue pas des
    // gigaoctets même avec SEEN_BITS_MAX = 30.
    let need = budget.saturating_mul(2);
    let mut bits = SEEN_BITS_MIN;
    while bits < SEEN_BITS_MAX && ((1u64 << bits) < need) { bits += 1; }
    bits
}

// Seen PARTAGÉE lock-free : (tag56<<8)|cost8. Dédup heuristique ; tout FOUND
// est re-vérifié plein (masked_eq + garde) puis par Bitwuzla + Lean.
struct AtomicSeenTable { slots: Vec<AtomicU64>, mask: u64 }

impl AtomicSeenTable {
    fn new(bits: usize) -> AtomicSeenTable {
        let n = 1usize << bits;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n { v.push(AtomicU64::new(EMPTY)); }
        AtomicSeenTable { slots: v, mask: (n - 1) as u64 }
    }
    #[inline(always)]
    fn check_insert(&self, key: u64, cost: usize) -> bool {
        let cost8 = cost.min(254) as u64;
        let tag = (key ^ (key >> 32)) & 0x00FF_FFFF_FFFF_FFFF;
        let packed = (tag << 8) | cost8;
        let mut slot = (key & self.mask) as usize;
        let mut probes = 0u32;
        loop {
            let cur = self.slots[slot].load(Ordering::Acquire);
            if cur == EMPTY {
                match self.slots[slot].compare_exchange_weak(
                    EMPTY, packed, Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => return false,
                    Err(_) => continue,
                }
            }
            if (cur >> 8) == tag {
                if (cur & 255) <= cost8 { return true; }
                let _ = self.slots[slot].compare_exchange(
                    cur, packed, Ordering::AcqRel, Ordering::Acquire);
                return false;
            }
            probes += 1;
            if probes > MAX_PROBES { return false; }
            slot = (slot + 1) & self.mask as usize;
        }
    }
}

#[inline(always)] fn kb_const(c: u64) -> (u64, u64) { (!c, c) }
#[inline(always)] fn kb_icmp() -> (u64, u64) { (!1u64, 0) }

#[inline(always)]
fn kb_shift(op: Op, z1: u64, o1: u64, amt: u32) -> (u64, u64) {
    match op {
        Op::Shl => if amt == 0 { (z1, o1) }
                   else { ((z1 << amt) | ((1u64 << amt) - 1), o1 << amt) },
        Op::Lshr => if amt == 0 { (z1, o1) }
                    else { ((z1 >> amt) | (((1u64 << amt) - 1) << (64 - amt)), o1 >> amt) },
        Op::Ashr => kb_ashr_refine(z1, o1, amt),
        _ => (z1.rotate_left(amt), o1.rotate_left(amt)),
    }
}

#[inline(always)]
fn kb_op(op: Op, kz: &[u64; MAX_REG], ko: &[u64; MAX_REG],
         r1: usize, r2: usize, r3: usize) -> (u64, u64) {
    let z1 = kz[r1]; let o1 = ko[r1]; let z2 = kz[r2]; let o2 = ko[r2];
    if let Some(r) = kb_refine(op, kz, ko, r1, r2, r3) { return r; }
    match op {
        Op::And => (z1 | z2, o1 & o2),
        Op::Or => (z1 & z2, o1 | o2),
        Op::Xor => ((z1 & z2) | (o1 & o2), (z1 & o2) | (o1 & z2)),
        Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt => kb_icmp(),
        Op::Select => (z2 & kz[r3], o2 & ko[r3]),
        Op::Add | Op::Sub => {
            let unknown = !((z1 | o1) & (z2 | o2));
            if unknown == 0 {
                let p = if matches!(op, Op::Add) { o1.wrapping_add(o2) }
                        else { o1.wrapping_sub(o2) };
                (!p, p)
            } else {
                let p = unknown.trailing_zeros() as u32;
                let low = if p == 0 { 0 } else { (1u64 << p) - 1 };
                let s = if matches!(op, Op::Add) { (o1 & low).wrapping_add(o2 & low) }
                        else { (o1 & low).wrapping_sub(o2 & low) };
                let sl = s & low; ((!sl) & low, sl)
            }
        }
        Op::Mul => {
            if (z1 | o1) == u64::MAX && (z2 | o2) == u64::MAX {
                let p = o1.wrapping_mul(o2); (!p, p)
            } else {
                let t = (z1.trailing_ones() + z2.trailing_ones()).min(64);
                let low = if t >= 64 { u64::MAX } else { (1u64 << t) - 1 };
                (low, 0)
            }
        }
        _ => (0, 0),
    }
}

#[inline(always)] fn kb_conflict(z: u64, o: u64, tz: u64, to: u64) -> bool { (o & tz) | (z & to) != 0 }
#[inline(always)] fn is_bool_reg(kz: &[u64; MAX_REG], r: usize) -> bool { (kz[r] | 1) == u64::MAX }
#[inline(always)]
fn fully_known(kz: &[u64; MAX_REG], ko: &[u64; MAX_REG], r: usize) -> Option<u64> {
    if (kz[r] | ko[r]) == u64::MAX { Some(ko[r]) } else { None }
}

// Neutres/absorbants SONORES : le résultat est la valeur d'un registre existant.
// `and avec 1` n'est PAS neutre → non élagué (aucun faux négatif).
#[inline(always)]
fn redundant(op: Op, r1: usize, r2: usize, kz: &[u64; MAX_REG], ko: &[u64; MAX_REG],
             consts: &[u64], n_inputs: usize, cz: Option<usize>) -> bool {
    if op.is_shift() {
        if (consts[r2 - n_inputs] & 63) == 0 { return true; }
        return cz == Some(r1);
    }
    if matches!(op, Op::Select) { return fully_known(kz, ko, r1).is_some(); }
    let v2 = fully_known(kz, ko, r2);
    match op {
        Op::Add | Op::Sub | Op::Xor | Op::Or => if v2 == Some(0) { return true; },
        Op::Mul => if v2 == Some(1) || (v2 == Some(0) && cz.is_some()) { return true; },
        Op::And => if v2 == Some(u64::MAX) || (v2 == Some(0) && cz.is_some()) { return true; },
        _ => {}
    }
    if op.is_comm() {
        let v1 = fully_known(kz, ko, r1);
        match op {
            Op::Add | Op::Xor | Op::Or => if v1 == Some(0) { return true; },
            Op::Mul => if v1 == Some(1) || (v1 == Some(0) && cz.is_some()) { return true; },
            Op::And => if v1 == Some(u64::MAX) || (v1 == Some(0) && cz.is_some()) { return true; },
            _ => {}
        }
    }
    false
}

#[derive(Clone, Copy, Debug)]
struct Inst { op: Op, r1: usize, r2: usize, r3: usize }
#[inline(always)] fn inst_key(i: Inst) -> (u8, usize, usize, usize) { (i.op as u8, i.r1, i.r2, i.r3) }
#[inline(always)] fn reads(i: Inst, reg: usize) -> bool { i.r1 == reg || i.r2 == reg || i.r3 == reg }

struct FoundProgram { actual_cost: usize, instruction_count: usize, program: [Inst; MAX_DEPTH] }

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
fn cancels(prev: Inst, cur: Inst, prev_temp: usize, consts: &[u64], n_inputs: usize,
           cz: Option<usize>, ca: Option<usize>) -> bool {
    if cur.r1 != prev_temp { return false; }
    match (prev.op, cur.op) {
        (Op::Xor, Op::Xor) => {
            if cur.r2 == prev.r1 || cur.r2 == prev.r2 { return true; }
            if ca == Some(prev.r2) && ca == Some(cur.r2) { return true; }
        }
        (Op::And, Op::And) | (Op::Or, Op::Or) =>
            if cur.r2 == prev.r1 || cur.r2 == prev.r2 { return true; },
        (Op::Add, Op::Sub) => if cur.r2 == prev.r1 || cur.r2 == prev.r2 { return true; },
        (Op::Sub, Op::Add) => if cur.r2 == prev.r2 { return true; },
        (Op::Sub, Op::Sub) => if cz == Some(prev.r1) && cz == Some(cur.r1) { return true; },
        (Op::Shl, Op::Shl) | (Op::Lshr, Op::Lshr) => {
            let a1 = consts[prev.r2 - n_inputs] & 63;
            let a2 = consts[cur.r2 - n_inputs] & 63;
            if a1 + a2 < 64 { return true; }
        }
        _ => {}
    }
    false
}

#[derive(Clone, Copy)]
struct Cfg {
    n_base: usize, n_inputs: usize, demanded: u64, n_active: usize,
    tz: u64, to: u64, target_hash: u64,
    cz: Option<usize>, ca: Option<usize>,
    orbit: bool, use_seen: bool, lane_filter: bool,
}

// A2 : équivalence observationnelle EXACTE (comparaison pleine non masquée),
// bornée à EQUIV_CONFIRM_MAX confirmations (travail borné, aucun faux négatif).
#[inline(always)]
fn observably_duplicate(cur: usize, hk: u64, next: &Vec64,
                        regs: &[Vec64; MAX_REG], rh: &[u64; MAX_REG], n: usize) -> bool {
    let mut confirmed = 0usize;
    for r in 0..cur {
        if rh[r] == hk {
            if masked_eq(next, &regs[r], u64::MAX, n) { return true; }
            confirmed += 1;
            if confirmed >= EQUIV_CONFIRM_MAX { return false; }
        }
    }
    false
}

#[inline(always)]
fn lsb_mismatch16(values: &[u64; N_BASE_TESTS], target: &Vec64) -> bool {
    let mut diff = 0u64;
    for lane in 0..N_BASE_TESTS {
        diff |= (values[lane] ^ target.0[lane]) & 1;
    }
    diff != 0
}

// try_step : applique TOUTES les coupes, écrit regs/kz/ko/rh/prog, rend le hash.
#[inline(always)]
fn try_step(depth: usize, new_cost: usize, max_cost: usize, inst: Inst, cfg: &Cfg,
            regs: &mut [Vec64; MAX_REG], kz: &mut [u64; MAX_REG], ko: &mut [u64; MAX_REG],
            rh: &mut [u64; MAX_REG], prog: &mut [Inst; MAX_DEPTH], target: &Vec64,
            consts: &[u64], seen: &AtomicSeenTable, check_seen: bool) -> Option<u64> {
    let cur = cfg.n_base + depth;
    if cur >= MAX_REG || depth >= MAX_DEPTH { return None; }
    let op = inst.op;
    let (r1, r2, r3) = (inst.r1, inst.r2, inst.r3);
    if r1 >= cur || r2 >= cur || r3 >= cur { return None; }
    if matches!(op, Op::Select) { if !is_bool_reg(kz, r1) || r2 == r3 { return None; } }
    if op.is_icmp() && r1 == r2 { return None; }
    if !op.is_icmp() && !matches!(op, Op::Select)
        && r1 >= cfg.n_inputs && r1 < cfg.n_base
        && r2 >= cfg.n_inputs && r2 < cfg.n_base { return None; }
    if r1 == r2 && matches!(op, Op::Xor | Op::Sub | Op::And | Op::Or) { return None; }
    if op.is_shift() && !(cfg.n_inputs..cfg.n_base).contains(&r2) { return None; }

    // A6-i : orbite x↔y restreinte à {r1,r2}=={0,1}, chemin heuristique.
    if cfg.orbit && depth == 0 && cfg.n_inputs == 2 && !op.is_comm()
        && r1 != r2 && r1 < 2 && r2 < 2 && r1 > r2 { return None; }

    if redundant(op, r1, r2, kz, ko, consts, cfg.n_inputs, cfg.cz) { return None; }

    let (nz, no) = if op.is_shift() {
        kb_shift(op, kz[r1], ko[r1], (consts[r2 - cfg.n_inputs] & 63) as u32)
    } else { kb_op(op, kz, ko, r1, r2, r3) };
    if kb_conflict(nz, no, cfg.tz, cfg.to) { return None; }

    let last = new_cost == max_cost;
    if depth > 0 {
        let prev = prog[depth - 1];
        if last && !reads(inst, cur - 1) { return None; }
        if !reads(inst, cur - 1) && inst_key(prev) > inst_key(inst) { return None; }
        if cancels(prev, inst, cur - 1, consts, cfg.n_inputs, cfg.cz, cfg.ca) { return None; }
    }

    let a = &regs[r1]; let b = &regs[r2]; let c = &regs[r3];
    if cfg.lane_filter && last {
        let f16 = op.eval16(a, b, c);
        if (cfg.demanded & 1) != 0 && lsb_mismatch16(&f16, target) {
            return None;
        }
        // A6-ii : condition nécessaire EXACTE sur la lane 0 (tous opérateurs).
        let v0 = op.eval1(a.0[0], b.0[0], c.0[0]);
        if ((v0 ^ target.0[0]) & cfg.demanded) != 0 { return None; }
        // A4 : nibble bas sur la lane 1 (opérateurs causaux uniquement).
        if op.low_causal() && (cfg.demanded & 0xF) != 0 {
            let v1 = op.eval1(a.0[1], b.0[1], c.0[1]);
            if ((v1 ^ target.0[1]) & 0xF & cfg.demanded) != 0 { return None; }
        }
        if !masked_eq16(&f16, target, cfg.demanded) { return None; }
    }

    let next = if cfg.use_seen {
        match op.eval_checked(a, b, c, cfg.n_active, cfg.tz, cfg.to) {
            Some(v) => v, None => return None,
        }
    } else { op.eval(a, b, c, cfg.n_active) };

    let (h, hk) = if cfg.demanded == u64::MAX {
        let h = hash_vec(&next, u64::MAX, cfg.n_active);
        (h, h)
    } else {
        hash_vec_dual(&next, cfg.demanded, cfg.n_active)
    };
    if observably_duplicate(cur, hk, &next, regs, rh, cfg.n_active) { return None; }
    if check_seen && cfg.use_seen && seen.check_insert(h, new_cost) { return None; }

    regs[cur] = next; kz[cur] = nz; ko[cur] = no; rh[cur] = hk; prog[depth] = inst;
    Some(h)
}

#[inline(always)]
fn accepts(len: usize, h: u64, cfg: &Cfg, regs: &[Vec64; MAX_REG],
           kz: &[u64; MAX_REG], prog: &[Inst; MAX_DEPTH], target: &Vec64) -> bool {
    h == cfg.target_hash
        && masked_eq(&regs[cfg.n_base + len - 1], target, cfg.demanded, cfg.n_active)
        && (kz[cfg.n_base + len - 1] | cfg.demanded) == u64::MAX
        && no_dead_code(&prog[..len], cfg.n_base)
}

// ── P0 V19.1 : budget global réellement partagé ──
// Unité de budget : 1 tâche exécutée (worker) ou 1 nœud dfs. Le compteur est
// un AtomicU64 partagé par TOUS les workers et TOUTES les phases (niveaux,
// vagues CORE/FULL, fallback exact) : jamais de redémarrage avec un budget
// frais. La tablebase A1 (construction bornée par TB_MAX_ENTRIES, indépendante
// de l'espace de recherche) reste explicitement hors facturation — justifié :
// sa taille ne dépend ni du budget ni de la cible au-delà des registres de base.
struct GlobalBudget {
    limit: AtomicU64,
    consumed: AtomicU64,
}

impl GlobalBudget {
    fn new(limit: u64) -> Self {
        GlobalBudget { limit: AtomicU64::new(limit), consumed: AtomicU64::new(0) }
    }
    fn set_limit(&self, limit: u64) { self.limit.store(limit, Ordering::Relaxed); }
    fn try_consume(&self, n: u64) -> bool {
        let mut cur = self.consumed.load(Ordering::Relaxed);
        loop {
            let limit = self.limit.load(Ordering::Relaxed);
            if cur >= limit { return false; }
            let want = cur.saturating_add(n).min(limit);
            match self.consumed.compare_exchange_weak(
                cur, want, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return true,
                Err(c) => cur = c,
            }
        }
    }
    fn exhausted(&self) -> bool {
        self.consumed.load(Ordering::Relaxed) >= self.limit.load(Ordering::Relaxed)
    }
    fn consumed(&self) -> u64 { self.consumed.load(Ordering::Relaxed) }
}

fn dfs(depth: usize, cur_cost: usize, max_cost: usize, last_hash: u64, cfg: &Cfg,
       regs: &mut [Vec64; MAX_REG], kz: &mut [u64; MAX_REG], ko: &mut [u64; MAX_REG],
       rh: &mut [u64; MAX_REG], prog: &mut [Inst; MAX_DEPTH], target: &Vec64,
       consts: &[u64], seen: &AtomicSeenTable, budget: &GlobalBudget, ops: &[Op],
       stop: &AtomicBool)
       -> Option<(usize, usize)> {
    // 0.5.1 : un autre thread a trouvé → on déplie immédiatement. Sans ce
    // poll, le dfs d'UNE tâche peut dérouler tout le budget global restant
    // pendant que les autres threads attendent à la barrière (stall CI
    // mul:0,1 : 0,1 s × N puis >60 s / >12 min selon l'ordonnancement).
    if stop.load(Ordering::Relaxed) { return None; }
    if depth > 0 && accepts(depth, last_hash, cfg, regs, kz, prog, target) {
        return Some((cur_cost, depth));
    }
    if depth >= MAX_DEPTH || cur_cost >= max_cost { return None; }
    if !budget.try_consume(1) { return None; }
    let cur = cfg.n_base + depth;
    if cur >= MAX_REG { return None; }

    for &op in ops.iter() {
        let new_cost = cur_cost + op.cost();
        if new_cost > max_cost { continue; }
        let last = new_cost == max_cost;
        for r1 in 0..cur {
            if op.is_shift() {
                for r2 in cfg.n_inputs..cfg.n_base {
                    let inst = Inst { op, r1, r2, r3: 0 };
                    if let Some(h) = try_step(depth, new_cost, max_cost, inst, cfg,
                                              regs, kz, ko, rh, prog, target, consts, seen, true) {
                        if last {
                            if accepts(depth + 1, h, cfg, regs, kz, prog, target) {
                                return Some((new_cost, depth + 1));
                            }
                            continue;
                        }
                        if let Some(r) = dfs(depth + 1, new_cost, max_cost, h, cfg,
                                             regs, kz, ko, rh, prog, target, consts,
                                             seen, budget, ops, stop) { return Some(r); }
                    }
                }
                continue;
            }
            let r2_start = if op.is_comm() { r1 } else { 0 };
            for r2 in r2_start..cur {
                let r3_hi = if op.arity() == 3 { cur } else { 1 };
                for r3 in 0..r3_hi {
                    let inst = Inst { op, r1, r2, r3 };
                    if let Some(h) = try_step(depth, new_cost, max_cost, inst, cfg,
                                              regs, kz, ko, rh, prog, target, consts, seen, true) {
                        if last {
                            if accepts(depth + 1, h, cfg, regs, kz, prog, target) {
                                return Some((new_cost, depth + 1));
                            }
                            continue;
                        }
                        if let Some(r) = dfs(depth + 1, new_cost, max_cost, h, cfg,
                                             regs, kz, ko, rh, prog, target, consts,
                                             seen, budget, ops, stop) { return Some(r); }
                    }
                }
            }
        }
    }
    None
}

// ── A1 : Endgame tablebase (coûts 1-2 sur les registres de base) ──

struct TbEntry { cost: u8, len: u8, insts: [Inst; 2] }
struct Endgame { map: HashMap<u64, Vec<TbEntry>>, complete: bool, entries: usize }

fn build_endgame(cfg0: &Cfg, base_regs: &[Vec64; MAX_REG], base_kz: &[u64; MAX_REG],
                 base_ko: &[u64; MAX_REG], consts: &[u64], target: &Vec64) -> Endgame {
    let mut map: HashMap<u64, Vec<TbEntry>> = HashMap::new();
    let mut entries = 0usize;
    let mut complete = true;
    // lane_filter=false : la table indexe TOUTES les valeurs atteignables.
    let cfg = Cfg { lane_filter: false, use_seen: false, orbit: false, ..*cfg0 };
    let dummy = AtomicSeenTable::new(SEEN_BITS_MIN);
    let mut regs = *base_regs; let mut kz = *base_kz; let mut ko = *base_ko;
    let mut rh = [0u64; MAX_REG];
    for r in 0..cfg.n_base { rh[r] = hash_vec(&base_regs[r], u64::MAX, cfg.n_active); }
    let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
    let zero = Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 };

    'outer: for &op in ORDER_FULL.iter() {
        let c0 = op.cost();
        if c0 > 2 { continue; }
        for r1 in 0..cfg.n_base {
            let r2r: Vec<usize> = if op.is_shift() { (cfg.n_inputs..cfg.n_base).collect() }
                else if op.is_comm() { (r1..cfg.n_base).collect() }
                else { (0..cfg.n_base).collect() };
            for r2 in r2r {
                let r3_hi = if op.arity() == 3 { cfg.n_base } else { 1 };
                for r3 in 0..r3_hi {
                    let i0 = Inst { op, r1, r2, r3 };
                    if try_step(0, c0, 2, i0, &cfg, &mut regs, &mut kz, &mut ko,
                                &mut rh, &mut prog, target, consts, &dummy, true).is_none() { continue; }
                    let key0 = hash_vec16(&regs[cfg.n_base], cfg.demanded);
                    map.entry(key0).or_default().push(TbEntry { cost: c0 as u8, len: 1, insts: [i0, zero] });
                    entries += 1;
                    if entries >= TB_MAX_ENTRIES { complete = false; break 'outer; }
                    if c0 >= 2 { continue; }
                    let cur = cfg.n_base + 1;
                    for &op2 in ORDER_FULL.iter() {
                        if op2.cost() != 1 { continue; }
                        for s1 in 0..cur {
                            let r2s: Vec<usize> = if op2.is_shift() { (cfg.n_inputs..cfg.n_base).collect() }
                                else if op2.is_comm() { (s1..cur).collect() }
                                else { (0..cur).collect() };
                            for s2 in r2s {
                                let s3_hi = if op2.arity() == 3 { cur } else { 1 };
                                for s3 in 0..s3_hi {
                                    let i1 = Inst { op: op2, r1: s1, r2: s2, r3: s3 };
                                    if try_step(1, 2, 2, i1, &cfg, &mut regs, &mut kz, &mut ko,
                                                &mut rh, &mut prog, target, consts, &dummy, true).is_some() {
                                        let key1 = hash_vec16(&regs[cfg.n_base + 1], cfg.demanded);
                                        map.entry(key1).or_default().push(
                                            TbEntry { cost: 2, len: 2, insts: [i0, i1] });
                                        entries += 1;
                                        if entries >= TB_MAX_ENTRIES { complete = false; break 'outer; }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Endgame { map, complete, entries }
}

fn tb_eval(e: &TbEntry, cfg: &Cfg, base_regs: &[Vec64; MAX_REG],
           base_kz: &[u64; MAX_REG], base_ko: &[u64; MAX_REG], consts: &[u64]) -> (Vec64, u64) {
    let mut regs = *base_regs; let mut kz = *base_kz; let mut ko = *base_ko;
    for j in 0..e.len as usize {
        let inst = e.insts[j]; let op = inst.op;
        let (nz, no) = if op.is_shift() {
            kb_shift(op, kz[inst.r1], ko[inst.r1], (consts[inst.r2 - cfg.n_inputs] & 63) as u32)
        } else { kb_op(op, &kz, &ko, inst.r1, inst.r2, inst.r3) };
        let v = op.eval(&regs[inst.r1], &regs[inst.r2], &regs[inst.r3], cfg.n_active);
        regs[cfg.n_base + j] = v; kz[cfg.n_base + j] = nz; ko[cfg.n_base + j] = no;
    }
    let last = cfg.n_base + e.len as usize - 1;
    (regs[last], kz[last])
}

fn endgame_lookup(tb: &Endgame, m: usize, cfg: &Cfg, base_regs: &[Vec64; MAX_REG],
                  base_kz: &[u64; MAX_REG], base_ko: &[u64; MAX_REG],
                  consts: &[u64], target: &Vec64) -> Option<FoundProgram> {
    let bucket = tb.map.get(&hash_vec16(target, cfg.demanded))?;
    let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
    for e in bucket {
        if e.cost as usize > m { continue; }
        let (v, z) = tb_eval(e, cfg, base_regs, base_kz, base_ko, consts);
        if !masked_eq(&v, target, cfg.demanded, cfg.n_active) { continue; }
        if (z | cfg.demanded) != u64::MAX { continue; }
        for j in 0..e.len as usize { prog[j] = e.insts[j]; }
        if !no_dead_code(&prog[..e.len as usize], cfg.n_base) { continue; }
        return Some(FoundProgram { actual_cost: e.cost as usize,
                                   instruction_count: e.len as usize, program: prog });
    }
    None
}

// ── A5 : tâches granulaires (depth 0+1) ──

#[derive(Clone, Copy)]
struct Task { a: Inst, b: Inst, two: bool }

fn build_tasks1(m: usize, cfg: &Cfg, base_kz: &[u64; MAX_REG], ops: &[Op]) -> Vec<Inst> {
    let mut t = Vec::new();
    for &op in ops.iter() {
        if op.cost() > m { continue; }
        for r1 in 0..cfg.n_base {
            if matches!(op, Op::Select) && !is_bool_reg(base_kz, r1) { continue; }
            if op.is_shift() {
                for r2 in cfg.n_inputs..cfg.n_base { t.push(Inst { op, r1, r2, r3: 0 }); }
            } else if op.arity() == 3 {
                for r2 in 0..cfg.n_base {
                    for r3 in 0..cfg.n_base { if r2 != r3 { t.push(Inst { op, r1, r2, r3 }); } }
                }
            } else {
                let lo = if op.is_comm() { r1 } else { 0 };
                for r2 in lo..cfg.n_base { t.push(Inst { op, r1, r2, r3: 0 }); }
            }
        }
    }
    t
}

// 0.5.0 : émission d'un candidat trouvé APRÈS élagage DemandedBits —
// les instructions mortes (registre de sortie non demandé) sont retirées
// et les registres renumérotés ; le coût réel du programme compact est
// recalculé. Le candidat reste intégralement re-vérifié côté Python.
fn emit_found(tx: &mpsc::Sender<(usize, usize, [Inst; MAX_DEPTH])>,
              prog: &[Inst; MAX_DEPTH], len: usize, cost: usize,
              cfg: &Cfg, consts: &[u64]) {
    let (k, pruned) = db_prune(prog, len, cfg.n_base, cfg.n_inputs, consts);
    let c = if k == len { cost } else {
        let mut s = 0usize;
        for i in 0..k { s += pruned[i].op.cost(); }
        s
    };
    let _ = tx.send((c, k, pruned));
}

fn pairs_estimate(n1: usize, cfg: &Cfg, ops: &[Op]) -> usize {
    let regs = cfg.n_base + 1;
    n1.saturating_mul(ops.len().saturating_mul(regs.saturating_mul(regs)))
}

fn run_levels(max_cost: usize, cfg: &Cfg, base_regs: &[Vec64; MAX_REG],
              base_kz: &[u64; MAX_REG], base_ko: &[u64; MAX_REG], consts: &[u64],
              target: &Vec64, gb: &Arc<GlobalBudget>, threads: Option<usize>, ops: &[Op],
              tb: Option<&Endgame>, granular: bool, seen_bits: usize)
              -> (Option<FoundProgram>, bool, usize) {
    // Garde protocole : un budget global déjà épuisé (ou nul) interdit FOUND.
    if gb.exhausted() { return (None, true, 1); }
    let mut task_depth = 1usize;
    // A1 : niveaux 1-2 en O(1) (chemin heuristique uniquement).
    // Garde protocole : un budget de nœuds nul ou épuisé ne doit JAMAIS
    // produire de FOUND (l'endgame ne consomme pas de nœuds, il est donc
    // interdit ici) — contrat V17 : node_budget == 0 → BUDGET_EXHAUSTED.
    if let Some(t) = tb {
        if cfg.use_seen && !gb.exhausted() {
            for m in 1..=max_cost.min(2) {
                if let Some(fp) = endgame_lookup(t, m, cfg, base_regs, base_kz, base_ko, consts, target) {
                    return (Some(fp), false, 0);
                }
            }
            if t.complete && max_cost <= 2 { return (None, false, 0); }
        }
    }
    let start_m = if tb.map(|t| t.complete).unwrap_or(false) && cfg.use_seen { 3 } else { 1 };
    if start_m > max_cost { return (None, false, 0); }

    let mut batches: Vec<Vec<Task>> = Vec::new();
    for m in start_m..=max_cost {
        let t1 = build_tasks1(m, cfg, base_kz, ops);
        let use_pairs = granular && m >= 3 && pairs_estimate(t1.len(), cfg, ops) <= PAIRS_CAP;
        if use_pairs {
            let mut v = Vec::with_capacity(t1.len().saturating_mul(8));
            let regs2 = cfg.n_base + 1;
            for &a in t1.iter() {
                for &op in ops.iter() {
                    if op.cost() > m { continue; }
                    for r1 in 0..regs2 {
                        if op.is_shift() {
                            for r2 in cfg.n_inputs..cfg.n_base {
                                v.push(Task { a, b: Inst { op, r1, r2, r3: 0 }, two: true });
                            }
                        } else if op.arity() == 3 {
                            for r2 in 0..regs2 {
                                for r3 in 0..regs2 {
                                    if r2 != r3 { v.push(Task { a, b: Inst { op, r1, r2, r3 }, two: true }); }
                                }
                            }
                        } else {
                            let lo = if op.is_comm() { r1 } else { 0 };
                            for r2 in lo..regs2 {
                                v.push(Task { a, b: Inst { op, r1, r2, r3: 0 }, two: true });
                            }
                        }
                    }
                }
            }
            if !v.is_empty() { task_depth = 2; }
            // Les programmes à UNE instruction de coût m ne peuvent pas être
            // découverts par une paire (coût(b) ≥ 1) : sans ce filet, le chemin
            // granulaire rate tout programme singleton de coût m (ex. mul:0,1
            // à coût 5, protocole V17). On ajoute les singletons concernés.
            // 0.5.1 : en TÊTE de batch — un singleton est un test O(1) sans
            // dfs ; placés après les paires, une tâche paire au dfs gourmand
            // pouvait épuiser le budget global AVANT que le compteur n'atteigne
            // les singletons (stall non déterministe constaté en CI sur
            // mul:0,1 coût 5 : 0,1 s × N puis >60 s — ordonnancement des
            // threads). En tête, le gagnant singleton est testé avant tout
            // dfs de paire : trouvé → found=true → tous les dfs s'arrêtent.
            let mut singles = Vec::new();
            for &a in t1.iter() {
                if a.op.cost() == m {
                    singles.push(Task { a, b: Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }, two: false });
                }
            }
            if !singles.is_empty() { singles.extend(v); v = singles; }
            batches.push(v);
        } else {
            batches.push(t1.iter().map(|&a| Task {
                a, b: Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }, two: false }).collect());
        }
    }
    if batches.iter().all(|b| b.is_empty()) { return (None, false, task_depth); }

    let avail = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let n_threads = match threads { Some(t) => t.max(1).min(avail), None => avail };
    let n_levels = batches.len();
    let batches = Arc::new(batches);
    let counters: Arc<Vec<AtomicUsize>> =
        Arc::new((0..n_levels).map(|_| AtomicUsize::new(0)).collect());
    let found = Arc::new(AtomicBool::new(false));
    let budget_hit = Arc::new(AtomicBool::new(false));
    let barrier = Arc::new(Barrier::new(n_threads));
    let seen = Arc::new(AtomicSeenTable::new(seen_bits));
    if cfg.use_seen {
        for r in 0..cfg.n_base {
            seen.check_insert(hash_vec(&base_regs[r], cfg.demanded, cfg.n_active), 0);
        }
    }
    let (tx, rx) = mpsc::channel();
    let ops_arc = Arc::new(ops.to_vec());

    // 0.5.0 — std::thread::scope (100 % std, zéro crate) : les branches
    // initiales du DAG sont réparties par compteur atomique sur n_threads
    // cœurs (resolve_resource_plan().threads côté pipeline / --threads).
    // Déterminisme : TOUS les candidats trouvés sont collectés, le minimum
    // canonique (coût, nb d'instructions, programme) est retenu — le
    // résultat ne dépend plus de l'ordre d'arrivée des threads.
    // CEGIS : les contre-exemples injectés en tête de run (--cex) font
    // partie de base_regs, copiée dans TOUS les threads — propagation
    // garantie à toute la flotte.
    let mut result = None;
    thread::scope(|s| {
        let mut handles = Vec::new();
        for _ in 0..n_threads {
            let batches = Arc::clone(&batches); let counters = Arc::clone(&counters);
            let found = Arc::clone(&found); let budget_hit = Arc::clone(&budget_hit);
            let barrier = Arc::clone(&barrier); let seen = Arc::clone(&seen);
            let ops_v = Arc::clone(&ops_arc); let tx = tx.clone();
            let gb = Arc::clone(gb);
            let base = *base_regs; let bkz = *base_kz; let bko = *base_ko;
            let target = *target; let cfg = *cfg; let consts: Vec<u64> = consts.to_vec();
            handles.push(s.spawn(move || {
            let mut regs = base; let mut kz = bkz; let mut ko = bko;
            let mut rh = [0u64; MAX_REG];
            for r in 0..cfg.n_base { rh[r] = hash_vec(&base[r], u64::MAX, cfg.n_active); }
            let mut prog = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
            for (li, m) in (start_m..=max_cost).enumerate() {
                let tasks = &batches[li]; let counter = &counters[li];
                if !found.load(Ordering::Relaxed) {
                    loop {
                        if found.load(Ordering::Relaxed) { break; }
                        if gb.exhausted() { budget_hit.store(true, Ordering::Relaxed); break; }
                        let i = counter.fetch_add(1, Ordering::Relaxed);
                        if i >= tasks.len() { break; }
                        let task = tasks[i];
                        let ca = task.a.op.cost();
                        if ca > m { continue; }
                        // P0 : chaque tâche exécutée est facturée (1 unité).
                        if !gb.try_consume(1) {
                            budget_hit.store(true, Ordering::Relaxed); break;
                        }
                        let h0 = match try_step(0, ca, m, task.a, &cfg, &mut regs, &mut kz,
                                                &mut ko, &mut rh, &mut prog, &target,
                                                &consts, &seen, !task.two) {
                            Some(h) => h, None => continue,
                        };
                        if !task.two {
                            if ca == m {
                                if accepts(1, h0, &cfg, &regs, &kz, &prog, &target) {
                                    found.store(true, Ordering::Relaxed);
                                    emit_found(&tx, &prog, 1, ca, &cfg, &consts);
                                    break;
                                }
                                continue;
                            }
                            if let Some((c, l)) = dfs(1, ca, m, h0, &cfg, &mut regs, &mut kz,
                                                      &mut ko, &mut rh, &mut prog, &target,
                                                      &consts, &seen, &gb, &ops_v, &found) {
                                found.store(true, Ordering::Relaxed);
                                emit_found(&tx, &prog, l, c, &cfg, &consts);
                                break;
                            }
                            continue;
                        }
                        // A5 : deuxième instruction pré-générée (depth 1).
                        let cab = ca + task.b.op.cost();
                        if cab > m { continue; }
                        let h1 = match try_step(1, cab, m, task.b, &cfg, &mut regs, &mut kz,
                                                &mut ko, &mut rh, &mut prog, &target,
                                                &consts, &seen, true) {
                            Some(h) => h, None => continue,
                        };
                        if cab == m {
                            if accepts(2, h1, &cfg, &regs, &kz, &prog, &target) {
                                found.store(true, Ordering::Relaxed);
                                emit_found(&tx, &prog, 2, cab, &cfg, &consts);
                                break;
                            }
                            continue;
                        }
                        if let Some((c, l)) = dfs(2, cab, m, h1, &cfg, &mut regs, &mut kz,
                                                  &mut ko, &mut rh, &mut prog, &target,
                                                  &consts, &seen, &gb, &ops_v, &found) {
                            found.store(true, Ordering::Relaxed);
                            emit_found(&tx, &prog, l, c, &cfg, &consts);
                            break;
                        }
                    }
                }
                barrier.wait();
                // 0.5.1 — PAS de `break` sur found ici : le thread qui trouve
                // pendant la phase de tâches du niveau li+1 attend à la
                // barrière de CE niveau, alors que les autres — réveillés par
                // la barrière du niveau li — verraient found=true et sortiraient
                // de la boucle : barrière en quantité insuffisante → deadlock
                // (stall CI mul:0,1, ~1 run/10 en multi-thread). La garde
                // `if !found.load()` en tête de niveau saute déjà le travail :
                // tous les threads traversent TOUTES les barrières, en
                // lockstep, et la boucle se termine naturellement.
            }
        }));
        }
        drop(tx);
        for h in handles { let _ = h.join(); }
        // Réception DÉTERMINISTE (0.5.0) : ≤ n_threads candidats, tri
        // canonique (coût, nb d'instructions, programme) — le champion
        // émis ne dépend pas de l'ordonnanceur.
        let mut cands: Vec<(usize, usize, [Inst; MAX_DEPTH])> = Vec::new();
        while let Ok(item) = rx.try_recv() { cands.push(item); }
        if !cands.is_empty() {
            cands.sort_by(|p, q| {
                p.0.cmp(&q.0).then(p.1.cmp(&q.1)).then_with(|| {
                    for i in 0..p.1 {
                        let a = &p.2[i]; let b = &q.2[i];
                        let ka = (a.op as u8, a.r1, a.r2, a.r3);
                        let kb = (b.op as u8, b.r1, b.r2, b.r3);
                        if ka != kb { return ka.cmp(&kb); }
                    }
                    std::cmp::Ordering::Equal
                })
            });
            let (c, l, prog) = cands.remove(0);
            result = Some(FoundProgram { actual_cost: c, instruction_count: l, program: prog });
        }
    });
    (result, budget_hit.load(Ordering::Relaxed) || gb.exhausted(), task_depth)
}

fn eval_spec(prog: &[Inst], consts: &[u64], n_inputs: usize,
             tests: &[(u64, u64)], n: usize) -> Vec64 {
    let mut regs: Vec<Vec64> = Vec::with_capacity(n_inputs + consts.len() + prog.len());
    let mut rx = Vec64::zero(); let mut ry = Vec64::zero();
    for t in 0..n {
        let (x, y) = if t < tests.len() { tests[t] } else { (0, 0) };
        rx.0[t] = x; ry.0[t] = y;
    }
    regs.push(rx); if n_inputs == 2 { regs.push(ry); }
    for c in consts { let mut v = Vec64::zero(); for i in 0..n { v.0[i] = *c; } regs.push(v); }
    for inst in prog {
        let v = inst.op.eval(&regs[inst.r1], &regs[inst.r2], &regs[inst.r3], n);
        regs.push(v);
    }
    regs[regs.len() - 1]
}

fn spec_known_bits(prog: &[Inst], consts: &[u64], n_inputs: usize) -> (u64, u64) {
    let n_base = n_inputs + consts.len();
    let mut kz = [0u64; MAX_REG]; let mut ko = [0u64; MAX_REG];
    for (k, &c) in consts.iter().enumerate() {
        let (z, o) = kb_const(c); kz[n_inputs + k] = z; ko[n_inputs + k] = o;
    }
    for (idx, inst) in prog.iter().enumerate() {
        let out = n_base + idx; if out >= MAX_REG { break; }
        let (z, o) = if inst.op.is_shift() {
            kb_shift(inst.op, kz[inst.r1], ko[inst.r1], (consts[inst.r2 - n_inputs] & 63) as u32)
        } else { kb_op(inst.op, &kz, &ko, inst.r1, inst.r2, inst.r3) };
        kz[out] = z; ko[out] = o;
    }
    let last = n_base + prog.len() - 1; (kz[last], ko[last])
}

fn parse_u64(s: &str) -> u64 {
    let s = s.trim();
    if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(h, 16).unwrap_or(0)
    } else { s.parse::<u64>().unwrap_or(0) }
}


// ── V21.1 chantier 1 : BFS const-mul natif (portage de _shortest_chain) ──
// Ce mode ne produit JAMAIS d'IR : il émet une chaîne d'étapes indexées par
// VALEUR de coefficient ; le replay Python (const_mul.py) est l'unique
// constructeur du programme, puis les oracles re-vérifient (fail-closed).
// Ordre d'exploration IDENTIQUE au BFS Python (chaînes identiques à budget égal).

#[derive(Clone, Copy)]
struct CmStep { kind: u8, vi: u64, vj: u64, a: u32 } // 0=add, 1=sub, 2=shl

struct CmNode { parent: usize, step: CmStep, state: Vec<u64>, key: Vec<u64> }

fn cm_rebuild(nodes: &[CmNode], last_parent: usize, final_step: CmStep) -> Vec<CmStep> {
    let mut steps = vec![final_step];
    let mut cur = last_parent;
    while nodes[cur].parent != usize::MAX {
        steps.push(nodes[cur].step);
        cur = nodes[cur].parent;
    }
    steps.reverse();
    steps
}

// Retourne false UNIQUEMENT si le budget de nœuds est dépassé (abort global,
// comme le `return None` Python). Les doublons et clés déjà vus sont gratuits.
fn cm_push(v: u64, nid: usize, step: CmStep,
           best: &mut HashMap<Vec<u64>, usize>,
           nodes: &mut Vec<CmNode>, nxt: &mut Vec<usize>,
           consumed: &mut u64, node_budget: u64) -> bool {
    let (mut key, mut state) = {
        let node = &nodes[nid];
        if node.key.binary_search(&v).is_ok() { return true; }
        (node.key.clone(), node.state.clone())
    };
    let pos = key.binary_search(&v).unwrap_err();
    key.insert(pos, v);
    if best.contains_key(&key) { return true; }
    *consumed += 1;
    if *consumed > node_budget { return false; }
    state.push(v);
    let id = nodes.len();
    best.insert(key.clone(), id);
    nodes.push(CmNode { parent: nid, step, state, key });
    nxt.push(id);
    true
}

fn cm_chain(target: u64, width: u32, max_ops: usize, node_budget: u64)
    -> (Option<Vec<CmStep>>, u64, &'static str)
{
    let m: u64 = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
    let target = target & m;
    if target == 0 || target == 1 { return (None, 0, "NO_CHAIN"); }
    let start = vec![1u64 & m];
    let mut best: HashMap<Vec<u64>, usize> = HashMap::new();
    best.insert(start.clone(), 0);
    let mut nodes: Vec<CmNode> = vec![CmNode {
        parent: usize::MAX,
        step: CmStep { kind: 0, vi: 0, vj: 0, a: 0 },
        state: start.clone(),
        key: start.clone(),
    }];
    let mut frontier: Vec<usize> = vec![0];
    let mut consumed: u64 = 0;
    let shifts: Vec<u32> = (1..width).collect();
    for _depth in 1..=max_ops {
        let mut nxt: Vec<usize> = Vec::new();
        for fi in 0..frontier.len() {
            let nid = frontier[fi];
            let state = nodes[nid].state.clone();
            let n = state.len();
            for i in 0..n {
                let vi = state[i];
                for j in 0..n {
                    if i != j {
                        let vj = state[j];
                        let v = vi.wrapping_sub(vj) & m;
                        let step = CmStep { kind: 1, vi, vj, a: 0 };
                        if v == target {
                            return (Some(cm_rebuild(&nodes, nid, step)), consumed, "FOUND");
                        }
                        if !cm_push(v, nid, step, &mut best, &mut nodes,
                                    &mut nxt, &mut consumed, node_budget) {
                            return (None, consumed, "BUDGET_EXHAUSTED");
                        }
                    }
                    if i < j {
                        let vj = state[j];
                        let v = vi.wrapping_add(vj) & m;
                        let step = CmStep { kind: 0, vi, vj, a: 0 };
                        if v == target {
                            return (Some(cm_rebuild(&nodes, nid, step)), consumed, "FOUND");
                        }
                        if !cm_push(v, nid, step, &mut best, &mut nodes,
                                    &mut nxt, &mut consumed, node_budget) {
                            return (None, consumed, "BUDGET_EXHAUSTED");
                        }
                    }
                }
            }
            for i in 0..n {
                let vi = state[i];
                for &a in shifts.iter() {
                    let v = (vi << a) & m;
                    let step = CmStep { kind: 2, vi, vj: 0, a };
                    if v == target {
                        return (Some(cm_rebuild(&nodes, nid, step)), consumed, "FOUND");
                    }
                    if !cm_push(v, nid, step, &mut best, &mut nodes,
                                &mut nxt, &mut consumed, node_budget) {
                        return (None, consumed, "BUDGET_EXHAUSTED");
                    }
                }
            }
        }
        frontier = nxt;
        if frontier.is_empty() { break; }
    }
    (None, consumed, "NO_CHAIN")
}

fn cm_main(args: &[String]) {
    let mut target = 0u64;
    let mut width = 64u32;
    let mut max_ops = 4usize;
    let mut node_budget = 2_000_000u64;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => { target = args.get(i + 1).map(|s| parse_u64(s)).unwrap_or(0); i += 2; }
            "--width" => { width = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(64); i += 2; }
            "--max-ops" => { max_ops = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(4); i += 2; }
            "--node-budget" => { node_budget = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(2_000_000); i += 2; }
            _ => { i += 1; }
        }
    }
    if !matches!(width, 8 | 16 | 32 | 64) || max_ops == 0 || max_ops > 8 {
        println!("STATUS INVALID_SPEC");
        std::process::exit(1);
    }
    let (chain, consumed, status) = cm_chain(target, width, max_ops, node_budget);
    println!("CM_NODES {}", consumed);
    match chain {
        Some(steps) => {
            for s in steps.iter() {
                let kind = match s.kind { 0 => "add", 1 => "sub", _ => "shl" };
                println!("CM_STEP {} {} {} {}", kind, s.vi, s.vj, s.a);
            }
            println!("CM_LEN {}", steps.len());
            println!("STATUS FOUND");
        }
        None => { println!("STATUS {}", status); }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    // V21.1 : mode const-mul natif — dispatch avant le protocole moteur.
    if args.iter().any(|a| a == "--const-mul") {
        cm_main(&args);
        return;
    }
    // V21.2b : chemin multi-largeur monomorphisé (64 bits reste sur V20).
    if let Some(p) = args.iter().position(|a| a == "--width") {
        let w = args.get(p + 1).and_then(|s| s.parse::<u32>().ok()).unwrap_or(64);
        if w != 64 { word_main(&args); return; }
    }

    let mut spec_text = String::new();
    let mut n_inputs = 1usize; let mut consts: Vec<u64> = Vec::new();
    let mut max_cost = 4usize; let mut node_budget = 120_000_000u64;
    let mut retry_noseen = false; let mut dedup_prove = false; let mut threads = None;
    let mut cexs: Vec<(u64, u64)> = Vec::new();
    let mut demanded = u64::MAX; let mut seen_ov = 0usize;
    let mut want_tb = true; let mut want_waves = true; let mut want_pairs = true;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" => { spec_text = args.get(i + 1).cloned().unwrap_or_default(); i += 2; }
            "--n-inputs" => { n_inputs = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(1); i += 2; }
            "--consts" => {
                for c in args.get(i + 1).map(|s| s.split(',')).into_iter().flatten() {
                    let c = c.trim(); if !c.is_empty() { consts.push(parse_u64(c)); }
                }
                i += 2;
            }
            "--max-cost" => { max_cost = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(4); i += 2; }
            "--node-budget" => { node_budget = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(120_000_000); i += 2; }
            "--retry-noseen" => { retry_noseen = true; i += 1; }
            "--dedup" => { dedup_prove = matches!(args.get(i + 1).map(|s| s.as_str()), Some("prove_minimality")); i += 2; }
            "--threads" => { threads = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()); i += 2; }
            "--demanded" => { demanded = args.get(i + 1).map(|s| parse_u64(s)).unwrap_or(u64::MAX); i += 2; }
            "--seen-bits" => { seen_ov = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(0); i += 2; }
            "--tablebase" => { want_tb = args.get(i + 1).map(|s| s != "0").unwrap_or(true); i += 2; }
            "--waves" => { want_waves = args.get(i + 1).map(|s| s != "0").unwrap_or(true); i += 2; }
            "--pairs" => { want_pairs = args.get(i + 1).map(|s| s != "0").unwrap_or(true); i += 2; }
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
    // 0.6.2 — FIXME : le moteur suppose n_inputs ≤ 2 partout (tests en
    // paires (x,y), registres rx/ry uniquement, eval_spec/base_regs/
    // CEX/symétrie). Accepter n_inputs > 2 sans refactor complet de ces
    // chemins provoque des panics « index out of bounds » (constaté en CI
    // sur fnv1a_2, 3 entrées). On refuse donc PROPREMENT n_inputs > 2
    // (INVALID_SPEC → étage Rust ignoré en fail-soft, repli sur les
    // étages Python/SMT/Lean) jusqu'au refactor des tests en tuples
    // dynamiques. Ne pas relever cette borne sans ce refactor.
    if !(1..=2).contains(&n_inputs) {
        eprintln!("invalid --n-inputs (1 ou 2 attendus par le moteur Rust)");
        println!("STATUS {}", SearchStatus::InvalidSpec.name());
        std::process::exit(1);
    }

    let mut spec: Vec<Inst> = Vec::new();
    for part in spec_text.split(';') {
        let part = part.trim(); if part.is_empty() { continue; }
        let (opname, rest) = part.split_once(':').unwrap_or((part, ""));
        let op = match Op::from_name(opname.trim()) {
            Some(o) => o,
            None => { eprintln!("Unknown op in spec: {opname}");
                      println!("STATUS {}", SearchStatus::InvalidSpec.name());
                      std::process::exit(1); }
        };
        let mut f = [0usize; 3];
        for (k, fld) in rest.split(',').enumerate().take(3) {
            let t = fld.trim(); if t.is_empty() { continue; }
            match t.parse::<usize>() {
                Ok(v) => f[k] = v,
                Err(_) => { eprintln!("invalid register index in spec: {fld:?}");
                            println!("STATUS {}", SearchStatus::InvalidSpec.name());
                            std::process::exit(1); }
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
        eprintln!("resource limit: {} + {} > MAX_REG {}", n_base, MAX_DEPTH, MAX_REG);
        println!("STATUS {}", SearchStatus::ResourceLimit.name());
        std::process::exit(1);
    }
    for inst in &spec {
        for r in [inst.r1, inst.r2, inst.r3] {
            if r >= n_base + spec.len() {
                eprintln!("register out of range in spec: {r}");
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

    let base1: [u64; N_BASE_TESTS] = [0, 1, 2, 3, 7, 15, 31, 63,
        0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0x7FFFFFFFFFFFFFFF,
        0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0x123456789ABCDEF0,
        0xFEDCBA9876543210, 0x00000000FFFFFFFF];
    let base2: [(u64, u64); N_BASE_TESTS] = [(0, 0), (0, 1), (1, 0), (1, 1),
        (0, u64::MAX), (u64::MAX, 0), (u64::MAX, u64::MAX), (3, 7), (7, 3),
        (0x7FFFFFFFFFFFFFFF, 0x8000000000000000), (0x8000000000000000, 0x7FFFFFFFFFFFFFFF),
        (0x123456789ABCDEF0, 0xFEDCBA9876543210), (0xFEDCBA9876543210, 0x123456789ABCDEF0),
        (63, 1), (1, 63), (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)];
    let mut tests: Vec<(u64, u64)> = Vec::with_capacity(N_TESTS);
    // V21.1 chantier 3 : CEX EN TÊTE — les 16 lanes L1 filtrent d'abord
    // les faux positifs déjà connus (lane 0 = CEX, condition nécessaire).
    for &(cx, cy) in cexs.iter().take(MAX_CEX) {
        tests.push((cx, if n_inputs == 2 { cy } else { 0 }));
    }
    for t in 0..N_BASE_TESTS {
        tests.push(if n_inputs == 1 { (base1[t], 0) } else { base2[t] });
    }
    // Lanes actives : le padding (0,0) est redondant avec la lane 0.
    let n_active = tests.len();

    let target = eval_spec(&spec, &consts, n_inputs, &tests, n_active);
    let (tz_full, to_full) = spec_known_bits(&spec, &consts, n_inputs);
    let demanded = demanded | !tz_full;
    let tz = tz_full & demanded; let to = to_full & demanded;
    let target_hash = hash_vec(&target, demanded, n_active);

    let mut base_regs: [Vec64; MAX_REG] = std::array::from_fn(|_| Vec64::zero());
    let mut base_kz = [0u64; MAX_REG]; let mut base_ko = [0u64; MAX_REG];
    for t in 0..n_active {
        let (x, y) = if t < tests.len() { tests[t] } else { (0, 0) };
        base_regs[0].0[t] = x; if n_inputs == 2 { base_regs[1].0[t] = y; }
    }
    let mut cz = None; let mut ca = None;
    for (k, &c) in consts.iter().enumerate() {
        for t in 0..n_active { base_regs[n_inputs + k].0[t] = c; }
        let (z, o) = kb_const(c);
        base_kz[n_inputs + k] = z; base_ko[n_inputs + k] = o;
        if c == 0 { cz = Some(n_inputs + k); }
        if c == u64::MAX { ca = Some(n_inputs + k); }
    }

    // A6-i : symétrie x/y détectée sur les lanes actives (heuristique).
    let mut symmetric = false;
    if n_inputs == 2 {
        let swapped: Vec<(u64, u64)> = tests.iter().map(|&(x, y)| (y, x)).collect();
        let ts = eval_spec(&spec, &consts, n_inputs, &swapped, n_active);
        symmetric = masked_eq(&target, &ts, demanded, n_active);
    }

    let seen_bits = seen_bits_for(node_budget, seen_ov);
    let heuristic = !dedup_prove;
    let cfg = Cfg { n_base, n_inputs, demanded, n_active, tz, to, target_hash,
                    cz, ca, orbit: heuristic && symmetric,
                    use_seen: heuristic, lane_filter: true };

    let tb = if want_tb && heuristic && n_base <= TB_MAX_BASE {
        Some(build_endgame(&cfg, &base_regs, &base_kz, &base_ko, &consts, &target))
    } else { None };
    let tb_entries = tb.as_ref().map(|t| t.entries).unwrap_or(0);
    let granular = want_pairs && heuristic;

    // P0 V19.1 : budget global unique, partagé entre niveaux, vagues et fallback.
    // Quota déterministe pour la vague noyau (moitié du budget, arrondie vers
    // le haut à 1) : elle ne peut pas affamer la vague complète, qui consomme
    // le reliquat. Le compteur n'est jamais remis à zéro.
    let gb = Arc::new(GlobalBudget::new(node_budget));
    // Quota CORE : moitié du budget (min 1) — mais JAMAIS un budget artificiel
    // quand node_budget == 0 (contrat V17 : budget nul ⇒ BUDGET_EXHAUSTED).
    let quota_core = if node_budget == 0 { 0 } else { (node_budget / 2).max(1) };

    let mut found: Option<FoundProgram>;
    let mut any_budget_hit;
    let mut task_depth = 1usize;

    // A3 : vague 1 (noyau) puis vague 2 (15 op, cap = coût trouvé - 1).
    if heuristic && want_waves {
        gb.set_limit(quota_core);
        let (f1, _hit1, d1) = run_levels(max_cost, &cfg, &base_regs, &base_kz, &base_ko,
                                       &consts, &target, &gb, threads,
                                       &ORDER_CORE, tb.as_ref(), granular, seen_bits);
        task_depth = task_depth.max(d1);
        let cap2 = match &f1 { Some(fp) => fp.actual_cost.saturating_sub(1), None => max_cost };
        found = f1;
        if cap2 >= 1 {
            gb.set_limit(node_budget);
            let (f2, _hit2, d2) = run_levels(cap2, &cfg, &base_regs, &base_kz, &base_ko,
                                           &consts, &target, &gb, threads,
                                           &ORDER_FULL, tb.as_ref(), granular, seen_bits);
            task_depth = task_depth.max(d2);
            if let Some(fp2) = f2 {
                if found.as_ref().map(|f| fp2.actual_cost < f.actual_cost).unwrap_or(true) {
                    found = Some(fp2);
                }
            }
        }
    } else {
        gb.set_limit(node_budget);
        let (f, _hit, d) = run_levels(max_cost, &cfg, &base_regs, &base_kz, &base_ko,
                                     &consts, &target, &gb, threads,
                                     &ORDER_FULL, tb.as_ref(), granular, seen_bits);
        found = f; task_depth = d;
    }
    gb.set_limit(node_budget);
    // Statut global : BUDGET_EXHAUSTED dès que le budget partagé est épuisé,
    // quelle que soit la phase où il l'a été (jamais EXHAUSTED_NO_CANDIDATE).
    any_budget_hit = gb.exhausted();

    // Repli sans dédup : chemin exact, 15 opérateurs, sans tablebase ni orbites.
    // Ne consomme que le reliquat du budget global (jamais de budget frais).
    // V24.1 : autorisé aussi à max_cost 5-6 quand le budget est élevé
    // (>= 200M nœuds) — le plafond de coût seul ne protège plus rien face à
    // un budget gigantesque, et le passage exact reste borné par gb.
    let mut exhaustive_pass_done = false;
    if found.is_none() && (retry_noseen || dedup_prove)
        && (max_cost <= 4
            || (max_cost <= 6 && node_budget >= 200_000_000))
        && !any_budget_hit {
        exhaustive_pass_done = true;
        let cfg_exact = Cfg { orbit: false, use_seen: false, ..cfg };
        let (f2, _hit2, d2) = run_levels(max_cost, &cfg_exact, &base_regs, &base_kz, &base_ko,
                                       &consts, &target, &gb, threads,
                                       &ORDER_FULL, None, false, seen_bits);
        task_depth = task_depth.max(d2);
        found = f2;
        if gb.exhausted() { any_budget_hit = true; exhaustive_pass_done = false; }
    }

    println!("NODES_BUDGET_GLOBAL {}", node_budget);
    println!("NODES_CONSUMED {}", gb.consumed());
    println!("SEEN_BITS {}", seen_bits);
    println!("TABLEBASE {}", tb_entries);
    println!("TASK_DEPTH {}", task_depth);
    match found {
        None => {
            let status = if any_budget_hit { SearchStatus::BudgetExhausted }
                else if exhaustive_pass_done || dedup_prove { SearchStatus::ExhaustedNoCandidate }
                else { SearchStatus::ExhaustedWithHeuristicDedup };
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
