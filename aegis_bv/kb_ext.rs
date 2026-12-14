// ── V21.2b chantier 5 : raffinements SONORES de known-bits ──
// Contrat : kb_refine ne rend Some(...) QUE si le résultat est au moins
// aussi fort que le kb V20 (sinon None → chemin V20 inchangé). Une coupe
// tz/popcount générale sur registre intermédiaire est NON SONORE et n'est
// donc PAS implémentée (lshr/add réintroduisent les bits bas).

#[inline(always)]
fn kb_min_max(z: u64, o: u64) -> (u64, u64) {
    // min = bits connus à 1 ; max = connus à 1 | inconnus à 1. Sound.
    (o, o | !(z | o))
}

#[inline(always)]
fn kb_refine(op: Op, kz: &[u64; MAX_REG], ko: &[u64; MAX_REG],
             r1: usize, r2: usize, r3: usize) -> Option<(u64, u64)> {
    let (z1, o1) = (kz[r1], ko[r1]);
    let (z2, o2) = (kz[r2], ko[r2]);
    let k1 = (z1 | o1) == u64::MAX;
    let k2 = (z2 | o2) == u64::MAX;
    match op {
        // icmp eq : si un bit est connu à 1 d'un côté et à 0 de l'autre,
        // les valeurs diffèrent PARTOUT → constante 0 (V20 ne donnait que !1).
        Op::IcmpEq => {
            if k1 && k2 {
                let v = if o1 == o2 { 1u64 } else { 0u64 };
                Some((!v, v))
            } else if ((o1 & z2) | (z1 & o2)) != 0 {
                Some((u64::MAX, 0))
            } else { None }
        }
        // icmp ult / slt : bornes sonores issues des known-bits.
        Op::IcmpUlt => {
            if k1 && k2 {
                let v = if o1 < o2 { 1u64 } else { 0u64 };
                return Some((!v, v));
            }
            let (_, mx1) = kb_min_max(z1, o1);
            let (mn2, _) = kb_min_max(z2, o2);
            if mx1 < mn2 { return Some((u64::MAX, 1)); }
            let (mn1, _) = kb_min_max(z1, o1);
            let (_, mx2) = kb_min_max(z2, o2);
            if mn1 >= mx2 { return Some((u64::MAX, 0)); }
            None
        }
        Op::IcmpSlt => {
            if k1 && k2 {
                let v = if ((o1 ^ SIGN) as i64) < ((o2 ^ SIGN) as i64) { 1u64 } else { 0u64 };
                return Some((!v, v));
            }
            None
        }
        // select : condition entièrement connue → branche exacte.
        Op::Select => {
            if k1 {
                Some(if o1 != 0 { (z2, o2) } else { (kz[r3], ko[r3]) })
            } else { None }
        }
        _ => None,
    }
}

// ashr : V20 rend (0,0). Les k bits de poids fort valent le bit de signe ;
// s'il est connu, ils sont connus. Strictement plus fort, jamais plus faible.
#[inline(always)]
fn kb_ashr_refine(z1: u64, o1: u64, amt: u32) -> (u64, u64) {
    if amt == 0 { return (z1, o1); }
    let hi = ((1u64 << amt) - 1) << (64 - amt);
    let mut z = (z1 >> amt) & !hi;
    let mut o = o1 >> amt;
    if (z1 & SIGN) != 0 { z |= hi; }
    if (o1 & SIGN) != 0 { o |= hi; }
    (z, o)
}

// ── 0.5.0 : KnownBits ⇄ DemandedBits BIDIRECTIONNEL ──
// Bas en haut : les known-bits existants (kb_op / kb_refine) propagent les
// bits connus à 0/1 des opérandes vers le résultat. Haut en bas : les
// bits DEMANDÉS du résultat sont propagés vers les opérandes (transfert
// SONORE — en cas de doute, tout est demandé). Une instruction dont le
// registre de sortie n'est demandé ni par le résultat ni par une
// instruction ultérieure est MORTE : élaguée avant l'émission, avec
// RENUMÉROTATION SSA positionnelle. Le candidat élagué reste re-vérifié
// intégralement par les oracles Python (différentiel + Lean) — l'élagage
// ne décide jamais d'une équivalence, il retire uniquement du code mort.

#[inline(always)]
fn db_value(op: Op, dem: u64, amt: u32) -> u64 {
    match op {
        Op::And | Op::Or | Op::Xor | Op::Add | Op::Sub | Op::Mul | Op::Select => dem,
        Op::Shl => if amt >= 64 { 0 } else { dem >> amt },
        Op::Lshr => if amt >= 64 { 0 } else { dem << amt },
        Op::Ashr => {
            if amt == 0 { return dem; }
            if amt >= 64 { return 0; }
            let low = dem & ((1u64 << (64 - amt)) - 1);
            let hi = if (dem >> (64 - amt)) != 0 { 1u64 << 63 } else { 0 };
            (low << amt) | hi
        }
        Op::Rotl => dem.rotate_right(amt),
        Op::Rotr => dem.rotate_left(amt),
        _ => u64::MAX,
    }
}

fn db_prog(prog: &[Inst; MAX_DEPTH], len: usize, n_base: usize, n_inputs: usize,
           consts: &[u64], dem0: u64) -> [u64; MAX_REG] {
    let mut dem = [0u64; MAX_REG];
    if len == 0 { return dem; }
    let last = n_base + len - 1;
    if last >= MAX_REG { return dem; }
    dem[last] = dem0;
    for i in (0..len).rev() {
        let inst = prog[i];
        let d = n_base + i;
        if d >= MAX_REG { continue; }
        let dd = dem[d];
        if dd == 0 { continue; }
        let (r1, r2, r3) = (inst.r1, inst.r2, inst.r3);
        if inst.op.is_shift() {
            let cv = if r2 >= n_inputs && r2 - n_inputs < consts.len() {
                consts[r2 - n_inputs]
            } else { 0 };
            dem[r1] |= db_value(inst.op, dd, (cv & 63) as u32);
        } else if inst.op.arity() == 3 {
            dem[r1] |= u64::MAX;
            dem[r2] |= dd;
            dem[r3] |= dd;
        } else if inst.op.is_icmp() {
            dem[r1] |= u64::MAX;
            dem[r2] |= u64::MAX;
        } else {
            dem[r1] |= db_value(inst.op, dd, 0);
            dem[r2] |= db_value(inst.op, dd, 0);
        }
    }
    dem
}

// Élagage : retire les instructions mortes (masque de bits demandés nul),
// compacte et renumérote les registres. Retourne (longueur, programme).
fn db_prune(prog: &[Inst; MAX_DEPTH], len: usize, n_base: usize,
            n_inputs: usize, consts: &[u64]) -> (usize, [Inst; MAX_DEPTH]) {
    let dem = db_prog(prog, len, n_base, n_inputs, consts, u64::MAX);
    let mut out = [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH];
    let mut remap = [0usize; MAX_REG];
    for r in 0..n_base.min(MAX_REG) { remap[r] = r; }
    let mut k = 0usize;
    for i in 0..len {
        let d = n_base + i;
        if d >= MAX_REG || dem[d] == 0 { continue; }
        let mut inst = prog[i];
        inst.r1 = remap[inst.r1];
        inst.r2 = remap[inst.r2];
        inst.r3 = if inst.op.arity() == 3 { remap[inst.r3] } else { 0 };
        remap[d] = n_base + k;
        out[k] = inst;
        k += 1;
    }
    (k, out)
}
