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
