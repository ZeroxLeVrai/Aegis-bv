// ── V21.2b chantier 6 : moteur générique monomorphisé (u8/u16/u32/u64/u128) ──
// Soundness du known-bits plus faible : `demanded` est étendu par !tz_full
// calculé avec LE MÊME kb ⇒ égalité plus stricte, garde plus facile :
// aucun faux négatif introduit. Protocole de sortie identique à V20.

trait Word: Copy + Eq {
    const BITS: u32;
    fn from_u128(v: u128) -> Self;
    fn to_u128(self) -> u128;
    fn m() -> Self;
    fn z() -> Self;
    fn o() -> Self;
    fn add(self, b: Self) -> Self;
    fn sub(self, b: Self) -> Self;
    fn mul(self, b: Self) -> Self;
    fn bxor(self, b: Self) -> Self;
    fn band(self, b: Self) -> Self;
    fn bor(self, b: Self) -> Self;
    fn shl(self, k: u32) -> Self;
    fn lshr(self, k: u32) -> Self;
    fn ashr(self, k: u32) -> Self;
    fn rotl(self, k: u32) -> Self;
    fn rotr(self, k: u32) -> Self;
    fn ult(self, b: Self) -> bool;
    fn slt(self, b: Self) -> bool;
    fn tz(self) -> u32;
    fn h64(self) -> u64;
}

macro_rules! impl_word {
    ($t:ty, $s:ty, $bits:expr) => {
        impl Word for $t {
            const BITS: u32 = $bits;
            #[inline(always)] fn from_u128(v: u128) -> Self {
                let m = if $bits >= 128 { u128::MAX } else { (1u128 << $bits) - 1 };
                (v & m) as $t
            }
            #[inline(always)] fn to_u128(self) -> u128 { self as u128 }
            #[inline(always)] fn m() -> Self { <$t>::MAX }
            #[inline(always)] fn z() -> Self { 0 }
            #[inline(always)] fn o() -> Self { 1 }
            #[inline(always)] fn add(self, b: Self) -> Self { self.wrapping_add(b) }
            #[inline(always)] fn sub(self, b: Self) -> Self { self.wrapping_sub(b) }
            #[inline(always)] fn mul(self, b: Self) -> Self { self.wrapping_mul(b) }
            #[inline(always)] fn bxor(self, b: Self) -> Self { self ^ b }
            #[inline(always)] fn band(self, b: Self) -> Self { self & b }
            #[inline(always)] fn bor(self, b: Self) -> Self { self | b }
            #[inline(always)] fn shl(self, k: u32) -> Self { self.wrapping_shl(k) }
            #[inline(always)] fn lshr(self, k: u32) -> Self { self.wrapping_shr(k) }
            #[inline(always)] fn ashr(self, k: u32) -> Self {
                ((self as $s).wrapping_shr(k)) as $t
            }
            #[inline(always)] fn rotl(self, k: u32) -> Self { self.rotate_left(k) }
            #[inline(always)] fn rotr(self, k: u32) -> Self { self.rotate_right(k) }
            #[inline(always)] fn ult(self, b: Self) -> bool { self < b }
            #[inline(always)] fn slt(self, b: Self) -> bool { (self as $s) < (b as $s) }
            #[inline(always)] fn tz(self) -> u32 { self.trailing_zeros() }
            #[inline(always)] fn h64(self) -> u64 {
                let v = self.to_u128();
                (v as u64) ^ ((v >> 64) as u64)
            }
        }
    };
}

impl_word!(u8, i8, 8);
impl_word!(u16, i16, 16);
impl_word!(u32, i32, 32);
impl_word!(u64, i64, 64);
impl_word!(u128, i128, 128);

#[inline(always)]
fn w_eval<W: Word>(op: Op, a: W, b: W, c: W) -> W {
    let k = (b.to_u128() as u32) & (W::BITS - 1);
    match op {
        Op::Add => a.add(b), Op::Sub => a.sub(b), Op::Mul => a.mul(b),
        Op::Xor => a.bxor(b), Op::And => a.band(b), Op::Or => a.bor(b),
        Op::Shl => a.shl(k), Op::Lshr => a.lshr(k), Op::Ashr => a.ashr(k),
        Op::Rotl => a.rotl(k), Op::Rotr => a.rotr(k),
        Op::IcmpEq => if a == b { W::o() } else { W::z() },
        Op::IcmpUlt => if a.ult(b) { W::o() } else { W::z() },
        Op::IcmpSlt => if a.slt(b) { W::o() } else { W::z() },
        Op::Select => if a != W::z() { b } else { c },
    }
}

fn w_kb<W: Word>(op: Op, kz: &[W], ko: &[W], r1: usize, r2: usize, r3: usize,
                 consts: &[W], n_inputs: usize) -> (W, W) {
    let (z1, o1) = (kz[r1], ko[r1]);
    let (z2, o2) = (kz[r2], ko[r2]);
    if op.is_shift() {
        let k = (consts[r2 - n_inputs].to_u128() as u32) & (W::BITS - 1);
        if k == 0 { return (z1, o1); }
        let low = W::from_u128((1u128 << k) - 1);
        return match op {
            Op::Shl => (z1.shl(k).bor(low), o1.shl(k)),
            Op::Lshr => {
                let hi = W::m().shl(W::BITS - k);
                (z1.lshr(k).bor(hi), o1.lshr(k))
            }
            Op::Ashr => (W::z(), W::z()),
            _ => (z1.rotl(k), o1.rotl(k)),
        };
    }
    match op {
        Op::And => (z1.bor(z2), o1.band(o2)),
        Op::Or => (z1.band(z2), o1.bor(o2)),
        Op::Xor => (z1.band(z2).bor(o1.band(o2)), z1.band(o2).bor(o1.band(z2))),
        Op::Select => (z2.band(kz[r3]), o2.band(ko[r3])),
        Op::IcmpEq | Op::IcmpUlt | Op::IcmpSlt => (W::m().bxor(W::o()), W::z()),
        Op::Mul => {
            let t = (z1.tz() + z2.tz()).min(W::BITS);
            if t >= W::BITS { (W::m(), W::z()) }
            else { (W::from_u128((1u128 << t) - 1), W::z()) }
        }
        _ => (W::z(), W::z()),
    }
}

fn w_hash<W: Word>(v: &[W], dem: W) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for x in v.iter() {
        h ^= x.band(dem).h64();
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

struct WSearch<W: Word> {
    regs: Vec<Vec<W>>, kz: Vec<W>, ko: Vec<W>, rh: Vec<u64>,
    prog: [Inst; MAX_DEPTH], n_base: usize, n_inputs: usize,
    consts: Vec<W>, dem: W, tz: W, to: W, target: Vec<W>, thash: u64,
}

impl<W: Word> WSearch<W> {
    fn step(&mut self, d: usize, inst: Inst) -> Option<u64> {
        let cur = self.n_base + d;
        if cur >= MAX_REG || d >= MAX_DEPTH { return None; }
        let op = inst.op;
        let (r1, r2, r3) = (inst.r1, inst.r2, inst.r3);
        if r1 >= cur || r2 >= cur || r3 >= cur { return None; }
        if op.is_shift() && !(self.n_inputs..self.n_base).contains(&r2) { return None; }
        if op.is_icmp() && r1 == r2 { return None; }
        if r1 == r2 && matches!(op, Op::Xor | Op::Sub | Op::And | Op::Or) { return None; }
        let (nz, no) = w_kb(op, &self.kz, &self.ko, r1, r2, r3, &self.consts, self.n_inputs);
        if (no.band(self.tz).to_u128() | nz.band(self.to).to_u128()) != 0 { return None; }
        if d > 0 && !reads(inst, cur - 1) { return None; }
        let n = self.target.len();
        // V23 : prune rapide sur les 2 premières lanes (prédicat identique à
        // la boucle complète) AVANT toute allocation du Vec de n éléments —
        // évite une allocation inutile sur les branches rejetées dès le début.
        for t in 0..n.min(2) {
            let x = w_eval(op, self.regs[r1][t], self.regs[r2][t], self.regs[r3][t]);
            if (x.band(self.tz).to_u128() | (W::m().bxor(x)).band(self.to).to_u128()) != 0 {
                return None;
            }
        }
        let mut v = Vec::with_capacity(n);
        for t in 0..n {
            let x = w_eval(op, self.regs[r1][t], self.regs[r2][t], self.regs[r3][t]);
            if (x.band(self.tz).to_u128() | (W::m().bxor(x)).band(self.to).to_u128()) != 0 {
                return None;
            }
            v.push(x);
        }
        let h = w_hash(&v, self.dem);
        for r in 0..cur {
            if self.rh[r] == h && self.regs[r] == v { return None; }
        }
        self.rh.push(h); self.kz.push(nz); self.ko.push(no);
        self.regs.push(v); self.prog[d] = inst;
        Some(h)
    }

    fn pop(&mut self) { self.regs.pop(); self.kz.pop(); self.ko.pop(); self.rh.pop(); }

    fn accepts(&self, len: usize, h: u64) -> bool {
        if h != self.thash { return false; }
        let last = &self.regs[self.n_base + len - 1];
        for t in 0..self.target.len() {
            if last[t].bxor(self.target[t]).band(self.dem) != W::z() { return false; }
        }
        if self.kz[self.n_base + len - 1].bor(self.dem) != W::m() { return false; }
        no_dead_code(&self.prog[..len], self.n_base)
    }

    fn dfs(&mut self, d: usize, cost: usize, cap: usize, lh: u64,
           gb: &GlobalBudget) -> Option<(usize, usize)> {
        if d > 0 && self.accepts(d, lh) { return Some((cost, d)); }
        if d >= MAX_DEPTH || cost >= cap { return None; }
        if !gb.try_consume(1) { return None; }
        let cur = self.n_base + d;
        if cur >= MAX_REG { return None; }
        for &op in ORDER_FULL.iter() {
            let nc = cost + op.cost();
            if nc > cap { continue; }
            for r1 in 0..cur {
                if op.is_shift() {
                    for r2 in self.n_inputs..self.n_base {
                        let i = Inst { op, r1, r2, r3: 0 };
                        if let Some(h) = self.step(d, i) {
                            if nc == cap {
                                if self.accepts(d + 1, h) { return Some((nc, d + 1)); }
                            } else if let Some(r) = self.dfs(d + 1, nc, cap, h, gb) {
                                return Some(r);
                            }
                            self.pop();
                        }
                    }
                    continue;
                }
                let lo = if op.is_comm() { r1 } else { 0 };
                for r2 in lo..cur {
                    let hi3 = if op.arity() == 3 { cur } else { 1 };
                    for r3 in 0..hi3 {
                        let i = Inst { op, r1, r2, r3 };
                        if let Some(h) = self.step(d, i) {
                            if nc == cap {
                                if self.accepts(d + 1, h) { return Some((nc, d + 1)); }
                            } else if let Some(r) = self.dfs(d + 1, nc, cap, h, gb) {
                                return Some(r);
                            }
                            self.pop();
                        }
                    }
                }
            }
        }
        None
    }
}

fn word_run<W: Word>(spec: &[Inst], consts: &[u64], n_inputs: usize, cap: usize,
                     budget: u64, cexs: &[(u64, u64)]) -> (Option<(usize, usize, Vec<Inst>)>, bool) {
    let mut tests: Vec<(u128, u128)> = Vec::new();
    let b1: [u64; N_BASE_TESTS] = [0, 1, 2, 3, 7, 15, 31, 63,
        0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0x7FFFFFFFFFFFFFFF,
        0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0x123456789ABCDEF0,
        0xFEDCBA9876543210, 0x00000000FFFFFFFF];
    for t in 0..N_BASE_TESTS {
        let x = b1[t] as u128;
        let y = b1[(t + 5) % N_BASE_TESTS] as u128;
        tests.push(if W::BITS >= 128 { (x | (y << 64), y | (x << 64)) } else { (x, y) });
    }
    for &(cx, cy) in cexs.iter().take(MAX_CEX) {
        tests.push((cx as u128, cy as u128));
    }
    let n = tests.len();
    let cw: Vec<W> = consts.iter().map(|&c| W::from_u128(c as u128)).collect();
    let n_base = n_inputs + cw.len();
    let mut regs: Vec<Vec<W>> = Vec::new();
    let mut kz: Vec<W> = Vec::new();
    let mut ko: Vec<W> = Vec::new();
    for i in 0..n_inputs {
        regs.push(tests.iter().map(|t| W::from_u128(if i == 0 { t.0 } else { t.1 })).collect());
        kz.push(W::z()); ko.push(W::z());
    }
    for &c in cw.iter() {
        regs.push(vec![c; n]); kz.push(W::m().bxor(c)); ko.push(c);
    }
    let eval_prog = |regs: &mut Vec<Vec<W>>, prog: &[Inst]| -> Vec<W> {
        for inst in prog {
            let v: Vec<W> = (0..n).map(|t| w_eval(inst.op, regs[inst.r1][t],
                regs[inst.r2][t], regs[inst.r3][t])).collect();
            regs.push(v);
        }
        regs[regs.len() - 1].clone()
    };
    let target = eval_prog(&mut regs.clone(), spec);
    let mut skz = kz.clone(); let mut sko = ko.clone();
    for inst in spec {
        let (z, o) = w_kb(inst.op, &skz, &sko, inst.r1, inst.r2, inst.r3, &cw, n_inputs);
        skz.push(z); sko.push(o);
    }
    let tzf = skz[skz.len() - 1];
    let tof = sko[sko.len() - 1];
    let dem = W::m().bxor(tzf);
    let tz = tzf.band(dem); let to = tof.band(dem);
    let thash = w_hash(&target, dem);
    let rh: Vec<u64> = regs.iter().map(|r| w_hash(r, W::m())).collect();
    let gb = GlobalBudget::new(budget);
    let mut s = WSearch { regs, kz, ko, rh,
        prog: [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH],
        n_base, n_inputs, consts: cw, dem, tz, to, target, thash };
    let found = s.dfs(0, 0, cap, 0, &gb).map(|(c, l)| (c, l, s.prog[..l].to_vec()));
    (found, gb.exhausted())
}

fn word_main(args: &[String]) {
    let mut spec_text = String::new();
    let mut n_inputs = 1usize; let mut consts: Vec<u64> = Vec::new();
    let mut cap = 4usize; let mut budget = 40_000_000u64; let mut width = 64u32;
    let mut cexs: Vec<(u64, u64)> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" => { spec_text = args.get(i + 1).cloned().unwrap_or_default(); i += 2; }
            "--n-inputs" => { n_inputs = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(1); i += 2; }
            "--width" => { width = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(64); i += 2; }
            "--max-cost" => { cap = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(4); i += 2; }
            "--node-budget" => { budget = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(40_000_000); i += 2; }
            "--consts" => {
                for c in args.get(i + 1).map(|s| s.split(',')).into_iter().flatten() {
                    let c = c.trim(); if !c.is_empty() { consts.push(parse_u64(c)); }
                }
                i += 2;
            }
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
    let mut spec: Vec<Inst> = Vec::new();
    for part in spec_text.split(';') {
        let part = part.trim(); if part.is_empty() { continue; }
        let (name, rest) = part.split_once(':').unwrap_or((part, ""));
        let op = match Op::from_name(name.trim()) {
            Some(o) => o,
            None => { println!("STATUS {}", SearchStatus::InvalidSpec.name());
                      std::process::exit(1); }
        };
        let mut f = [0usize; 3];
        for (k, fld) in rest.split(',').enumerate().take(3) {
            f[k] = fld.trim().parse::<usize>().unwrap_or(0);
        }
        spec.push(Inst { op, r1: f[0], r2: f[1], r3: f[2] });
    }
    let n_base = n_inputs + consts.len();
    if spec.is_empty() || !(1..=2).contains(&n_inputs)
        || n_base + MAX_DEPTH > MAX_REG || cap > MAX_COST_CAP {
        println!("STATUS {}", SearchStatus::InvalidSpec.name());
        std::process::exit(1);
    }
    let (found, hit) = match width {
        8 => word_run::<u8>(&spec, &consts, n_inputs, cap, budget, &cexs),
        16 => word_run::<u16>(&spec, &consts, n_inputs, cap, budget, &cexs),
        32 => word_run::<u32>(&spec, &consts, n_inputs, cap, budget, &cexs),
        128 => word_run::<u128>(&spec, &consts, n_inputs, cap, budget, &cexs),
        _ => word_run::<u64>(&spec, &consts, n_inputs, cap, budget, &cexs),
    };
    println!("NODES_BUDGET_GLOBAL {}", budget);
    println!("WIDTH {}", width);
    match found {
        Some((c, l, prog)) => {
            for p in prog.iter() {
                println!("IR {} {} {} {}", p.op.name(), p.r1, p.r2, p.r3);
            }
            println!("COST {}", c);
            println!("LENGTH {}", l);
            println!("STATUS {}", SearchStatus::Found.name());
        }
        None => {
            let st = if hit { SearchStatus::BudgetExhausted }
                     else { SearchStatus::ExhaustedNoCandidate };
            println!("STATUS {}", st.name());
        }
    }
}
