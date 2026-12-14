// ── V21.2b chantier 6 : moteur générique monomorphisé (u8/u16/u32/u64/u128) ──
// Soundness du known-bits plus faible : `demanded` est étendu par !tz_full
// calculé avec LE MÊME kb ⇒ égalité plus stricte, garde plus facile :
// aucun faux négatif introduit. Protocole de sortie identique à V20.

trait Word: Copy + Eq + Send + Sync {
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
        Op::Zext | Op::Trunc => {
            // k brut (sans masque BITS-1) pour coller à ir.py : k >= BITS -> a.
            let k = b.to_u128();
            if k == 0 { W::z() }
            else if k >= W::BITS as u128 { a }
            else { let ku = k as u32;
                   a.band(W::from_u128((1u128 << ku) - 1)) }
        }
        Op::Sext => {
            let k = b.to_u128();
            if k == 0 { W::z() }
            else if k >= W::BITS as u128 { a }
            else { let sh = W::BITS - k as u32;
                   a.shl(sh).ashr(sh) }
        }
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
            // V24 : correctif — kz est un masque de bits CONNUS-ZÉRO ; le nombre
            // de bits bas garantis zéro est trailing-ONES(kz), pas trailing-
            // ZEROS(kz). L'ancien code (z.tz()) avait deux défauts : tz(0) = BITS
            // alors que kz = 0 signifie "rien de connu" (⇒ skz = m pour tout mul
            // avec une variable ⇒ dem = 0 ⇒ accepts() devenait vacuo et le
            // moteur émettait le premier programme DFS sans filtre réel), et
            // trailing-zeros d'un masque sous-comptait/mésumait les bits garantis
            // (ex. constante impaire c : ~c a tz = 1 alors que c·x peut être
            // impair). (!z).tz() = trailing-ones(z) corrige les deux (et tz(m)=0
            // traite kz=0 comme 0 bit garanti).
            let t1 = z1.bxor(W::m()).tz();
            let t2 = z2.bxor(W::m()).tz();
            let t = t1.saturating_add(t2).min(W::BITS);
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
           gb: &GlobalBudget, seen: &AtomicSeenTable, stop: &AtomicBool)
           -> Option<(usize, usize)> {
        // V24 : arrêt coopératif dès qu'un autre thread a trouvé une solution.
        if stop.load(Ordering::Acquire) { return None; }
        if d > 0 && self.accepts(d, lh) { return Some((cost, d)); }
        if d >= MAX_DEPTH || cost >= cap { return None; }
        if !gb.try_consume(1) { return None; }
        // V24 : dédup inter-threads lock-free (heuristique du GÉNÉRATEUR —
        // tout candidat reste re-prouvé par les oracles Python : un skip ne
        // peut jamais produire un candidat faux, seulement en rater un).
        if d > 0 && seen.check_insert(lh ^ mix64(d as u64), cost) { return None; }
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
                            } else if let Some(r) = self.dfs(d + 1, nc, cap, h, gb, seen, stop) {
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
                            } else if let Some(r) = self.dfs(d + 1, nc, cap, h, gb, seen, stop) {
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

// V24 : mixing 64 bits (finaliseur splitmix64) pour les clés de dédup.
fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D049BB133111EB);
    x ^ (x >> 31)
}

// V24 : nombre de threads pour word_run (1 = chemin séquentiel d'origine).
fn word_threads(threads_arg: Option<usize>) -> usize {
    let t = threads_arg
        .or_else(|| env::var("AEGIS_ENGINE_THREADS").ok()
            .and_then(|s| s.parse::<usize>().ok()))
        .unwrap_or(0);
    let avail = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    if t == 0 { avail.min(8) } else { t.min(16) }
}

#[allow(clippy::type_complexity)]
fn word_prepare<W: Word>(spec: &[Inst], consts: &[u64], n_inputs: usize,
                         cexs: &[(u64, u64)])
                         -> (Vec<Vec<W>>, Vec<W>, Vec<W>, Vec<u64>, Vec<W>,
                             W, W, W, u64, usize, Vec<W>) {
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
    let target: Vec<W> = {
        let mut r2 = regs.clone();
        for inst in spec {
            let v: Vec<W> = (0..n).map(|t| w_eval(inst.op, r2[inst.r1][t],
                r2[inst.r2][t], r2[inst.r3][t])).collect();
            r2.push(v);
        }
        r2[r2.len() - 1].clone()
    };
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
    (regs, kz, ko, rh, target, dem, tz, to, thash, n_base, cw)
}

fn word_first_moves<W: Word>(s: &WSearch<W>, cap: usize) -> Vec<Inst> {
    // Énumération déterministe des mouvements de profondeur 0 (coût ≤ cap),
    // même ordre que dfs → partition équitable et reproductible.
    let mut moves = Vec::new();
    let cur = s.n_base;
    for &op in ORDER_FULL.iter() {
        if op.cost() > cap { continue; }
        for r1 in 0..cur {
            if op.is_shift() {
                for r2 in s.n_inputs..s.n_base {
                    moves.push(Inst { op, r1, r2, r3: 0 });
                }
                continue;
            }
            let lo = if op.is_comm() { r1 } else { 0 };
            for r2 in lo..cur {
                let hi3 = if op.arity() == 3 { cur } else { 1 };
                for r3 in 0..hi3 {
                    moves.push(Inst { op, r1, r2, r3 });
                }
            }
        }
    }
    moves
}

fn word_run_parallel<W: Word>(spec: &[Inst], consts: &[u64], n_inputs: usize,
                              cap: usize, budget: u64, cexs: &[(u64, u64)],
                              nthreads: usize)
                              -> (Option<(usize, usize, Vec<Inst>)>, bool) {
    let (init_regs, init_kz, init_ko, init_rh, target, dem, tz, to, thash,
         n_base, cw) = word_prepare::<W>(spec, consts, n_inputs, cexs);
    let n_inputs2 = n_inputs;
    let gb = Arc::new(GlobalBudget::new(budget));
    let seen = Arc::new(AtomicSeenTable::new(seen_bits_for(budget, 0)));
    let stop = Arc::new(AtomicBool::new(false));
    let probe = WSearch {
        regs: init_regs.clone(), kz: init_kz.clone(), ko: init_ko.clone(),
        rh: init_rh.clone(),
        prog: [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH],
        n_base, n_inputs: n_inputs2, consts: cw.clone(), dem, tz, to,
        target: target.clone(), thash };
    let moves = word_first_moves(&probe, cap);
    if moves.is_empty() {
        let mut s = probe;
        let gb2 = GlobalBudget::new(budget);
        let found = s.dfs(0, 0, cap, 0, &gb2, &seen, &stop)
            .map(|(c, l)| (c, l, s.prog[..l].to_vec()));
        return (found, gb2.exhausted());
    }
    let nthreads = nthreads.max(1).min(moves.len());
    let chunk = (moves.len() + nthreads - 1) / nthreads;
    let best: Arc<std::sync::Mutex<Option<(usize, usize, Vec<Inst>)>>> =
        Arc::new(std::sync::Mutex::new(None));
    let hit = Arc::new(AtomicBool::new(false));
    thread::scope(|scope| {
        for part in moves.chunks(chunk) {
            let gb = gb.clone();
            let seen = seen.clone();
            let stop = stop.clone();
            let best = best.clone();
            let hit = hit.clone();
            let regs = init_regs.clone();
            let kz = init_kz.clone();
            let ko = init_ko.clone();
            let rh = init_rh.clone();
            let target = target.clone();
            let cw = cw.clone();
            scope.spawn(move || {
                let mut s = WSearch {
                    regs, kz, ko, rh,
                    prog: [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH],
                    n_base, n_inputs: n_inputs2, consts: cw, dem, tz, to,
                    target, thash };
                for &mv in part {
                    if stop.load(Ordering::Acquire) { break; }
                    if let Some(h) = s.step(0, mv) {
                        let nc = mv.op.cost();
                        if nc == cap {
                            if s.accepts(1, h) {
                                let mut b = best.lock().unwrap();
                                if b.as_ref().map_or(true, |(c, _, _)| nc < *c) {
                                    *b = Some((nc, 1, s.prog[..1].to_vec()));
                                }
                                stop.store(true, Ordering::Release);
                                break;
                            }
                        } else if let Some(r) =
                            s.dfs(1, nc, cap, h, &gb, &seen, &stop) {
                            let mut b = best.lock().unwrap();
                            if b.as_ref().map_or(true, |(c, _, _)| r.0 < *c) {
                                *b = Some((r.0, r.1, s.prog[..r.1].to_vec()));
                            }
                            stop.store(true, Ordering::Release);
                            break;
                        }
                        s.pop();
                    }
                }
                if gb.exhausted() { hit.store(true, Ordering::Release); }
            });
        }
    });
    let found = best.lock().unwrap().take();
    let hit_flag = found.is_none();
    (found, hit.load(Ordering::Acquire) && hit_flag)
}

fn word_run<W: Word>(spec: &[Inst], consts: &[u64], n_inputs: usize, cap: usize,
                     budget: u64, cexs: &[(u64, u64)],
                     threads: Option<usize>) -> (Option<(usize, usize, Vec<Inst>)>, bool) {
    let nt = word_threads(threads);
    if nt > 1 {
        return word_run_parallel::<W>(spec, consts, n_inputs, cap, budget,
                                      cexs, nt);
    }
    let (regs, kz, ko, rh, target, dem, tz, to, thash, n_base, cw) =
        word_prepare::<W>(spec, consts, n_inputs, cexs);
    let gb = GlobalBudget::new(budget);
    let seen = AtomicSeenTable::new(seen_bits_for(budget, 0));
    let stop = AtomicBool::new(false);
    let mut s = WSearch { regs, kz, ko, rh,
        prog: [Inst { op: Op::Add, r1: 0, r2: 0, r3: 0 }; MAX_DEPTH],
        n_base, n_inputs, consts: cw, dem, tz, to, target, thash };
    let found = s.dfs(0, 0, cap, 0, &gb, &seen, &stop)
        .map(|(c, l)| (c, l, s.prog[..l].to_vec()));
    (found, gb.exhausted())
}

fn word_main(args: &[String]) {
    let mut spec_text = String::new();
    let mut n_inputs = 1usize; let mut consts: Vec<u64> = Vec::new();
    let mut cap = 4usize; let mut budget = 40_000_000u64; let mut width = 64u32;
    let mut cexs: Vec<(u64, u64)> = Vec::new();
    let mut threads: Option<usize> = None;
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
            "--threads" => {
                threads = args.get(i + 1).and_then(|s| s.parse().ok());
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
        8 => word_run::<u8>(&spec, &consts, n_inputs, cap, budget, &cexs, threads),
        16 => word_run::<u16>(&spec, &consts, n_inputs, cap, budget, &cexs, threads),
        32 => word_run::<u32>(&spec, &consts, n_inputs, cap, budget, &cexs, threads),
        128 => word_run::<u128>(&spec, &consts, n_inputs, cap, budget, &cexs, threads),
        _ => word_run::<u64>(&spec, &consts, n_inputs, cap, budget, &cexs, threads),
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
