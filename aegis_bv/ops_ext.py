"""V21.3 chantiers 10/11 — opérations SIMD étendues : sémantique, Lean, SMT.

Registre autonome (aucun import de ir → pas de cycle). Toutes ces ops sont
128 bits, coût 1. L'imm8 de lut3 est transporté dans le champ `amt` du
5-tuple IR : AUCUN changement de format IR.

lut3(a,b,c,imm) : bit i du résultat = imm[(a_i<<2)|(b_i<<1)|c_i]
                  (convention Intel vpternlogd).
pmaddwd(a,b)    : 4 voies 32 = sext16(a[2k])*sext16(b[2k])
                              + sext16(a[2k+1])*sext16(b[2k+1]).
vpmovmskb(a)    : bits de signe des 16 octets → 16 bits bas, reste à 0.
vhadd32(a,b)    : réduction horizontale — somme (mod 2^32) des voies 32 de
                  (a+b) dans la voie 0, voies hautes à zéro (128/256/512).
vhxor32(a,b)    : réduction horizontale — xor des voies 32 de (a^b) dans la
                  voie 0, voies hautes à zéro (128/256/512).
vselect32(a,b,c): par voie 32 : bit 31 de c_k ? b_k : a_k (128/256/512).
"""
EXT_OPS = ("lut3", "pmaddwd", "vpmovmskb", "vpcmpgtb",
           "vhadd32", "vhxor32", "vselect32")
EXT_ARITY = {"lut3": 3, "pmaddwd": 2, "vpmovmskb": 1, "vpcmpgtb": 2,
             "vhadd32": 2, "vhxor32": 2, "vselect32": 3}
EXT_COST = {op: 1 for op in EXT_OPS}


def _m(width):
    return (1 << width) - 1


def lut3_eval(a, b, c, imm, width=128):
    m = _m(width)
    a &= m; b &= m; c &= m; imm &= 0xFF
    r = 0
    for k in range(8):
        if (imm >> k) & 1:
            r |= (a if (k >> 2) & 1 else (~a & m)) \
               & (b if (k >> 1) & 1 else (~b & m)) \
               & (c if k & 1 else (~c & m))
    return r & m


def pmaddwd_eval(a, b, width=128):
    m = _m(width)
    a &= m; b &= m
    r = 0
    for k in range(4):
        def s16(v, off):
            x = (v >> off) & 0xFFFF
            return x - 0x10000 if x >= 0x8000 else x
        o = 32 * k
        v = s16(a, o) * s16(b, o) + s16(a, o + 16) * s16(b, o + 16)
        r |= (v & 0xFFFFFFFF) << o
    return r & m


def vpmovmskb_eval(a, width=128):
    a &= _m(width)
    r = 0
    for i in range(16):
        r |= ((a >> (8 * i + 7)) & 1) << i
    return r


def vpcmpgtb_eval(a, b, width=128):
    """0.4.4 — vpcmpgtb : 0xFF par octet où int8(a_i) > int8(b_i)."""
    m = _m(width)
    a &= m
    b &= m
    r = 0
    for i in range(16):
        x = (a >> (8 * i)) & 0xFF
        y = (b >> (8 * i)) & 0xFF
        xs = x - 0x100 if x >= 0x80 else x
        ys = y - 0x100 if y >= 0x80 else y
        if xs > ys:
            r |= 0xFF << (8 * i)
    return r


def _lanes32(width):
    if width not in (128, 256, 512):
        raise ValueError(f"voie 32 : width ∈ (128,256,512) requis (reçu {width})")
    return width // 32


def _lane32(v, k):
    return (v >> (32 * k)) & 0xFFFFFFFF


def vhadd32_eval(a, b, width=128):
    n = _lanes32(width)
    r = 0
    for k in range(n):
        r += _lane32(a, k) + _lane32(b, k)
    return r & 0xFFFFFFFF


def vhxor32_eval(a, b, width=128):
    n = _lanes32(width)
    r = 0
    for k in range(n):
        r ^= _lane32(a, k) ^ _lane32(b, k)
    return r


def vselect32_eval(a, b, c, width=128):
    n = _lanes32(width)
    r = 0
    for k in range(n):
        o = 32 * k
        sel = (_lane32(c, k) >> 31) & 1
        r |= ((_lane32(b, k) if sel else _lane32(a, k)) & 0xFFFFFFFF) << o
    return r


def ext_eval(op, a, b, c=0, imm=0, width=128):
    # V24 : lut3 est générique bit-à-bit → 128/256/512 ; pmaddwd et vpmovmskb
    # restent 128 SEULEMENT (nombre de voies figé dans leur sémantique).
    if op == "lut3":
        if width not in (128, 256, 512):
            raise ValueError(f"lut3 exige width ∈ (128,256,512) (reçu {width})")
        return lut3_eval(a, b, c, imm, width)
    if op in ("vhadd32", "vhxor32", "vselect32"):
        if width not in (128, 256, 512):
            raise ValueError(
                f"{op} exige width ∈ (128,256,512) (reçu {width})")
        if op == "vhadd32":
            return vhadd32_eval(a, b, width)
        if op == "vhxor32":
            return vhxor32_eval(a, b, width)
        return vselect32_eval(a, b, c, width)
    if width != 128:
        raise ValueError(f"{op} exige width=128 (reçu {width})")
    if op == "pmaddwd":
        return pmaddwd_eval(a, b, width)
    if op == "vpmovmskb":
        return vpmovmskb_eval(a, width)
    if op == "vpcmpgtb":
        return vpcmpgtb_eval(a, b, width)
    raise ValueError(f"op étendue inconnue : {op}")


def ext_kb(op, kz, ko, r1, r2, r3, width=128):
    """Sound : constant seulement si TOUTES les entrées sont connues.

    lut3 n'est JAMAIS plié ici : son imm8 voyage dans inst[4] (champ amt),
    inaccessible à ce niveau (kb_op ne reçoit pas l'instruction complète) —
    un pli avec imm=0 serait FAUX. pmaddwd/vpmovmskb n'ont pas d'imm : le
    pli est exact. Fail-closed : en cas de doute, (0, 0) (rien de connu).
    """
    m = _m(width)
    if op == "lut3":
        return 0, 0
    rs = (r1, r2, r3)[:EXT_ARITY[op]]
    if all(((kz[r] | ko[r]) & m) == m for r in rs):
        v = ext_eval(op, ko[r1], ko[r2], ko[r3] if len(rs) > 2 else 0, 0, width)
        return (~v) & m, v & m
    return 0, 0


def _slice(a, off, n):
    return f"(BitVec.extractLsb' {off} {n} ({a}))"


def _concat(parts):
    out = parts[0]
    for p in parts[1:]:
        out = f"({out} ++ {p})"
    return out


def ext_lean(op, a, b, c, imm, width=128):
    m = _m(width)
    ones = f"({m} : BitVec {width})"
    if op == "lut3":
        terms = []
        for k in range(8):
            if not (imm >> k) & 1:
                continue
            parts = []
            for expr, bit in ((a, (k >> 2) & 1), (b, (k >> 1) & 1), (c, k & 1)):
                parts.append(f"({expr})" if bit else f"(({expr}) ^^^ {ones})")
            t = parts[0]
            for p in parts[1:]:
                t = f"({t} &&& {p})"
            terms.append(t)
        if not terms:
            return f"(0 : BitVec {width})"
        out = terms[0]
        for t in terms[1:]:
            out = f"({out} ||| {t})"
        return out
    if op == "pmaddwd":
        lanes = []
        for k in (3, 2, 1, 0):
            o = 32 * k
            a0 = f"(BitVec.signExtend 32 {_slice(a, o, 16)})"
            a1 = f"(BitVec.signExtend 32 {_slice(a, o + 16, 16)})"
            b0 = f"(BitVec.signExtend 32 {_slice(b, o, 16)})"
            b1 = f"(BitVec.signExtend 32 {_slice(b, o + 16, 16)})"
            lanes.append(f"(({a0} * {b0}) + ({a1} * {b1}))")
        return _concat(lanes)
    if op == "vpmovmskb":
        bits = [_slice(a, 8 * i + 7, 1) for i in range(15, -1, -1)]
        return f"(BitVec.zeroExtend {width} {_concat(bits)})"
    if op in ("vhadd32", "vhxor32"):
        n = width // 32
        sym = "+" if op == "vhadd32" else "^^^"
        parts = [f"({_slice(a, 32 * k, 32)} {sym} {_slice(b, 32 * k, 32)})"
                 for k in range(n)]
        acc = parts[0]
        for t in parts[1:]:
            acc = f"({acc} {sym} {t})"
        return f"(BitVec.zeroExtend {width} {acc})"
    if op == "vselect32":
        lanes = []
        for k in range(width // 32 - 1, -1, -1):
            o = 32 * k
            ak = _slice(a, o, 32)
            bk = _slice(b, o, 32)
            ck = _slice(c, o, 32)
            sel = f"(BitVec.extractLsb' 31 1 {ck})"
            mask = f"((0 : BitVec 32) - (BitVec.zeroExtend 32 {sel}))"
            lanes.append(f"({ak} ^^^ (({ak} ^^^ {bk}) &&& {mask}))")
        return _concat(lanes)
    if op == "vpcmpgtb":
        # 0.4.4 — par octet i : a_i >s b_i ⟺ (a_i ^ 0x80) >u (b_i ^ 0x80).
        # Le >u 8 bits est calculé à 9 bits (emprunt = bit 8) ; le masque
        # 0xFF/0x00 est -(zext8(gt)) : formes bit-blastables par bv_decide.
        bytes_ = []
        for i in range(15, -1, -1):
            ai = _slice(a, 8 * i, 8)
            bi = _slice(b, 8 * i, 8)
            xi = f"(({ai}) ^^^ (128 : BitVec 8))"
            yi = f"(({bi}) ^^^ (128 : BitVec 8))"
            d = f"((BitVec.zeroExtend 9 {xi}) - (BitVec.zeroExtend 9 {yi}))"
            gt = f"((BitVec.extractLsb' 8 1 {d}) ^^^ (1 : BitVec 1))"
            bytes_.append(f"((0 : BitVec 8) - (BitVec.zeroExtend 8 {gt}))")
        return _concat(bytes_)
    raise ValueError(op)


def _bz_concat(ctx, hi, lo):
    return ctx.mk(ctx.K.BV_CONCAT, [hi, lo])


def _bz_sext16to32(ctx, v16):
    z16 = ctx.tm.mk_bv_value(ctx.tm.mk_bv_sort(16), "0", 10)
    z = _bz_concat(ctx, z16, v16)
    s32 = ctx.tm.mk_bv_sort(32)
    bit15 = ctx.tm.mk_bv_value(ctx.tm.mk_bv_sort(16), str(0x8000), 10)
    step = ctx.tm.mk_bv_value(s32, str(0x10000), 10)
    return ctx.ite(ctx.ult(v16, bit15), z, ctx.sub(z, step))


def ext_bz(ctx, op, a, b, c, imm, width=128):
    """Encodage de SYNTHÈSE : lut3 uniquement (minterms, sans extracteur).
    pmaddwd/vpmovmskb exigent des extracteurs indexés : REFUS explicite
    (fail-closed) — l'équivalence passe par ext_bz_equiv."""
    if op == "lut3":
        m = (1 << width) - 1
        ones = ctx.val(m)
        terms = []
        for k in range(8):
            if not (imm >> k) & 1:
                continue
            parts = []
            for expr, bit in ((a, (k >> 2) & 1), (b, (k >> 1) & 1), (c, k & 1)):
                parts.append(expr if bit else ctx.xor(expr, ones))
            t = parts[0]
            for p in parts[1:]:
                t = ctx.and_(t, p)
            terms.append(t)
        if not terms:
            return ctx.zero()
        out = terms[0]
        for t in terms[1:]:
            out = ctx.or_(out, t)
        return out
    if op in ("pmaddwd", "vpmovmskb", "vhadd32", "vhxor32", "vselect32"):
        raise ValueError(f"{op} : encodage SMT de synthèse réservé au "
                         f"vérificateur d'équivalence (voir ext_bz_equiv)")
    raise ValueError(op)


def ext_bz_equiv(ctx, op, a, b, c, imm, width=128):
    """Encodage d'ÉQUIvalence (pas de synthèse) : extraction par décalage +
    narrow via BV_EXTRACT indexé (mk_term), refus fail-closed si indisponible."""
    s = ctx.tm.mk_bv_sort(width)

    def cut(v, off, n):
        sh = ctx.tm.mk_bv_value(s, str(off), 10)
        # _narrow reconstruit un terme de largeur n : bits [n-1:0] du champ.
        return _narrow(ctx, ctx.shr(v, sh), n, width)

    if op == "lut3":
        return ext_bz(ctx, op, a, b, c, imm, width)
    if op == "pmaddwd":
        lanes = []
        for k in (3, 2, 1, 0):
            o = 32 * k
            a0 = _bz_sext16to32(ctx, cut(a, o, 16))
            a1 = _bz_sext16to32(ctx, cut(a, o + 16, 16))
            b0 = _bz_sext16to32(ctx, cut(b, o, 16))
            b1 = _bz_sext16to32(ctx, cut(b, o + 16, 16))
            lanes.append(ctx.add(ctx.mul(a0, b0), ctx.mul(a1, b1)))
        out = lanes[0]
        for t in lanes[1:]:
            out = _bz_concat(ctx, out, t)
        return out
    if op in ("vhadd32", "vhxor32"):
        n = width // 32
        s32 = ctx.tm.mk_bv_sort(32)
        acc = None
        for k in range(n):
            ak = cut(a, 32 * k, 32)
            bk = cut(b, 32 * k, 32)
            t = ctx.add(ak, bk) if op == "vhadd32" else ctx.xor(ak, bk)
            if acc is None:
                acc = t
            else:
                acc = ctx.add(acc, t) if op == "vhadd32" else ctx.xor(acc, t)
        zw = ctx.tm.mk_bv_value(ctx.tm.mk_bv_sort(width - 32), "0", 10)
        return _bz_concat(ctx, zw, acc)
    if op == "vselect32":
        n = width // 32
        s32 = ctx.tm.mk_bv_sort(32)
        one32 = ctx.tm.mk_bv_value(s32, "1", 10)
        z32 = ctx.tm.mk_bv_value(s32, "0", 10)
        sh31 = ctx.tm.mk_bv_value(s32, "31", 10)
        lanes = []
        for k in range(n):
            ak = cut(a, 32 * k, 32)
            bk = cut(b, 32 * k, 32)
            ck = cut(c, 32 * k, 32)
            sign = ctx.and_(ctx.shr(ck, sh31), one32)
            mask = ctx.sub(z32, sign)
            lanes.append(ctx.xor(ak, ctx.and_(ctx.xor(ak, bk), mask)))
        out = lanes[n - 1]
        for t in reversed(lanes[:n - 1]):
            out = _bz_concat(ctx, out, t)
        return out
    if op == "vpmovmskb":
        one = ctx.tm.mk_bv_value(s, "1", 10)
        bits = []
        for i in range(15, -1, -1):
            sh = ctx.tm.mk_bv_value(s, str(8 * i + 7), 10)
            wide = ctx.and_(ctx.shr(a, sh), one)
            bits.append(_narrow(ctx, wide, 1, width))
        m16 = bits[0]
        for t in bits[1:]:
            m16 = _bz_concat(ctx, m16, t)
        z112 = ctx.tm.mk_bv_value(ctx.tm.mk_bv_sort(112), "0", 10)
        return _bz_concat(ctx, z112, m16)
    raise ValueError(op)


def _narrow(ctx, wide, n, width):
    """Reconstruit un terme de largeur n depuis un terme `wide` (≥ n bits)
    dont les n bits bas portent la valeur : BV_EXTRACT indexé via mk_term.

    API 0.11.1 : BV_EXTRACT est un kind indexé ; on l'appelle via
    `mk_term(BV_EXTRACT, [wide], [n-1, 0])`. Si l'API installée le refuse,
    refus explicite (fail-closed, jamais d'encodage approximatif).
    """
    try:
        return ctx.tm.mk_term(ctx.K.BV_EXTRACT, [wide], [n - 1, 0])
    except Exception as exc:
        raise ValueError(f"BV_EXTRACT indisponible sur cette API : {exc}")
