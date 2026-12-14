"""Tests 0.5.1 — inlining inter-procédural, SROA pile, boucles symboliques,
SLP large (<8 x i32> / <16 x i8>) et SIMD horizontal
(vhadd32/vhxor32/vselect32).

1. Inlining : corps pur mono-bloc inliné avec renommage SSA frais, module
   résultant reparsable ; refus fail-closed (récursion, multi-bloc, arité).
2. SROA : paires store/load d'un alloca scalaire non échappé → SSA direct ;
   refus si le pointeur échappe (call, store du pointeur), load non
   initialisé, ou type mismatch ; AEGIS_MEM=0 → passe désactivée.
3. Boucles symboliques : accumulation linéaire → forme close O(1)
   (`acc0 + N*C`, garde `icmp ult` exclusive — slt et borne littérale
   refusées) et Kernighan → SWAR pur (équivalence sémantique Python) ;
   SANS certificat Lean (gate de production sans lean) → texte inchangé.
4. SLP multi-configs : <4 x i32> préservé, <8 x i32> (align 32) et
   <16 x i8> (align 16) détectés, rendus, noyaux Lean paramétrés ;
   certify_kernel fail-closed sans Lean.
5. SIMD horizontal : différentiel ext_eval vs référence par voie sur
   128/256/512, largeurs invalides refusées, shapes Lean, émission
   AVX2/AVX-512/NEON, équivalence Bitwuzla (faux contexte pur Python pour
   vhadd32/vhxor32 — vselect32 : shapes seulement), kb exact.

Fail-closed partout : sans Lean/Bitwuzla, les chemins de preuve sont
SKIPPÉS ou honorés comme refus honnêtes — jamais un faux OK.
"""

import os
import re
import sys
import random
import shutil
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aegis_bv  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import mem_sym  # noqa: E402
import mem_vec  # noqa: E402
import ops_ext  # noqa: E402
import emit_simd  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
M32 = 0xFFFFFFFF
M64 = (1 << 64) - 1


def parse_ok(text):
    try:
        ll_ast.parse_module(text)
        return True
    except Exception:
        return False


class TestVersion051(unittest.TestCase):
    def test_version_aligned(self):
        self.assertEqual(aegis_bv.__version__, "0.5.1")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.5.1"', f.read())
        with open(os.path.join(ROOT, "CHANGELOG.md")) as f:
            self.assertIn("## 0.5.1", f.read())
        with open(os.path.join(AEGIS, "cli.py")) as f:
            self.assertIn('_ver = "0.5.1"', f.read())
        with open(os.path.join(ROOT, "app.py")) as f:
            self.assertIn("0.5.1", f.read())
        for md in ("ARCHITECTURE.md", "CONTRIBUTING.md", "README.md",
                   "README.fr.md",
                   os.path.join(".github", "ISSUE_TEMPLATE",
                                "bug_report.md")):
            with open(os.path.join(ROOT, md)) as f:
                self.assertIn("0.5.1", f.read())

    def test_hooks_wired(self):
        with open(os.path.join(AEGIS, "cli.py")) as f:
            cli = f.read()
        self.assertIn("inline_pure_callees", cli)
        self.assertIn("fold_symbolic_loops", cli)
        with open(os.path.join(AEGIS, "opt_aegis.py")) as f:
            opt = f.read()
        self.assertIn("inline_pure_callees", opt)
        self.assertIn("fold_symbolic_loops", opt)
        with open(os.path.join(AEGIS, "mem_sym.py")) as f:
            ms = f.read()
        self.assertIn("lut_fold_pass", ms)
        self.assertIn("sroa", ms)


class TestInlining(unittest.TestCase):
    SRC = """define i64 @add2(i64 %x) {
entry:
  %s = add i64 %x, 7
  ret i64 %s
}

define i64 @f(i64 %a) {
entry:
  %r = call i64 @add2(i64 %a)
  ret i64 %r
}
"""

    def test_inline_simple(self):
        new, n = ll_ast.inline_pure_callees(self.SRC)
        self.assertEqual(n, 1)
        self.assertNotIn("call", new)
        self.assertRegex(new, r"add i64 %a\s*,\s*7")
        self.assertTrue(parse_ok(new))
        self.assertIn("ret i64", new)

    def test_inline_two_sites(self):
        src = self.SRC.replace(
            "  %r = call i64 @add2(i64 %a)\n  ret i64 %r",
            "  %r = call i64 @add2(i64 %a)\n"
            "  %r2 = call i64 @add2(i64 %r)\n  ret i64 %r2")
        new, n = ll_ast.inline_pure_callees(src)
        self.assertEqual(n, 2)
        self.assertNotIn("call", new)
        self.assertTrue(parse_ok(new))

    def test_refuse_recursion(self):
        src = """define i64 @a(i64 %x) {
entry:
  %r = call i64 @a(i64 %x)
  ret i64 %r
}

define i64 @f(i64 %a) {
entry:
  %r = call i64 @a(i64 %a)
  ret i64 %r
}
"""
        new, n = ll_ast.inline_pure_callees(src)
        self.assertEqual((new, n), (src, 0))

    def test_refuse_multi_block(self):
        src = """define i64 @mb(i64 %x) {
entry:
  %c = icmp eq i64 %x, 0
  br i1 %c, label %t, label %e
t:
  br label %e
e:
  %s = add i64 %x, 1
  ret i64 %s
}

define i64 @f(i64 %a) {
entry:
  %r = call i64 @mb(i64 %a)
  ret i64 %r
}
"""
        new, n = ll_ast.inline_pure_callees(src)
        self.assertEqual((new, n), (src, 0))

    def test_refuse_arity(self):
        src = self.SRC.replace("call i64 @add2(i64 %a)",
                               "call i64 @add2(i64 %a, i64 %a)")
        new, n = ll_ast.inline_pure_callees(src)
        self.assertEqual((new, n), (src, 0))

    def test_no_callee_noop(self):
        src = """define i64 @f(i64 %a) {
entry:
  %r = add i64 %a, 3
  ret i64 %r
}
"""
        new, n = ll_ast.inline_pure_callees(src)
        self.assertEqual((new, n), (src, 0))


class TestSROA(unittest.TestCase):
    def _run(self, src):
        return mem_sym.sroa_pass(src, certify=True)

    def test_sroa_simple(self):
        src = """define i64 @g(i64 %x) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  %v = load i64, ptr %p
  %r = add i64 %v, 5
  ret i64 %r
}
"""
        new, n = self._run(src)
        self.assertEqual(n, 1)
        self.assertNotIn("alloca", new)
        self.assertNotIn("load", new)
        self.assertNotIn("store", new)
        self.assertIn("%r = add i64 %x, 5", new)
        self.assertTrue(parse_ok(new))

    def test_sroa_double_store(self):
        src = """define i64 @g(i64 %x) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  %v1 = load i64, ptr %p
  store i64 7, ptr %p
  %v2 = load i64, ptr %p
  %r = add i64 %v1, %v2
  ret i64 %r
}
"""
        new, n = self._run(src)
        self.assertEqual(n, 1)
        self.assertIn("%r = add i64 %x, 7", new)
        self.assertTrue(parse_ok(new))

    def test_refuse_escape_call(self):
        src = """define i64 @g(i64 %x) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  %q = call i64 @h(ptr %p)
  %v = load i64, ptr %p
  %r = add i64 %v, %q
  ret i64 %r
}
"""
        new, n = self._run(src)
        self.assertEqual((new, n), (src, 0))

    def test_refuse_escape_store_ptr(self):
        src = """define i64 @g(i64 %x, ptr %p2) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  store ptr %p, ptr %p2
  %v = load i64, ptr %p
  ret i64 %v
}
"""
        new, n = self._run(src)
        self.assertEqual((new, n), (src, 0))

    def test_refuse_uninit_load(self):
        src = """define i64 @g(i64 %x) {
entry:
  %p = alloca i64
  %v = load i64, ptr %p
  store i64 %x, ptr %p
  %r = add i64 %v, %x
  ret i64 %r
}
"""
        new, n = self._run(src)
        self.assertEqual((new, n), (src, 0))

    def test_refuse_type_mismatch(self):
        src = """define i32 @g(i64 %x) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
"""
        new, n = self._run(src)
        self.assertEqual((new, n), (src, 0))

    def test_gate_skip_aegis_mem_0(self):
        src = """define i64 @g(i64 %x) {
entry:
  %p = alloca i64
  store i64 %x, ptr %p
  %v = load i64, ptr %p
  ret i64 %v
}
"""
        with mock.patch.dict(os.environ, {"AEGIS_MEM": "0"}):
            new, n = mem_sym.sroa_pass(src)
        self.assertEqual((new, n), (src, 0))


_ACC_LOOP = """define i64 @loop(i64 %N, i64 %acc0) {
entry:
  br label %h

h:
  %i = phi i64 [ 0, %entry ], [ %inext, %h ]
  %acc = phi i64 [ %acc0, %entry ], [ %anext, %h ]
  %inext = add i64 %i, 1
  %anext = add i64 %acc, 5
  %c = icmp ult i64 %i, %N
  br i1 %c, label %h, label %exit
exit:
  ret i64 %acc
}
"""

_KERN_LOOP = """define i64 @pop(i64 %x) {
entry:
  br label %h

h:
  %xc = phi i64 [ %x, %entry ], [ %xn, %h ]
  %n = phi i64 [ 0, %entry ], [ %nn, %h ]
  %t = sub i64 %xc, 1
  %xn = and i64 %xc, %t
  %nn = add i64 %n, 1
  %c = icmp ne i64 %xc, 0
  br i1 %c, label %h, label %exit
exit:
  ret i64 %n
}
"""


def kern_count(x, w=64):
    n = 0
    while x:
        x &= (x - 1) & M64
        n += 1
    return n


def swar_count(x, w=64):
    top = (1 << w) - 1
    m55 = int("5" * (w // 4), 16)
    m33 = int("3" * (w // 4), 16)
    m0f = sum(0xF << (8 * i) for i in range(w // 8))
    x &= top
    t1 = x - ((x >> 1) & m55)
    t2 = (t1 & m33) + ((t1 >> 2) & m33)
    t3 = (t2 + (t2 >> 4)) & m0f
    t4 = t3 + (t3 >> 8)
    t5 = t4 + (t4 >> 16)
    t6 = (t5 + (t5 >> 32)) & top if w == 64 else t5 & top
    return t6 & 0x7F


class TestSymbolicLoops(unittest.TestCase):
    def test_acc_closed_form(self):
        gate = lambda: {"acc": True, "kern": False}  # noqa: E731
        new, n = ll_ast.fold_symbolic_loops(_ACC_LOOP, gate=gate)
        self.assertEqual(n, 1)
        self.assertNotIn("br label %h", new)
        self.assertIn("mul i64 %N, 5", new)
        self.assertTrue(parse_ok(new))
        rng = random.Random(5151)
        for _ in range(30):
            N = rng.randrange(0, 200)
            acc0 = rng.getrandbits(64)
            x, a = N, acc0
            while x:
                a = (a + 5) & M64
                x -= 1
            self.assertEqual(a, (acc0 + N * 5) & M64)

    def test_acc_without_gate_unchanged(self):
        new, n = ll_ast.fold_symbolic_loops(_ACC_LOOP)
        self.assertEqual(n, 0)
        self.assertEqual(new, _ACC_LOOP)

    def test_acc_refuse_slt(self):
        src = _ACC_LOOP.replace("icmp ult i64 %i, %N",
                                "icmp slt i64 %i, %N")
        gate = lambda: {"acc": True, "kern": True}  # noqa: E731
        new, n = ll_ast.fold_symbolic_loops(src, gate=gate)
        self.assertEqual((new, n), (src, 0))

    def test_acc_refuse_literal_bound(self):
        src = _ACC_LOOP.replace("icmp ult i64 %i, %N",
                                "icmp ult i64 %i, 10")
        gate = lambda: {"acc": True, "kern": True}  # noqa: E731
        new, n = ll_ast.fold_symbolic_loops(src, gate=gate)
        self.assertEqual((new, n), (src, 0))

    def test_kern_swar(self):
        gate = lambda: {"acc": False, "kern": True}  # noqa: E731
        new, n = ll_ast.fold_symbolic_loops(_KERN_LOOP, gate=gate)
        self.assertEqual(n, 1)
        self.assertNotIn("br label %h", new)
        self.assertIn("0x0101010101010101", new)
        self.assertTrue(parse_ok(new))
        self.assertNotIn("phi", new)

    def test_kern_without_gate_unchanged(self):
        new, n = ll_ast.fold_symbolic_loops(_KERN_LOOP)
        self.assertEqual((new, n), (_KERN_LOOP, 0))

    def test_swar_semantics_vs_kernighan(self):
        rng = random.Random(5252)
        for w in (32, 64):
            top = (1 << w) - 1
            for _ in range(1500):
                x = rng.getrandbits(w)
                self.assertEqual(swar_count(x, w), kern_count(x, w),
                                 f"x=0x{x:x} w={w}")
        for x in (0, 1, 2, 0xFF, 0x8000000000000000):
            self.assertEqual(swar_count(x & M64), kern_count(x & M64))

    def test_count_symbolic_loops(self):
        a, k = ll_ast.count_symbolic_loops(_ACC_LOOP)
        self.assertEqual((a, k), (1, 0))
        a, k = ll_ast.count_symbolic_loops(_KERN_LOOP)
        self.assertEqual((a, k), (0, 1))


class TestSLPWide(unittest.TestCase):
    def _sample(self, elem, lanes, align):
        L = [f"define i32 @f(ptr align {align} %p, {elem} %k) {{", "entry:"]
        for o in range(lanes):
            L.append(f"  %p{o} = getelementptr inbounds {elem}, "
                     f"ptr %p, i64 {o}")
        for o in range(lanes):
            L.append(f"  %a{o} = load {elem}, ptr %p{o}, align {align}")
        for o in range(lanes):
            L.append(f"  %r{o} = add {elem} %a{o}, %k")
        for o in range(lanes):
            L.append(f"  store {elem} %r{o}, ptr %p{o}, align {align}")
        L += ["  ret i32 0", "}"]
        return "\n".join(L) + "\n"

    def test_4xi32_preserved(self):
        gs = mem_vec.find_fusable_groups(self._sample("i32", 4, 16))
        self.assertEqual(len(gs), 1)
        g = gs[0]
        self.assertEqual(g["op"], "add")
        self.assertEqual(g["base"], "%p")
        self.assertEqual(g["lanes"], 4)
        self.assertEqual(g["elem"], "i32")

    def test_8xi32(self):
        gs = mem_vec.find_fusable_groups(self._sample("i32", 8, 32))
        self.assertEqual(len(gs), 1)
        self.assertEqual(gs[0]["lanes"], 8)
        self.assertEqual(gs[0]["align"], 32)
        out = mem_vec._render_group(gs[0], "mv1")
        self.assertTrue(any("<8 x i32>" in ln and "align 32" in ln
                            for ln in out))
        new, fused = mem_vec.vectorize_mem(self._sample("i32", 8, 32),
                                           certify=False)
        self.assertEqual(len(fused), 1)
        self.assertIn("load <8 x i32>, ptr %p, align 32", new)

    def test_16xi8(self):
        gs = mem_vec.find_fusable_groups(self._sample("i8", 16, 16))
        self.assertEqual(len(gs), 1)
        self.assertEqual(gs[0]["lanes"], 16)
        self.assertEqual(gs[0]["elem"], "i8")
        out = mem_vec._render_group(gs[0], "mv1")
        self.assertTrue(any("<16 x i8>" in ln for ln in out))

    def test_8xi32_align16_refused(self):
        gs = mem_vec.find_fusable_groups(self._sample("i32", 8, 16))
        self.assertEqual(gs, [])

    def test_kernel_lean_shapes(self):
        code = mem_vec._kernel_lean_code("add", "i32", 8)
        self.assertIn("theorem memvec_v8i32_add", code)
        self.assertIn("BitVec 256", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms memvec_v8i32_add", code)
        code = mem_vec._kernel_lean_code("xor", "i8", 16)
        self.assertIn("theorem memvec_v16i8_xor", code)
        self.assertIn("BitVec 128", code)
        self.assertIn("BitVec.extractLsb' 8 8", code)
        code = mem_vec._kernel_lean_code("sub", "i32", 4)
        self.assertIn("theorem memvec_sub", code)
        self.assertIn("BitVec 128", code)

    @unittest.skipUnless(HAVE_LEAN, "Lean absent")
    def test_certify_kernel_lean(self):
        self.assertTrue(mem_vec.certify_kernel("add", "i32", 8))
        self.assertTrue(mem_vec.certify_kernel("add", "i8", 16))

    @unittest.skipIf(HAVE_LEAN, "Lean présent")
    def test_certify_kernel_failclosed_without_lean(self):
        self.assertFalse(mem_vec.certify_kernel("add", "i32", 8))


class _FakeBzCtx:
    class K:
        BV_CONCAT = "concat"
        BV_EXTRACT = "extract"

    def __init__(self):
        self.tm = self

    def mk_bv_sort(self, w):
        return w

    def mk_bv_value(self, sort, s, base=10):
        return int(s, base)

    def mk_term(self, kind, args, idx):
        assert kind == self.K.BV_EXTRACT
        hi, lo = idx
        return (args[0] >> lo) & ((1 << (hi - lo + 1)) - 1)

    def mk(self, kind, args):
        assert kind == self.K.BV_CONCAT
        hi, lo = args
        assert 0 <= lo < (1 << 32)
        return (hi << 32) | lo

    def val(self, v):
        return int(v)

    def zero(self):
        return 0

    def one(self):
        return 1

    def and_(self, a, b):
        return a & b

    def or_(self, a, b):
        return a | b

    def xor(self, a, b):
        return a ^ b

    def add(self, a, b):
        return (a + b) & 0xFFFFFFFF

    def sub(self, a, b):
        return (a - b) & 0xFFFFFFFF

    def shr(self, a, b):
        return a >> b


def _ref_horizontal(op, a, b, c, width):
    n = width // 32
    la = [(a >> 32 * k) & M32 for k in range(n)]
    lb = [(b >> 32 * k) & M32 for k in range(n)]
    lc = [(c >> 32 * k) & M32 for k in range(n)]
    if op == "vhadd32":
        return sum((x + y) & M32 for x, y in zip(la, lb)) & M32
    if op == "vhxor32":
        r = 0
        for x, y in zip(la, lb):
            r ^= x ^ y
        return r
    r = 0
    for k in range(n):
        r |= (lb[k] if (lc[k] >> 31) else la[k]) << (32 * k)
    return r


class TestHorizontalSIMD(unittest.TestCase):
    OPS = ("vhadd32", "vhxor32", "vselect32")

    def test_differential(self):
        rng = random.Random(5353)
        for op in self.OPS:
            for width in (128, 256, 512):
                for _ in range(200):
                    a = rng.getrandbits(width)
                    b = rng.getrandbits(width)
                    c = rng.getrandbits(width)
                    got = ops_ext.ext_eval(op, a, b, c, 0, width)
                    want = _ref_horizontal(op, a, b, c, width)
                    self.assertEqual(got, want, f"{op} w={width}")
                    top = got >> 32 if width > 32 else 0
                    if op != "vselect32":
                        self.assertEqual(got >> 32, 0,
                                         "voies hautes à zéro")

    def test_invalid_widths_refused(self):
        for op in self.OPS:
            for w in (8, 16, 32, 64):
                with self.assertRaises(ValueError):
                    ops_ext.ext_eval(op, 1, 2, 3, 0, w)
            self.assertTrue(ir_mod.simd_width_ok(op, 128))
            self.assertTrue(ir_mod.simd_width_ok(op, 256))
            self.assertTrue(ir_mod.simd_width_ok(op, 512))
            self.assertFalse(ir_mod.simd_width_ok(op, 64))

    def test_in_ir_registry(self):
        for op in self.OPS:
            self.assertIn(op, ir_mod.OPS)
            self.assertIn(op, ir_mod.OP_ORDER)
            self.assertEqual(ir_mod.OP_ARITY[op],
                             3 if op == "vselect32" else 2)
            self.assertEqual(ir_mod.OP_COST[op], 1)
        self.assertIn("vhadd32", ir_mod.COMMUTATIVE_ALL)
        self.assertIn("vhxor32", ir_mod.COMMUTATIVE_ALL)
        self.assertNotIn("vselect32", ir_mod.COMMUTATIVE_ALL)

    def test_ir_eval_end_to_end(self):
        rng = random.Random(5454)
        for width in (128, 256, 512):
            a = rng.getrandbits(width)
            b = rng.getrandbits(width)
            c = rng.getrandbits(width)
            for op in self.OPS:
                got = ir_mod.ir_eval(op, a, b, c, width)
                self.assertEqual(got,
                                 _ref_horizontal(op, a, b, c, width))

    def test_ext_lean_shapes(self):
        for width in (128, 256, 512):
            code = ops_ext.ext_lean("vhadd32", "a", "b", "c", 0, width)
            self.assertIn("BitVec.zeroExtend", code)
            self.assertIn("BitVec.extractLsb' 0 32", code)
            code = ops_ext.ext_lean("vhxor32", "a", "b", "c", 0, width)
            self.assertIn("^^^", code)
            code = ops_ext.ext_lean("vselect32", "a", "b", "c", 0, width)
            self.assertIn("BitVec.extractLsb' 31 1", code)
            self.assertIn("(0 : BitVec 32)", code)

    def test_bz_equiv_horizontal_fake_ctx(self):
        ctx = _FakeBzCtx()
        rng = random.Random(5555)
        for op in ("vhadd32", "vhxor32"):
            for width in (128, 256, 512):
                for _ in range(60):
                    a = rng.getrandbits(width)
                    b = rng.getrandbits(width)
                    got = ops_ext.ext_bz_equiv(ctx, op, a, b, 0, 0, width)
                    want = _ref_horizontal(op, a, b, 0, width)
                    self.assertEqual(got & ((1 << width) - 1), want,
                                     f"{op} w={width}")

    def test_vselect32_bz_equiv_refused_in_synthesis(self):
        ctx = _FakeBzCtx()
        with self.assertRaises(ValueError):
            ops_ext.ext_bz(ctx, "vhadd32", 1, 2, 0, 0, 128)
        with self.assertRaises(ValueError):
            ops_ext.ext_bz(ctx, "vselect32", 1, 2, 3, 0, 128)

    def test_kb_exact_when_inputs_known(self):
        width = 128
        m = (1 << width) - 1
        kz = {0: m, 1: m, 2: m}
        rng = random.Random(5656)
        for op in self.OPS:
            a = rng.getrandbits(width)
            b = rng.getrandbits(width)
            c = rng.getrandbits(width)
            ko = {0: a, 1: b, 2: c}
            z, o = ops_ext.ext_kb(op, kz, ko, 0, 1, 2, width)
            v = ops_ext.ext_eval(op, a, b, c, 0, width)
            self.assertEqual(o, v)
            self.assertEqual(z, (~v) & m)

    def test_emit_c_rust_neon(self):
        def mkres(op, width):
            prog = ([("vhadd32", 0, 1, 0, 0)] if op == "vhadd32" else
                    [("vhxor32", 0, 1, 0, 0)] if op == "vhxor32" else
                    [("vselect32", 0, 1, 2, 0)])
            return {"status": "PROVED", "width": width, "prog": prog,
                    "consts": [], "lean": "x", "hypotheses": []}

        sel = {"vselect32": {128: "_mm_blendv_epi8",
                             256: "_mm256_blendv_epi8",
                             512: "_mm512_mask_blend_epi32("
                                  "_mm512_movepi32_mask"},
               "vhadd32": {128: "_mm_cvtsi32_si128",
                           256: "_mm256_insert_epi32",
                           512: "_mm512_mask_blend_epi32(1,"},
               "vhxor32": {128: "_mm_cvtsi32_si128",
                           256: "_mm256_insert_epi32",
                           512: "_mm512_mask_blend_epi32(1,"}}
        rsel = {"vhadd32": {128: "_mm_cvtsi32_si128(h)",
                            256: "_mm256_insert_epi32::<0>",
                            512: "_mm512_mask_blend_epi32(1,"},
                "vhxor32": {128: "_mm_cvtsi32_si128(h)",
                            256: "_mm256_insert_epi32::<0>",
                            512: "_mm512_mask_blend_epi32(1,"}}
        for op in self.OPS:
            for width in (128, 256, 512):
                cres = emit_simd.emit_simd_c(mkres(op, width), 3)
                rres = emit_simd.emit_simd_rust(mkres(op, width), 3)
                self.assertIn(sel[op][width], cres, f"{op} w={width}")
                want = rsel[op][width] if op != "vselect32" \
                    else sel[op][width]
                self.assertIn(want, rres, f"{op} w={width} rust")
            neon = emit_simd.emit_simd_rust(mkres(op, 128), 3)
            self.assertIn("aarch64", neon)
            want = {"vselect32": "vbslq_s32", "vhadd32": "vaddvq_s32",
                    "vhxor32": "vgetq_lane_s32"}[op]
            self.assertIn(want, neon)

    def test_emit_failclosed(self):
        prog = [("vhadd32", 0, 1, 0, 0)]
        res = {"status": "UNKNOWN", "width": 128, "prog": prog,
               "consts": [], "lean": "x", "hypotheses": []}
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_c(res, 3)
        res = {"status": "PROVED", "width": 64, "prog": prog,
               "consts": [], "lean": "x", "hypotheses": []}
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_c(res, 3)


if __name__ == "__main__":
    unittest.main()
