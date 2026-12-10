"""Tests V24 « Beyond Minotaur & Souper » :
  * const_mul récursif dans l'e-graph (expressions composées) ;
  * mca_cost : parsing llvm-mca mocké + repli fail-soft ;
  * SIMD 256 (AVX2) / 512 (AVX-512) : ir_eval, simd_width_ok fail-closed,
    émission intrinsics AVX2/AVX-512 ;
  * mem_vec : coalescing SLP (fusion + refus fail-closed) ;
  * redirection dynamique v13.<module> → aegis_bv.<module> ;
  * preuves Lean 4 réelles mul105/mul315 (non-régression heartbeats).

Aucun de ces accélérateurs n'affaiblit les oracles : chaque candidat reste
intégralement re-vérifié (diff_check + Bitwuzla + Lean 4) par le pipeline.
"""
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ir  # noqa: E402
from egraph import EGraph, extract, saturate, tree_to_prog  # noqa: E402
from frontend import parse_ll, scan_ll_blocks  # noqa: E402
import mca_cost  # noqa: E402
import mem_vec  # noqa: E402
from slicer import rewrite_ll_blocks  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

MCA_SUMMARY = """\
Analysis of assembly file 'a.s':
Total uOps: 6

Block RThroughput: 1.5

Timeline view:
...
Total Cycles: 7
"""


def _equiv_300(prog_a, consts_a, prog_b, consts_b, n_inputs, width, seed=42):
    """Différentiel 300 points (mêmes entrées, même masque)."""
    rng = random.Random(seed)
    mask = (1 << width) - 1
    for _ in range(300):
        pts = tuple(rng.getrandbits(min(width, 64)) for _ in range(n_inputs))
        pts = tuple(v & mask for v in pts)
        t = [pts + tuple(0 for _ in range(n_inputs, 2))]
        va = ir.prog_on_tests(prog_a, consts_a, n_inputs, t, width)[0]
        vb = ir.prog_on_tests(prog_b, consts_b, n_inputs, t, width)[0]
        if va != vb:
            return False
    return True


# ─────────────────────────── Partie 2.4 : const_mul récursif ──────────────

class TestEgraphConstMulRecursive(unittest.TestCase):
    def test_composite_mul45_add_mul73(self):
        # (x*45)+(y*73) : consts=[0,1,45,73] aux regs 2..5 (dests implicites
        # 6,7,8). La récursion e-graph doit réduire le coût 11 → 10.
        prog = [("mul", 0, 4, 0, 0), ("mul", 1, 5, 0, 0), ("add", 6, 7, 0, 0)]
        consts = [0, 1, 45, 73]
        self.assertEqual(ir.prog_cost(prog), 11)
        g = EGraph()
        g.from_ir(prog, consts, 2, width=64)
        saturate(g)
        root = g.find(2 + len(consts) + len(prog) - 1)
        p, c = tree_to_prog(extract(g, root), 2)
        self.assertLess(ir.prog_cost(p), 11)
        self.assertEqual(ir.prog_cost(p), 10)
        self.assertTrue(_equiv_300(prog, consts, p, c, 2, 64))

    def test_mul7_xor1_chain(self):
        # (x*7)^1 : consts=[0,1,7] aux regs 1..3 ; mul(0,3)→dest 4 ;
        # xor(4,2)→dest 5. Coût 6 → 3 (shl+sub+xor).
        prog = [("mul", 0, 3, 0, 0), ("xor", 4, 2, 0, 0)]
        consts = [0, 1, 7]
        self.assertEqual(ir.prog_cost(prog), 6)
        g = EGraph()
        g.from_ir(prog, consts, 1, width=64)
        saturate(g)
        root = g.find(1 + len(consts) + len(prog) - 1)
        p, c = tree_to_prog(extract(g, root), 1)
        self.assertEqual(ir.prog_cost(p), 3)
        self.assertTrue(_equiv_300(prog, consts, p, c, 1, 64))

    def test_identity_no_regression(self):
        # x*1 ne doit PAS être unionné avec une constante (correctif V24 :
        # coefficient 1 == multiplicande, jamais const 1).
        prog = [("mul", 0, 2, 0, 0)]
        consts = [0, 1]
        g = EGraph()
        g.from_ir(prog, consts, 1, width=64)
        saturate(g)
        root = g.find(1 + len(consts) + len(prog) - 1)
        p, c = tree_to_prog(extract(g, root), 1)
        self.assertTrue(_equiv_300(prog, consts, p, c, 1, 64))


# ─────────────────────────── Partie 1.1 : mca_cost ────────────────────────

class TestMcaCost(unittest.TestCase):
    def test_parse_mca_output_summary(self):
        met = mca_cost.parse_mca_output(MCA_SUMMARY)
        self.assertEqual(met, (1.5, 7, 6))

    def test_parse_mca_output_incomplete_fail_soft(self):
        self.assertIsNone(mca_cost.parse_mca_output("Total uOps: 3\n"))

    def test_mca_metrics_mocked(self):
        fake = subprocess.CompletedProcess(
            args=["llvm-mca"], returncode=0, stdout=MCA_SUMMARY, stderr="")
        with mock.patch.object(mca_cost.shutil, "which", return_value="/usr/bin/llvm-mca"), \
             mock.patch.object(mca_cost.subprocess, "run", return_value=fake), \
             mock.patch.dict(mca_cost._memo, clear=True):
            met = mca_cost.mca_metrics([("add", 0, 1, 0, 0)], [0, 1], 1, 64,
                                       "x86-64")
            self.assertEqual(met, (1.5, 7, 6))
            # mémo : second appel identique sans subprocess
            with mock.patch.object(mca_cost.subprocess, "run",
                                   side_effect=AssertionError("no call")):
                met2 = mca_cost.mca_metrics([("add", 0, 1, 0, 0)], [0, 1], 1,
                                            64, "x86-64")
            self.assertEqual(met2, (1.5, 7, 6))

    def test_mca_metrics_fail_soft_no_tool(self):
        with mock.patch.object(mca_cost.shutil, "which", return_value=None):
            self.assertIsNone(
                mca_cost.mca_metrics([("add", 0, 1, 0, 0)], [0, 1], 1, 64,
                                     "x86-64"))

    def test_rank_key_fn_fallback(self):
        keyfn = mca_cost.rank_key_fn(None, 1, 64)
        self.assertIsNone(keyfn)
        with mock.patch.object(mca_cost.shutil, "which", return_value=None):
            keyfn = mca_cost.rank_key_fn("x86-64", 1, 64)
            self.assertIsNotNone(keyfn)
            inf = float("inf")
            c1 = ("stage", [("add", 0, 1, 0, 0)], [0, 1], 1)
            c2 = ("stage", [("add", 0, 1, 0, 0), ("add", 2, 3, 0, 0)],
                  [0, 1], 2)
            self.assertEqual(keyfn(c1), (inf, inf, 1))
            self.assertEqual(keyfn(c2), (inf, inf, 2))
            self.assertLess(keyfn(c1), keyfn(c2))


# ─────────────────────────── Partie 1.2 : SIMD 256/512 ────────────────────

class TestSimdWide(unittest.TestCase):
    def test_widths_registered(self):
        self.assertIn(256, ir.WIDTHS)
        self.assertIn(512, ir.WIDTHS)

    def test_ir_eval_vadd32_256_lane_wise(self):
        # 8 voies 32 bits ; vérification lane-à-lane contre une référence.
        import struct
        rng = random.Random(7)
        a = rng.getrandbits(256)
        b = rng.getrandbits(256)
        got = ir.ir_eval("vadd32", a, b, 0, 256)
        for lane in range(8):
            la = (a >> (32 * lane)) & 0xFFFFFFFF
            lb = (b >> (32 * lane)) & 0xFFFFFFFF
            want = (la + lb) & 0xFFFFFFFF
            self.assertEqual((got >> (32 * lane)) & 0xFFFFFFFF, want)

    def test_ir_eval_vxor512(self):
        a, b = 0xA5 * (1 << 504) | 123, 0x5A * (1 << 504) | 321
        got = ir.ir_eval("vxor512", a, b, 0, 512)
        self.assertEqual(got, (a ^ b) & ((1 << 512) - 1))

    def test_simd_width_ok_fail_closed(self):
        self.assertTrue(ir.simd_width_ok("vxor256", 256))
        self.assertTrue(ir.simd_width_ok("vxor512", 512))
        self.assertTrue(ir.simd_width_ok("vadd32", 512))
        # refus : vxor128 hors de sa largeur exacte
        self.assertFalse(ir.simd_width_ok("vxor128", 256))
        self.assertFalse(ir.simd_width_ok("vxor256", 128))
        self.assertFalse(ir.simd_width_ok("vxor512", 256))
        # refus : ops scalaires aux largeurs vectorielles
        self.assertFalse(ir.simd_width_ok("add", 256))

    def test_emit_simd_256_avx2(self):
        res = {"status": "PROVED", "width": 256, "hypotheses": None,
               "lean": "theorem t : True := by trivial",
               "prog": [("vadd32", 0, 1, 0, 0)], "consts": [0, 1]}
        code = ir.__dict__  # sanity: ir importé
        from emit_simd import emit_simd_c
        out = emit_simd_c(res, 1)
        self.assertIn("_mm256_add_epi32", out)
        self.assertIn("__m256i", out)
        self.assertIn("AVX2", out)

    def test_emit_simd_512_avx512(self):
        from emit_simd import emit_simd_c
        res = {"status": "PROVED", "width": 512, "hypotheses": None,
               "lean": "theorem t : True := by trivial",
               "prog": [("vxor512", 0, 1, 0, 0)], "consts": [0, 1]}
        out = emit_simd_c(res, 1)
        self.assertIn("_mm512_xor", out)
        self.assertIn("__m512i", out)

    def test_emit_simd_fail_closed(self):
        from emit_simd import SimdEmitRefused, emit_simd_c
        # statut non PROVED
        with self.assertRaises(SimdEmitRefused):
            emit_simd_c({"status": "CANDIDATE", "width": 256,
                         "prog": [("vadd32", 0, 1, 0, 0)], "consts": [0, 1]}, 1)
        # op invalide à cette largeur (vxor128 @ 256)
        with self.assertRaises(SimdEmitRefused):
            emit_simd_c({"status": "PROVED", "width": 256,
                         "hypotheses": None, "lean": "t",
                         "prog": [("vxor128", 0, 1, 0, 0)],
                         "consts": [0, 1]}, 1)
        # largeur non SIMD
        with self.assertRaises(SimdEmitRefused):
            emit_simd_c({"status": "PROVED", "width": 64,
                         "hypotheses": None, "lean": "t",
                         "prog": [("add", 0, 1, 0, 0)], "consts": [0, 1]}, 1)


# ─────────────────────────── Partie 1.3 : mem_vec SLP ─────────────────────

SAMPLE_FUSE_LL = """\
define i32 @f(ptr align 16 %p, i32 %k) {
entry:
  %p0 = getelementptr inbounds i32, ptr %p, i64 0
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  %p2 = getelementptr inbounds i32, ptr %p, i64 2
  %p3 = getelementptr inbounds i32, ptr %p, i64 3
  %a0 = load i32, ptr %p0
  %a1 = load i32, ptr %p1
  %a2 = load i32, ptr %p2
  %a3 = load i32, ptr %p3
  %r0 = add i32 %a0, %k
  %r1 = add i32 %a1, %k
  %r2 = add i32 %a2, %k
  %r3 = add i32 %a3, %k
  store i32 %r0, ptr %p0
  store i32 %r1, ptr %p1
  store i32 %r2, ptr %p2
  store i32 %r3, ptr %p3
  ret i32 0
}
"""


class TestMemVec(unittest.TestCase):
    def test_fuse_contiguous_add(self):
        new, fused = mem_vec.vectorize_mem(SAMPLE_FUSE_LL, certify=False)
        self.assertEqual(fused, [("add", "%p")])
        self.assertIn("<4 x i32>", new)
        self.assertIn("shufflevector", new)

    def test_refuse_aliased_store_in_span(self):
        # store intermédiaire aliasant %p → refus fail-closed
        aliased = SAMPLE_FUSE_LL.replace(
            "  %r2 = add i32 %a2, %k\n",
            "  store i32 7, ptr %p2\n  %r2 = add i32 %a2, %k\n")
        _new, fused = mem_vec.vectorize_mem(aliased, certify=False)
        self.assertEqual(fused, [])

    def test_refuse_unaligned_base(self):
        unaligned = SAMPLE_FUSE_LL.replace("ptr align 16 %p", "ptr %p")
        _new, fused = mem_vec.vectorize_mem(unaligned, certify=False)
        self.assertEqual(fused, [])

    def test_refuse_foreign_instruction_in_span(self):
        foreign = SAMPLE_FUSE_LL.replace(
            "  %r2 = add i32 %a2, %k\n",
            "  %q = call i32 @external(i32 %a2)\n  %r2 = add i32 %q, %k\n")
        _new, fused = mem_vec.vectorize_mem(foreign, certify=False)
        self.assertEqual(fused, [])

    @unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
    def test_kernels_certified_lean(self):
        for op in ("sub", "add", "xor"):
            self.assertTrue(mem_vec.certify_kernel(op))

    def test_two_contiguous_groups_same_function(self):
        """2 groupes contigus distincts (%a puis %b) dans la MÊME fonction :
        les deux sont fusionnés, sans collision SSA (l'ancien `break`
        plafonnait à 1 groupe par (fonction, opcode) et le span global
        engloutissait les GEP de l'autre groupe)."""
        import re
        two = """define void @two(ptr align 16 %a, ptr align 16 %b, i32 %k) {
entry:
  %pa0 = getelementptr inbounds i32, ptr %a, i64 0
  %pa1 = getelementptr inbounds i32, ptr %a, i64 1
  %pa2 = getelementptr inbounds i32, ptr %a, i64 2
  %pa3 = getelementptr inbounds i32, ptr %a, i64 3
  %xa0 = load i32, ptr %pa0
  %xa1 = load i32, ptr %pa1
  %xa2 = load i32, ptr %pa2
  %xa3 = load i32, ptr %pa3
  %r0 = add i32 %xa0, %k
  %r1 = add i32 %xa1, %k
  %r2 = add i32 %xa2, %k
  %r3 = add i32 %xa3, %k
  store i32 %r0, ptr %pa0
  store i32 %r1, ptr %pa1
  store i32 %r2, ptr %pa2
  store i32 %r3, ptr %pa3
  %pb0 = getelementptr inbounds i32, ptr %b, i64 0
  %pb1 = getelementptr inbounds i32, ptr %b, i64 1
  %pb2 = getelementptr inbounds i32, ptr %b, i64 2
  %pb3 = getelementptr inbounds i32, ptr %b, i64 3
  %xb0 = load i32, ptr %pb0
  %xb1 = load i32, ptr %pb1
  %xb2 = load i32, ptr %pb2
  %xb3 = load i32, ptr %pb3
  %q0 = add i32 %xb0, %k
  %q1 = add i32 %xb1, %k
  %q2 = add i32 %xb2, %k
  %q3 = add i32 %xb3, %k
  store i32 %q0, ptr %pb0
  store i32 %q1, ptr %pb1
  store i32 %q2, ptr %pb2
  store i32 %q3, ptr %pb3
  ret void
}
"""
        groups = mem_vec.find_fusable_groups(two)
        self.assertEqual([g["base"] for g in groups], ["%a", "%b"])
        spans = sorted((g["start"], g["end"]) for g in groups)
        self.assertLess(spans[0][1], spans[1][0], "spans chevauchants")
        new, fused = mem_vec.vectorize_mem(two, certify=False)
        self.assertEqual(fused, [("add", "%a"), ("add", "%b")])
        self.assertEqual(new.count("load <4 x i32>"), 2)
        defs = re.findall(r"^\s*(%[\w.$-]+)\s*=", new, re.M)
        self.assertEqual([d for d in set(defs) if defs.count(d) > 1], [],
                         "collision SSA : registre défini deux fois")
        self.assertNotIn("getelementptr inbounds i32", new)


# ─────────────────────────── Partie 3.8 : redirection v13 ─────────────────

class TestV13DynamicRedirect(unittest.TestCase):
    def test_redirect_shares_module_object(self):
        sys.path.insert(0, ROOT)
        import v13.ir as via_v13
        import ir as flat
        self.assertIs(via_v13, flat)
        import v13.egraph as e13
        import egraph as flat_eg
        self.assertIs(e13, flat_eg)
        self.assertIs(sys.modules["v13.ir"], sys.modules["ir"])

    def test_redirect_fail_closed(self):
        sys.path.insert(0, ROOT)
        with self.assertRaises(ImportError):
            import v13.definitely_not_a_module  # noqa: F401

    def test_shims_removed(self):
        py = [f for f in os.listdir(os.path.join(ROOT, "v13"))
              if f.endswith(".py")]
        self.assertEqual(py, ["__init__.py"])


# ─────────────────────────── Partie 3.7 : Lean mul105 / mul315 ────────────

@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestLeanMul105Mul315(unittest.TestCase):
    def test_mul105_lean_ok(self):
        import const_mul
        from lean_judge import certify
        from ir import prog_to_lean
        prog, cconsts, _cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [105], 1, width=64)
        self.assertIsNotNone(prog)
        targ = prog_to_lean([("mul", 0, 1, 0, 0)], [105], 1, None, 64)
        cand = prog_to_lean(prog, cconsts, 1, None, 64)
        status, _info, _dt = certify("v24_mul105", targ, cand, 1, width=64)
        self.assertEqual(status, "OK")

    def test_mul315_lean_ok(self):
        import const_mul
        from lean_judge import certify
        from ir import prog_to_lean
        prog, cconsts, _cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [315], 1, width=64)
        self.assertIsNotNone(prog)
        targ = prog_to_lean([("mul", 0, 1, 0, 0)], [315], 1, None, 64)
        cand = prog_to_lean(prog, cconsts, 1, None, 64)
        status, _info, _dt = certify("v24_mul315", targ, cand, 1, width=64)
        self.assertEqual(status, "OK")


if __name__ == "__main__":
    unittest.main()
