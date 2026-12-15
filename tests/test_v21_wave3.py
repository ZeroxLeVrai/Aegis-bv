"""Tests V21.3 — ops étendues, découverte lut3/SWAR, export SIMD,
preuves conditionnelles, optimalité scopée, rulepack."""
import os
import random
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import (MASK128, ir_eval, parse_spec_ir, prog_on_tests,  # noqa: E402
                prog_to_lean)
from ops_ext import (lut3_eval, pmaddwd_eval, vpmovmskb_eval,  # noqa: E402
                     ext_eval, ext_lean)
import emit_simd  # noqa: E402
import optimal  # noqa: E402
import llvm_flags  # noqa: E402
import lut3_synth  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
try:
    import bitwuzla  # noqa: F401
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False


class TestExtSemantics(unittest.TestCase):
    def test_lut3_synth_rejects_nonconstant_shift_register(self):
        with self.assertRaises(ValueError):
            lut3_synth._eval_at([("shl", 0, 0, 0, 0)], [], 1, [1], 64)

    def test_lut3_matches_minterm_reference(self):
        rng = random.Random(7)
        for imm in (0x00, 0xFF, 0xF0, 0xCC, 0xAA, 0x96, 0x69, 0x1E):
            for _ in range(20):
                a, b, c = (rng.getrandbits(128) for _ in range(3))
                ref = 0
                for i in range(128):
                    k = (((a >> i) & 1) << 2) | (((b >> i) & 1) << 1) | ((c >> i) & 1)
                    ref |= ((imm >> k) & 1) << i
                self.assertEqual(lut3_eval(a, b, c, imm), ref, msg=f"imm={imm}")

    def test_lut3_projections(self):
        rng = random.Random(1)
        a, b, c = (rng.getrandbits(128) for _ in range(3))
        self.assertEqual(lut3_eval(a, b, c, 0xF0), a)
        self.assertEqual(lut3_eval(a, b, c, 0xCC), b)
        self.assertEqual(lut3_eval(a, b, c, 0xAA), c)
        self.assertEqual(lut3_eval(a, b, c, 0x00), 0)
        self.assertEqual(lut3_eval(a, b, c, 0xFF), MASK128)

    def test_pmaddwd_lane_reference(self):
        rng = random.Random(2)
        for _ in range(50):
            a, b = rng.getrandbits(128), rng.getrandbits(128)
            ref = 0
            for k in range(4):
                def s(v, o):
                    x = (v >> o) & 0xFFFF
                    return x - 0x10000 if x >= 0x8000 else x
                o = 32 * k
                v = s(a, o) * s(b, o) + s(a, o + 16) * s(b, o + 16)
                ref |= (v & 0xFFFFFFFF) << o
            self.assertEqual(pmaddwd_eval(a, b), ref)

    def test_vpmovmskb_reference(self):
        rng = random.Random(3)
        for _ in range(50):
            a = rng.getrandbits(128)
            ref = sum(((a >> (8 * i + 7)) & 1) << i for i in range(16))
            self.assertEqual(vpmovmskb_eval(a), ref)

    def test_ext_rejected_outside_128(self):
        with self.assertRaises(ValueError):
            ext_eval("lut3", 1, 2, 3, 0xF0, 64)

    def test_ir_roundtrip_uses_amt_as_imm(self):
        prog = [("lut3", 0, 1, 2, 0x96)]
        consts = [0, 1, 0xFF]
        rng = random.Random(4)
        pts = [(rng.getrandbits(128), rng.getrandbits(128)) for _ in range(8)]
        got = prog_on_tests(prog, consts, 2, pts, 128)
        self.assertEqual(len(got), 8)
        self.assertIn("&&&", prog_to_lean(prog, consts, 2, width=128))


@unittest.skipUnless(HAVE_LEAN, "lean indisponible")
class TestLut3LeanProof(unittest.TestCase):
    def test_and_or_tree_compresses_to_lut3(self):
        from lean_judge import build_lean, run_lean
        # (x & y) | (~x & m)  →  lut3(x, y, m, 0xCA)
        consts = [0, 1, MASK128]
        spec = parse_spec_ir("and:0,1;xor:0,4;and:6,3;or:5,7")
        cand = [("lut3", 0, 1, 3, 0xCA)]
        code = build_lean("v21_lut3",
                          prog_to_lean(spec, consts, 2, width=128),
                          prog_to_lean(cand, [0, 1, MASK128], 2, width=128),
                          2, width=128)
        d = tempfile.mkdtemp(prefix="v21_lut3_")
        st, info, _ = run_lean(code, os.path.join(d, "t.lean"), 2, timeout=300)
        self.assertEqual(st, "OK", msg=str(info)[-400:])


class TestSimdEmitFailClosed(unittest.TestCase):
    RES = {"status": "PROVED", "prog": [("vadd32", 0, 1, 0, 0)],
           "consts": [0, 1], "width": 128, "lean": "thm"}

    def test_refuses_non_proved(self):
        for st in ("CANDIDATE", "FAILED", "CACHED", "UNKNOWN"):
            r = dict(self.RES, status=st)
            with self.assertRaises(emit_simd.SimdEmitRefused, msg=st):
                emit_simd.emit_simd_c(r, 2)

    def test_refuses_conditional_proof(self):
        r = dict(self.RES, hypotheses=["nsw"])
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_rust(r, 2)

    def test_intrinsics_present(self):
        self.assertIn("_mm_add_epi32", emit_simd.emit_simd_c(self.RES, 2))
        self.assertIn("std::arch", emit_simd.emit_simd_rust(self.RES, 2))

    def test_refusal_writes_nothing(self):
        d = tempfile.mkdtemp(prefix="v21_simd_")
        p = os.path.join(d, "out.c")
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.write_simd(dict(self.RES, status="FAILED"), p, "c", 2)
        self.assertFalse(os.path.exists(p))


class TestOptimalityHonesty(unittest.TestCase):
    def test_never_absolute_status(self):
        with mock.patch.object(optimal, "_run_exhaustive",
                               return_value={"status": "EXHAUSTED_NO_CANDIDATE",
                                             "consumed": 10, "returncode": 0}):
            st, cert = optimal.prove_optimal_in_space(
                parse_spec_ir("add:0,0"), [0, 1], 1, 2, node_budget=1000)
        self.assertEqual(st, "PROVED_OPTIMAL_IN_SPACE")
        self.assertNotEqual(st, "PROVED_OPTIMAL")
        self.assertIn("scope", cert)
        self.assertIsNone(cert["lrat"])

    def test_lrat_external_fail_closed(self):
        """Plomberie LRAT : sans checker ni fichier → NO_CHECKER ; avec un
        faux checker → OK (0) / REJECTED (≠0). Jamais de renforcement
        silencieux d'un statut."""
        self.assertEqual(optimal.check_lrat_external("/nonexistent.lean"),
                         ("NO_CHECKER", None))
        with tempfile.NamedTemporaryFile(suffix=".lrat", delete=False) as f:
            f.write(b"fake lrat\n")
            lpath = f.name
        try:
            with mock.patch.object(optimal.shutil, "which",
                                   return_value="/fake/lrat-check"), \
                    mock.patch.object(optimal.subprocess, "run",
                                      return_value=mock.Mock(
                                          returncode=0, stdout="ok",
                                          stderr="")):
                self.assertEqual(optimal.check_lrat_external(lpath)[0],
                                 "LRAT_CHECKED")
            with mock.patch.object(optimal.shutil, "which",
                                   return_value="/fake/lrat-check"), \
                    mock.patch.object(optimal.subprocess, "run",
                                      return_value=mock.Mock(
                                          returncode=1, stdout="",
                                          stderr="bad proof")):
                st, out = optimal.check_lrat_external(lpath)
                self.assertEqual(st, "LRAT_REJECTED")
                self.assertIn("bad proof", out)
            with mock.patch.object(optimal.shutil, "which",
                                   return_value=None):
                self.assertEqual(optimal.check_lrat_external(lpath),
                                 ("NO_CHECKER", None))
        finally:
            os.unlink(lpath)

    def test_budget_exhausted_is_not_optimal(self):
        with mock.patch.object(optimal, "_run_exhaustive",
                               return_value={"status": "BUDGET_EXHAUSTED",
                                             "consumed": 1000, "returncode": 0}):
            st, _ = optimal.prove_optimal_in_space(
                parse_spec_ir("add:0,0"), [0, 1], 1, 2, node_budget=1000)
        self.assertEqual(st, "BUDGET_EXHAUSTED")

    def test_timeout_is_not_unsat(self):
        with mock.patch.object(optimal, "_run_exhaustive",
                               return_value={"status": "TIMEOUT",
                                             "consumed": None, "returncode": 0}):
            st, _ = optimal.prove_optimal_in_space(
                parse_spec_ir("add:0,0"), [0, 1], 1, 2, node_budget=1000)
        self.assertEqual(st, "TIMEOUT")

    def test_lrat_absent_checker_never_upgrades(self):
        st, _ = optimal.check_lrat_external("/nonexistent.lrat", checker=None)
        self.assertEqual(st, "NO_CHECKER")


class TestLlvmFlags(unittest.TestCase):
    def test_flags_extracted_and_stripped(self):
        txt = "  %a = add nsw i64 %x, 1\n  ret i64 %a\n"
        out, hyps = llvm_flags.extract_flags(txt)
        self.assertNotIn("nsw", out)
        self.assertEqual(len(hyps), 1)
        self.assertEqual(hyps[0]["flags"], ["nsw"])

    def test_conditional_theorem_has_binder(self):
        code = llvm_flags.build_conditional_lean(
            "t", "x", "x", 1,
            [{"op": "add", "flags": ["nsw"], "lhs": "x",
              "rhs": "(1 : BitVec 64)", "res": "(x + (1 : BitVec 64))"}])
        self.assertIn("(h0 :", code)
        self.assertIn("bv_decide", code)

    def test_impure_diamond_not_rewritten(self):
        txt = ("  br i1 %c, label %T, label %F\n"
               "T:\n  %a = call i64 @g(i64 %x)\n  br label %J\n"
               "F:\n  %b = add i64 %x, 1\n  br label %J\n"
               "J:\n  %r = phi i64 [ %a, %T ], [ %b, %F ]\n")
        out, n = llvm_flags.rewrite_diamonds(txt)
        self.assertEqual(n, 0)


class TestLut3MultiStatementTree(unittest.TestCase):
    """V22.2 — propose_lut3 compresse les arbres multi-instructions : les
    registres TEMPORAIRES (r >= n_base) ne comptent plus comme feuilles."""

    def _pts(self, n=32, seed=42):
        rng = random.Random(seed)
        return [(rng.getrandbits(128), rng.getrandbits(128),
                 rng.getrandbits(128)) for _ in range(n)]

    def test_tree_with_temporary_compresses_to_lut3(self):
        from lut3_synth import propose_lut3
        consts = [0, 1]
        n_base = 3 + len(consts)
        # (x & y) ^ z : deux instructions, feuilles de base {0, 1, 2} et un
        # temporaire (ancien code : 4 feuilles -> rejet ; nouveau : cost 1).
        spec = [("and", 0, 1, 0, 0), ("xor", n_base, 2, 0, 0)]
        res = propose_lut3(spec, consts, 3, width=128)
        self.assertIsNotNone(res)
        prog, c2, cost = res
        self.assertEqual(cost, 1)
        self.assertEqual(len(prog), 1)
        self.assertEqual(prog, [("lut3", 0, 1, 2, 106)])  # (x&y)^z
        pts = self._pts()
        self.assertEqual(prog_on_tests(prog, c2, 3, pts, 128),
                         prog_on_tests(spec, consts, 3, pts, 128))

    def test_two_leaf_tree_still_rejected(self):
        from lut3_synth import propose_lut3
        spec = [("and", 0, 1, 0, 0)]
        self.assertIsNone(propose_lut3(spec, [0, 1], 2, width=128))

    def test_four_leaf_tree_still_rejected(self):
        from lut3_synth import propose_lut3
        n_base = 4 + 2
        spec = [("and", 0, 1, 0, 0), ("or", 2, 3, 0, 0),
                ("xor", n_base, n_base + 1, 0, 0)]
        self.assertIsNone(propose_lut3(spec, [0, 1], 4, width=128))

    def test_const_leaf_mux_compresses_to_lut3(self):
        """V23 — feuilles constantes : MASK128 est absorbé dans l'imm du
        lut3 (seul le bit k sondé compte), le trio (x, y, 1) suffit :
        mux = (x & y) | ((x ^ y) & ~MASK?) …  arbre and:0,1 ; xor:0,4 ;
        and:6,3 ; or:5,7 avec consts [0, 1, MASK128] → coût 1."""
        from lut3_synth import propose_lut3
        consts = [0, 1, MASK128]
        spec = parse_spec_ir("and:0,1;xor:0,4;and:6,3;or:5,7")
        res = propose_lut3(spec, consts, 2, width=128)
        self.assertIsNotNone(res)
        prog, c2, cost = res
        self.assertEqual(cost, 1)
        self.assertEqual(len(prog), 1)
        self.assertEqual(prog[0][:4], ("lut3", 0, 1, 3))
        rng = random.Random(1234)
        pts = [(rng.getrandbits(128), rng.getrandbits(128))
               for _ in range(64)]
        pts += [(0, 0), (0, MASK128), (MASK128, 0), (MASK128, MASK128),
                (0, 1), (1, 0), (1, 1)]
        self.assertEqual(prog_on_tests(prog, c2, 2, pts, 128),
                         prog_on_tests(spec, consts, 2, pts, 128))


if __name__ == "__main__":
    unittest.main()
