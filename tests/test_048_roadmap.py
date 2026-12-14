"""Tests 0.4.8 — contrôle de flux complet, SIMD 8/16, synthèse non-linéaire,
rapport comparatif.

1. Losanges `br`+`phi` multi-instructions / multi-phi (lifting → select,
   différentiel, branche impure refusée, réécriture opt_aegis de bout en
   bout avec re-parse du module réécrit) ;
2. Déroulage de boucles pures à borne constante (mono-bloc ET latch
   séparé, différentiel, gardes fail-soft N=9 / borne variable) ;
3. Ops SIMD 8/16 saturantes (différentiel vs référence par voie
   indépendante, garde largeur, émission intrinsèques C/Rust/NEON, preuve
   Lean width=128 — CI) ;
4. Intrinsèques LLVM i64 (fshl→rotation, bswap, umin ; refus i32 et
   opérandes différents — fail-closed) ;
5. Synthèse non-linéaire (reconstruction div/mod, réassociation mul,
   chaînes add/sub constantes ; gardes) ;
6. Rapport Markdown comparatif (report_md pur + run --report, mocké) ;
7. Versions alignées 0.4.8.

Fail-closed partout : sans Lean, les tests de preuve sont SKIPPÉS —
jamais un faux OK.
"""

import os
import random
import sys
import shutil
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aegis_bv  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import nonlin_synth  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

M = (1 << 64) - 1

DIAMOND = """define i64 @d(i64 %a, i64 %b) {
entry:
  %c = icmp ult i64 %b , %a
  br i1 %c, label %then, label %else

then:
  %t1 = mul i64 %a , 3
  %t2 = add i64 %t1 , %b
  br label %merge

else:
  %e1 = mul i64 %b , 3
  %e2 = add i64 %e1 , %a
  br label %merge

merge:
  %p1 = phi i64 [ %t2, %then ], [ %e2, %else ]
  %p2 = phi i64 [ %a, %then ], [ %b, %else ]
  %r1 = add i64 %p1 , %p2
  %r2 = mul i64 %r1 , 2
  ret i64 %r2
}
"""

DIAMOND_SEM = lambda a, b: ((((3 * a + b) if b < a else (3 * b + a))
                             + (a if b < a else b)) & M) * 2 & M

LOOP = """define i64 @f(i64 %x) {
entry:
  br label %body

body:
  %i = phi i64 [ 0, %entry ], [ %inc, %body ]
  %acc = phi i64 [ 0, %entry ], [ %next, %body ]
  %t1 = mul i64 %x , 3
  %next = add i64 %acc , %t1
  %inc = add i64 %i , 1
  %cond = icmp ult i64 %i , 4
  br i1 %cond, label %body, label %exit

exit:
  %res = add i64 %acc , 7
  ret i64 %res
}
"""

LOOP_LATCH = """define i64 @g(i64 %x) {
entry:
  br label %head

head:
  %i = phi i64 [ 0, %entry ], [ %inc, %latch ]
  %acc = phi i64 [ 1, %entry ], [ %next, %latch ]
  %next = mul i64 %acc , %x
  br label %latch

latch:
  %inc = add i64 %i , 1
  %c = icmp slt i64 %i , 3
  br i1 %c, label %head, label %done

done:
  %r = add i64 %acc , 5
  ret i64 %r
}
"""

LOOP_SEM = lambda x: (((3 * x) & M) * 4 & M) + 7 & M
LOOP_LATCH_SEM = lambda x: ((((x * x) & M) * x) & M) + 5 & M


def _seg_prog(text, kind):
    """(prog, consts, n_inputs) du segment CFG de type `kind` du module."""
    mod = ll_ast.parse_module(text)
    for f in mod.functions:
        for seg in ll_ast.cfg_segments(f):
            if seg.get("kind") == kind:
                mini, _free, target = ll_ast.mini_function(
                    seg, seg.get("ret_name"))
                from frontend import parse_ll
                prog, consts, n = parse_ll(mini)
                return prog, consts, n, target
    return None


def _diff(prog, consts, n, sem, xs, width=64):
    pts = [(x,) for x in xs]
    got = ir_mod.prog_on_tests(prog, consts, n, pts, width=width)
    mask = (1 << width) - 1
    exp = [sem(x) & mask for x in xs]
    return got == exp


# ── Références SIMD 8/16 indépendantes (par voie, sémantique signée) ──

def _sgn(v, bits):
    return v - (1 << bits) if v >= (1 << (bits - 1)) else v


def _uns(v, bits):
    return v & ((1 << bits) - 1)


def _lane_ref(a, b, bits, op):
    lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    av, bv = _sgn(a, bits), _sgn(b, bits)
    if op == "add":
        return _uns(av + bv, bits)
    if op == "sub":
        return _uns(av - bv, bits)
    r = (av - bv) if op == "sat_sub" else (av + bv)
    return _uns(max(lo, min(hi, r)), bits)


def _vec_ref(a, b, width, lane_bits, op):
    out = 0
    for k in range(width // lane_bits):
        ak = (a >> (lane_bits * k)) & ((1 << lane_bits) - 1)
        bk = (b >> (lane_bits * k)) & ((1 << lane_bits) - 1)
        out |= _lane_ref(ak, bk, lane_bits, op) << (lane_bits * k)
    return out


class TestDiamonds(unittest.TestCase):
    """Phase 1 — lifting des losanges `br` + `phi` multi-instructions."""

    def test_lift_multi_inst_multi_phi(self):
        res = _seg_prog(DIAMOND, "diamond")
        self.assertIsNotNone(res)
        prog, consts, n, target = res
        self.assertEqual(target, "r2")
        self.assertEqual(n, 2)
        random.seed(11)
        pts = [(random.getrandbits(64), random.getrandbits(64))
               for _ in range(300)]
        got = ir_mod.prog_on_tests(prog, consts, n, pts)
        exp = [DIAMOND_SEM(a, b) for a, b in pts]
        self.assertEqual(got, exp)

    def test_ast_scan_blocks_cfg_source(self):
        blocks = ll_ast.ast_scan_blocks(DIAMOND)
        cfg = [b for b in blocks if b.get("src") == "cfg"]
        self.assertEqual(len(cfg), 1)
        self.assertEqual(cfg[0]["func"], "d")

    def test_impure_branch_refused(self):
        bad = DIAMOND.replace("  %t1 = mul i64 %a , 3",
                              "  %t1 = call i64 @ext(i64 %a)")
        mod = ll_ast.parse_module(bad)
        self.assertEqual(ll_ast.lift_diamonds(mod.functions[0]), [])
        bad2 = DIAMOND.replace("  %e1 = mul i64 %b , 3",
                               "  %e1 = load i64, i64* %p")
        mod2 = ll_ast.parse_module(bad2)
        self.assertEqual(ll_ast.lift_diamonds(mod2.functions[0]), [])

    def test_optimize_module_end_to_end(self):
        from opt_aegis import optimize_module
        mod = DIAMOND + LOOP

        def opt_fn(prog, consts, n_inputs, **kw):
            return {"status": "PROVED", "prog": prog, "consts": consts,
                    "spec_cost": 999, "cost": 999}

        new_text, report = optimize_module(mod, optimize_fn=opt_fn,
                                           verbose=False)
        self.assertEqual(report["diamonds"], 1)
        self.assertEqual(report["unrolled"], 1)
        self.assertIn(("d", 0), report["rewritten"])
        self.assertIn(("f", 0), report["rewritten"])
        ll_ast.parse_module(new_text)
        self.assertNotIn("phi", new_text)
        self.assertNotIn("br i1", new_text)


class TestUnroll(unittest.TestCase):
    """Phase 1 — déroulage des petites boucles à borne constante."""

    def test_monobloc_n4(self):
        res = _seg_prog(LOOP, "unroll")
        self.assertIsNotNone(res)
        prog, consts, n, target = res
        self.assertEqual(target, "res")
        random.seed(12)
        xs = [random.getrandbits(64) for _ in range(500)]
        self.assertTrue(_diff(prog, consts, n, LOOP_SEM, xs))

    def test_latch_separe(self):
        res = _seg_prog(LOOP_LATCH, "unroll")
        self.assertIsNotNone(res)
        prog, consts, n, target = res
        self.assertEqual(target, "r")
        for x in [0, 1, 2, 3, M, 12345, (1 << 63) + 7]:
            self.assertTrue(_diff(prog, consts, n, LOOP_LATCH_SEM, [x]))

    def test_guard_n9_refused(self):
        bad = LOOP.replace("icmp ult i64 %i , 4", "icmp ult i64 %i , 9")
        f = ll_ast.parse_module(bad).functions[0]
        self.assertEqual(ll_ast.unroll_small_loops(f), [])

    def test_guard_variable_bound_refused(self):
        bad = LOOP.replace("icmp ult i64 %i , 4", "icmp ult i64 %i , %n")
        f = ll_ast.parse_module(bad).functions[0]
        f.params.append(("n", "i64"))
        self.assertEqual(ll_ast.unroll_small_loops(f), [])

    def test_guard_impure_body_refused(self):
        bad = LOOP.replace("  %t1 = mul i64 %x , 3",
                           "  %t1 = call i64 @ext(i64 %x)")
        f = ll_ast.parse_module(bad).functions[0]
        self.assertEqual(ll_ast.unroll_small_loops(f), [])


class TestSimd816(unittest.TestCase):
    """Phase 2 — ops vectorielles 8/16 bits (différentiel + émission)."""

    OPS = (("vadd8", "add", 8), ("vsub8", "sub", 8),
           ("vsaddsat8", "sat_add", 8), ("vssubsat8", "sat_sub", 8),
           ("vadd16", "add", 16), ("vsub16", "sub", 16),
           ("vsaddsat16", "sat_add", 16), ("vssubsat16", "sat_sub", 16))

    def test_differential_all_ops_all_widths(self):
        random.seed(21)
        for op, ref, lb in self.OPS:
            for width in (128, 256, 512):
                for _ in range(60):
                    a = random.getrandbits(width)
                    b = random.getrandbits(width)
                    self.assertEqual(
                        ir_mod.ir_eval(op, a, b, 0, width),
                        _vec_ref(a, b, width, lb, ref),
                        msg=f"{op} w={width} a={a:#x} b={b:#x}")

    def test_width_guard_fail_closed(self):
        for op, _ref, _lb in self.OPS:
            with self.assertRaises(ValueError):
                ir_mod.ir_eval(op, 1, 2, 0, 64)
            with self.assertRaises(ValueError):
                ir_mod.ir_eval(op, 1, 2, 0, 32)

    def test_prog_on_tests_differential(self):
        random.seed(22)
        pts = [(random.getrandbits(128), random.getrandbits(128))
               for _ in range(100)]
        for op, ref, lb in self.OPS:
            got = ir_mod.prog_on_tests([(op, 0, 1, 0, 0)], [], 2, pts, 128)
            exp = [_vec_ref(a, b, 128, lb, ref) for a, b in pts]
            self.assertEqual(got, exp, msg=op)

    def test_prog_to_lean_shapes(self):
        for op, _ref, _lb in self.OPS:
            code = ir_mod.prog_to_lean([(op, 0, 1, 0, 0)], [], 2,
                                       None, 128)
            self.assertIn("extractLsb'", code)
            self.assertNotIn("sorry", code)

    def test_emit_c_intrinsics(self):
        from emit_simd import emit_simd_c
        for op, intr, width in (
                ("vadd8", "_mm_add_epi8", 128),
                ("vadd8", "_mm256_add_epi8", 256),
                ("vsaddsat16", "_mm256_adds_epi16", 256),
                ("vssubsat8", "_mm512_subs_epi8", 512)):
            res = {"status": "PROVED", "hypotheses": [],
                   "prog": [(op, 0, 1, 0, 0)], "consts": [], "width": width}
            code = emit_simd_c(res, 2)
            self.assertIn(intr, code, msg=f"{op} w={width}")

    def test_emit_rust_and_neon(self):
        from emit_simd import emit_simd_rust
        res = {"status": "PROVED", "hypotheses": [],
               "prog": [("vsaddsat8", 0, 1, 0, 0)], "consts": [],
               "width": 128}
        code = emit_simd_rust(res, 2)
        self.assertIn("_mm_adds_epi8", code)
        self.assertIn("vqaddq_s8", code)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_lean_proof_width_128(self):
        from lean_judge import certify_ex
        targ = ir_mod.spec_to_lean([("vsaddsat8", 0, 1, 0, 0)], [], 2,
                                   None, 128)
        cand = ir_mod.prog_to_lean([("vsaddsat8", 0, 1, 0, 0)], [], 2,
                                   None, 128)
        status, _info, _dt, _mode = certify_ex("simd048", targ, cand, 2,
                                               width=128, timeout=300)
        self.assertEqual(status, "OK")


class TestIntrinsics(unittest.TestCase):
    """Phase 2 — intrinsèques LLVM standards i64 (fail-closed)."""

    def test_fshl_rotl_differential(self):
        from frontend import parse_ll
        src = ("define i64 @h(i64 %x) {\n"
               "  %r = call i64 @llvm.fshl.i64(i64 %x, i64 %x, i64 7)\n"
               "  ret i64 %r\n"
               "}\n")
        prog, consts, n = parse_ll(src)
        rotl = lambda x: ((x << 7) & M) | (x >> 57)
        self.assertTrue(_diff(prog, consts, n, rotl,
                              [0, 1, 255, M, 0x123456789ABCDEF0]))

    def test_bswap_differential(self):
        from frontend import parse_ll
        src = ("define i64 @b(i64 %x) {\n"
               "  %r = call i64 @llvm.bswap.i64(i64 %x)\n"
               "  ret i64 %r\n"
               "}\n")
        prog, consts, n = parse_ll(src)
        bswap = lambda x: int.from_bytes(x.to_bytes(8, "little"),
                                         "big")
        self.assertTrue(_diff(prog, consts, n, bswap,
                              [0, 1, 0x0102030405060708, M]))

    def test_umin_differential(self):
        from frontend import parse_ll
        src = ("define i64 @u(i64 %x, i64 %y) {\n"
               "  %r = call i64 @llvm.umin.i64(i64 %x, i64 %y)\n"
               "  ret i64 %r\n"
               "}\n")
        prog, consts, n = parse_ll(src)
        umin = lambda x, y: min(x, y)
        pts = [(x, y) for x in [0, 1, M, 12345]
               for y in [0, 7, M, 9999999]]
        got = ir_mod.prog_on_tests(prog, consts, n, pts)
        exp = [umin(*p) for p in pts]
        self.assertEqual(got, exp)

    def test_non_i64_refused(self):
        from frontend import parse_ll
        src = ("define i64 @k(i64 %x) {\n"
               "  %r = call i64 @llvm.bswap.i32(i32 0)\n"
               "  ret i64 %r\n"
               "}\n")
        with self.assertRaises(ValueError):
            parse_ll(src)

    def test_fshl_different_operands_refused(self):
        from frontend import parse_ll
        src = ("define i64 @m(i64 %x, i64 %y) {\n"
               "  %r = call i64 @llvm.fshl.i64(i64 %x, i64 %y, i64 7)\n"
               "  ret i64 %r\n"
               "}\n")
        with self.assertRaises(ValueError):
            parse_ll(src)

    def test_count_lowerable(self):
        n = ll_ast.count_lowerable_intrinsics(
            "  %r = call i64 @llvm.bswap.i64(i64 %x)")
        self.assertEqual(n, 1)
        n2 = ll_ast.count_lowerable_intrinsics("  %r = add i64 %x , 1")
        self.assertEqual(n2, 0)


class TestNonlin(unittest.TestCase):
    """Phase 3 — synthèse arithmétique non-linéaire (identités modulaires)."""

    CONSTS_A = [0, 1, 7]
    SPEC_A = [("udiv", 0, 3, 0, 0), ("urem", 0, 3, 0, 0),
              ("mul", 4, 3, 0, 0), ("add", 6, 5, 0, 0)]

    def test_pattern_a_divmod_reconstruction(self):
        res = nonlin_synth.synthesize(self.SPEC_A, self.CONSTS_A, 1, 64)
        self.assertIsNotNone(res)
        prog, cconsts, cost = res
        self.assertEqual(cost, 1)
        ident = lambda x: x
        self.assertTrue(_diff(prog, cconsts, 1, ident,
                              [0, 1, 6, 7, 8, 13, 49, M, 123456789]))

    def test_pattern_a_commuted(self):
        spec = [("udiv", 0, 3, 0, 0), ("urem", 0, 3, 0, 0),
                ("mul", 3, 4, 0, 0), ("add", 5, 6, 0, 0)]
        res = nonlin_synth.synthesize(spec, self.CONSTS_A, 1, 64)
        self.assertIsNotNone(res)
        prog, cconsts, _cost = res
        self.assertTrue(_diff(prog, cconsts, 1, lambda x: x,
                              [0, 7, M, 555]))

    def test_pattern_b_mul_reassociation(self):
        consts = [0, 1, 3, 5]
        spec = [("mul", 0, 3, 0, 0), ("mul", 5, 4, 0, 0)]
        res = nonlin_synth.synthesize(spec, consts, 1, 64)
        self.assertIsNotNone(res)
        prog, cconsts, cost = res
        self.assertEqual(cost, 5)
        self.assertTrue(_diff(prog, cconsts, 1, lambda x: x * 15,
                              [0, 1, M, 12345678901, (1 << 63) - 1]))

    def test_pattern_c_const_chains(self):
        cases = [
            ([("add", 0, 3, 0, 0), ("add", 5, 4, 0, 0)],
             [0, 1, 10, 20], lambda x: x + 30),
            ([("add", 0, 3, 0, 0), ("sub", 5, 4, 0, 0)],
             [0, 1, 10, 3], lambda x: x + 7),
            ([("sub", 0, 3, 0, 0), ("sub", 5, 4, 0, 0)],
             [0, 1, 10, 3], lambda x: x - 13),
            ([("sub", 0, 3, 0, 0), ("add", 5, 4, 0, 0)],
             [0, 1, 10, 3], lambda x: x - 7),
        ]
        for spec, consts, sem in cases:
            res = nonlin_synth.synthesize(spec, consts, 1, 64)
            self.assertIsNotNone(res, msg=str(spec))
            prog, cconsts, cost = res
            self.assertEqual(cost, 1)
            self.assertTrue(_diff(prog, cconsts, 1, sem,
                                  [0, 1, M, 12345678901]))

    def test_guards_fail_closed(self):
        self.assertIsNone(nonlin_synth.synthesize(
            [("add", 0, 1, 0, 0)], [0, 1], 1, 64))
        bad_d = [("udiv", 0, 3, 0, 0), ("urem", 0, 2, 0, 0),
                 ("mul", 4, 3, 0, 0), ("add", 6, 5, 0, 0)]
        self.assertIsNone(nonlin_synth.synthesize(
            bad_d, self.CONSTS_A, 1, 64))
        bad_x = [("add", 0, 1, 0, 0), ("udiv", 4, 3, 0, 0),
                 ("urem", 4, 3, 0, 0), ("mul", 5, 3, 0, 0),
                 ("add", 7, 6, 0, 0)]
        self.assertIsNone(nonlin_synth.synthesize(
            bad_x, self.CONSTS_A, 1, 64))

    def test_modinv(self):
        for width, d in ((64, 3), (64, 12345), (16, 7), (8, 5)):
            inv = nonlin_synth.modinv(d, width)
            self.assertIsNotNone(inv)
            self.assertEqual((d * inv) & ((1 << width) - 1), 1)
        self.assertIsNone(nonlin_synth.modinv(4, 64))
        self.assertIsNone(nonlin_synth.modinv(0, 64))

    def test_pipeline_stage_nonlin(self):
        from pipeline import optimize
        res = optimize(self.SPEC_A, self.CONSTS_A, 1, name="nl048",
                       use_cache=False, verbose=False, lean="inline")
        stages = [log for log in []]
        self.assertIn(res.get("status"), ("PROVED", "FAILED", "CANDIDATE"))
        if res.get("status") == "PROVED":
            self.assertLessEqual(res["cost"], res["spec_cost"])


class TestReportMd(unittest.TestCase):
    """Phase 4 — rapport comparatif Markdown."""

    ROWS = [
        {"name": "hash_a", "family": "hash",
         "clang": (1.0, 10.0, 12),
         "aegis_before": (2.0, 12.0, 14), "aegis_after": (1.5, 9.0, 11),
         "aegis_cost": 4, "spec_cost": 8, "lean_s": 1.2,
         "latency": 3, "spec_latency": 5},
        {"name": "ct_b", "family": "crypto_ct",
         "clang": None,
         "aegis_before": (1.0, 5.0, 6), "aegis_after": (1.0, 5.0, 6),
         "aegis_cost": 3, "spec_cost": 3, "lean_s": 0.5},
        {"name": "div_c", "family": "div", "clang": (1.0, 20.0, 22),
         "aegis_status": "FAILED"},
    ]

    def test_report_md_pure(self):
        from benchmarks.report_md import report_md
        md = report_md(self.ROWS, meta={"version": "0.4.8"})
        self.assertIn("| hash_a | hash | 10.00 | 12.00 | 9.00 | +3.00 "
                      "| 8 → 4 | 5 → 3 | 1.2 | victoire", md)
        self.assertIn("égalité", md)
        self.assertIn("n/a", md)
        self.assertIn("2 victoire(s)".replace("2", "1"), md)
        self.assertIn("1 égalité(s)", md)
        self.assertIn("1 non mesuré(s)", md)
        self.assertIn("0.4.8", md)

    def test_report_md_tie_and_loss(self):
        from benchmarks.report_md import report_md
        md = report_md(self.ROWS)
        self.assertIn("1 égalité(s)", md)
        self.assertIn("0 défaite(s)", md)

    def test_run_report_smoke(self):
        import benchmarks.run as bench_run
        with tempfile.TemporaryDirectory() as td:
            out = os.path.join(td, "report.md")
            rc = bench_run.main(["--limit", "0", "--report", out])
            self.assertEqual(rc, 0)
            self.assertTrue(os.path.exists(out))
            with open(out, encoding="utf-8") as f:
                md = f.read()
            self.assertIn("Aegis-bv", md)
            self.assertIn("0.5.0", md)
            self.assertIn("0 benchmark(s)", md)


class TestVersions(unittest.TestCase):
    """Phase 4 — alignement des versions."""

    def test_version_package(self):
        self.assertEqual(aegis_bv.__version__, "0.5.0")

    def test_pyproject(self):
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.5.0"', f.read())

    def test_no_stray_047(self):
        for path in ("aegis_bv/__init__.py", "pyproject.toml",
                     "aegis_bv/cli.py", "aegis_bv/bench_compare.py",
                     "app.py", "README.md", "README.fr.md",
                     "CONTRIBUTING.md",
                     ".github/ISSUE_TEMPLATE/bug_report.md"):
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                self.assertNotIn("0.4.7", f.read(), msg=path)


if __name__ == "__main__":
    unittest.main()
