"""Tests 0.4.4 — minimalité prouvée automatique, opt-aegis (--llvm-pass),
sémantique LLVM étendue (disjoint/samesign/trunc/shl/udiv), synthèse SIMD
(vpcmpgtb, réseaux de permutation d'octets) et preuve paramétrique
automatique ∀ (w : Nat).

Fail-closed partout : aucun statut n'est promu sans preuve réelle, les
réécritures ne touchent que des blocs PROVED, et `opt -passes=verify`
absent est signalé honnêtement (SKIP_NO_OPT), jamais converti en succès."""

import os
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import i18n  # noqa: E402
import llvm_flags  # noqa: E402
import pipeline  # noqa: E402
from ir import ir_eval, simd_width_ok  # noqa: E402
from lut3_synth import (_SHUFFLE_NETS, _pshufb_perm_mask,  # noqa: E402
                        propose_cmp_mask)
from ops_ext import vpcmpgtb_eval  # noqa: E402


class TestMinimalityMessages(unittest.TestCase):
    def test_locale_keys_exist_fr_en(self):
        for lang in ("fr", "en"):
            strings = i18n._load_locale(lang) if hasattr(
                i18n, "_load_locale") else None
            if strings is None:
                continue
            for key in ("cli.minimality_proved_lb",
                        "cli.minimality_proved_space"):
                self.assertIn(key, strings)

    def test_cli_prints_proved_lb_message(self):
        import inspect
        import cli
        src = inspect.getsource(cli)
        self.assertIn('minimality_proved_lb', src)
        self.assertIn('minimality_proved_space', src)
        self.assertIn('res.get("minimality")', src)

    def test_fr_strings_content(self):
        import json
        with open(os.path.join(ROOT, "aegis_bv", "locales", "fr", "strings.json"),
                  encoding="utf-8") as f:
            strings = json.load(f)
        self.assertIn("borne inférieure mathématique",
                      strings["cli.minimality_proved_lb"])
        self.assertIn("coût < C",
                      strings["cli.minimality_proved_space"])


class TestLlvmFlagsExtended(unittest.TestCase):
    def test_or_disjoint_extracted_with_operands(self):
        out, hyps = llvm_flags.extract_flags(
            "  %r = or disjoint i64 %x, %y\n  ret i64 %r\n")
        self.assertNotIn("disjoint", out)
        self.assertEqual(hyps[0]["op"], "or")
        self.assertEqual(hyps[0]["lhs"], "x")
        self.assertEqual(hyps[0]["rhs"], "y")
        self.assertEqual(hyps[0]["res"], "(x ||| y)")

    def test_trunc_nuw_extracted_with_widths(self):
        _out, hyps = llvm_flags.extract_flags(
            "  %r = trunc nuw i64 %x to i32\n")
        self.assertEqual(hyps[0]["op"], "trunc")
        self.assertEqual(hyps[0]["w2"], 32)
        self.assertEqual(hyps[0]["w"], 64)

    def test_shl_nsw_extracted_with_amt(self):
        _out, hyps = llvm_flags.extract_flags("  %r = shl nsw i64 %x, 3\n")
        self.assertEqual(hyps[0].get("amt"), 3)

    def test_conditional_lean_new_binders(self):
        code = llvm_flags.build_conditional_lean(
            "t", "x", "x", 1, [
                {"op": "or", "flags": ["disjoint"], "lhs": "x",
                 "rhs": "y", "res": "(x ||| y)"},
                {"op": "trunc", "flags": ["nuw"], "lhs": "x", "w2": 32},
                {"op": "udiv", "flags": ["exact"], "lhs": "x", "rhs": "y",
                 "res": "(x / y)"},
                {"op": "shl", "flags": ["nsw"], "lhs": "x", "rhs": "2",
                 "amt": 2, "res": "(x <<< 2)"},
                {"op": "shl", "flags": ["nuw"], "lhs": "x", "rhs": "4",
                 "amt": 4, "res": "(x <<< 4)"},
                {"op": "trunc", "flags": ["nsw"], "lhs": "x", "w2": 33},
            ])
        self.assertIn("((x) &&& (y)) = (0 : BitVec 64)", code)
        self.assertIn("((x) >>> 32) = (0 : BitVec 64)", code)
        self.assertIn("((x) % (y)) = (0 : BitVec 64)", code)
        self.assertIn("∨", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms t", code)

    def test_unmodeled_flag_raises(self):
        with self.assertRaises(ValueError):
            llvm_flags.build_conditional_lean(
                "t", "x", "x", 1,
                [{"op": "add", "flags": ["frob"], "lhs": "x",
                  "rhs": "y", "res": "(x + y)"}])

    def test_samesign_rewrites_to_signed(self):
        out, n = llvm_flags.rewrite_samesign(
            "  %a = icmp samesign ult i64 %x, %y\n"
            "  %b = icmp samesign ule i64 %x, %y\n"
            "  %c = icmp samesign ugt i64 %x, %y\n"
            "  %d = icmp samesign uge i64 %x, %y\n")
        self.assertEqual(n, 4)
        self.assertIn("slt", out)
        self.assertIn("sle", out)
        self.assertIn("sgt", out)
        self.assertIn("sge", out)
        self.assertNotIn("samesign", out)

    def test_samesign_absent_noop(self):
        out, n = llvm_flags.rewrite_samesign(
            "  %a = icmp ult i64 %x, %y\n")
        self.assertEqual(n, 0)
        self.assertIn("icmp ult", out)

    def test_preprocess_ll_combines_counts(self):
        text = ("  br i1 %c, label %T, label %F\n"
                "T:\n  %a = add i64 %x, 1\n  br label %J\n"
                "F:\n  %b = add i64 %x, 2\n  br label %J\n"
                "J:\n  %r = phi i64 [ %a, %T ], [ %b, %F ]\n"
                "  %s = icmp samesign ult i64 %r, %x\n")
        out, hyps, nd = llvm_flags.preprocess_ll(text)
        self.assertEqual(nd, 2)
        self.assertNotIn("phi i64", out)
        self.assertNotIn("samesign", out)

    def test_diamond_positive_rewrite(self):
        out, n = llvm_flags.rewrite_diamonds(
            "  br i1 %c, label %T, label %F\n"
            "T:\n  %a = add i64 %x, 1\n  br label %J\n"
            "F:\n  %b = add i64 %x, 2\n  br label %J\n"
            "J:\n  %r = phi i64 [ %a, %T ], [ %b, %F ]\n")
        self.assertEqual(n, 1)
        self.assertIn("select i1 %c, i64 %a, i64 %b", out)


class TestVpcmpgtb(unittest.TestCase):
    def test_eval_matches_reference(self):
        import random
        rng = random.Random(7)
        for _ in range(300):
            a = rng.getrandbits(128)
            b = rng.getrandbits(128)
            ref = 0
            for i in range(16):
                x = (a >> (8 * i)) & 0xFF
                y = (b >> (8 * i)) & 0xFF
                xs = x - 0x100 if x >= 0x80 else x
                ys = y - 0x100 if y >= 0x80 else y
                if xs > ys:
                    ref |= 0xFF << (8 * i)
            self.assertEqual(vpcmpgtb_eval(a, b), ref)

    def test_width_gate_128_only(self):
        self.assertTrue(simd_width_ok("vpcmpgtb", 128))
        self.assertFalse(simd_width_ok("vpcmpgtb", 256))
        with self.assertRaises(ValueError):
            ir_eval("vpcmpgtb", 1, 2, 0, 256)

    def test_lean_emission_bit_blastable(self):
        from ops_ext import ext_lean
        e = ext_lean("vpcmpgtb", "x", "y", "0", 0)
        self.assertIn("extractLsb'", e)
        self.assertIn("zeroExtend 9", e)
        self.assertNotIn("sorry", e)

    def test_emit_simd_c_and_rust(self):
        from emit_simd import emit_simd_c, emit_simd_rust
        res = {"status": "PROVED", "width": 128, "hypotheses": [],
               "lean": "theorem t : True := trivial",
               "prog": [("vpcmpgtb", 0, 1, 0, 0), ("vpmovmskb", 2, 0, 0, 0)],
               "consts": [0, 1]}
        c = emit_simd_c(res, 2, name="cmp_mask")
        rust = emit_simd_rust(res, 2, name="cmp_mask")
        self.assertIn("_mm_cmpgt_epi8", c)
        self.assertIn("_mm_movemask_epi8", c)
        self.assertIn("_mm_cmpgt_epi8", rust)

    def test_emit_refused_without_proof(self):
        from emit_simd import SimdEmitRefused, emit_simd_c
        with self.assertRaises(SimdEmitRefused):
            emit_simd_c({"status": "CANDIDATE", "width": 128,
                         "prog": [("vpcmpgtb", 0, 1, 0, 0)],
                         "consts": [0, 1]}, 2)


class TestShuffleNetworks(unittest.TestCase):
    def test_reverse_mask_reverses_bytes(self):
        mask = _pshufb_perm_mask(_SHUFFLE_NETS[0][1], 1)
        x = 0x00112233445566778899aabbccddeeff
        self.assertEqual(ir_eval("vpshufb", x, mask, 0, 128),
                         0xffeeddccbbaa99887766554433221100)

    def test_swap16_mask_swaps_adjacent_bytes(self):
        mask = _pshufb_perm_mask(_SHUFFLE_NETS[1][1], 1)
        x = 0x00112233445566778899aabbccddeeff
        want = sum(((x >> (8 * (i ^ 1))) & 0xFF) << (8 * i) for i in range(16))
        self.assertEqual(ir_eval("vpshufb", x, mask, 0, 128), want)

    def test_masks_replicate_per_lane_256(self):
        for _name, perm in _SHUFFLE_NETS:
            mask = _pshufb_perm_mask(perm, 2)
            lo = mask & ((1 << 128) - 1)
            hi = (mask >> 128) & ((1 << 128) - 1)
            self.assertEqual(lo, hi)

    def test_propose_cmp_mask_detects_pattern(self):
        spec = [("vpcmpgtb", 0, 1, 0, 0), ("vpmovmskb", 2, 0, 0, 0)]
        res = propose_cmp_mask(spec, [0, 1], 2, width=128)
        self.assertIsNotNone(res)
        prog, cconsts, cost = res
        self.assertEqual(prog[-1][0], "vpmovmskb")
        self.assertEqual(cost, 2)

    def test_propose_cmp_mask_rejects_unrelated(self):
        self.assertIsNone(
            propose_cmp_mask([("add", 0, 1, 0, 0)], [0, 1], 2, width=128))
        self.assertIsNone(
            propose_cmp_mask([("add", 0, 1, 0, 0)], [0, 1], 2, width=256))

    def test_pipeline_wires_propose_cmp_mask(self):
        import inspect
        src = inspect.getsource(pipeline)
        self.assertIn("propose_cmp_mask", src)


class TestOptAegis(unittest.TestCase):
    MODULE = (
        "define i64 @f(i64 %a, i64 %b) {\n"
        "entry:\n"
        "  %s = add i64 %a, %b\n"
        "  %t = xor i64 %s, %s\n"
        "  ret i64 %t\n"
        "}\n"
        "\n"
        "define i64 @g(ptr %p, i64 %i) {\n"
        "entry:\n"
        "  %q = getelementptr i64, ptr %p, i64 %i\n"
        "  %v = load i64, ptr %q\n"
        "  %w = add i64 %v, 1\n"
        "  store i64 %w, ptr %q\n"
        "  ret i64 %w\n"
        "}\n")

    def test_llvm_verify_skip_without_opt(self):
        from opt_aegis import llvm_verify
        with mock.patch("shutil.which", return_value=None):
            self.assertEqual(llvm_verify("define i64 @f() {\nret i64 0\n}"),
                             "SKIP_NO_OPT")

    def test_llvm_verify_fail_propagates(self):
        from opt_aegis import llvm_verify
        fake = mock.Mock(returncode=1, stdout="", stderr="broken module")
        with mock.patch("shutil.which", return_value="/usr/bin/opt"), \
                mock.patch("subprocess.run", return_value=fake):
            self.assertEqual(llvm_verify("x"), "FAIL")

    def test_optimize_module_rewrites_only_proved(self):
        from opt_aegis import optimize_module
        calls = []

        def fake_optimize(prog, consts, n, name="", **kw):
            calls.append(name)
            if any(p[0] == "xor" for p in prog):
                return {"status": "PROVED", "prog": [( "xor", 0, 0, 0, 0)],
                        "consts": list(consts), "cost": 1,
                        "spec_cost": 2, "stage": "egraph"}
            return {"status": "FAILED"}

        with mock.patch("opt_aegis.llvm_verify", return_value="SKIP_NO_OPT"):
            new_text, report = optimize_module(
                self.MODULE, optimize_fn=fake_optimize, verbose=False)
        # 0.4.5 : le parseur AST ajoute le segment pur %w = add %v, 1 de @g
        # (variable libre %v typée i64 via le load) que le scanner regex
        # rejetait — report["blocks"] compte donc les deux.
        self.assertEqual(report["blocks"], 2)
        self.assertEqual(report["proved"], 1)
        self.assertEqual(report["verify"], "SKIP_NO_OPT")
        self.assertEqual(len(calls), 2)
        self.assertIn("aegis_f_0", calls[0])
        self.assertIn("xor i64 %a, %a", new_text)
        self.assertNotIn("%s =", new_text)

    def test_optimize_module_verify_fail_keeps_original(self):
        from opt_aegis import optimize_module

        def fake_optimize(prog, consts, n, name="", **kw):
            return {"status": "PROVED", "prog": [("xor", 0, 0, 0, 0)],
                    "consts": list(consts), "cost": 1, "spec_cost": 2,
                    "stage": "egraph"}

        with mock.patch("opt_aegis.llvm_verify", return_value="FAIL"):
            new_text, report = optimize_module(
                self.MODULE, optimize_fn=fake_optimize, verbose=False)
        self.assertEqual(new_text, self.MODULE)
        self.assertEqual(report["verify"], "FAIL")

    def test_skipped_reports_memory_barriers(self):
        from frontend import scan_ll_blocks
        blocks, skipped = scan_ll_blocks(self.MODULE)
        funcs = {b["func"] for b in blocks}
        self.assertIn("f", funcs)
        self.assertNotIn("g", funcs)

    def test_cli_llvm_pass_done(self):
        import cli
        args = mock.Mock(llvm_pass="m.ll", rewrite_ir=None, max_cost=6,
                         smt_instrs=6, width=64)
        with mock.patch("opt_aegis.run_file",
                        return_value=("m.aegis.ll",
                                      {"proved": 1, "blocks": 2,
                                       "verify": "OK"})) as rf:
            rc = cli._run_llvm_pass(args)
        self.assertEqual(rc, 0)
        rf.assert_called_once()
        args2 = mock.Mock(llvm_pass="m.ll", rewrite_ir=None, max_cost=6,
                          smt_instrs=6, width=64)
        with mock.patch("opt_aegis.run_file",
                        return_value=(None, {"verify": "FAIL"})):
            self.assertEqual(cli._run_llvm_pass(args2), 2)

    def test_pyproject_declares_opt_aegis(self):
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            txt = f.read()
        self.assertIn('opt-aegis = "aegis_bv.opt_aegis:main"', txt)


class TestAutoPolymorphic(unittest.TestCase):
    def test_poly_attempt_after_proved(self):
        """Un PROVED à ops algébriques déclenche la tentative ∀ (w : Nat)
        sous budget court ; un OK élargit la règle enregistrée."""
        calls = {}

        def fake_poly(name, targ, cand, arity, path=None, timeout=180):
            calls["timeout"] = timeout
            return ("OK", name, "ring")

        recorded = {}

        def fake_record(name, spec_prog, consts, cand, cconsts, n, lean,
                        width=64, widths=None, proof_scope=None):
            recorded[proof_scope] = widths

        with mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0, "TIMEOUT")), \
                mock.patch.object(pipeline.engine, "compile_engine",
                                  lambda: None), \
                mock.patch.object(pipeline, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline, "certify_ex",
                                  return_value=("OK", "ok", 0.0, "nat")), \
                mock.patch.object(pipeline, "record_rule",
                                  side_effect=fake_record), \
                mock.patch("lean_judge.certify_polymorphic_ex",
                           side_effect=fake_poly), \
                mock.patch.dict(os.environ, {"AEGIS_POLY_BUDGET": "0.4"}):
            res = pipeline.optimize([("mul", 0, 3, 0, 0)], [0, 1, 7], 1,
                                    name="t_poly", use_cache=False,
                                    verbose=False, lean="inline")
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(calls.get("timeout"), 0.4)
        self.assertIn("PARAMETRIC_LEAN_OK", recorded)
        self.assertEqual(
            recorded["PARAMETRIC_LEAN_OK"], list((8, 16, 32, 64, 128)))

    def test_poly_gate_skips_shifts(self):
        """Des constantes hors portée générique (≥ 256) ne déclenchent pas
        la tentative : aucun appel certify_polymorphic_ex."""
        with mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0, "TIMEOUT")), \
                mock.patch.object(pipeline.engine, "compile_engine",
                                  lambda: None), \
                mock.patch.object(pipeline, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline, "certify_ex",
                                  return_value=("OK", "ok", 0.0, "nat")), \
                mock.patch.object(pipeline, "record_rule"), \
                mock.patch("lean_judge.certify_polymorphic_ex") as poly, \
                mock.patch.dict(os.environ, {"AEGIS_POLY_BUDGET": "0.4"}):
            pipeline.optimize([("mul", 0, 3, 0, 0)],
                              [0, 1, 2 ** 64 + 7], 1,
                              name="t_poly_shift", use_cache=False,
                              verbose=False, lean="inline")
        poly.assert_not_called()


class TestVersion044(unittest.TestCase):
    def test_version_alignment(self):
        import aegis_bv
        self.assertEqual(aegis_bv.__version__, "0.5.1")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.5.1"', f.read())


if __name__ == "__main__":
    unittest.main()
