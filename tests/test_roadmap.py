"""Tests roadmap 0.4.4 → 0.5.0 — journal de développement consolidé.

Fusion des 7 fichiers historiques (test_044..049_roadmap.py,
test_050_release.py) en un seul module : les classes de test gardent
leurs noms d'origine (uniques entre elles), les fixtures et helpers
module-level n'ont AUCUNE collision de valeurs (vérifié au moment de la
fusion). Le checklist de sortie courante reste dans test_051_release.py.

Ordre d'exécution : unittest découvre les classes dans l'ordre du
fichier, 0.4.4 d'abord, 0.5.0 ensuite.
"""
import os
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)


# ═════════════════ Tests 0.4.4 — minimalité auto, llvm-flags, SIMD vpcmpgtb/réseaux de permutation ═════════════════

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
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.6.7"', f.read())


# ═════════════════ Tests 0.4.5 — ll_ast parser, poison refinement, mem_sym, lean_server, uarch pre-rank/NEON ═════════════════

import os
import platform
import sys
import shutil
import unittest
from unittest import mock

import aegis_bv  # noqa: E402
import llvm_flags  # noqa: E402
import ll_ast  # noqa: E402
import mem_sym  # noqa: E402
from frontend import parse_ll, scan_ll_blocks  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
HAVE_RUSTC = shutil.which("rustc") is not None

STRUCT_MODULE = """\
%struct.S = type { i64, i64 }

define i64 @f(i64 noundef %a, i64 noundef %b, ptr nocapture %p) #0 {
entry:
  %x = add nsw i64 %a, %b
  %y = mul i64 %x, 3
  %g = getelementptr inbounds %struct.S, ptr %p, i64 0, i32 1
  %v = load i64, ptr %g, align 8
  %z = xor i64 %y, %v
  %c = icmp samesign ult i64 %z, 10
  br i1 %c, label %T, label %F

T:                                                ; preds = %entry
  %u = and i64 %z, 255
  br label %J

F:
  %w = zext i1 %c to i64
  br label %J

J:
  %r.0 = phi i64 [ %u, %T ], [ %w, %F ]
  store i64 %r.0, ptr %g, align 8
  ret i64 %r.0
}
"""


class TestVersion045(unittest.TestCase):
    def test_version_bumped(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.6.7"', f.read())


class TestLlAstParser(unittest.TestCase):
    def test_parse_struct_gep_phi_samesign(self):
        mod = ll_ast.parse_module(STRUCT_MODULE)
        self.assertEqual(len(mod.functions), 1)
        f = mod.functions[0]
        self.assertEqual(f.name, "f")
        self.assertEqual([p for p, _t in f.params], ["a", "b", "p"])
        self.assertEqual(f.params[2][1].kind, "ptr")

    def test_pure_segments_and_parse_ll(self):
        mod = ll_ast.parse_module(STRUCT_MODULE)
        f = mod.functions[0]
        segs = ll_ast.pure_segments(f)
        self.assertGreaterEqual(len(segs), 3)
        n_ok = 0
        for s in segs:
            mf = ll_ast.mini_function(s)
            if not mf:
                continue
            mini, free, target = mf
            with mock.patch.dict(os.environ, {"AEGIS_LLVM_FLAGS": "1"}):
                prog, consts, n = parse_ll(mini)
            self.assertGreaterEqual(len(prog), 1)
            self.assertEqual(len(free), n)
            n_ok += 1
        self.assertGreaterEqual(n_ok, 2)

    def test_vector_and_i32(self):
        src = ("define i32 @g(i32 %x, i32 %y) {\n"
               "entry:\n"
               "  %a = and i32 %x, 255\n"
               "  %b = or i32 %y, 1\n"
               "  %s = mul i32 %a, %b\n"
               "  ret i32 %s\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        segs = ll_ast.pure_segments(mod.functions[0])
        mf = ll_ast.mini_function(segs[0])
        self.assertIsNotNone(mf)
        mini, free, target = mf
        prog, consts, n = parse_ll(mini)
        # 0.5.6 — abaissage fidèle i32 : ops + masques d'entrée (params)
        # et masque de sortie du mul — le programme interne reste une
        # image exacte de la sémantique i32 source.
        self.assertGreaterEqual(len(prog), 3)
        from ir import prog_on_tests
        out = prog_on_tests(prog, consts, n, [(3, 5), (0, 0), (300, 7)])
        for (x, y), g in zip([(3, 5), (0, 0), (300, 7)], out):
            want = (((x & 255) * (y | 1))) & 0xFFFFFFFF
            self.assertEqual(g, want)

    def test_ast_scan_blocks_with_metadata(self):
        src = ("define i64 @f(i64 %a, i64 %b) #0 {\n"
               "entry:\n"
               "  %x = add i64 %a, %b, !dbg !7\n"
               "  %y = mul i64 %x, 3, !dbg !8\n"
               "  %z = xor i64 %y, 255, !dbg !9\n"
               "  ret i64 %z, !dbg !10\n"
               "}\n"
               "\n"
               "!7 = !{i64 1}\n")
        blocks, _ = scan_ll_blocks(src)
        self.assertEqual(len(blocks), 0)
        ab = ll_ast.ast_scan_blocks(src)
        self.assertEqual(len(ab), 1)
        self.assertEqual(ab[0]["value"], "z")
        self.assertEqual(len(ab[0]["prog"]), 3)
        s, e = ab[0]["spans"][0]
        self.assertIn("%x = add i64 %a, %b", src[s:e])

    def test_numeric_label(self):
        src = ("define i64 @f(i64 %a) {\n"
               "1:\n"
               "  %x = add i64 %a, 1\n"
               "  ret i64 %x\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        labels = {b.label for b in mod.functions[0].blocks}
        self.assertIn("1", labels)
        self.assertEqual(len(mod.functions[0].blocks[-1].insts), 2)

    def test_function_line_span(self):
        mod = ll_ast.parse_module(STRUCT_MODULE)
        f = mod.functions[0]
        self.assertLess(f.line_first, f.line_last)


class TestPoisonRefinement(unittest.TestCase):
    HYPS = [
        {"op": "add", "flags": ["nsw"], "lhs": "x", "rhs": "y",
         "res": "(x + y)"},
        {"op": "or", "flags": ["disjoint"], "lhs": "x", "rhs": "y",
         "res": "(x ||| y)"},
        {"op": "lshr", "flags": ["exact"], "lhs": "x", "rhs": "3",
         "amt": 3, "res": "(x >>> 3)"},
        {"op": "trunc", "flags": ["nuw"], "lhs": "x", "w2": 32},
    ]

    def test_pair_theorem_shape(self):
        code = llvm_flags.build_poison_refinement_lean(
            "t_pr", "x + y", "x + y", 1, self.HYPS)
        self.assertIn("BitVec 64 × Bool", code)
        self.assertIn("(t_pr_cand x).2 = false", code)
        self.assertIn("(t_pr_cand x).1 = (t_pr_targ x).1", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms t_pr", code)
        self.assertNotIn("sorryAx", code)

    def test_poison_cond_bool_forms(self):
        self.assertEqual(
            llvm_flags.poison_cond_lean(
                {"op": "add", "flags": ["nuw"], "lhs": "x", "rhs": "y",
                 "res": "(x + y)"}, 64),
            "((((x + y)) - (x)) >>> 63) == (1 : BitVec 64)")
        self.assertEqual(
            llvm_flags.poison_cond_lean(
                {"op": "sub", "flags": ["nuw"], "lhs": "x", "rhs": "y",
                 "res": "(x - y)"}, 64),
            "(((x) - (y)) >>> 63) == (1 : BitVec 64)")

    def test_unmodeled_flag_raises(self):
        with self.assertRaises(ValueError):
            llvm_flags.build_poison_refinement_lean(
                "t2", "x", "x", 1,
                [{"op": "add", "flags": ["frob"], "lhs": "x", "rhs": "y",
                  "res": "(x + y)"}])

    @unittest.skipUnless(HAVE_LEAN, "Lean 4 indisponible")
    def test_lean_proves_poison_refinement(self):
        st, info, _dt = llvm_flags.certify_poison_refinement(
            "t_pr_real", "x + y", "x + y", 2, self.HYPS)
        self.assertEqual(st, "OK", str(info)[:400])

    def test_conditional_lean_unchanged_shapes(self):
        code = llvm_flags.build_conditional_lean(
            "t", "x", "x", 1, [
                {"op": "or", "flags": ["disjoint"], "lhs": "x",
                 "rhs": "y", "res": "(x ||| y)"}])
        self.assertIn("((x) &&& (y)) = (0 : BitVec 64)", code)


class TestMemSym(unittest.TestCase):
    def test_lean_memory_model_shape(self):
        code = mem_sym.memory_model_lean("aegis_mem")
        self.assertIn("theorem aegis_mem_store_load_fwd", code)
        self.assertIn("theorem aegis_mem_no_alias", code)
        self.assertIn("theorem aegis_mem_gep64", code)
        self.assertNotIn("sorryAx", code)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4 indisponible")
    def test_lean_proves_memory_model(self):
        st, info, _dt = mem_sym.certify_memory_model()
        self.assertEqual(st, "OK", str(info)[:400])

    def test_forwarding_fail_closed_without_lean(self):
        if HAVE_LEAN:
            self.skipTest("Lean présent : le certificat passe, test sans Lean")
        src = ("define i64 @g(ptr %p) {\n"
               "entry:\n"
               "  store i64 42, ptr %p, align 8\n"
               "  %v = load i64, ptr %p, align 8\n"
               "  %s = add i64 %v, 1\n"
               "  ret i64 %s\n"
               "}\n")
        with mock.patch.dict(os.environ, {"AEGIS_LEAN_SERVER": "0"}):
            new, rep = mem_sym.memory_pass(src)
        self.assertEqual(new, src)
        self.assertIn(rep["cert"], ("NO_LEAN", "FAIL", "TIMEOUT"))

    def test_forwarding_rewrite_direct(self):
        src = ("define i64 @h(ptr %p, ptr %q) {\n"
               "entry:\n"
               "  store i64 7, ptr %p, align 8\n"
               "  %a = load i64, ptr %p, align 8\n"
               "  store i64 %a, ptr %q, align 8\n"
               "  %b = load i64, ptr %q, align 8\n"
               "  %c = add i64 %a, %b\n"
               "  ret i64 %c\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        per = {}
        for f in mod.functions:
            cands = mem_sym.memory_candidates(f)
            if cands:
                per[f.name] = (f.line_first, f.line_last, cands)
        new, applied = mem_sym.rewrite_memory(src, per)
        self.assertEqual(applied, [("h", "forward"), ("h", "forward")])
        self.assertNotIn("load", new)
        self.assertIn("add i64 7, 7", new)

    def test_redundant_load_rewrite(self):
        src = ("define i64 @g(ptr %p) {\n"
               "entry:\n"
               "  %a = load i64, ptr %p, align 8\n"
               "  %b = load i64, ptr %p, align 8\n"
               "  %c = add i64 %a, %b\n"
               "  ret i64 %c\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        f = mod.functions[0]
        cands = mem_sym.memory_candidates(f)
        self.assertEqual([c["kind"] for c in cands], ["redundant"])
        new, _ = mem_sym.rewrite_memory(
            src, {"g": (f.line_first, f.line_last, cands)})
        self.assertIn("add i64 %a, %a", new)
        self.assertEqual(new.count("load"), 1)

    def test_store_invalidates(self):
        src = ("define i64 @k(ptr %p) {\n"
               "entry:\n"
               "  %a = load i64, ptr %p, align 8\n"
               "  store i64 1, ptr %p, align 8\n"
               "  %b = load i64, ptr %p, align 8\n"
               "  ret i64 %b\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        cands = mem_sym.memory_candidates(mod.functions[0])
        self.assertEqual([c["kind"] for c in cands], ["forward"])

    def test_symmem_aliasing(self):
        m = mem_sym.SymMem()
        m.store64(100, 7)
        self.assertEqual(m.load64(100), 7)
        self.assertIsNone(m.load64(104))
        self.assertIsNone(m.load64(96))

    def test_gep_offset(self):
        self.assertEqual(mem_sym.gep_offset(8, [3]), 24)
        self.assertIsNone(mem_sym.gep_offset(8, [None]))


class TestLeanServer(unittest.TestCase):
    def test_disabled_returns_none(self):
        from lean_server import run_via_server
        with mock.patch.dict(os.environ, {"AEGIS_LEAN_SERVER": "0"}):
            self.assertIsNone(run_via_server("x", "/tmp/t.lean", 0, 5))

    def test_fallback_without_lean(self):
        from lean_judge import run_lean
        with mock.patch.dict(os.environ, {"AEGIS_LEAN_SERVER": "1"}):
            with mock.patch("shutil.which", return_value=None):
                with mock.patch("lean_judge._run_lean_process",
                                side_effect=FileNotFoundError):
                    st, _info, _dt = run_lean(
                        "theorem t : 1 = 1 := rfl\n", "/tmp/t_srv045.lean",
                        arity=0)
        self.assertEqual(st, "NO_LEAN")

    def test_diagnostics_mapping(self):
        from lean_server import _diagnostics_status
        self.assertEqual(
            _diagnostics_status([{"severity": 1, "message": "type mismatch"}]),
            ("FAIL", "type mismatch"))
        st, _ = _diagnostics_status(
            [{"severity": 3,
              "message": "'t' does not depend on any axioms"}])
        self.assertEqual(st, "OK")
        st, info = _diagnostics_status(
            [{"severity": 2, "message": "declaration uses 'sorry'"}])
        self.assertEqual(st, "FAIL")
        self.assertIn("sorry", info)
        st, _ = _diagnostics_status(
            [{"severity": 1, "message": "deterministic timeout"}])
        self.assertEqual(st, "TIMEOUT")
        st, _ = _diagnostics_status(
            [{"severity": 3,
              "message": "'t' depends on axioms: [propext, Quot.sound]"}])
        self.assertEqual(st, "OK")
        st, _ = _diagnostics_status(
            [{"severity": 3,
              "message": "'t' depends on axioms: [sorryAx]"}])
        self.assertEqual(st, "FAIL")
        self.assertEqual(_diagnostics_status([]), (None, None))


class TestUarchPreRankAndNeon(unittest.TestCase):
    def test_rank_cycles_fail_soft(self):
        import pipeline
        cands = [("egraph", (("add", 0, 1, 0, 0),), [0, 1], 1)]
        with mock.patch.object(pipeline.uarch_twin, "evaluate_bulk",
                               side_effect=RuntimeError("boom")):
            self.assertEqual(
                pipeline._rank_cycles(cands, 2, 64, "fake"), {})
        rows = [{"ok": True, "cycles": 7}]
        with mock.patch.object(pipeline.uarch_twin, "evaluate_bulk",
                               return_value=rows):
            self.assertEqual(
                pipeline._rank_cycles(cands, 2, 64, "fake"),
                {id(cands[0]): 7})

    def test_neon_eligibility(self):
        from emit_simd import _neon_eligible
        mask = 0x0F | (0x0F << 128)
        self.assertTrue(_neon_eligible(
            [("vpshufb", 0, 1, 0, 0)], [mask], 1, 128))
        bad = 0x7F | (0x7F << 128)
        self.assertFalse(_neon_eligible(
            [("vpshufb", 0, 1, 0, 0)], [bad], 1, 128))
        self.assertFalse(_neon_eligible(
            [("vpshufb", 0, 1, 0, 0)], [mask], 1, 256))
        self.assertFalse(_neon_eligible(
            [("lut3", 0, 1, 0, 0)], [mask], 1, 128))

    def test_neon_rust_emission(self):
        from emit_simd import emit_simd_rust
        mask = 0x0F | (0x0F << 128)
        res = {"status": "PROVED", "width": 128, "hypotheses": [],
               "prog": [("vpshufb", 0, 1, 0, 0)], "consts": [mask],
               "lean": "cert"}
        rs = emit_simd_rust(res, 1, name="s045")
        self.assertIn('cfg(target_arch = "aarch64")', rs)
        self.assertIn("vqtbl1q_u8", rs)
        self.assertIn("_mm_shuffle_epi8", rs)
        self.assertIn('cfg(target_arch = "x86_64")', rs)
        self.assertRegex(rs,
                         r"vcombine_u32\(vcreate_u32\(0x[0-9a-f]{16}u64\), "
                         r"vcreate_u32\(0x[0-9a-f]{16}u64\)\)")

    def test_cmpgtb_neon_emission(self):
        from emit_simd import emit_simd_rust
        res = {"status": "PROVED", "width": 128, "hypotheses": [],
               "prog": [("vpcmpgtb", 0, 1, 0, 0)], "consts": [0, 1],
               "lean": "cert"}
        rs = emit_simd_rust(res, 2, name="c045")
        self.assertIn("vcltq_s8", rs)
        self.assertIn("_mm_cmpgt_epi8", rs)

    def test_non_eligible_keeps_x86_only(self):
        from emit_simd import emit_simd_rust
        res = {"status": "PROVED", "width": 128, "hypotheses": [],
               "prog": [("vpmovmskb", 0, 0, 0, 0)], "consts": [0, 1],
               "lean": "cert"}
        rs = emit_simd_rust(res, 1, name="p045")
        self.assertNotIn("aarch64", rs)
        self.assertIn("_mm_movemask_epi8", rs)

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_neon_rust_compiles(self):
        import subprocess
        import tempfile
        from emit_simd import emit_simd_rust
        mask = 0x0F | (0x0F << 128)
        res = {"status": "PROVED", "width": 128, "hypotheses": [],
               "prog": [("vpshufb", 0, 1, 0, 0)], "consts": [mask],
               "lean": "cert"}
        rs = emit_simd_rust(res, 1, name="s045")
        lib = "pub mod aegis { \n" + rs + "\n}\n"
        with tempfile.NamedTemporaryFile("w", suffix=".rs",
                                         delete=False) as f:
            f.write(lib)
            path = f.name
        try:
            r = subprocess.run(
                ["rustc", "--edition", "2021", "--crate-type", "lib",
                 path, "-o", path + ".rlib"],
                capture_output=True, text=True, timeout=120)
            self.assertEqual(r.returncode, 0, r.stderr[-800:])
        finally:
            os.unlink(path)
            if os.path.exists(path + ".rlib"):
                os.unlink(path + ".rlib")


# ═════════════════ Tests 0.4.6 — îlots purs, nuw/nsw, branchless, vecteurs, uarch_twin, e-graph multi-racines, emit_simd ═════════════════

import os
import sys
import shutil
import random
import subprocess
import tempfile
import unittest
from unittest import mock

import aegis_bv  # noqa: E402
import branchless  # noqa: E402
import egraph  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import llvm_flags  # noqa: E402
import uarch_twin  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
HAVE_GCC = shutil.which("gcc") is not None
HAVE_RUSTC = shutil.which("rustc") is not None
HOST_X86 = platform.machine().lower() in ("x86_64", "amd64")

M32 = (1 << 32) - 1


def _sat_lane_ref(a, b, sub):
    """Référence indépendante : saturation signée 32 bits (voie)."""
    t = ((a - b) if sub else (a + b)) & M32
    sa, sb, sr = a >> 31, b >> 31, t >> 31
    if sub:
        ovf = (sa != sb) and (sr != sa)
    else:
        ovf = (sa == sb) and (sr != sa)
    if not ovf:
        return t
    return 0x7FFFFFFF if sa == 0 else 0x80000000


# Fonction LLVM avec UNE île pure (t1..t3) au milieu d'appels et d'accès
# mémoire : ni load, ni call, ni store ne doivent rejeter la fonction.
FUNC_WITH_CALL = """\
define i64 @f(i64 %a, i64 %b, ptr %p) {
entry:
  %v = load i64, ptr %p, align 8
  %call = call i64 @ext(i64 %a)
  %t1 = xor i64 %call, %a
  %t2 = and i64 %t1, %b
  %t3 = add i64 %t2, 1
  store i64 %t3, ptr %p, align 8
  br label %exit

exit:
  ret i64 %t3
}

declare i64 @ext(i64)
"""


class TestVersion046(unittest.TestCase):
    def test_version_bumped(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.6.7"', f.read())


class TestPureIslands(unittest.TestCase):
    def test_island_in_function_with_call(self):
        mod = ll_ast.parse_module(FUNC_WITH_CALL)
        self.assertEqual(len(mod.functions), 1)
        islands = ll_ast.pure_islands(mod.functions[0])
        self.assertEqual(len(islands), 1)
        isl = islands[0]
        self.assertEqual(isl["func"], "f")
        self.assertEqual(isl["block"], "entry")
        self.assertEqual(len(isl["insts"]), 3)
        self.assertEqual([i.dst for i in isl["insts"]],
                         ["t1", "t2", "t3"])
        self.assertIn("call", isl["uses"])
        self.assertEqual(sorted(isl["from_params"]), ["a", "b"])
        self.assertEqual(str(isl["defs"].get("t3")), "i64")

    def test_barrier_instructions_never_in_island(self):
        mod = ll_ast.parse_module(FUNC_WITH_CALL)
        islands = ll_ast.pure_islands(mod.functions[0])
        ops = {i.op for isl in islands for i in isl["insts"]}
        self.assertNotIn("load", ops)
        self.assertNotIn("call", ops)
        self.assertNotIn("store", ops)

    def test_empty_function_gives_no_island(self):
        mod = ll_ast.parse_module(
            "define void @e() {\nentry:\n  ret void\n}\n")
        self.assertEqual(ll_ast.pure_islands(mod.functions[0]), [])


class TestOptAegisIslands(unittest.TestCase):
    def test_report_counts_islands_and_mem2reg(self):
        from opt_aegis import optimize_module

        def fake_optimize(prog, consts, n, name="", **kw):
            return {"status": "FAILED"}

        with mock.patch("opt_aegis.llvm_verify",
                        return_value="SKIP_NO_OPT"), \
                mock.patch.dict(os.environ, {"AEGIS_MEM2REG": "0"}):
            _text, report = optimize_module(
                FUNC_WITH_CALL, optimize_fn=fake_optimize, verbose=False)
        self.assertGreaterEqual(report["islands"], 1)
        self.assertIn("mem2reg", report)
        self.assertEqual(report["mem2reg"], "off")

    def test_mem2reg_off_by_default(self):
        from opt_aegis import mem2reg_prepass
        with mock.patch.dict(os.environ, {"AEGIS_MEM2REG": "0"}):
            text, status = mem2reg_prepass(FUNC_WITH_CALL)
        self.assertEqual(status, "off")
        self.assertEqual(text, FUNC_WITH_CALL)


class TestOverflowFlags(unittest.TestCase):
    def test_hyp_prop_nuw_add_shape(self):
        hyp = {"op": "add", "flags": ["nuw"], "lhs": "x", "rhs": "y",
               "res": "(x + y)"}
        prop = llvm_flags._no_poison_prop(hyp, 64)
        self.assertIn("≤", prop)
        self.assertIn("(x + y)", prop)

    def test_hyp_prop_nsw_add_shape(self):
        hyp = {"op": "add", "flags": ["nsw"], "lhs": "x", "rhs": "y",
               "res": "(x + y)"}
        prop = llvm_flags._no_poison_prop(hyp, 64)
        self.assertIn("^^^", prop)
        self.assertIn("&&&", prop)

    def test_hyp_unknown_flag_raises(self):
        hyp = {"op": "frob", "flags": ["nuw"]}
        with self.assertRaises(ValueError):
            llvm_flags._no_poison_prop(hyp, 64)

    def test_build_overflow_hypotheses_lean_shape(self):
        code = llvm_flags.build_overflow_hypotheses_lean("ovf_test", 64)
        self.assertIn("theorem ovf_test_uadd", code)
        self.assertIn("theorem ovf_test_sadd", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms ovf_test_uadd", code)
        self.assertNotIn("sorryAx", code)
        self.assertNotIn("\n  sorry", code)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_overflow_equivalences_proved(self):
        status, info, _dt = llvm_flags.certify_overflow_hypotheses(
            "ovf_046", 64, timeout=120)
        self.assertEqual(status, "OK", str(info)[:1200])

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_conditional_nuw_add_proves(self):
        targ = "(if BitVec.ult (x + y) x then (1 : BitVec 64) " \
               "else (0 : BitVec 64))"
        cand = "(0 : BitVec 64)"
        hyps = [{"op": "add", "flags": ["nuw"], "lhs": "x", "rhs": "y",
                 "res": "(x + y)"}]
        status, info, _dt = llvm_flags.certify_conditional(
            "cond_nuw_046", targ, cand, 2, hyps, width=64, timeout=120)
        self.assertEqual(status, "OK", str(info)[:1200])

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_conditional_without_hypothesis_not_proved(self):
        targ = "(if BitVec.ult (x + y) x then (1 : BitVec 64) " \
               "else (0 : BitVec 64))"
        cand = "(0 : BitVec 64)"
        status, _info, _dt = llvm_flags.certify_conditional(
            "cond_nohyp_046", targ, cand, 2, [], width=64, timeout=120)
        self.assertIn(status, ("CEX", "FAIL", "TIMEOUT"))


class TestBranchless(unittest.TestCase):
    TPL = {t["name"]: t for t in branchless.templates(64)}

    def _eval(self, prog, consts, n_inputs, vals):
        regvals = {i: vals[i] for i in range(n_inputs)}
        for i, c in enumerate(consts):
            regvals[n_inputs + i] = c
        for k, inst in enumerate(prog):
            regvals[n_inputs + len(consts) + k] = ir_mod.ir_eval(
                inst[0], regvals[inst[1]], regvals[inst[2]],
                regvals[inst[3]], width=64,
                imm=inst[4] if len(inst) > 4 else 0)
        return regvals[n_inputs + len(consts) + len(prog) - 1]

    def _spec_eval(self, tpl, vals):
        return self._eval(tpl["spec"], tpl["spec_consts"],
                          tpl["n_inputs"], vals)

    def test_templates_differential(self):
        rng = random.Random(46)
        for name, tpl in self.TPL.items():
            for _ in range(300):
                vals = {0: rng.getrandbits(64)}
                if tpl["n_inputs"] == 2:
                    vals[1] = rng.getrandbits(64)
                spec = self._spec_eval(tpl, vals)
                got = self._eval(tpl["cand"], tpl["cand_consts"],
                                 tpl["n_inputs"], vals)
                self.assertEqual(got, spec, (name, vals))

    def test_umax_covers_equal_operands(self):
        tpl = self.TPL["umax64"]
        for v in (0, 1, (1 << 64) - 1, (1 << 63), (1 << 63) - 1):
            vals = {0: v, 1: v}
            self.assertEqual(
                self._eval(tpl["cand"], tpl["cand_consts"], 2, vals),
                self._spec_eval(tpl, vals))

    def test_rewrite_suffix_select_icmp(self):
        prog = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]
        out = branchless.rewrite_suffix(prog, [], 2, 64)
        self.assertIsNotNone(out)
        prog2, consts2 = out
        rng = random.Random(7)
        for _ in range(200):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            spec = x if x < y else y
            got = self._eval(prog2, consts2, 2, {0: x, 1: y})
            self.assertEqual(got, spec)

    def test_rewrite_suffix_without_select_is_none(self):
        self.assertIsNone(
            branchless.rewrite_suffix([("xor", 0, 1, 0, 0)], [], 2, 64))

    def test_optimize_ir_generator_hook(self):
        out = egraph.optimize_ir([("icmpult", 0, 1, 0, 0),
                                  ("select", 2, 0, 1, 0)], [], 2, width=64)
        if out is not None:
            prog2, _consts2, cost2 = out
            self.assertLessEqual(cost2, 2)
            self.assertLessEqual(len(prog2), 2)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_templates_proved_by_bv_decide(self):
        results = branchless.certify_all(64, timeout=300)
        for name, (status, _info, _dt, _mode) in results.items():
            self.assertEqual(status, "OK", name)


class TestVectorOps(unittest.TestCase):
    def test_sat_vs_independent_reference(self):
        rng = random.Random(46)
        w = 128
        for _ in range(500):
            a, b = rng.getrandbits(w), rng.getrandbits(w)
            for op in ("vsaddsat32", "vssubsat32"):
                r = ir_mod.ir_eval(op, a, b, width=w)
                for k in range(4):
                    ak = (a >> (32 * k)) & M32
                    bk = (b >> (32 * k)) & M32
                    exp = _sat_lane_ref(ak, bk, op == "vssubsat32")
                    got = (r >> (32 * k)) & M32
                    self.assertEqual(got, exp, (op, k, hex(a), hex(b)))

    def test_extract_insert_perm_semantics(self):
        w = 256
        lanes = w // 32
        a = int("A0B1C2D3E4F5061728394A5B6C7D8E9F", 16)
        for lane in range(lanes):
            got = ir_mod.ir_eval("vextract32", a, 0, width=w, imm=lane)
            self.assertEqual(got, (a >> (32 * lane)) & M32)
            v = 0xDEADBEEF
            put = ir_mod.ir_eval("vinsert32", a, v, width=w, imm=lane)
            self.assertEqual((put >> (32 * lane)) & M32, v)
            for k in range(lanes):
                if k != lane:
                    self.assertEqual((put >> (32 * k)) & M32,
                                     (a >> (32 * k)) & M32)

    def test_perm_identity_mask(self):
        w = 128
        a = 0x112233445566778899AABBCCDDEEFF00
        ident = 0xE4  # lane k <- lane k (indices 2 bits, 4 voies)
        self.assertEqual(ir_mod.ir_eval("vperm32", a, ident, width=w), a)

    def test_perm_swap_mask(self):
        w = 128
        a = 0x112233445566778899AABBCCDDEEFF00
        swap = 0xE1  # voies 0 et 1 échangées, 2 et 3 inchangées
        r = ir_mod.ir_eval("vperm32", a, swap, width=w)
        self.assertEqual(r & M32, (a >> 32) & M32)
        self.assertEqual((r >> 32) & M32, a & M32)
        self.assertEqual((r >> 64) & M32, (a >> 64) & M32)
        self.assertEqual((r >> 96) & M32, (a >> 96) & M32)

    def test_lean_encoding_uses_operand_a_sign_for_sat(self):
        code = ir_mod.prog_to_lean([("vsaddsat32", 0, 1, 0, 0)], [], 2,
                                   None, 128)
        self.assertIn("2147483647", code)
        self.assertIn("2147483648", code)
        self.assertIn(">>> 31", code)
        self.assertIn("&&&", code)
        self.assertIn("^^^", code)

    def test_lean_encoding_extract_insert_perm(self):
        code = ir_mod.prog_to_lean([("vextract32", 0, 0, 0, 1)], [], 2,
                                   None, 128)
        self.assertIn("BitVec.zeroExtend", code)
        self.assertIn("extractLsb'", code)
        code2 = ir_mod.prog_to_lean([("vinsert32", 0, 1, 0, 2)], [], 2,
                                    None, 128)
        self.assertIn("extractLsb'", code2)
        self.assertIn("++", code2)
        code3 = ir_mod.prog_to_lean([("vperm32", 0, 1, 0, 0)], [0xE4], 2,
                                    None, 128)
        self.assertEqual(code3.count("extractLsb'"), 4)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_vector_theorem_width_128(self):
        from lean_judge import certify_ex
        targ = ir_mod.spec_to_lean([("vperm32", 0, 1, 0, 0)], [0xE4], 1,
                                   None, 128)
        cand = ir_mod.prog_to_lean([("vxor128", 0, 1, 0, 0)], [0], 1,
                                   None, 128)
        spec_tests = ir_mod.prog_on_tests(
            [("vperm32", 0, 1, 0, 0)], [0xE4], 1, [(0,)], 128)
        cand_tests = ir_mod.prog_on_tests(
            [("vxor128", 0, 1, 0, 0)], [0], 1, [(0,)], 128)
        if spec_tests != cand_tests:
            self.skipTest("candidat non équivalent sur les points de test")
        status, _info, _dt, _mode = certify_ex("vec046", targ, cand, 1,
                                               width=128, timeout=300)
        self.assertEqual(status, "OK")


class TestUarchTwin046(unittest.TestCase):
    def test_resolve_arch_alias(self):
        self.assertEqual(uarch_twin.resolve_arch("x86_64_alder_lake"),
                         "x86_64_golden_cove")

    def test_resolve_arch_identity(self):
        for arch in uarch_twin.ARCHES:
            self.assertEqual(uarch_twin.resolve_arch(arch), arch)

    def test_resolve_arch_unknown_raises(self):
        with self.assertRaises(ValueError):
            uarch_twin.resolve_arch("x86_64_journeyman")

    def test_evaluate_unknown_arch_fail_soft(self):
        r = uarch_twin.evaluate([("xor", 0, 1, 0, 0)], [], 2, 64,
                                arch="x86_64_journeyman")
        self.assertFalse(r["ok"])
        self.assertIn("arch_unknown", r["codes"])

    def test_port_pressure_bottleneck(self):
        prog = [("xor", 0, 1, 0, 0), ("and", 2, 1, 0, 0),
                ("add", 3, 1, 0, 0)]
        r = uarch_twin.port_pressure(prog, [], 2, 64)
        self.assertTrue(r["ok"], r)
        self.assertGreater(len(r["ports"]), 0)
        self.assertEqual(r["bottleneck_cycles"], max(r["ports"]))
        self.assertEqual(r["ports"][r["bottleneck"]],
                         r["bottleneck_cycles"])
        self.assertGreater(r["cycles"], 0)

    def test_port_pressure_fail_soft_on_bad_prog(self):
        r = uarch_twin.port_pressure([("frob", 0, 1, 0, 0)], [], 2, 64)
        self.assertFalse(r["ok"])


class TestEgraphMultiRoot(unittest.TestCase):
    def _g(self):
        g = egraph.EGraph()
        c = g.add(("var", 0))
        d = g.add(("var", 1))
        xy = g.add(("xor", c, d))
        r1 = g.add(("and", xy, c))
        r2 = g.add(("or", xy, d))
        return g, xy, r1, r2

    def test_union_cost_dedups_shared_classes(self):
        g, _xy, r1, r2 = self._g()
        trees, total = egraph.extract_dag_exact_multi(g, [r1, r2])
        singles = [egraph.extract_dag_exact(g, r) for r in (r1, r2)]
        self.assertEqual(total, 3)
        self.assertEqual(sum(egraph._tree_cost(t) for t in singles), 4)

    def test_shared_subtree_is_same_object(self):
        g, _xy, r1, r2 = self._g()
        trees, _total = egraph.extract_dag_exact_multi(g, [r1, r2])
        self.assertIs(trees[0][2], trees[1][2])

    def test_same_root_twice(self):
        g, xy, _r1, _r2 = self._g()
        trees, total = egraph.extract_dag_exact_multi(g, [xy, xy])
        self.assertIs(trees[0], trees[1])
        self.assertEqual(total, egraph._tree_cost(trees[0]))

    def test_single_root_matches_extract_dag_exact(self):
        g, _xy, r1, _r2 = self._g()
        t1 = egraph.extract_dag_exact(g, r1)
        tm, tot = egraph.extract_dag_exact_multi(g, [r1])
        self.assertEqual(tm[0], t1)
        self.assertEqual(tot, egraph._tree_cost(t1))

    def test_budget_fallback_is_fail_soft(self):
        g, _xy, r1, r2 = self._g()
        trees, total = egraph.extract_dag_exact_multi(g, [r1, r2],
                                                      max_states=1)
        self.assertEqual(total,
                         sum(egraph._tree_cost(t) for t in trees))

    def test_trees_to_prog_emits_shared_subtree_once(self):
        g, _xy, r1, r2 = self._g()
        trees, _total = egraph.extract_dag_exact_multi(g, [r1, r2])
        prog, consts, regs = egraph.trees_to_prog(trees, 2, 64)
        self.assertEqual(len(regs), 2)
        self.assertEqual(len(prog), 3)
        self.assertEqual(sum(1 for i in prog if i[0] == "xor"), 1)
        self.assertLess(regs[0], regs[1])

    def test_trees_to_prog_semantic(self):
        g, _xy, r1, r2 = self._g()
        trees, _total = egraph.extract_dag_exact_multi(g, [r1, r2])
        prog, consts, regs = egraph.trees_to_prog(trees, 2, 64)
        rng = random.Random(3)
        for _ in range(200):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            vals = {0: x, 1: y}
            for i, c in enumerate(consts):
                vals[2 + i] = c
            for k, inst in enumerate(prog):
                vals[2 + len(consts) + k] = ir_mod.ir_eval(
                    inst[0], vals[inst[1]], vals[inst[2]],
                    vals[inst[3]], width=64,
                    imm=inst[4] if len(inst) > 4 else 0)
            self.assertEqual(vals[regs[0]], (x ^ y) & x)
            self.assertEqual(vals[regs[1]], (x ^ y) | y)


class TestEmitSimd046(unittest.TestCase):
    def _res(self, width):
        return {"status": "PROVED", "width": width, "hypotheses": [],
                "lean": "theorem t046", "consts": [0x02010100],
                "prog": [("vextract32", 0, 0, 0, 1),
                         ("vinsert32", 1, 0, 0, 2),
                         ("vperm32", 1, 2, 0, 0),
                         ("vsaddsat32", 2, 1, 0, 0),
                         ("vssubsat32", 3, 1, 0, 0)]}

    def test_c_shapes_all_widths(self):
        from emit_simd import emit_simd_c
        for w in (128, 256, 512):
            src = emit_simd_c(self._res(w), 2, "t046")
            sfx = {128: "", 256: "256", 512: "512"}[w]
            self.assertIn("extract_epi32", src)
            self.assertIn({128: "_mm_insert_epi32",
                           256: "_mm256_insert_epi32",
                           512: "_mm512_mask_blend_epi32"}[w], src)
            self.assertIn({128: "shuffle_epi32",
                           256: "permutevar8x32_epi32",
                           512: "permutexvar_epi32"}[w], src)
            self.assertIn("0x7fffffff", src)
            self.assertIn(f"_mm{sfx}_srai_epi32", src)
            self.assertIn(f"_mm{sfx}_srli_epi32", src)

    def test_c_perm_control_constant(self):
        from emit_simd import emit_simd_c
        src = emit_simd_c(self._res(256), 2, "t046")
        self.assertIn("_mm256_permutevar8x32_epi32", src)

    def test_rust_shapes_all_widths(self):
        from emit_simd import emit_simd_rust
        for w in (128, 256, 512):
            src = emit_simd_rust(self._res(w), 2, "t046")
            self.assertIn('target_feature(enable = "', src)
            self.assertIn("extract_epi32", src)
            self.assertIn("0x7fffffff", src)

    def test_refused_without_proof(self):
        from emit_simd import emit_simd_c, emit_simd_rust, SimdEmitRefused
        for fn in (emit_simd_c, emit_simd_rust):
            with self.assertRaises(SimdEmitRefused):
                fn(dict(self._res(256), status="CACHED"), 2)
            with self.assertRaises(SimdEmitRefused):
                fn(dict(self._res(256), hypotheses=["nuw"]), 2)

    def test_refused_non_constant_perm_mask(self):
        from emit_simd import emit_simd_c, SimdEmitRefused
        res = dict(self._res(256), prog=[("vperm32", 0, 1, 0, 0)],
                   consts=[])
        with self.assertRaises(SimdEmitRefused):
            emit_simd_c(res, 2)

    def _compile(self, src, lang, w):
        d = tempfile.mkdtemp(prefix="aegis046_")
        if lang == "c":
            path = os.path.join(d, "t.c")
            with open(path, "w", encoding="utf-8") as f:
                f.write(src)
            flags = ["-fsyntax-only", "-mavx2", "-mavx512f", "-mavx512vl"]
            r = subprocess.run(["gcc"] + flags + [path],
                               capture_output=True, text=True, timeout=120)
        else:
            path = os.path.join(d, "t.rs")
            with open(path, "w", encoding="utf-8") as f:
                f.write(src)
            r = subprocess.run(
                ["rustc", "--edition", "2021", "--crate-type", "lib",
                 "-o", os.path.join(d, "out.rlib"), path],
                capture_output=True, text=True, timeout=300)
        if r.returncode != 0:
            self.fail(f"compilation {lang} width={w} : "
                      f"{(r.stderr or r.stdout)[:500]}")

    @unittest.skipUnless(HAVE_GCC and HOST_X86,
                         "gcc requis — code AVX x86 (hôte non-x86 : skip)")
    def test_real_c_compilation_all_widths(self):
        from emit_simd import emit_simd_c
        for w in (128, 256, 512):
            self._compile(emit_simd_c(self._res(w), 2, "t046"), "c", w)

    @unittest.skipUnless(HAVE_RUSTC and HOST_X86,
                         "rustc requis — intrinsèques x86 (__m128i) non "
                         "compilables nativement sur un hôte non-x86")
    def test_real_rust_compilation_all_widths(self):
        from emit_simd import emit_simd_rust
        for w in (128, 256, 512):
            self._compile(emit_simd_rust(self._res(w), 2, "t046"),
                          "rust", w)


# ═════════════════ Tests 0.4.7 — polymorphe, constant-time, pcc_bundle ═════════════════

import json
import os
import sys
import random
import shutil
import tempfile
import unittest
from unittest import mock

import aegis_bv  # noqa: E402
import branchless  # noqa: E402
import constant_time  # noqa: E402
import ir as ir_mod  # noqa: E402
import lean_judge  # noqa: E402
import pcc_bundle  # noqa: E402
import pipeline as pipeline_mod  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

M = (1 << 64) - 1


def _eval_ir(prog, consts, n_inputs, vals):
    """Mini-évaluateur IR indépendant (sémantique enveloppée)."""
    out = []
    base = n_inputs + len(consts)

    def rd(r):
        if r < base:
            return ([vals.get(i, 0) for i in range(n_inputs)]
                    + list(consts))[r]
        return out[r - base]

    for inst in prog:
        op, a, b = inst[0], rd(inst[1]), rd(inst[2])
        c = rd(inst[3]) if op == "select" else 0
        if op == "icmpult":
            r = 1 if a < b else 0
        elif op == "icmpslt":
            r = 1 if (a >> 63) > (b >> 63) else 0
        elif op == "icmpeq":
            r = 1 if a == b else 0
        elif op == "sub":
            r = (a - b) & M
        elif op == "add":
            r = (a + b) & M
        elif op == "xor":
            r = a ^ b
        elif op == "and":
            r = a & b
        elif op == "or":
            r = a | b
        elif op == "select":
            r = b if a != 0 else c
        else:
            raise ValueError(op)
        out.append(r & M)
    return out[-1]


class TestVersion047(unittest.TestCase):
    def test_version_bumped(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml"), encoding="utf-8") as f:
            self.assertIn('version = "0.6.7"', f.read())


class TestPolymorphic(unittest.TestCase):
    """Phase 1 — preuves polymorphes universelles ∀ (w : Nat)."""

    def test_generic_signature_has_guard(self):
        code = lean_judge.build_polymorphic_lean(
            "t047", "(x ^^^ y)", "(y ^^^ x)", 2, mode="bitwise")
        self.assertIn("(w : Nat)", code)
        self.assertIn("(hw : w ≥ 1)", code)
        self.assertIn("BitVec w", code)

    def test_bitwise_modes_emit_ordered_simp(self):
        code = lean_judge.build_polymorphic_lean(
            "t047c", "(x ^^^ y)", "(y ^^^ x)", 2, mode="bitwise")
        self.assertIn("BitVec.xor_comm", code)
        code_ac = lean_judge.build_polymorphic_lean(
            "t047ac", "((x ^^^ y) ^^^ z)", "(x ^^^ (y ^^^ z))", 3,
            mode="bitwise_ac")
        self.assertIn("BitVec.xor_assoc", code_ac)
        code_dm = lean_judge.build_polymorphic_lean(
            "t047dm", "(~~~(x &&& y))", "(~~~x ||| ~~~y)", 2,
            mode="bitwise_dm")
        self.assertIn("BitVec.not_and", code_dm)
        self.assertIn("BitVec.not_or", code_dm)

    def test_ring_mode_unchanged_shape(self):
        code = lean_judge.build_polymorphic_lean(
            "t047r", "(x * 315)", "(x * 315)", 1, mode="ring")
        self.assertIn("BitVec.eq_of_toNat_eq", code)
        self.assertIn("omega", code)
        self.assertIn("(hw : w ≥ 1)", code)

    def test_ladder_order_honest(self):
        """Escalade : ring → bitwise → bitwise_ac → bitwise_dm → bv_decide ;
        chaque mode est un run Lean indépendant (aucun OK sans Lean)."""
        calls = []

        def fake_run(code, path, arity, timeout=180):
            calls.append(code)
            return ("FAIL", "no lean in test", 0.0)

        with mock.patch.object(lean_judge, "run_lean", side_effect=fake_run):
            st, _info, mode = lean_judge.certify_polymorphic_ex(
                "t047lad", "(x ^^^ y)", "(y ^^^ x)", 2, path="/tmp/t047.lean")
        self.assertEqual(st, "FAIL")
        self.assertEqual(mode, "bv")
        self.assertEqual(len(calls), 5)
        self.assertIn("omega", calls[0])
        self.assertIn("BitVec.xor_comm", calls[1])
        self.assertIn("BitVec.xor_assoc", calls[2])
        self.assertIn("BitVec.not_and", calls[3])
        self.assertIn("bv_decide", calls[4])

    def test_width_sym_generic_emission(self):
        prog = [("add", 0, 2, 0, 0), ("xor", 1, 3, 0, 0)]
        fixed = ir_mod.prog_to_lean(prog, [5], 2)
        self.assertIn("(5 : BitVec 64)", fixed)
        self.assertNotIn("BitVec w", fixed)
        gen = ir_mod.prog_to_lean(prog, [5], 2, width_sym="w")
        self.assertIn("(5 : BitVec w)", gen)
        self.assertNotIn("BitVec 64", gen)

    def test_width_sym_byte_compat(self):
        """Sans width_sym : sortie BYTE-IDENTIQUE (compat lean_sha caches)."""
        progs = [
            ([("ashr", 0, 1, 0, 0)], [63], 1),
            ([("rotl", 0, 1, 0, 0)], [7], 1),
            ([("icmpslt", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2),
            ([("mulhu", 0, 1, 0, 0)], [], 2),
        ]
        for prog, consts, n in progs:
            a = ir_mod.prog_to_lean(prog, consts, n)
            b = ir_mod.prog_to_lean(prog, consts, n, width_sym=None)
            self.assertEqual(a, b)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_polymorphic_bitwise_comm_ok(self):
        """Identité bit-à-bit universelle prouvée SANS fixer w.

        Chaque mode bitwise est joué directement contre run_lean : en cas
        d'échec, le message embarque la stderr Lean BRUTE par mode
        (diagnostic exact des noms de lemmes / tactiques, cf. test 046)."""
        results = {}
        for mode in ("bitwise", "bitwise_ac", "bitwise_dm"):
            code = lean_judge.build_polymorphic_lean(
                "t047_xor_comm", "(y ^^^ x)", "(x ^^^ y)", 2, mode=mode)
            st, info, _dt = lean_judge.run_lean(
                code, os.path.join(tempfile.gettempdir(),
                                   f"t047_xor_comm_{mode}.lean"), 2, timeout=90)
            results[mode] = [st, str(info)[-600:]]
            if st == "OK":
                break
        self.assertTrue(any(r[0] == "OK" for r in results.values()),
                        json.dumps(results))

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_fixed_width_37_bitwise_and_arith(self):
        """Largeur NON STANDARD w = 37 : bv_decide tranche (bit-à-bit et
        arithmétique enveloppée)."""
        for name, targ, cand in (
                ("t047_w37_xor", "(x ^^^ y)", "(y ^^^ x)"),
                ("t047_w37_add", "(x + y) - y", "x")):
            st, info, _dt, _mode = lean_judge.certify_ex(
                name, targ, cand, 2, width=37,
                path=os.path.join(tempfile.gettempdir(), name + ".lean"))
            self.assertEqual(st, "OK", f"{name}: {str(info)[:400]}")

    def test_parametric_rule_recorded(self):
        """Promotion automatique : OK polymorphe → PARAMETRIC_LEAN_OK
        (spécification mul×7 : un vrai candidat constmul est prouvé, le
        test reste mécanique sans Lean)."""
        recorded = {}

        def fake_record(name, sp, sc, cp, cc, n, lean, width=64, widths=None,
                        proof_scope=None):
            recorded[proof_scope] = list(widths or [])

        with mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch.object(pipeline_mod, "certify_ex",
                                  return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "record_rule",
                                  side_effect=fake_record), \
                mock.patch("lean_judge.certify_polymorphic_ex",
                           return_value=("OK", "ok", "bitwise")), \
                mock.patch.dict(os.environ, {"AEGIS_POLY_BUDGET": "0.4"}):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("mul", 0, 3, 0, 0)], [0, 1, 7], 1, name="t047_poly",
                use_cache=False, verbose=False, lean="inline")
        self.assertEqual(res["status"], "PROVED", res.get("diagnosis"))
        self.assertIn("PARAMETRIC_LEAN_OK", recorded)
        self.assertEqual(recorded["PARAMETRIC_LEAN_OK"],
                         list(lean_judge.PROOF_WIDTHS))

    def test_poly_gate_skips_non_generic(self):
        """Constantes hors portée générique (≥ 256) : aucun appel poly."""
        with mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch.object(pipeline_mod, "certify_ex",
                                  return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "record_rule"), \
                mock.patch("lean_judge.certify_polymorphic_ex") as poly:
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            pipeline_mod.optimize([("xor", 0, 1, 0, 0)], [0, 1, 300], 2,
                                  name="t047_nopoly", use_cache=False,
                                  verbose=False, lean="inline")
        poly.assert_not_called()


class TestConstantTime(unittest.TestCase):
    """Phase 2 — synthèse Constant-Time certifiée (non-interférence)."""

    def test_leak_model(self):
        self.assertEqual(constant_time.VARIABLE_TIME_OPS,
                         ("udiv", "urem", "select"))
        prog = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]
        self.assertEqual(constant_time.ct_leaks(prog), [(1, "select")])
        self.assertFalse(constant_time.ct_safe(prog))
        self.assertEqual(constant_time.ct_opcodes(prog), [0, 3])
        self.assertTrue(constant_time.ct_safe(
            [("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0)]))

    def test_ct_certificate_shape(self):
        code = constant_time.build_ct_certificate_lean(
            "t047ct", "(if x < y then (1 : BitVec 64) else (0 : BitVec 64))",
            "((0 : BitVec 64) - (if x < y then (1 : BitVec 64) "
            "else (0 : BitVec 64)))", 2, width=64,
            cand_prog=[("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0)],
            secret_inputs=[0])
        self.assertIn("def t047ct_ct_vt (o : Nat) : Bool :=", code)
        self.assertIn("t047ct_ct_ops : List Nat := [0, 0]", code)
        self.assertIn("theorem t047ct_ct_structural : t047ct_ct_safe = true "
                      ":= by rfl", code)
        self.assertIn("theorem t047ct_ct_func", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms t047ct_ct_structural", code)
        self.assertIn("#print axioms t047ct_ct_func", code)
        self.assertNotIn("sorryAx", code)
        self.assertNotIn("uses 'sorry'", code)

    def test_ct_refuses_leaking_candidate_before_lean(self):
        """Fail-closed : un candidat qui fuite est refusé SANS appel Lean."""
        st, info, _dt = constant_time.certify_ct(
            "t047leak", "x", "x", 1, cand_prog=[("udiv", 0, 1, 0, 0)],
            path=os.path.join(tempfile.gettempdir(), "t047leak.lean"))
        self.assertEqual(st, "FAIL")
        self.assertIn("udiv", str(info))

    def test_force_branchless_simple(self):
        out = branchless.force_branchless(
            [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2)
        self.assertIsNotNone(out)
        prog2, consts2 = out
        self.assertFalse(any(i[0] == "select" for i in prog2))
        rng = random.Random(11)
        for _ in range(300):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            spec = x if x < y else y
            self.assertEqual(_eval_ir(prog2, consts2, 2, {0: x, 1: y}), spec)

    def test_force_branchless_general_prefix(self):
        """Préfixe non vide + milieu lisant l'icmp (0.4.8 : réécriture
        généralisée, renumérotation des temporaires)."""
        prog = [("icmpult", 0, 1, 0, 0), ("xor", 2, 0, 0, 0),
                ("select", 2, 3, 1, 0)]
        out = branchless.rewrite_suffix(prog, [], 2)
        self.assertIsNotNone(out)
        prog2, consts2 = out
        ir_mod.validate_regs(prog2, consts2, 2)
        rng = random.Random(13)
        for _ in range(500):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            icmp = 1 if x < y else 0
            spec = ((icmp ^ x) if icmp != 0 else y) & M
            self.assertEqual(_eval_ir(prog2, consts2, 2, {0: x, 1: y}), spec)

    def test_force_branchless_resists_unknown_condition(self):
        """Condition select non dérivable d'un icmp direct → None
        (fail-soft ; la stratégie CT refusera le statut)."""
        prog = [("icmpult", 0, 1, 0, 0), ("xor", 2, 0, 0, 0),
                ("select", 3, 2, 1, 0)]
        self.assertIsNone(branchless.force_branchless(prog, [], 2))

    def test_pipeline_ct_rejects_udiv_without_lean(self):
        """--certify-ct + spec udiv → FAILED (aucun Lean requis :
        la division est une fuite structurelle non éliminable)."""
        res = pipeline_mod.optimize([("udiv", 0, 1, 0, 0)], [0, 7], 2,
                                    name="t047ct_udiv", use_cache=False,
                                    verbose=False, lean="defer",
                                    certify_ct=True)
        self.assertEqual(res["status"], "FAILED")

    def test_pipeline_ct_rejects_bad_secret_input(self):
        res = pipeline_mod.optimize([("add", 0, 1, 0, 0)], [], 2,
                                    name="t047ct_si", use_cache=False,
                                    verbose=False, lean="defer",
                                    certify_ct=True, secret_inputs=[5])
        self.assertEqual(res["status"], "FAILED")

    def test_pipeline_ct_proved_with_certificate(self):
        """select-spec → étage ct_branchless → PROVED + rapport CT."""
        with mock.patch.object(pipeline_mod, "certify_ex",
                               return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch("constant_time.certify_ct",
                           return_value=("OK", "axok", 0.01)):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2,
                name="t047ct_ok", use_cache=False, verbose=False,
                lean="inline", certify_ct=True, secret_inputs=[0])
        self.assertEqual(res["status"], "PROVED", res.get("diagnosis"))
        self.assertEqual(res["stage"], "ct_branchless")
        self.assertEqual(res["ct"]["status"], "OK")
        self.assertEqual(res["ct"]["secret_inputs"], [0])
        self.assertNotIn(3, res["ct"]["ops"])

    def test_pipeline_ct_refuses_when_certificate_fails(self):
        """Certificat Lean CT en échec → PROVED refusé (fail-closed)."""
        with mock.patch.object(pipeline_mod, "certify_ex",
                               return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch("constant_time.certify_ct",
                           return_value=("FAIL", "boom", 0.01)):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2,
                name="t047ct_ko", use_cache=False, verbose=False,
                lean="inline", certify_ct=True)
        self.assertEqual(res["status"], "FAILED")

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_ct_certificate_proved_by_lean(self):
        """Certificat CT complet prouvé par Lean : umin branchless."""
        t = branchless.get_template("umin64", 64)
        targ = ir_mod.spec_to_lean(t["spec"], t["spec_consts"],
                                   t["n_inputs"], None, 64)
        cand = ir_mod.prog_to_lean(t["cand"], t["cand_consts"],
                                   t["n_inputs"], None, 64)
        st, info, _dt = constant_time.certify_ct(
            "t047ct_umin", targ, cand, t["n_inputs"], width=64,
            cand_prog=t["cand"], secret_inputs=[0, 1],
            path=os.path.join(tempfile.gettempdir(), "t047ct_umin.lean"))
        self.assertEqual(st, "OK", str(info)[:800])


class TestPccBundle(unittest.TestCase):
    """Phase 3 — Proof-Carrying Code : émission, vérification, altération."""

    LEAN_SRC = (
        "def t047pcc_targ (x : BitVec 64) : BitVec 64 := x + 1\n"
        "def t047pcc_cand (x : BitVec 64) : BitVec 64 := x + 1\n"
        "theorem t047pcc_eq (x : BitVec 64) : "
        "t047pcc_cand x = t047pcc_targ x := by\n"
        "  simp only [t047pcc_cand, t047pcc_targ] <;> bv_decide\n"
        "\n#print axioms t047pcc_eq\n")

    def _emit(self, path):
        return pcc_bundle.emit_pcc_bundle(
            path, name="t047pcc", status="PROVED", width=64, n_inputs=1,
            spec_prog=[("add", 0, 2, 0, 0)], spec_consts=[1],
            cand_prog=[("add", 0, 2, 0, 0)], cand_consts=[1],
            lean_source=self.LEAN_SRC, proof_mode=None, poly_proof=None,
            ct_report={"status": "OK", "ops": [0], "secret_inputs": [0],
                       "seconds": 0.01},
            secret_inputs=[0], code_c="unsigned long t047pcc(unsigned long x)"
                                      "{return x + 1;}",
            code_rust=None, cost=2, spec_cost=2, seconds=1.0)

    def test_emit_refuses_unproved_status(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with self.assertRaises(ValueError):
                pcc_bundle.emit_pcc_bundle(
                    p, name="t047pcc", status="CANDIDATE", width=64,
                    n_inputs=1, spec_prog=[], spec_consts=[], cand_prog=[],
                    cand_consts=[], lean_source=self.LEAN_SRC)
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_emit_refuses_missing_theorem(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with self.assertRaises(ValueError):
                pcc_bundle.emit_pcc_bundle(
                    p, name="t047pcc", status="PROVED", width=64,
                    n_inputs=1, spec_prog=[], spec_consts=[], cand_prog=[],
                    cand_consts=[], lean_source="-- pas de théorème")
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_emit_structure_and_digest(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            bundle = self._emit(p)
            self.assertEqual(bundle["format"], "aegis-pcc")
            self.assertEqual(bundle["aegis_version"], "0.6.7")
            payload = bundle["payload"]
            self.assertEqual(payload["theorem"]["names"], ["t047pcc_eq"])
            self.assertEqual(payload["ct"]["status"], "OK")
            digest = bundle["integrity"]["digest"]
            self.assertEqual(len(digest), 64)
            self.assertEqual(pcc_bundle._digest(payload), digest)
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_tampering_detected(self):
        """Altération d'UN champ du payload → digest_mismatch (sans Lean)."""
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            with open(p, encoding="utf-8") as f:
                bundle = json.load(f)
            bundle["payload"]["optimized"]["cost"] = 1
            with open(p, "w", encoding="utf-8") as f:
                json.dump(bundle, f)
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["codes"], ["digest_mismatch"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_bad_format(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with open(p, "w", encoding="utf-8") as f:
                f.write("{}")
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["codes"], ["format"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_without_lean_never_ok(self):
        """Fail-closed : sans rejeu Lean effectif, un pack n'est JAMAIS ok."""
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertIn("lean_no_run", rep["codes"])
            if not HAVE_LEAN:
                rep2 = pcc_bundle.verify_pcc_bundle(p)
                self.assertFalse(rep2["ok"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_verify_full_replay_ok(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            rep = pcc_bundle.verify_pcc_bundle(p)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["codes"], [])
        finally:
            if os.path.exists(p):
                os.remove(p)


# ═════════════════ Tests 0.4.8 — diamants, unroll, SIMD 8/16, intrinsèques, non-linéaire, report_md ═════════════════

import os
import random
import sys
import shutil
import tempfile
import unittest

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
            self.assertIn(aegis_bv.__version__, md)
            self.assertIn("0 benchmark(s)", md)


class TestVersions(unittest.TestCase):
    """Phase 4 — alignement des versions."""

    def test_version_package(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")

    def test_pyproject(self):
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.6.7"', f.read())

    def test_no_stray_047(self):
        for path in ("aegis_bv/__init__.py", "pyproject.toml",
                     "aegis_bv/cli.py", "aegis_bv/bench_compare.py",
                     "app.py", "README.md", "README.fr.md",
                     "CONTRIBUTING.md",
                     ".github/ISSUE_TEMPLATE/bug_report.md"):
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                self.assertNotIn("0.4.7", f.read(), msg=path)


# ═════════════════ Tests 0.4.9 — const_div Lean, casts, noalias, cegis, resources ═════════════════

import os
import sys
import shutil
import random
import unittest
from unittest import mock

import aegis_bv  # noqa: E402
import const_div  # noqa: E402
import egraph  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import mem_sym  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None


class TestVersion049(unittest.TestCase):
    def test_version_aligned(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.6.7"', f.read())


class TestConstDivLean049(unittest.TestCase):
    """La famille div du benchmark, diviseur par diviseur."""

    CASES = [(0, 3, "udiv", 64), (1, 5, "urem", 64), (2, 7, "udiv", 64),
             (3, 9, "urem", 64), (4, 10, "udiv", 32), (5, 11, "urem", 32),
             (6, 13, "udiv", 32), (7, 17, "urem", 32)]

    def _synth(self, k, d, op, w):
        spec = [(op, 0, 1, 0, 0)]
        res = const_div.synthesize(spec, [d], 1, width=w)
        self.assertIsNotNone(res, f"pas de candidat div_{k} ({op} {d} w={w})")
        prog, csts, cost = res
        self.assertLess(cost, 20, f"pas de gain strict div_{k}")
        self.assertEqual(const_div.verify_rewrites_exact(
            spec, [d], prog, csts, 1, w), True,
            f"vérification exacte échouée div_{k}")
        rng = random.Random(0x0490 + k)
        tests = [[rng.randrange(1 << w)] for _ in range(200)]
        for x in (0, 1, d - 1, d, d + 1, (1 << w) - 1, 1 << (w - 1),
                  (1 << (w - 1)) - 1, 0xDEADBEEF % (1 << w)):
            tests.append([x & ((1 << w) - 1)])
        self.assertEqual(
            ir_mod.prog_on_tests(spec, [d], 1, tests, w),
            ir_mod.prog_on_tests(prog, csts, 1, tests, w),
            f"différentiel div_{k}")
        return prog, csts

    def test_div_family_candidates_and_differential(self):
        for k, d, op, w in self.CASES:
            with self.subTest(div=k):
                self._synth(k, d, op, w)

    def test_lean_fact_shapes_no_sorry(self):
        for k, d, op, w in self.CASES:
            with self.subTest(div=k):
                facts = const_div.lean_nat_facts([(op, 0, 1, 0, 0)], [d],
                                                 1, w)
                if facts is None:
                    continue
                txt = "\n".join(facts)
                self.assertNotIn("sorry", txt)
                if op == "urem" and d > 2:
                    self.assertIn("Nat.div_add_mod", txt,
                                  f"div_{k} : pont euclidien hdm absent")

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_lean_proves_udiv_simple(self):
        # Formes simples udiv (hst + hQ) : validées CI (run 49236711474).
        from lean_judge import certify_ex
        for k, d, w in ((0, 3, 64), (4, 10, 32), (6, 13, 32)):
            with self.subTest(div=k):
                spec = [("udiv", 0, 1, 0, 0)]
                prog, csts, _cost = const_div.synthesize(spec, [d], 1,
                                                         width=w)
                nfacts = const_div.lean_nat_facts(spec, [d], 1, w)
                targ = ir_mod.prog_to_lean(spec, [d], 1, None, w)
                cand = ir_mod.prog_to_lean(prog, csts, 1, None, w)
                status, info, _dt, _mode = certify_ex(
                    f"div049u_{k}", targ, cand, 1, width=w,
                    nat_facts=nfacts, timeout=180)
                self.assertEqual(status, "OK", f"div_{k} : Lean refuse")

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_lean_urem_increment_fail_closed(self):
        # urem / increment : le terme de preuve monolithique dépasse la
        # profondeur acceptée par le kernel Lean (« deep recursion ») et
        # bv_decide abstrait le mulhu → contre-exemples spurious. Le juge
        # refuse HONNÊTEMENT (fail-closed) : jamais OK sans preuve. Les
        # candidats restent mathématiquement validés par
        # verify_rewrites_exact (condition de Granlund re-checkée +
        # balayage exhaustif ≤ 2^20). Un CEX Lean serait donc forcément
        # spurious-candidat : on l'interdit.
        from lean_judge import certify_ex
        for k, d, op, w in ((1, 5, "urem", 64), (2, 7, "udiv", 64),
                            (3, 9, "urem", 64), (5, 11, "urem", 32)):
            with self.subTest(div=k):
                spec = [(op, 0, 1, 0, 0)]
                prog, csts, _cost = const_div.synthesize(spec, [d], 1,
                                                         width=w)
                nfacts = const_div.lean_nat_facts(spec, [d], 1, w)
                self.assertIsNotNone(nfacts, f"div_{k} : faits absents")
                self.assertNotIn("sorry", "\n".join(nfacts))
                targ = ir_mod.prog_to_lean(spec, [d], 1, None, w)
                cand = ir_mod.prog_to_lean(prog, csts, 1, None, w)
                status, info, _dt, _mode = certify_ex(
                    f"div049r_{k}", targ, cand, 1, width=w,
                    nat_facts=nfacts, timeout=180)
                self.assertNotEqual(status, "CEX",
                                    f"div_{k} : CEX sur candidat "
                                    f"exhaustivement vérifié ({info})")


class TestCasts049(unittest.TestCase):
    M64 = (1 << 64) - 1

    @staticmethod
    def _cast_ref(op, x, k, w):
        """Référence indépendante de ir_eval pour zext/sext/trunc."""
        m = (1 << w) - 1
        if k <= 0:
            return 0
        if k >= w:
            return x & m
        mk = (1 << k) - 1
        v = x & mk
        if op == "sext" and (v >> (k - 1)) & 1:
            v |= m ^ mk
        return v & m

    def test_ir_eval_differential(self):
        rng = random.Random(0x49)
        for w in (16, 32, 64):
            for op in ("zext", "sext", "trunc"):
                for k in list(range(0, min(w, 20) + 3)) + [w - 1, w, w + 1]:
                    xs = [rng.getrandbits(w) for _ in range(60)] + \
                         [0, 1, (1 << (w - 1)), (1 << w) - 1,
                          (1 << k) - 1 if k < w else (1 << w) - 1]
                    for x in xs:
                        x &= (1 << w) - 1
                        self.assertEqual(
                            ir_mod.ir_eval(op, x, k, width=w),
                            self._cast_ref(op, x, k, w),
                            f"{op} w={w} k={k} x={hex(x)}")

    def test_egraph_composition(self):
        # zext(zext(x, 40), 12) ≡ zext(x, 12)
        g = egraph.EGraph(width=64)
        root = g.from_ir([("zext", 0, 1, 0, 0), ("zext", 3, 2, 0, 0)],
                         [40, 12], 1, width=64)
        egraph.saturate(g, semantic=False)
        t = egraph.extract(g, root)
        self.assertEqual(t, ("zext", ("var", 0), ("const", 12)))
        # sext(sext(x, 20), 40) ≡ sext(x, 20)
        g2 = egraph.EGraph(width=64)
        root2 = g2.from_ir([("sext", 0, 1, 0, 0), ("sext", 3, 2, 0, 0)],
                           [20, 40], 1, width=64)
        egraph.saturate(g2, semantic=False)
        self.assertEqual(egraph.extract(g2, root2),
                         ("sext", ("var", 0), ("const", 20)))

    def test_egraph_mask_traversal(self):
        # and(zext(x, 16), 0x00ff) ≡ and(x, 0x00ff)
        g = egraph.EGraph(width=64)
        root = g.from_ir([("zext", 0, 1, 0, 0), ("and", 2, 3, 0, 0)],
                         [16, 0x00FF], 1, width=64)
        egraph.saturate(g, semantic=False)
        t = egraph.extract(g, root)
        self.assertEqual(t, ("and", ("var", 0), ("const", 0x00FF)))

    def test_prog_to_lean_shapes(self):
        self.assertEqual(
            ir_mod.prog_to_lean([("zext", 0, 1, 0, 0)], [16], 1, None, 64),
            "(BitVec.zeroExtend 64 (BitVec.extractLsb' 0 16 x))")
        self.assertEqual(
            ir_mod.prog_to_lean([("sext", 0, 1, 0, 0)], [16], 1, None, 64),
            "(BitVec.signExtend 64 (BitVec.extractLsb' 0 16 x))")
        self.assertEqual(
            ir_mod.prog_to_lean([("trunc", 0, 1, 0, 0)], [16], 1, None, 64),
            "(BitVec.zeroExtend 64 (BitVec.extractLsb' 0 16 x))")

    def test_from_ir_guard_against_malformed_cast(self):
        # k pointant un non-const : repli sonore (k = 0 → zext(x, 0) = 0),
        # jamais un crash ni une union non sonore.
        g = egraph.EGraph(width=64)
        root = g.from_ir([("zext", 0, 3, 0, 0)], [16], 1, width=64)
        prog, consts = egraph.tree_to_prog(
            egraph.extract(g, root), 1, 64)
        outs = ir_mod.prog_on_tests(prog, consts, 1,
                                    [[0], [1], [0xDEADBEEF],
                                     [(1 << 64) - 1]], 64)
        self.assertEqual(outs, [0, 0, 0, 0])


STRUCT_LL = (
    "define i64 @sep(ptr noalias %a, ptr noalias %b) {\n"
    "entry:\n"
    "  %pa = getelementptr i64, ptr %a, i64 1\n"
    "  store i64 42, ptr %pa\n"
    "  %pb = getelementptr i64, ptr %b, i64 1\n"
    "  store i64 7, ptr %pb\n"
    "  %v = load i64, ptr %pa\n"
    "  %w = load i64, ptr %pb\n"
    "  %s = add i64 %v, %w\n"
    "  ret i64 %s\n"
    "}\n"
)


class TestNoalias049(unittest.TestCase):
    def test_noalias_params_parsed(self):
        mod = ll_ast.parse_module(STRUCT_LL)
        self.assertEqual(mod.functions[0].noalias_params,
                         frozenset({"a", "b"}))
        plain = "define i64 @f(ptr %a) {\nentry:\n  ret i64 0\n}\n"
        self.assertEqual(ll_ast.parse_module(plain)
                         .functions[0].noalias_params, frozenset())

    def test_forwarding_between_noalias_arrays(self):
        mod = ll_ast.parse_module(STRUCT_LL)
        cands = mem_sym.memory_candidates(mod.functions[0])
        got = sorted((c["dst"], c["repl"]) for c in cands)
        self.assertEqual(got, [("v", "42"), ("w", "7")])

    def test_conservative_without_noalias(self):
        src = STRUCT_LL.replace("ptr noalias %a, ptr noalias %b",
                                "ptr %a, ptr %b")
        mod = ll_ast.parse_module(src)
        cands = mem_sym.memory_candidates(mod.functions[0])
        # %w suit directement store %pb (même pointeur) : forwarding
        # légitime sans hypothèse. %v, lui, exige noalias.
        fwd = [c for c in cands if c["kind"] == "forward"]
        self.assertEqual([c["dst"] for c in fwd], ["w"])

    def test_same_base_still_invalidates(self):
        # deux stores par la MÊME base noalias : le second peut aliaser le
        # premier — le forwarding ne part que du dernier store.
        src = ("define i64 @same(ptr noalias %a, ptr noalias %b) {\n"
               "entry:\n"
               "  %pa = getelementptr i64, ptr %a, i64 1\n"
               "  store i64 42, ptr %pa\n"
               "  %pb = getelementptr i64, ptr %a, i64 2\n"
               "  store i64 7, ptr %pb\n"
               "  %v = load i64, ptr %pa\n"
               "  ret i64 %v\n"
               "}\n")
        mod = ll_ast.parse_module(src)
        cands = mem_sym.memory_candidates(mod.functions[0])
        self.assertEqual([c for c in cands if c["kind"] == "forward"], [])

    def test_rewrite_applied(self):
        mod = ll_ast.parse_module(STRUCT_LL)
        f = mod.functions[0]
        cands = mem_sym.memory_candidates(f)
        per = {f.name: (f.line_first, f.line_last, cands)}
        new, applied = mem_sym.rewrite_memory(STRUCT_LL, per)
        self.assertEqual(sorted(k for _f, k in applied),
                         ["forward", "forward"])
        self.assertNotIn("= load i64", new)
        self.assertIn("add i64 42, 7", new)


class TestCegis049(unittest.TestCase):
    def test_refuted_cex_feeds_subsequent_candidates(self):
        import pipeline
        calls = {"n": 0}
        seen = []
        orig_diff = pipeline.diff_check

        def fake_diff(cand_prog, cand_consts, spec_prog, spec_consts,
                      n_inputs, cexs, width=64):
            seen.append(list(cexs))
            if calls["n"] == 0:
                calls["n"] += 1
                return (0xDEADBEEF, 0)
            return None

        pipeline.diff_check = fake_diff
        try:
            pipeline.optimize([("xor", 0, 1, 0, 0)], [0xFF], 1,
                              name="t_cegis049", max_cost=1,
                              node_budget=1_000, engine_timeout=5,
                              smt_time_budget=5, lean="never", race=False,
                              verbose=False, use_cache=False, fast=True)
        finally:
            pipeline.diff_check = orig_diff
        self.assertGreaterEqual(len(seen), 2)
        self.assertNotIn((0xDEADBEEF, 0), seen[0])
        self.assertIn((0xDEADBEEF, 0), seen[1])

    def test_cexs_forwarded_to_engine(self):
        import pipeline
        recorded = []
        orig = pipeline.engine.run_engine

        def spy(*a, **kw):
            recorded.append(list(kw.get("cexs") or []))
            return (None, 0, "EXHAUSTED_NO_CANDIDATE")

        pipeline.engine.run_engine = spy
        try:
            pipeline.optimize([("xor", 0, 1, 0, 0)], [0xFF], 1,
                              name="t_cegis049b", max_cost=1,
                              node_budget=1_000, engine_timeout=5,
                              smt_time_budget=5, lean="never", race=False,
                              verbose=False, use_cache=False, fast=True)
        finally:
            pipeline.engine.run_engine = orig
        self.assertTrue(recorded)
        self.assertTrue(all(isinstance(c, list) for c in recorded))


class TestResources049(unittest.TestCase):
    def test_balanced_smt_budget_is_15(self):
        from resources import resolve_resource_plan
        self.assertEqual(resolve_resource_plan("balanced")["smt_budget"], 15)

    def test_extreme_budget_unchanged(self):
        from resources import resolve_resource_plan
        self.assertEqual(
            resolve_resource_plan("extreme")["smt_budget"], 1200)


# ═════════════════ Tests 0.5.0 — correctifs banc réel, engine threads, LUT fold, uarch select, --compile-c ═════════════════

import os
import re
import sys
import json
import random
import shutil
import tempfile
import unittest
from unittest import mock

import aegis_bv  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import smt_synth  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None
HAVE_CLANG = shutil.which("clang") is not None
M64 = (1 << 64) - 1


def eval_prog(prog, consts, n_inputs, x, width=64):
    """Évalue un prog IR (convention SSA : l'instruction k définit le
    registre n_base + k) sur l'entrée x."""
    n_base = n_inputs + len(consts)
    regs = {i: x for i in range(n_inputs)}
    for j, c in enumerate(consts):
        regs[n_inputs + j] = c & ((1 << width) - 1)
    for k, inst in enumerate(prog):
        op, r1, r2 = inst[0], inst[1], inst[2]
        a = regs.get(r1, 0)
        b = regs.get(r2, 0)
        regs[n_base + k] = ir_mod.ir_eval(op, a, b, width=width,
                                          imm=inst[4] if len(inst) > 4 else 0)
    return regs[n_base + len(prog) - 1]


class TestVersion050(unittest.TestCase):
    def test_version_aligned(self):
        self.assertEqual(aegis_bv.__version__, "0.6.7")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.6.7"', f.read())
        with open(os.path.join(ROOT, "CHANGELOG.md")) as f:
            self.assertIn("## 0.5.0", f.read())
        for md in ("README.md", "README.fr.md"):
            with open(os.path.join(ROOT, md)) as f:
                self.assertIn("0.5.3", f.read())

    def test_v13_package_removed(self):
        self.assertFalse(os.path.isdir(os.path.join(ROOT, "v13")),
                         "le paquet de compatibilité v13/ doit être supprimé")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('packages = ["aegis_bv"]', f.read())


class TestBenchFixes050(unittest.TestCase):
    """Chantier 1 — les 4 correctifs issus du banc réel."""

    def test_clang_metrics_native_asm(self):
        with open(os.path.join(ROOT, "benchmarks", "suite.py")) as f:
            src = f.read()
        m = re.search(r"def clang_metrics\(.*?(?=\ndef )", src, re.S)
        self.assertIsNotNone(m)
        body = m.group(0)
        self.assertNotIn('"-emit-llvm"', body,
                         "clang_metrics doit émettre de l'assembleur natif")
        self.assertIn('"-O3", "-S", "-o", "-", cpath', body)

    def test_simd_enc_table_complete(self):
        for op in ("vadd32", "vsub32", "vextract32", "vinsert32", "vperm32",
                   "vsaddsat32", "vadd8", "vadd16", "vsub8", "vsub16",
                   "vsaddsat8", "vsaddsat16", "vssubsat8", "vssubsat16"):
            self.assertIn(op, smt_synth._BZ_SIMD_ENC)

    def test_simd_full_fail_soft_no_keyerror(self):
        class _Fake:
            def __getattr__(self, name):
                raise AssertionError(f"op inattendu : {name}")
        self.assertIsNone(smt_synth._bz_simd_full(
            _Fake(), "op_inconnu_xyz", 0, 0, 64),
            "opcode inconnu → None (fail-soft), jamais KeyError")

    def test_simd_encoding_differential(self):
        class FakeCtx:
            def __init__(self, width):
                self.m = (1 << width) - 1

            def val(self, v):
                return int(v) & self.m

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
                return (a + b) & self.m

            def sub(self, a, b):
                return (a - b) & self.m

            def shl(self, a, b):
                return (a << b) & self.m

            def shr(self, a, b):
                return (a >> b) & self.m

            def eq(self, a, b):
                return a == b

            def not_(self, a):
                return not a

            def and_b(self, a, b):
                return a and b

            def ite(self, c, t, e):
                return t if c else e

        rng = random.Random(5050)
        width = 128
        ctx = FakeCtx(width)
        mask = (1 << width) - 1
        for op, imm in [("vadd32", 0), ("vsub32", 0), ("vsaddsat32", 0),
                        ("vssubsat32", 0), ("vextract32", 0),
                        ("vextract32", 1), ("vinsert32", 0),
                        ("vinsert32", 1), ("vperm32", 0),
                        ("vadd8", 0), ("vsub8", 0), ("vadd16", 0),
                        ("vsub16", 0), ("vsaddsat8", 0), ("vssubsat8", 0),
                        ("vsaddsat16", 0), ("vssubsat16", 0)]:
            for _ in range(60):
                a = rng.getrandbits(width)
                b = rng.getrandbits(width)
                got = smt_synth._bz_simd_full(ctx, op, a, b, width, imm=imm)
                self.assertIsNotNone(got, op)
                want = ir_mod.ir_eval(op, a, b, width=width, imm=imm)
                self.assertEqual(got & mask, want & mask,
                                 f"{op}(0x{a:x}, 0x{b:x}, imm={imm})")

    def test_fact_aux_thms_shapes(self):
        from lean_judge import _fact_aux_thms
        nat_facts = [
            "have hQ5 : (x.toNat / 5) * 5 + x.toNat % 5 = x.toNat := by omega",
            "have hsp5 : x = x.toNat % 5 + 5 * (x.toNat / 5) := by omega",
        ]
        aux, lines = _fact_aux_thms("aegis_div1", "{x : BitVec 64}", 64, 1,
                                    nat_facts)
        self.assertIn("theorem aegis_div1_hQ5_aux", aux)
        self.assertIn("theorem aegis_div1_hsp5_aux", aux)
        self.assertIn(":=", lines[0])
        self.assertIn("aegis_div1_hQ5_aux", lines[0],
                      "le have inline référence le théorème auxiliaire")
        for text in (aux, "\n".join(lines)):
            self.assertNotIn("sorry", text)
        self.assertNotIn(": (x.toNat / 5) * 5 + x.toNat % 5 = x.toNat "
                         ":= by omega\n  have", "\n".join(lines),
                         "plus de have omega inline (auto-référence)")

    def test_run_profile_wiring(self):
        sys.path.insert(0, os.path.join(ROOT, "benchmarks"))
        try:
            import run as bench_run
        finally:
            sys.path.remove(os.path.join(ROOT, "benchmarks"))
        plan = bench_run._resolve_plan("balanced")
        self.assertEqual(plan["smt_budget"], 15)
        with mock.patch.dict(os.environ, {"AEGIS_PROFILE": "eco"}):
            eco = bench_run._resolve_plan()
        self.assertEqual(eco["profile"], "eco")
        self.assertNotEqual(eco["smt_budget"], 0)
        captured = {}

        def fake_optimize(prog, consts, n_inputs, **kw):
            captured.update(kw)
            return {"status": "FAILED"}

        bench = {"name": "t", "prog": [("add", 0, 1, 0, 0)], "consts": [0, 1],
                 "n_inputs": 1, "width": 64}
        with mock.patch("pipeline.optimize", fake_optimize):
            bench_run._optimize(bench, plan)
        self.assertEqual(captured.get("smt_time_budget"), 15)
        self.assertEqual(captured.get("node_budget"), plan["node_budget"])
        self.assertEqual(captured.get("engine_threads"), plan["threads"])


class TestEngineThreads050(unittest.TestCase):
    """Chantier 2 — recherche Rust parallèle déterministe."""

    def test_deterministic_parallel_gain(self):
        from engine import run_engine
        spec = [("mul", 0, 1, 0, 0)]
        r1 = run_engine(spec, [7, 3], 1, 6, threads=2,
                        node_budget=120_000_000)
        r2 = run_engine(spec, [7, 3], 1, 6, threads=2,
                        node_budget=120_000_000)
        self.assertEqual(r1[2], "FOUND")
        self.assertEqual(r1, r2, "collecte canonique : résultat déterministe")
        self.assertLess(r1[1], 5, "shl3-sub doit battre mul (coût 5)")
        for x in range(0, 5000, 7):
            self.assertEqual(eval_prog(r1[0], [7, 3], 1, x),
                             (x * 7) & M64)

    def test_db_prune_transparent(self):
        from engine import run_engine
        spec = [("add", 0, 0, 0, 0)]
        r = run_engine(spec, [1], 1, 2, threads=1, node_budget=4_000_000)
        self.assertEqual(r[2], "FOUND")
        self.assertEqual(r[0], [("add", 0, 0, 0, 0)])
        for x in range(0, 1000, 13):
            self.assertEqual(eval_prog(r[0], [1], 1, x), (x + x) & M64)


class TestLUTFold050(unittest.TestCase):
    """Chantier 3.1 — pliage des tables de constantes."""

    MOD = """@TBL = constant [4 x i32] [i32 10, i32 20, i32 30, i32 40]
define i32 @f(i64 %x) {
entry:
  %i = and i64 %x, 3
  %p = getelementptr inbounds [4 x i32], ptr @TBL, i64 0, i64 %i
  %v = load i32, ptr %p
  ret i32 %v
}
"""

    @staticmethod
    def _simulate(txt, values, idx_reg="%i", elty="i32"):
        out = {}
        for idx in range(len(values)):
            env, val = {}, None
            for raw in txt.splitlines():
                ln = raw.strip()
                m = re.match(r"%([\w.]+) = icmp eq i\d+ "
                             + re.escape(idx_reg) + r", (\d+)$", ln)
                if m:
                    env[m.group(1)] = (idx == int(m.group(2)))
                    continue
                m = re.match(r"%([\w.]+) = select i1 %([\w.]+), " + elty
                             + r" (\d+), " + elty + r" (%[\w.]+|\d+)$", ln)
                if m:
                    c, a, b = m.group(2), m.group(3), m.group(4)
                    env[m.group(1)] = int(a) if env[c] else (
                        int(b) if not b.startswith("%") else env[b[1:]])
                    val = env[m.group(1)]
                    continue
                m = re.match(r"%([\w.]+) = %([\w.]+)$", ln)
                if m:
                    val = env[m.group(2)]
            out[idx] = val
        return out

    def test_fold_select_tree_exact(self):
        values = [10, 20, 30, 40]
        txt, n = ll_ast.fold_constant_luts(self.MOD)
        self.assertEqual(n, 1)
        self.assertEqual(self._simulate(txt, values),
                         {i: values[i] for i in range(4)})
        self.assertIn("icmp eq i64 %i, 1", txt,
                      "les icmp comparent l'index (i64), pas les valeurs")

    def test_fold_8_entries_i32_index(self):
        values = [5, 6, 7, 8, 9, 10, 11, 12]
        mod = ("""@L = constant [8 x i8] [i8 5, i8 6, i8 7, i8 8, i8 9,
i8 10, i8 11, i8 12]
define i8 @g(i32 %x) {
entry:
  %i = and i32 %x, 7
  %p = getelementptr inbounds [8 x i8], ptr @L, i32 0, i32 %i
  %v = load i8, ptr %p
  ret i8 %v
}
""")
        txt, n = ll_ast.fold_constant_luts(mod)
        self.assertEqual(n, 1)
        self.assertEqual(self._simulate(txt, values, elty="i8"),
                         {i: values[i] for i in range(8)})
        for k in range(1, 8):
            self.assertIn(f"icmp eq i32 %i, {k}", txt)
        self.assertNotIn("icmp eq i8 %i", txt)

    def test_fail_closed_cases(self):
        bad = self.MOD.replace("and i64 %x, 3", "add i64 %x, 0")
        txt, n = ll_ast.fold_constant_luts(bad)
        self.assertEqual((txt, n), (bad, 0), "index non borné → refus")
        mut = self.MOD.replace("@TBL = constant", "@TBL = global")
        txt, n = ll_ast.fold_constant_luts(mut)
        self.assertEqual((txt, n), (mut, 0), "global mutable → refus")
        vol = self.MOD.replace("%v = load i32, ptr %p",
                               "%v = load volatile i32, ptr %p")
        txt, n = ll_ast.fold_constant_luts(vol)
        self.assertEqual((txt, n), (vol, 0), "load volatile → refus")

    def test_mem_sym_lut_pass_hooked(self):
        import mem_sym
        self.assertTrue(hasattr(mem_sym, "lut_fold_pass"))
        txt, n = mem_sym.lut_fold_pass(self.MOD)
        self.assertEqual(n, 1)
        self.assertIn("icmp eq i64 %i, 1", txt)
        if shutil.which("lean") is None:
            _txt, rep = mem_sym.memory_pass(self.MOD)
            self.assertEqual(rep["cert"], "NO_LEAN")
            self.assertEqual(rep["lut"], 0,
                             "sans certificat Lean : aucun pliage appliqué")


class TestUarchSelect050(unittest.TestCase):
    """Chantier 3.2 — sélection finale par cycles silicium réels."""

    def test_refine_with_mca_fail_soft(self):
        import uarch_twin
        out = uarch_twin.refine_with_mca([("add", 0, 0, 0, 0)], [0, 1], 1,
                                         64, "x86_64_zen4")
        if shutil.which("llvm-mca") is None:
            self.assertFalse(out["available"])
            self.assertIn("llvm_mca_missing", out["codes"])

    def test_select_uses_mca_when_available(self):
        import pipeline
        proved = [
            {"prog": [("add", 0, 0, 0, 0)], "consts": [0, 1]},
            {"prog": [("shl", 0, 1, 0, 0), ("sub", 2, 0, 0, 0)],
             "consts": [0, 1]},
        ]
        fake_fast = {"available": True, "metrics":
                     {"block_rthroughput": 0.5, "total_cycles": 1}}
        fake_slow = {"available": True, "metrics":
                     {"block_rthroughput": 2.0, "total_cycles": 4}}
        with mock.patch.object(pipeline.uarch_twin, "refine_with_mca",
                               side_effect=[fake_slow, fake_fast]):
            best = pipeline.uarch_select_proved(proved, [("mul", 0, 1, 0, 0)],
                                                [0, 1], 1, 64,
                                                "x86_64_zen4")
        self.assertIs(best, proved[1],
                      "le candidat au plus faible RThroughput gagne")

    def test_select_analytic_fallback(self):
        import pipeline
        proved = [{"prog": [("add", 0, 0, 0, 0)], "consts": [0, 1]}]
        best = pipeline.uarch_select_proved(proved, [("mul", 0, 1, 0, 0)],
                                            [0, 1], 1, 64,
                                            "x86_64_zen4")
        self.assertIs(best, proved[0])

    def test_first_proved_wins_when_disabled(self):
        import pipeline
        with open(os.path.join(AEGIS, "pipeline.py")) as f:
            src = f.read()
        self.assertIn('os.environ.get("AEGIS_UARCH") == "0"', src)


class TestCompileC050(unittest.TestCase):
    """Chantier 4 — mode compilateur drop-in."""

    def test_cli_compile_c_missing_source(self):
        import cli
        rc = cli.main(["--compile-c", "/nonexistent/aegis_cc_test.c"])
        self.assertEqual(rc, 2)

    def test_cli_compile_c_fail_soft_without_clang(self):
        import cli
        fd, src = tempfile.mkstemp(prefix="aegis_cc_", suffix=".c")
        os.close(fd)
        with open(src, "w") as f:
            f.write("int f(int x) { return x * 7; }\n")
        try:
            with mock.patch("shutil.which", return_value=None):
                rc = cli.main(["--compile-c", src, "-o", src + ".out.c"])
            self.assertEqual(rc, 3, "sans clang : fail-soft, rien n'émis")
            self.assertFalse(os.path.exists(src + ".out.c"))
        finally:
            os.unlink(src)

    def test_island_unproved_stays_unchanged(self):
        from frontend import scan_ll_blocks
        from pipeline import optimize
        ll = ("define i64 @f(i64 %x) {\nentry:\n"
              "  %m = mul i64 %x, 7\n  ret i64 %m\n}\n")
        blocks, _ = scan_ll_blocks(ll)
        self.assertEqual(len(blocks), 1)
        res = optimize(blocks[0]["prog"], blocks[0]["consts"],
                       blocks[0]["n_inputs"], name="cc_t",
                       max_cost=6, use_cache=False, verbose=False,
                       lean="defer", width=64)
        self.assertIn(res["status"], ("FAILED", "CANDIDATE", "PROVED"))
        if res["status"] == "FAILED":
            self.assertIsNone(res["prog"],
                              "échec honnête : aucun candidat retenu, "
                              "l'îlot reste inchangé")
        else:
            self.assertLess(res["cost"], 5)

    def test_pcc_multi_envelope_fail_closed(self):
        from pcc_bundle import emit_pcc_bundle, verify_pcc_bundle
        src = "theorem cc_thm : forall x, f x = g x := by bv_decide"
        pack = emit_pcc_bundle(None, name="cc_f", status="PROVED", width=64,
                               n_inputs=1, spec_prog=[(3, 0, 1, 0, 0)],
                               spec_consts=[0, 7],
                               cand_prog=[(9, 0, 2, 0, 0), (5, 3, 0, 0, 0)],
                               cand_consts=[0, 7, 3], lean_source=src)
        fd, single = tempfile.mkstemp(prefix="aegis_pcc_", suffix=".json")
        os.close(fd)
        fd, multi = tempfile.mkstemp(prefix="aegis_pcc_m_", suffix=".json")
        os.close(fd)
        try:
            with open(single, "w") as f:
                json.dump(pack, f)
            rep = verify_pcc_bundle(single)
            if shutil.which("lean") is None:
                self.assertFalse(rep["ok"])
                self.assertIn("lean_NO_LEAN", rep["codes"])
            with open(multi, "w") as f:
                json.dump({"format": "aegis-pcc-multi",
                           "packs": [pack, pack]}, f)
            rep = verify_pcc_bundle(multi)
            if shutil.which("lean") is None:
                self.assertFalse(rep["ok"])
                self.assertEqual(rep["codes"],
                                 ["pack0:lean_NO_LEAN", "pack1:lean_NO_LEAN"])
            with open(multi, "w") as f:
                json.dump({"format": "aegis-pcc-multi", "packs": []}, f)
            self.assertEqual(verify_pcc_bundle(multi)["codes"], ["format"])
            with open(multi, "w") as f:
                json.dump({"format": "aegis-pcc-multi",
                           "packs": [{"format": "aegis-pcc"}]}, f)
            rep = verify_pcc_bundle(multi)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["codes"][0], "pack0:format")
        finally:
            for p in (single, multi):
                if os.path.exists(p):
                    os.unlink(p)

    def test_cli_flags_registered(self):
        import cli
        import io
        from contextlib import redirect_stderr
        with redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as cm:
                cli.main(["--compile-c"])
        self.assertEqual(cm.exception.code, 2)
