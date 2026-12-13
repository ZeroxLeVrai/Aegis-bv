"""Tests 0.4.5 — « Ultra-Léger & Plus Fort que Minotaur ».

1. Parseur AST LLVM récursif descendant en Python pur (ll_ast.py) :
   structs, vecteurs, phi multi-branches, samesign, métadonnées, spans
   absolus, mini-fonctions validées par parse_ll.
2. Sémantique Alive2 (val, poison) dans Lean 4 : build_poison_refinement_lean
   (exécuté par Lean quand disponible — CI —, skip sinon, jamais un faux OK).
3. Mémoire symbolique (mem_sym.py) : certificats Lean du modèle mémoire,
   forwarding + lectures redondantes FAIL-CLOSED (sans Lean : aucune
   réécriture mémoire).
4. Serveur Lean persistant (lean_server.py) : mapping diagnostics, repli
   subprocess transparent, désactivation AEGIS_LEAN_SERVER=0.
5. uarch pré-preuve (_rank_cycles) + émission Rust NEON (cfg aarch64).

Fail-closed partout : aucun statut promu sans preuve réelle.
"""

import os
import sys
import shutil
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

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
        self.assertEqual(aegis_bv.__version__, "0.4.5")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.4.5"', f.read())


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
        self.assertEqual(len(prog), 3)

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
                with mock.patch("subprocess.run",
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


if __name__ == "__main__":
    unittest.main()
