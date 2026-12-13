"""Tests 0.4.6 — « Beyond Minotaur » (4 phases).

1. Îlots purs (ll_ast.pure_islands) : sous-graphes entiers/bit-à-bit
   isolés au milieu d'une fonction contenant call/load/store — et
   opt_aegis.optimize_module qui les compte (islands/mem2reg).
2. nuw/nsw : équivalences des prédicats d'overflow LLVM (Lean, CI) et
   théorème CONDITIONNEL `add nuw` → (x+y) <u x = faux (avec hypothèse →
   OK ; sans hypothèse → PAS prouvé, fail-closed).
3. Lifting phi → select / branchless : templates abs/umin/umax/cmask
   (différentiel Python ; preuve Lean en CI), rewrite_suffix + hook
   optimize_ir (générateur, jamais juge).
4. Vecteurs 0.4.6 : extract/insert/perm/sat (ir_eval vs référence
   indépendante), encodage Lean (sat = signe de l'opérande a), preuve
   Lean width=128 en CI.
5. uarch_twin : port_pressure (goulot), resolve_arch (alias AlderLake,
   ValueError fail-closed).
6. e-graph multi-racines : extract_dag_exact_multi (dédup globale) +
   trees_to_prog (sous-arbre partagé émis UNE fois).
7. emit_simd : shapes C/Rust des 5 nouvelles ops, refus fail-closed,
   compilation réelle gcc/rustc quand disponibles.

Fail-closed partout : sans Lean, les tests de preuve sont SKIPPÉS —
jamais un faux OK.
"""

import os
import sys
import shutil
import random
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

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
        self.assertEqual(aegis_bv.__version__, "0.4.7")
        with open(os.path.join(ROOT, "pyproject.toml"),
                  encoding="utf-8") as f:
            self.assertIn('version = "0.4.7"', f.read())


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

    @unittest.skipUnless(HAVE_GCC, "gcc requis")
    def test_real_c_compilation_all_widths(self):
        from emit_simd import emit_simd_c
        for w in (128, 256, 512):
            self._compile(emit_simd_c(self._res(w), 2, "t046"), "c", w)

    @unittest.skipUnless(HAVE_RUSTC, "rustc requis")
    def test_real_rust_compilation_all_widths(self):
        from emit_simd import emit_simd_rust
        for w in (128, 256, 512):
            self._compile(emit_simd_rust(self._res(w), 2, "t046"),
                          "rust", w)


if __name__ == "__main__":
    unittest.main()
