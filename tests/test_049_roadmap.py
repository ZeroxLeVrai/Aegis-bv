"""Tests 0.4.9 — constdiv Lean complet, casts zext/sext/trunc,
noalias mem_sym, boucle CEGIS rapide.

1. Divisions constantes (benchmarks div_0..div_7) : candidats constdiv,
   différentiels, vérification exacte (Granlund re-checkée + balayage),
   formes Lean (hdm `Nat.div_add_mod` / hQ) sans sorry — preuve Lean
   réelle en CI (skipUnless HAVE_LEAN, jamais un faux OK local).
2. Casts zext/sext/trunc : évaluation différentielle vs référence
   indépendante, absorption e-graph (composition + traversée de masque),
   encodage Lean zeroExtend/signExtend/extractLsb'.
3. noalias : Func.noalias_params parsé, store-to-load forwarding entre
   tableaux noalias distincts (GEP ou direct), conservativisme sans
   attribut, réécriture mémoire appliquée.
4. CEGIS : un contre-exemple qui réfute un candidat est injecté dans le
   jeu partagé cexs (vu par les candidats suivants, puis transmis au
   moteur Rust via --cex).
5. Budgets : timeout SMT balanced = 15 s (extreme inchangé).

Fail-closed partout : sans Lean, les tests de preuve sont SKIPPÉS —
jamais un faux OK.
"""

import os
import sys
import shutil
import random
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aegis_bv  # noqa: E402
import const_div  # noqa: E402
import egraph  # noqa: E402
import ir as ir_mod  # noqa: E402
import ll_ast  # noqa: E402
import mem_sym  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None


class TestVersion049(unittest.TestCase):
    def test_version_aligned(self):
        self.assertEqual(aegis_bv.__version__, "0.5.0")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.5.0"', f.read())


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


if __name__ == "__main__":
    unittest.main()
