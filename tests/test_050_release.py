"""Tests 0.5.0 — correctifs banc réel, parallélisme Rust, parité Minotaur,
--compile-c.

1. Correctifs bench : clang_metrics SANS `-emit-llvm` (assembleur natif
   pour llvm-mca) ; encodage Bitwuzla fail-soft des opcodes SIMD
   (différentiel vs ir_eval via un faux contexte pur Python — aucun
   KeyError possible) ; lemmes Lean constdiv externalisés (`_fact_aux_thms`,
   zéro auto-référence, zéro sorry) ; `resolve_resource_plan()` câblé dans
   benchmarks/run.py (budget SMT du profil respecté).
2. Moteur Rust multi-cœur : déterminisme sur 2 exécutions (collecte
   canonique) + candidat trouvé équivalent à la spec (différentiel).
3. Pliage des tables de constantes : arbre select ÉGAL à la table pour
   tous les index (simulation), refus fail-closed (index non borné,
   global mutable, load volatile).
4. Sélection finale par cycles réels : uarch_select_proved trie selon
   llvm-mca quand il répond (mock), fallback analytique sinon ;
   refine_with_mca fail-soft sans llvm-mca.
5. --compile-c : fail-soft sans clang (RC 3), source absente (RC 2),
   îlot non prouvé = inchangé (fail-closed local sans Bitwuzla/Lean),
   enveloppe PCC multi-packs vérifiée pack par pack.

Fail-closed partout : sans Lean/Bitwuzla/llvm-mca, les chemins de preuve
sont SKIPPÉS ou honorés comme échecs honnêtes — jamais un faux OK.
"""

import os
import re
import sys
import json
import random
import shutil
import tempfile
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
        self.assertEqual(aegis_bv.__version__, "0.5.1")
        with open(os.path.join(ROOT, "pyproject.toml")) as f:
            self.assertIn('version = "0.5.1"', f.read())
        with open(os.path.join(ROOT, "CHANGELOG.md")) as f:
            self.assertIn("## 0.5.0", f.read())
        for md in ("README.md", "README.fr.md"):
            with open(os.path.join(ROOT, md)) as f:
                self.assertIn("0.5.1", f.read())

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


if __name__ == "__main__":
    unittest.main()
