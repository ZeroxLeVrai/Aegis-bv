"""Tests V23 — accélérations majeures :
  * cache persistant des chaînes const_mul (const_mul_cache.json) ;
  * réécriture IR in-place --rewrite-ir (fail-closed) ;
  * prune rapide du moteur Rust multi-largeur (engine_word.rs).
Aucun de ces accélérateurs n'affaiblit les oracles : chaque candidat reste
intégralement re-vérifié (Bitwuzla + Lean 4) par le pipeline.
"""
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import parse_spec_ir, prog_on_tests  # noqa: E402
import const_mul  # noqa: E402
from frontend import parse_ll, scan_ll_blocks  # noqa: E402
from slicer import rewrite_ll_blocks  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
SAMPLE_LL = """\
define i64 @g(i64 %x) {
  %d = mul i64 %x, 45
  ret i64 %d
}
"""


def _fresh_cache_env(tmp):
    """Environnement cache isolé + mémo processus const_mul vidé."""
    os.environ["AEGIS_CACHE"] = os.path.join(tmp, "verified_cache.json")
    const_mul._CM_MEMO.clear()


class TestConstMulCache(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.mkdtemp(prefix="aegis_v23_")
        self._old_cache = os.environ.get("AEGIS_CACHE")
        _fresh_cache_env(self._tmp)
        # BFS Python forcé : déterministe, indépendant de rustc.
        self._old_py = os.environ.get("AEGIS_CONST_MUL_PY")
        os.environ["AEGIS_CONST_MUL_PY"] = "1"

    def tearDown(self):
        if self._old_cache is None:
            os.environ.pop("AEGIS_CACHE", None)
        else:
            os.environ["AEGIS_CACHE"] = self._old_cache
        if self._old_py is None:
            os.environ.pop("AEGIS_CONST_MUL_PY", None)
        else:
            os.environ["AEGIS_CONST_MUL_PY"] = self._old_py
        const_mul._CM_MEMO.clear()
        shutil.rmtree(self._tmp, ignore_errors=True)

    def test_cache_file_written_and_hit(self):
        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 45]
        r1 = const_mul.synthesize(spec, consts, 1, width=64)
        self.assertIsNotNone(r1)
        path = const_mul._cache_path()
        self.assertTrue(os.path.exists(path))
        self.assertEqual(os.path.basename(path), "const_mul_cache.json")
        import json
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        self.assertIn("64:45", data)
        # 2e appel : même résultat SANS relancer la recherche (BFS patché).
        with unittest.mock.patch.object(
                const_mul, "_chain_for",
                side_effect=AssertionError("BFS relancé : cache non utilisé")):
            r2 = const_mul.synthesize(spec, consts, 1, width=64)
        self.assertEqual(r1, r2)
        # < 0.1 ms visé sur constante déjà vue (mémo processus).
        import time
        t0 = time.perf_counter()
        const_mul.synthesize(spec, consts, 1, width=64)
        self.assertLess(time.perf_counter() - t0, 0.1)

    def test_corrupt_cache_falls_back(self):
        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 45]
        self.assertIsNotNone(const_mul.synthesize(spec, consts, 1, width=64))
        # cache corrompu : lookup silencieux -> None, synthesize retombe
        # sur le BFS et reste correct.
        with open(const_mul._cache_path(), "w", encoding="utf-8") as f:
            f.write("{corrompu !!")
        const_mul._CM_MEMO.clear()
        self.assertIsNone(const_mul.cache_lookup(64, 45))
        r = const_mul.synthesize(spec, consts, 1, width=64)
        self.assertIsNotNone(r)
        pts = [(random.Random(5).getrandbits(64),)]
        self.assertEqual(
            prog_on_tests(r[0], r[1], 1, pts, 64),
            prog_on_tests(spec, consts, 1, pts, 64))

    def test_cache_poison_not_trusted_without_check(self):
        """Une chaîne mémorisée incohérente est rejetée (fail-closed) :
        le replay lève KeyError -> repli BFS honnête."""
        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 45]
        import json
        path = const_mul._cache_path()
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"64:45": [["add", 0, 99, 0]]}, f)  # étape invalide
        const_mul._CM_MEMO.clear()
        r = const_mul.synthesize(spec, consts, 1, width=64)
        self.assertIsNotNone(r)  # repli BFS, jamais un résultat faux


class TestRewriteIR(unittest.TestCase):
    def test_block_replaced_and_rest_intact(self):
        blocks, _ = scan_ll_blocks(SAMPLE_LL)
        b0 = blocks[0]
        chain = const_mul._shortest_chain(45, 64)
        self.assertIsNotNone(chain)
        prog, cconsts, _last = const_mul._replay_chain(chain, 0, 1, 64)
        omap = {(b0["func"], b0["index"]): {
            "prog": prog, "consts": cconsts, "n_inputs": b0["n_inputs"]}}
        new_text, keys = rewrite_ll_blocks(SAMPLE_LL, omap)
        self.assertEqual(keys, [(b0["func"], b0["index"])])
        self.assertIn("ret i64 %d", new_text)          # ret préservé
        self.assertIn("define i64 @g(i64 %x) {", new_text)
        self.assertNotIn("mul i64", new_text)          # mul remplacé
        self.assertIn("shl i64 %x, 1", new_text)
        # le bloc réécrit se re-parse et reste équivalent à x*45
        prog2, c2, n2 = parse_ll(new_text)
        rng = random.Random(9)
        pts = [(rng.getrandbits(64),) for _ in range(200)]
        want = [((x * 45) & ((1 << 64) - 1)) for x, in pts]
        self.assertEqual(prog_on_tests(prog2, c2, n2, pts, 64), want)

    def test_block_not_in_map_untouched(self):
        new_text, keys = rewrite_ll_blocks(SAMPLE_LL, {})
        self.assertEqual(keys, [])
        self.assertEqual(new_text, SAMPLE_LL)

    def test_temp_used_later_fail_closed(self):
        ll = """define i64 @f(i64 %x, i64 %y) {
entry:
  %a = add i64 %x, %y
  %b = mul i64 %a, 3
  br label %next

next:
  %c = xor i64 %a, %y
  ret i64 %c
}
"""
        blocks, _ = scan_ll_blocks(ll)
        b0 = [b for b in blocks if b["index"] == 0][0]
        omap = {(b0["func"], b0["index"]): {
            "prog": [("add", 0, 1, 0, 0), ("mul", 2, 3, 0, 0)],
            "consts": [0, 1, 3], "n_inputs": b0["n_inputs"]}}
        new_text, keys = rewrite_ll_blocks(ll, omap)
        self.assertEqual(keys, [])          # fail-closed : inchangé
        self.assertIn("%a = add i64 %x, %y", new_text)

    def test_cli_rewrite_requires_scan_file(self):
        r = subprocess.run(
            [sys.executable, os.path.join(PKG, "cli.py"),
             "--rewrite-ir", os.path.join(self._tmp_placeholder(), "o.ll")],
            capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(r.returncode, 2)

    @staticmethod
    def _tmp_placeholder():
        return tempfile.gettempdir()


class TestEngineWordPrune(unittest.TestCase):
    """V23 : le prune rapide (2 premières lanes avant allocation du Vec)
    préserve la sémantique — le moteur retrouve bien les candidats."""

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_multiwidth_search_still_finds(self):
        import engine
        engine.compile_engine()
        for width in (8, 16, 64):
            res = engine.run_engine(
                [("xor", 0, 1, 0, 0)], [0, 1], 2, max_cost=1,
                width=width, node_budget=200_000, threads=1)
            self.assertIsNotNone(res[0], f"width={width}")
            self.assertEqual(res[0], [("xor", 0, 1, 0, 0)])


if __name__ == "__main__":
    unittest.main()
