"""Tests 0.6.2 — toolchain.py (empreinte + sel de cache), perf_trace.py
(spans de temps) et l'intégration du sel dans cache.fingerprint().

Cœur sans outil externe : les versions d'outils sont mockées ; aucun
test ne requiert Lean/Bitwuzla/rustc présents.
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

import toolchain  # noqa: E402
import perf_trace  # noqa: E402
import cache as cache_mod  # noqa: E402


class TestToolchainFingerprint(unittest.TestCase):
    def setUp(self):
        toolchain.reset()

    def test_fingerprint_keys(self):
        fp = toolchain.fingerprint(refresh=True)
        for k in ("aegis", "python", "machine", "system", "lean",
                  "rustc", "clang", "bitwuzla", "emulated"):
            self.assertIn(k, fp)
        self.assertEqual(fp["aegis"], toolchain.__version__)

    def test_fingerprint_memoized(self):
        a = toolchain.fingerprint()
        b = toolchain.fingerprint()
        self.assertEqual(a, b)

    def test_fingerprint_refresh(self):
        toolchain.fingerprint()
        with mock.patch.object(toolchain, "_version_line",
                               return_value="mocked-1.0"):
            fp = toolchain.fingerprint(refresh=True)
        self.assertEqual(fp["lean"], "mocked-1.0")
        self.assertEqual(fp["rustc"], "mocked-1.0")

    def test_version_line_absent_tool(self):
        self.assertIsNone(toolchain._version_line(["outil_inexistant_xyz",
                                                   "--version"]))

    def test_cache_salt_stable_and_hex(self):
        toolchain.reset()
        s1 = toolchain.cache_salt()
        s2 = toolchain.cache_salt()
        self.assertEqual(s1, s2)
        self.assertEqual(len(s1), 16)
        int(s1, 16)  # hexadécimal valide

    def test_cache_salt_covers_verdict_tools_only(self):
        """Le sel ne dépend que de (aegis, lean, bitwuzla) — rustc/clang
        en sont EXCLUS (générateurs, pas verdict)."""
        toolchain.reset()
        with mock.patch.object(toolchain, "_version_line",
                               side_effect=lambda cmd: (
                                   "rustc-A" if cmd[0] == "rustc"
                                   else "clang-B" if cmd[0] == "clang"
                                   else "lean-C" if cmd[0] == "lean" else None
                               )), \
             mock.patch.object(toolchain, "_bitwuzla_version",
                               return_value="bw-1"):
            s1 = toolchain.cache_salt()
            toolchain.reset()
        with mock.patch.object(toolchain, "_version_line",
                               side_effect=lambda cmd: (
                                   "rustc-Z" if cmd[0] == "rustc"
                                   else "clang-Z" if cmd[0] == "clang"
                                   else "lean-C" if cmd[0] == "lean" else None
                               )), \
             mock.patch.object(toolchain, "_bitwuzla_version",
                               return_value="bw-1"):
            s2 = toolchain.cache_salt()
        self.assertEqual(s1, s2,
                         "rustc/clang ne doivent PAS changer le sel de verdict")

    def test_cache_salt_changes_with_lean(self):
        toolchain.reset()
        with mock.patch.object(toolchain, "_version_line",
                               return_value="lean-1"), \
             mock.patch.object(toolchain, "_bitwuzla_version",
                               return_value="bw-1"):
            s1 = toolchain.cache_salt()
            toolchain.reset()
        with mock.patch.object(toolchain, "_version_line",
                               return_value="lean-2"), \
             mock.patch.object(toolchain, "_bitwuzla_version",
                               return_value="bw-1"):
            s2 = toolchain.cache_salt()
        self.assertNotEqual(s1, s2,
                            "changer Lean doit changer le sel de verdict")

    def test_cache_salt_fail_soft(self):
        with mock.patch.object(toolchain, "fingerprint",
                               side_effect=RuntimeError("boom")):
            self.assertEqual(toolchain.cache_salt(),
                             toolchain._SALT_UNAVAILABLE)

    def test_self_test_returns_int(self):
        lines = []
        rc = toolchain.self_test(emit=lines.append)
        self.assertIn(rc, (0, 2))
        self.assertTrue(any("self-test" in ln for ln in lines))


class TestPerfTrace(unittest.TestCase):
    def setUp(self):
        perf_trace.reset()

    def tearDown(self):
        perf_trace.reset()
        os.environ.pop("AEGIS_PERF_TRACE", None)

    def test_disabled_is_noop(self):
        os.environ.pop("AEGIS_PERF_TRACE", None)
        self.assertFalse(perf_trace.enabled())
        with perf_trace.span("x"):
            pass
        perf_trace.note("hits", 5)
        snap = perf_trace.snapshot()
        self.assertEqual(snap["spans"], {})
        self.assertEqual(snap["counters"], {})
        self.assertEqual(perf_trace.total("x"), 0.0)

    def test_enabled_span_and_note(self):
        os.environ["AEGIS_PERF_TRACE"] = "1"
        self.assertTrue(perf_trace.enabled())
        with perf_trace.span("etage"):
            pass
        perf_trace.note("hits", 3)
        perf_trace.note("hits", 2)
        snap = perf_trace.snapshot()
        self.assertEqual(snap["schema_version"], "aegis_perf/1")
        self.assertTrue(snap["enabled"])
        self.assertIn("etage", snap["spans"])
        self.assertEqual(snap["spans"]["etage"]["calls"], 1)
        self.assertGreaterEqual(snap["spans"]["etage"]["seconds"], 0.0)
        self.assertEqual(snap["counters"]["hits"], 5)
        self.assertGreaterEqual(perf_trace.total("etage"), 0.0)

    def test_span_propagates_exception(self):
        os.environ["AEGIS_PERF_TRACE"] = "1"
        with self.assertRaises(ValueError):
            with perf_trace.span("boom"):
                raise ValueError("x")
        self.assertIn("boom", perf_trace.snapshot()["spans"])

    def test_note_bad_value_ignored(self):
        os.environ["AEGIS_PERF_TRACE"] = "1"
        perf_trace.note("k", "pas-un-int")
        self.assertNotIn("k", perf_trace.snapshot()["counters"])

    def test_reset_clears(self):
        os.environ["AEGIS_PERF_TRACE"] = "1"
        with perf_trace.span("x"):
            pass
        perf_trace.note("k", 1)
        perf_trace.reset()
        snap = perf_trace.snapshot()
        self.assertEqual(snap["spans"], {})
        self.assertEqual(snap["counters"], {})


class TestCacheSaltIntegration(unittest.TestCase):
    """L'intégration du sel dans cache.fingerprint() : clé différente
    selon le sel, fail-soft si toolchain indisponible."""

    def test_fingerprint_includes_salt(self):
        prog = [("add", 0, 1, 0, 0)]
        consts = [42]
        with mock.patch.object(cache_mod, "_toolchain_salt",
                               return_value="sel-AAAA"):
            fp1 = cache_mod.fingerprint(prog, consts, 1)
        with mock.patch.object(cache_mod, "_toolchain_salt",
                               return_value="sel-BBBB"):
            fp2 = cache_mod.fingerprint(prog, consts, 1)
        self.assertNotEqual(fp1, fp2,
                            "changer le sel doit changer la clé de cache")
        self.assertEqual(len(fp1), 64)

    def test_fingerprint_stable_same_salt(self):
        prog = [("add", 0, 1, 0, 0)]
        with mock.patch.object(cache_mod, "_toolchain_salt",
                               return_value="sel-STABLE"):
            fp1 = cache_mod.fingerprint(prog, [42], 1)
            fp2 = cache_mod.fingerprint(prog, [42], 1)
        self.assertEqual(fp1, fp2)

    def test_toolchain_salt_fail_soft(self):
        with mock.patch.dict(sys.modules, {"toolchain": None,
                                           "aegis_bv.toolchain": None}):
            salt = cache_mod._toolchain_salt()
        self.assertIsInstance(salt, str)
        self.assertTrue(salt)

    def test_real_salt_matches_toolchain(self):
        """Sans mock : cache._toolchain_salt() == toolchain.cache_salt()."""
        self.assertEqual(cache_mod._toolchain_salt(), toolchain.cache_salt())


if __name__ == "__main__":
    unittest.main()
