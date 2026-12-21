"""V19 — Tests de régression hardening (P0/P1).

Contrats vérifiés :
- Lean fail-closed : certify_batch n'accepte JAMAIS une preuve sans code
  retour 0 et un rapport #print axioms unique et conforme.
- Cache : SSA stricte (pas de lecture de registre non encore produit) et
  liaison de l'entrée au fingerprint de la spec demandée + à la largeur.
- ci_smoke : le cache utilisateur est isolé AVANT tout cache.clear().
- boot : aucune donnée détruite (pull échoué conservé, archive hostile
  refusée, installation par rename avec backup restauré).
- engine.compile_engine : échec rustc sans troncature du binaire ni du stamp.
"""

import io
import os
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, "aegis_bv"))
sys.path.insert(0, HERE)

import cache as cache_mod            # noqa: E402
import lean_judge                    # noqa: E402
import engine as engine_mod          # noqa: E402
import boot                          # noqa: E402


class TestCacheSSA(unittest.TestCase):
    def test_first_instruction_cannot_read_future_register(self):
        # n_base = 1 + 2 = 3 ; à l'instruction 0, seuls 0..2 existent.
        self.assertFalse(cache_mod._validate_prog(
            [("add", 0, 3, 0, 0)], [0, 1], 1))

    def test_valid_chain_reads_only_produced_registers(self):
        # i0 lit 0,1 (base) ; i1 lit 3 (sortie de i0) et 0.
        self.assertTrue(cache_mod._validate_prog(
            [("add", 0, 1, 0, 0), ("xor", 3, 0, 0, 0)], [0, 1], 1))

    def test_negative_bool_and_nonint_registers_rejected(self):
        self.assertFalse(cache_mod._validate_prog(
            [("add", -1, 0, 0, 0)], [0, 1], 1))
        self.assertFalse(cache_mod._validate_prog(
            [("add", True, 0, 0, 0)], [0, 1], 1))
        self.assertFalse(cache_mod._validate_prog(
            [("add", "0", 0, 0, 0)], [0, 1], 1))
        self.assertFalse(cache_mod._validate_prog(
            [("add", 0, 1, 0, 0)], [0, 1], True))

    def test_empty_and_malformed_rejected(self):
        self.assertFalse(cache_mod._validate_prog([], [0, 1], 1))
        self.assertFalse(cache_mod._validate_prog("add", [0, 1], 1))
        self.assertFalse(cache_mod._validate_prog([("add", 0, 1)], [0, 1], 1))


class TestCacheSpecBinding(unittest.TestCase):
    def setUp(self):
        fd, path = tempfile.mkstemp(suffix="verified_cache.json")
        os.close(fd)
        os.remove(path)
        self._old = os.environ.get("AEGIS_CACHE")
        os.environ["AEGIS_CACHE"] = path
        self.path = path
        self.spec_a = [("add", 0, 1, 0, 0)]
        self.spec_b = [("xor", 0, 1, 0, 0)]
        self.consts = [0, 1]

    def tearDown(self):
        if self._old is None:
            os.environ.pop("AEGIS_CACHE", None)
        else:
            os.environ["AEGIS_CACHE"] = self._old
        if os.path.exists(self.path):
            os.remove(self.path)

    def _entry(self, name, spec):
        fp = cache_mod.fingerprint(spec, self.consts, 1)
        entry = cache_mod.build_entry(
            name, spec, self.consts, [("sub", 0, 1, 0, 0)], self.consts, 1,
            "LEANCODE")
        cache_mod.store(fp, entry)
        return fp

    def test_lookup_with_other_spec_returns_none(self):
        fp_a = self._entry("t", self.spec_a)
        calls = []

        def verify(code, path, arity):
            calls.append(code)
            return ("OK", None, 0.0)

        self.assertIsNone(cache_mod.lookup(
            fp_a, "t", self.spec_b, self.consts, 1, verify))
        self.assertEqual(calls, [])

    def test_lookup_with_fp_of_other_spec_returns_none(self):
        self._entry("t", self.spec_a)
        fp_b = cache_mod.fingerprint(self.spec_b, self.consts, 1)
        self.assertIsNone(cache_mod.lookup(
            fp_b, "t", self.spec_a, self.consts, 1,
            lambda c, p, a: ("OK", None, 0.0)))

    def test_width_mismatch_rejected(self):
        fp = self._entry("t", self.spec_a)
        self.assertIsNone(cache_mod.lookup(
            fp, "t", self.spec_a, self.consts, 1,
            lambda c, p, a: ("OK", None, 0.0), width=16))

    def test_coherent_entry_always_replays_lean(self):
        fp = self._entry("t", self.spec_a)
        with mock.patch.object(lean_judge, "build_lean",
                               return_value="LEANCODE"):
            calls = []

            def verify(code, path, arity):
                calls.append(code)
                return ("OK", None, 0.0)

            entry = cache_mod.lookup(fp, "t", self.spec_a, self.consts, 1,
                                     verify)
        self.assertIsNotNone(entry)
        self.assertEqual(calls, ["LEANCODE"])


class TestLeanBatchFailClosed(unittest.TestCase):
    def _run(self, returncode, stdout, stderr=""):
        fake = mock.Mock(returncode=returncode, stdout=stdout, stderr=stderr)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "suite.lean")
            with mock.patch.object(lean_judge, "_run_lean_process",
                                   return_value=fake):
                return lean_judge.certify_batch(
                    [("t", "x", "x", 1)], path)

    def test_returncode_one_with_apparent_ok_report_is_fail(self):
        out = "'t' does not depend on any axioms"
        results, _code, _dt = self._run(1, out)
        self.assertEqual(results["t"][0], "FAIL")

    def test_error_in_output_is_fail(self):
        out = "error: something failed\n't' does not depend on any axioms"
        results, _code, _dt = self._run(0, out)
        self.assertEqual(results["t"][0], "FAIL")

    def test_missing_or_duplicated_report_is_fail(self):
        results, _code, _dt = self._run(0, "nothing here")
        self.assertEqual(results["t"][0], "FAIL")
        results, _code, _dt = self._run(
            0, "'t' does not depend on any axioms\n"
               "'t' does not depend on any axioms")
        self.assertEqual(results["t"][0], "FAIL")

    def test_forbidden_axiom_and_sorry_rejected(self):
        out = "'t' depends on axioms: [propext, Lean.trustCompiler, sorryAx]"
        results, _code, _dt = self._run(0, out)
        self.assertEqual(results["t"][0], "FAIL")
        out = "'t' depends on axioms: [someForeignAx]"
        results, _code, _dt = self._run(0, out)
        self.assertEqual(results["t"][0], "FAIL")

    def test_valid_report_with_returncode_zero_is_ok(self):
        out = "'t' does not depend on any axioms"
        results, _code, _dt = self._run(0, out)
        self.assertEqual(results["t"][0], "OK")
        out = "'t' depends on axioms: [propext, Classical.choice]"
        results, _code, _dt = self._run(0, out)
        self.assertEqual(results["t"][0], "OK")

    def test_injection_name_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            for bad in ("evil;exec", "a b", "x#y\n", ""):
                with self.assertRaises(ValueError):
                    lean_judge.certify_batch(
                        [(bad, "x", "x", 1)],
                        os.path.join(d, "s.lean"))
            with self.assertRaises(ValueError):
                lean_judge.build_lean("bad name", "x", "x", 1)


class TestBootNoDataLoss(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_boot_test_")
        self.repo = os.path.join(self.tmp, "repo")
        os.makedirs(self.repo)
        with open(os.path.join(self.repo, "menu.py"), "w") as f:
            f.write("# sentinel\n")
        with open(os.path.join(self.repo, "sentinel.txt"), "w") as f:
            f.write("precieux\n")
        os.makedirs(os.path.join(self.repo, ".git"))

    def tearDown(self):
        import shutil
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_failed_git_pull_preserves_checkout(self):
        failed = mock.Mock(returncode=1, stdout="", stderr="network down")
        with mock.patch.object(boot, "_git", return_value=failed):
            path, how = boot.ensure_repo(self.repo)
        self.assertEqual(how, "git pull failed; checkout preserved")
        self.assertTrue(os.path.isfile(os.path.join(self.repo, "sentinel.txt")))
        self.assertTrue(os.path.isfile(os.path.join(self.repo, "menu.py")))

    def test_git_checkout_attempts_pull(self):
        ok = mock.Mock(returncode=0, stdout="", stderr="")
        with mock.patch.object(boot, "_git", return_value=ok) as git_mock:
            path, how = boot.ensure_repo(self.repo)
        self.assertEqual(how, "git pull")
        git_mock.assert_called_once()
        self.assertIn("pull", git_mock.call_args[0])

    def test_archive_install_refetches_via_staging(self):
        repo_archive = os.path.join(self.tmp, "archive_install")
        os.makedirs(repo_archive)
        with open(os.path.join(repo_archive, "menu.py"), "w") as f:
            f.write("# old archive\n")
        seen = {}

        def fake_fetch(p):
            seen["path"] = p
            return "archive tar.gz"

        with mock.patch.object(boot, "_git") as git_mock, \
             mock.patch.object(boot, "_fetch_staged", side_effect=fake_fetch):
            path, how = boot.ensure_repo(repo_archive)
        self.assertEqual(how, "archive tar.gz")
        self.assertEqual(seen["path"], repo_archive)
        git_mock.assert_not_called()
        self.assertTrue(os.path.isfile(os.path.join(repo_archive, "menu.py")))

    def test_is_git_checkout_distinguishes_worktree_file(self):
        self.assertTrue(boot.is_git_checkout(self.repo))
        plain = os.path.join(self.tmp, "plain")
        os.makedirs(plain)
        with open(os.path.join(plain, "menu.py"), "w") as f:
            f.write("x\n")
        self.assertFalse(boot.is_git_checkout(plain))
        with open(os.path.join(plain, ".git"), "w") as f:
            f.write("gitdir: /somewhere\n")
        self.assertTrue(boot.is_git_checkout(plain))

    def test_safe_extract_refuses_traversal_symlink_and_device(self):
        with tempfile.TemporaryDirectory() as d:
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as tf:
                data = b"x"
                ti = tarfile.TarInfo("../evil")
                ti.size = len(data)
                tf.addfile(ti, io.BytesIO(data))
            with self.assertRaises(RuntimeError):
                boot._safe_extract(tarfile.open(fileobj=io.BytesIO(
                    buf.getvalue())), d)
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as tf:
                ti = tarfile.TarInfo("link")
                ti.type = tarfile.SYMTYPE
                ti.linkname = "/etc/passwd"
                tf.addfile(ti)
            with self.assertRaises(RuntimeError):
                boot._safe_extract(tarfile.open(fileobj=io.BytesIO(
                    buf.getvalue())), d)
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as tf:
                ti = tarfile.TarInfo("dev")
                ti.type = tarfile.CHRTYPE
                ti.devmajor = 1
                ti.devminor = 3
                tf.addfile(ti)
            with self.assertRaises(RuntimeError):
                boot._safe_extract(tarfile.open(fileobj=io.BytesIO(
                    buf.getvalue())), d)

    def test_install_failure_restores_backup(self):
        staged = os.path.join(self.tmp, "staged")
        os.makedirs(staged)
        real_replace = os.replace

        def flaky_replace(src, dst, *a, **kw):
            if src == staged:
                raise OSError("disk full")
            return real_replace(src, dst, *a, **kw)

        with mock.patch.object(boot.os, "replace", side_effect=flaky_replace):
            with self.assertRaises(OSError):
                boot._install_staged(self.repo, staged)
        self.assertTrue(os.path.isfile(os.path.join(self.repo, "sentinel.txt")))
        self.assertFalse(os.path.exists(self.repo + ".previous"))

    def test_existing_previous_refused_without_overwrite(self):
        with open(self.repo + ".previous", "w") as f:
            f.write("ancien\n")
        staged = os.path.join(self.tmp, "staged")
        os.makedirs(staged)
        with self.assertRaises(RuntimeError):
            boot._install_staged(self.repo, staged)
        self.assertTrue(os.path.isfile(os.path.join(self.repo, "sentinel.txt")))
        with open(self.repo + ".previous") as f:
            self.assertEqual(f.read(), "ancien\n")


class TestSmokeCacheIsolation(unittest.TestCase):
    def test_smoke_discovery_is_serial_to_avoid_resource_contention(self):
        import contextlib
        import ci_smoke
        import time
        active = 0
        peak = 0

        def fake_optimize(*_args, **_kwargs):
            nonlocal active, peak
            active += 1
            peak = max(peak, active)
            time.sleep(0.005)
            active -= 1
            return {"status": "FAILED", "cost": None, "stage": None,
                    "seconds": 0.0}

        with mock.patch.object(ci_smoke, "optimize",
                               side_effect=fake_optimize), \
                mock.patch.object(ci_smoke.cache, "clear"), \
                mock.patch.object(ci_smoke.egraph, "_RULES_CACHE",
                                  dict(ci_smoke.egraph._RULES_CACHE)), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ci_smoke.main(), 1)
        self.assertEqual(peak, 1)

    def test_aegis_cache_points_inside_smoke_dir_before_clear(self):
        import ci_smoke
        recorded = {}

        def spy_clear():
            recorded["cache"] = os.environ.get("AEGIS_CACHE", "")
            recorded["rules"] = os.environ.get("AEGIS_RULES", "")

        sentinel_dir = os.path.join(tempfile.mkdtemp(prefix="aegis_user_"),
                                    ".cache")
        os.makedirs(sentinel_dir, exist_ok=True)
        sentinel = os.path.join(sentinel_dir, "verified_cache.json")
        with open(sentinel, "w") as f:
            f.write("{}")

        old_env = {k: os.environ.get(k) for k in ("AEGIS_CACHE", "AEGIS_RULES")}
        try:
            os.environ["AEGIS_CACHE"] = sentinel
            os.environ.pop("AEGIS_RULES", None)
            with mock.patch.object(cache_mod, "clear", side_effect=spy_clear), \
                 mock.patch.object(ci_smoke.cache, "clear",
                                   side_effect=spy_clear), \
                 mock.patch.object(ci_smoke.egraph, "_RULES_CACHE",
                                   dict(ci_smoke.egraph._RULES_CACHE)), \
                 mock.patch.object(ci_smoke, "optimize",
                                   side_effect=RuntimeError("stop")):
                with self.assertRaises(RuntimeError):
                    ci_smoke.main()
        finally:
            for k, v in old_env.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

        self.assertEqual(recorded.get("cache"), os.path.join(
            ci_smoke.SMOKE_DIR, "verified_cache.json"))
        self.assertEqual(recorded.get("rules"), os.path.join(
            ci_smoke.SMOKE_DIR, "learned_rules.json"))
        self.assertTrue(os.path.isfile(sentinel),
                        "le cache utilisateur sentinelle a été supprimé")


class TestAtomicRustCompile(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_build_test_")
        self._old = (engine_mod.BUILD_DIR, engine_mod.ENGINE_BIN)
        engine_mod.BUILD_DIR = self.tmp
        engine_mod.ENGINE_BIN = os.path.join(self.tmp, "aegis_engine")

    def tearDown(self):
        engine_mod.BUILD_DIR, engine_mod.ENGINE_BIN = self._old
        import shutil
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_rustc_failure_leaves_binary_and_stamp_untouched(self):
        with open(engine_mod.ENGINE_BIN, "wb") as f:
            f.write(b"OLDBIN")
        with open(os.path.join(engine_mod.BUILD_DIR, "engine.stamp"), "w") as f:
            f.write("OLDSTAMP")
        failed = mock.Mock(returncode=1, stdout="", stderr="rustc error")
        with mock.patch.object(engine_mod.subprocess, "run",
                               return_value=failed):
            with self.assertRaises(RuntimeError):
                engine_mod.compile_engine(force=True)
        with open(engine_mod.ENGINE_BIN, "rb") as f:
            self.assertEqual(f.read(), b"OLDBIN")
        with open(os.path.join(engine_mod.BUILD_DIR, "engine.stamp")) as f:
            self.assertEqual(f.read(), "OLDSTAMP")

    def test_successful_compile_replaces_atomically(self):
        fp = engine_mod._src_fingerprint()

        def fake_rustc(args, **kw):
            out = args[args.index("-o") + 1]
            with open(out, "wb") as f:
                f.write(b"NEWBIN")
            return mock.Mock(returncode=0, stdout="", stderr="")

        with mock.patch.object(engine_mod.subprocess, "run",
                               side_effect=fake_rustc):
            engine_mod.compile_engine(force=True)
        with open(engine_mod.ENGINE_BIN, "rb") as f:
            self.assertEqual(f.read(), b"NEWBIN")
        with open(os.path.join(engine_mod.BUILD_DIR, "engine.stamp")) as f:
            self.assertEqual(f.read(), fp)
        leftovers = [n for n in os.listdir(engine_mod.BUILD_DIR)
                     if n.startswith(("aegis_engine.", "engine.stamp."))]
        self.assertEqual(leftovers, [])


if __name__ == "__main__":
    unittest.main()
