"""Tests du mémo process-local des preuves Lean auditées."""

import io
import os
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import pipeline  # noqa: E402


class TestLeanMemo(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="aegis_lean_memo_")
        self.path = os.path.join(self.tmp, "aegis_t.lean")
        pipeline._LEAN_MEMO.clear()
        self._orig = pipeline._tcb_orig_certify_ex
        self._env = dict(os.environ)
        os.environ["AEGIS_LEAN_MEMO"] = "1"
        os.environ.pop("AEGIS_STRICT_TCB", None)
        os.environ.pop("AEGIS_KEEP_LEAN", None)

    def tearDown(self):
        pipeline._tcb_orig_certify_ex = self._orig
        pipeline._LEAN_MEMO.clear()
        os.environ.clear()
        os.environ.update(self._env)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _fake_orig(self, calls, status="OK", write_artifact=True):
        def fake(name, target_lean, cand_lean, arity, **kw):
            calls["n"] += 1
            if write_artifact:
                with open(kw["path"], "w", encoding="utf-8") as handle:
                    handle.write("theorem %s : True := by trivial\n" % name)
            return (status, "info-" + status, 0.5, None)
        return fake

    def _audit(self, result=None):
        return mock.patch.object(
            pipeline.tcb_guard, "audit_lean_proof",
            return_value=result or {"ok": True, "codes": []})

    def test_memo_hit_replays_only_after_reaudit(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls)
        with self._audit(), mock.patch.object(pipeline, "_tcb_ledger",
                                               return_value=None), \
                mock.patch("sys.stderr", new=io.StringIO()) as err:
            first = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=True)
            self.assertFalse(os.path.exists(self.path))
            second = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
        self.assertEqual(calls["n"], 1)
        self.assertEqual(first[0], "OK")
        self.assertEqual(second[0], "OK")
        self.assertTrue(os.path.exists(self.path))
        self.assertIn("memo_replay", err.getvalue())

    def test_memo_hit_rejects_when_reaudit_fails(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls)
        audits = [{"ok": True, "codes": []},
                  {"ok": False, "codes": ["tampered"]}]
        with mock.patch.object(pipeline.tcb_guard, "audit_lean_proof",
                               side_effect=audits), \
                mock.patch.object(pipeline, "_tcb_ledger", return_value=None), \
                mock.patch("sys.stderr", new=io.StringIO()):
            first = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=True)
            second = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=True)
        self.assertEqual(first[0], "OK")
        self.assertEqual(second[0], "FAIL")
        self.assertEqual(calls["n"], 1)
        self.assertEqual(len(pipeline._LEAN_MEMO), 0)

    def test_ok_without_artifact_is_fail_closed_and_not_memoized(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(
            calls, write_artifact=False)
        with mock.patch("sys.stderr", new=io.StringIO()) as err:
            first = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
            second = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
        self.assertEqual(first[0], "FAIL")
        self.assertEqual(second[0], "FAIL")
        self.assertEqual(calls["n"], 2)
        self.assertEqual(len(pipeline._LEAN_MEMO), 0)
        self.assertIn("artifact_absent", err.getvalue())

    def test_non_ok_result_emits_tcb_line_and_is_not_memoized(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(
            calls, status="FAIL", write_artifact=False)
        with mock.patch("sys.stderr", new=io.StringIO()) as err:
            first = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
            second = pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
        self.assertEqual(first[0], "FAIL")
        self.assertEqual(second[0], "FAIL")
        self.assertEqual(calls["n"], 2)
        self.assertEqual(len(pipeline._LEAN_MEMO), 0)
        self.assertIn("lean=FAIL", err.getvalue())
        self.assertIn("audit=SKIP(lean=FAIL)", err.getvalue())

    def test_memo_disabled_under_strict_tcb(self):
        os.environ["AEGIS_STRICT_TCB"] = "1"
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls)
        with self._audit(), mock.patch.object(pipeline, "_tcb_ledger",
                                               return_value=None), \
                mock.patch("sys.stderr", new=io.StringIO()):
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
        self.assertEqual(calls["n"], 2)

    def test_memo_enabled_by_default(self):
        os.environ.pop("AEGIS_LEAN_MEMO", None)
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls)
        with self._audit(), mock.patch.object(pipeline, "_tcb_ledger",
                                               return_value=None), \
                mock.patch("sys.stderr", new=io.StringIO()):
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
        self.assertEqual(calls["n"], 1)

    def test_memo_can_be_disabled_explicitly(self):
        os.environ["AEGIS_LEAN_MEMO"] = "0"
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls)
        with self._audit(), mock.patch.object(pipeline, "_tcb_ledger",
                                               return_value=None), \
                mock.patch("sys.stderr", new=io.StringIO()):
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path, cleanup=False)
        self.assertEqual(calls["n"], 2)

    def test_never_memoizes_cex(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(
            calls, status="CEX", write_artifact=False)
        with mock.patch("sys.stderr", new=io.StringIO()):
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
            pipeline._tcb_audit_certify_ex(
                "t", "ta", "ca", 1, path=self.path)
        self.assertEqual(calls["n"], 2)
        self.assertEqual(len(pipeline._LEAN_MEMO), 0)

    def test_memo_key_distinguishes_inputs_and_proof_mode_env(self):
        k1 = pipeline._lean_memo_key("a", "ta", "ca", 1, 64, None, "auto")
        k2 = pipeline._lean_memo_key("a", "ta", "cb", 1, 64, None, "auto")
        k3 = pipeline._lean_memo_key("a", "ta", "ca", 2, 64, None, "auto")
        self.assertNotEqual(k1, k2)
        self.assertNotEqual(k1, k3)
        with mock.patch.dict(os.environ, {"AEGIS_PROOF_MODE": "bv"}):
            k4 = pipeline._lean_memo_key("a", "ta", "ca", 1, 64, None, "auto")
        self.assertNotEqual(k1, k4)


if __name__ == "__main__":
    unittest.main()
