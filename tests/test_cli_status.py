"""Tests du CLI : codes retour honnêtes, artefact uniquement si preuve OK."""

import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cli  # noqa: E402
from ir import MASK, prog_cost, prog_to_lean  # noqa: E402

HAVE_ALL = all(shutil.which(t) for t in ("lean", "rustc"))


def failed_res(spec_cost=2):
    return {"status": "FAILED", "cost": None, "spec_cost": spec_cost,
            "stage": None, "prog": None, "consts": None, "lean": None,
            "lean_s": 0.0, "seconds": 1.0}


def proved_res(spec_cost=2, cost=1):
    prog = [("shl", 0, 2, 0, 1)]
    return {"status": "PROVED", "cost": cost, "spec_cost": spec_cost,
            "stage": "egraph", "prog": prog, "consts": [0, 1],
            "lean": "(théorème)", "lean_s": 0.1, "seconds": 1.0}


class CliCase(unittest.TestCase):
    def _run_cli(self, tmp, res, lean_status="OK"):
        out = os.path.join(tmp, "Optimized.lean")
        js = os.path.join(tmp, "report.json")

        def fake_run_lean(code, path, arity, keep=False):
            if lean_status == "OK":
                with open(path, "w") as f:
                    f.write(code)
            return (lean_status, "info" if lean_status != "OK" else "", 0.1)

        buf = io.StringIO()
        with mock.patch.object(cli, "optimize", return_value=res), \
                mock.patch.object(cli, "run_lean", side_effect=fake_run_lean), \
                redirect_stdout(buf):
            code = cli.main(["--expr", "(x + x)", "--arity", "1",
                             "--no-cache", "--out", out, "--json", js])
        payload = None
        if os.path.exists(js):
            with open(js) as f:
                payload = json.load(f)
        return code, out, payload, buf.getvalue()


class TestFailedNoArtifact(CliCase):
    def test_failed_writes_no_lean_file(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            code, out, payload, text = self._run_cli(tmp, failed_res())
            self.assertEqual(code, 2)
            self.assertFalse(os.path.exists(out))
            self.assertFalse(payload["artifact_written"])
            self.assertNotIn("bv_decide", text.split("livrable")[0])
        finally:
            shutil.rmtree(tmp)

    def test_failed_json_has_lean_status(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            code, _out, payload, _t = self._run_cli(tmp, failed_res())
            self.assertEqual(payload["lean_status"], "NO_ARTIFACT")
            self.assertEqual(payload["result"]["status"], "FAILED")
        finally:
            shutil.rmtree(tmp)


class TestProvedArtifact(CliCase):
    def test_proved_writes_artifact_after_recheck(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            code, out, payload, _t = self._run_cli(tmp, proved_res())
            self.assertEqual(code, 0)
            self.assertTrue(os.path.exists(out))
            with open(out) as f:
                content = f.read()
            self.assertIn("bv_decide", content)
            self.assertTrue(payload["artifact_written"])
            self.assertEqual(payload["lean_status"], "OK")
        finally:
            shutil.rmtree(tmp)

    def test_lean_timeout_refuses_artifact(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            code, out, payload, _t = self._run_cli(
                tmp, proved_res(), lean_status="TIMEOUT")
            self.assertEqual(code, 4)
            self.assertFalse(os.path.exists(out))
            self.assertFalse(payload["artifact_written"])
            self.assertEqual(payload["lean_status"], "TIMEOUT")
        finally:
            shutil.rmtree(tmp)

    def test_lean_fail_refuses_artifact(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            code, out, payload, _t = self._run_cli(
                tmp, proved_res(), lean_status="FAIL")
            self.assertEqual(code, 4)
            self.assertFalse(os.path.exists(out))
        finally:
            shutil.rmtree(tmp)


class TestCostMismatch(CliCase):
    def test_wrong_cost_rejected(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_")
        try:
            res = proved_res()
            res["cost"] = 7
            code, out, payload, _t = self._run_cli(tmp, res)
            self.assertEqual(code, 3)
            self.assertFalse(os.path.exists(out))
            self.assertFalse(payload["artifact_written"])
            self.assertEqual(payload["lean_status"], "COST_MISMATCH")
        finally:
            shutil.rmtree(tmp)

    def test_correct_cost_matches_prog_cost(self):
        res = proved_res()
        self.assertEqual(prog_cost(res["prog"]), res["cost"])


@unittest.skipUnless(HAVE_ALL, "lean/rustc indisponibles")
class TestRealPipeline(unittest.TestCase):
    def test_real_proved_produces_verified_lean(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_real_")
        out = os.path.join(tmp, "Optimized.lean")
        try:
            buf = io.StringIO()
            with redirect_stdout(buf):
                code = cli.main(["--expr", "(x * 1)", "--arity", "1",
                                 "--consts", "0,1", "--max-cost", "2",
                                 "--fresh-cache", "--out", out])
            self.assertEqual(code, 0, msg=buf.getvalue()[-800:])
            self.assertTrue(os.path.exists(out))
        finally:
            shutil.rmtree(tmp)

    def test_real_already_optimal_fails_without_artifact(self):
        tmp = tempfile.mkdtemp(prefix="v13_cli_real_")
        out = os.path.join(tmp, "Optimized.lean")
        try:
            buf = io.StringIO()
            with redirect_stdout(buf):
                code = cli.main(["--expr", "(x + 1)", "--arity", "1",
                                 "--max-cost", "2", "--fresh-cache",
                                 "--out", out])
            self.assertEqual(code, 2)
            self.assertFalse(os.path.exists(out))
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main()
