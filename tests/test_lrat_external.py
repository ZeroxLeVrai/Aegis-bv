import os
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import optimal  # noqa: E402


class TestExternalCertificateChecks(unittest.TestCase):
    def setUp(self):
        self.tempdir = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.tempdir.cleanup()

    def path(self, name, content=b"proof\n"):
        path = os.path.join(self.tempdir.name, name)
        with open(path, "wb") as handle:
            handle.write(content)
        return path

    def test_empty_certificate_never_reaches_checker(self):
        path = self.path("empty.lrat", b" \n\t")
        with mock.patch.object(optimal.subprocess, "run") as run:
            status, info = optimal.check_lrat_external(
                path, checker="/fake/lrat-check")
        self.assertEqual(status, "LRAT_INVALID")
        self.assertIn("vide", info)
        run.assert_not_called()

    def test_timeout_is_explicit(self):
        path = self.path("timeout.lrat")
        error = subprocess.TimeoutExpired(["lrat-check"], 0.01)
        with mock.patch.object(optimal.subprocess, "run", side_effect=error):
            status, info = optimal.check_lrat_external(
                path, checker="/fake/lrat-check", timeout=0.01)
        self.assertEqual(status, "LRAT_TIMEOUT")
        self.assertIn("expiré", info)

    def test_drat_is_not_reported_as_lrat(self):
        path = self.path("proof.drat")
        result = mock.Mock(returncode=0, stdout="checked", stderr="")
        with mock.patch.object(optimal.subprocess, "run",
                               return_value=result) as run:
            status, _ = optimal.check_lrat_external(
                path, checker=["/fake/drat-trim", "formula.cnf"])
        self.assertEqual(status, "DRAT_CHECKED")
        self.assertEqual(run.call_args.args[0],
                         ["/fake/drat-trim", "formula.cnf", path])

    def test_checker_os_error_is_fail_closed(self):
        path = self.path("error.lrat")
        with mock.patch.object(optimal.subprocess, "run",
                               side_effect=OSError("missing checker")):
            status, info = optimal.check_lrat_external(
                path, checker="/fake/lrat-check")
        self.assertEqual(status, "LRAT_ERROR")
        self.assertIn("missing checker", info)


if __name__ == "__main__":
    unittest.main()
