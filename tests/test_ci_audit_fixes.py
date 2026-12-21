"""Régressions issues de l'audit des logs CI."""

import io
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (ROOT, AEGIS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ci_smoke  # noqa: E402
import lean_judge  # noqa: E402
import lean_server  # noqa: E402
import ll_ast  # noqa: E402
import pipeline  # noqa: E402
from benchmarks.ci_corpus_check import check  # noqa: E402
from benchmarks.spec_extract import _prove_entry  # noqa: E402


class TestCiAuditFixes(unittest.TestCase):
    def test_corpus_missing_status_is_an_error(self):
        data = {
            "summary": {"frontend_ok": 8, "blocks": 8},
            "functions": [{"name": "f", "reason": None, "results": [
                {"index": 0, "status": None},
            ]}],
        }
        errors, _proved = check(data)
        self.assertTrue(any("statut manquant" in error for error in errors),
                        errors)

    def test_smoke_results_use_the_uploaded_path(self):
        self.assertEqual(ci_smoke.RESULTS_PATH,
                         os.path.join(ci_smoke.HERE,
                                      "aegis_smoke_results.json"))

    def test_stamp_reader_uses_context_manager(self):
        opened = mock.mock_open(read_data="fingerprint")
        with mock.patch("builtins.open", opened):
            self.assertTrue(ll_ast._stamp_matches("stamp", "fingerprint"))
        self.assertTrue(opened().__exit__.called)

    def test_lean_server_honours_keep_and_cleanup(self):
        tmp = tempfile.mkdtemp(prefix="aegis_lean_keep_")
        path = os.path.join(tmp, "proof.lean")
        code = "theorem proof : True := by trivial\n"
        try:
            with mock.patch("lean_server.run_via_server",
                            return_value=("OK", "ok", 0.01)):
                status, _info, _dt = lean_judge.run_lean(
                    code, path, keep=True)
                self.assertEqual(status, "OK")
                with open(path, encoding="utf-8") as handle:
                    self.assertEqual(handle.read(), code)
                status, _info, _dt = lean_judge.run_lean(
                    code, path, keep=False)
                self.assertEqual(status, "OK")
                self.assertFalse(os.path.exists(path))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_perf_trace_is_emitted_by_proof_worker(self):
        import perf_trace
        perf_trace.reset()
        with mock.patch("benchmarks.spec_extract.run_prove",
                        return_value=[]), \
                mock.patch.dict(os.environ, {"AEGIS_PERF_TRACE": "1"}), \
                mock.patch("sys.stderr", new=io.StringIO()) as err:
            _prove_entry({"blocks": [], "name": "f"}, {}, False)
        self.assertIn("[PERF]", err.getvalue())
        perf_trace.reset()

    def test_ct_failure_has_no_proved_line_or_cache_write(self):
        spec = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]
        with mock.patch.object(pipeline, "certify_ex",
                               return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline, "engine") as engine, \
                mock.patch("constant_time.certify_ct",
                           return_value=("FAIL", "boom", 0.01)), \
                mock.patch.object(pipeline.cache_mod, "store") as store, \
                mock.patch.object(pipeline, "record_rule") as record, \
                mock.patch("sys.stderr", new=io.StringIO()) as err:
            engine.run_engine.return_value = (None, 0, "TIMEOUT")
            engine.compile_engine = lambda: None
            result = pipeline.optimize(
                spec, [], 2, name="ct_audit_regression", use_cache=True,
                verbose=False, lean="inline", certify_ct=True,
                secret_inputs=[0])
        self.assertEqual(result["status"], "FAILED")
        store.assert_not_called()
        record.assert_not_called()
        lines = [line for line in err.getvalue().splitlines()
                 if "ct_audit_regression" in line]
        self.assertFalse(any("verdict=PROVED" in line for line in lines), lines)
        self.assertTrue(any("ct_certificate_failed" in line for line in lines),
                        lines)


class TestLeanServerProtocol(unittest.TestCase):
    def test_empty_initial_diagnostics_do_not_finish_proof(self):
        server = lean_server.LeanServer()
        uri = "file:///tmp/aegis_protocol.lean"
        server.msgs.put({
            "method": "textDocument/publishDiagnostics",
            "params": {"uri": uri, "diagnostics": []},
        })

        def finish_proof():
            server.msgs.put({
                "method": "textDocument/publishDiagnostics",
                "params": {"uri": uri, "diagnostics": [{"message": "final"}]},
            })
            server.msgs.put({
                "method": "$/lean/fileProgress",
                "params": {"textDocument": {"uri": uri}, "processing": []},
            })

        timer = threading.Timer(0.7, finish_proof)
        timer.start()
        try:
            diagnostics = server._drain(time.time() + 2, uri)
        finally:
            timer.join()
        self.assertEqual(diagnostics, [{"message": "final"}])


class TestProcessGroupCleanup(unittest.TestCase):
    @unittest.skipUnless(sys.platform.startswith("linux"),
                         "inspection POSIX via /proc")
    def test_worker_kills_its_child_process_group(self):
        import smt_synth
        from smt_synth import SmtWatchdog
        tmp = tempfile.mkdtemp(prefix="aegis_process_group_")
        pidfile = os.path.join(tmp, "child.pid")
        child_pid = None
        wd = SmtWatchdog()
        previous_watchdog = smt_synth._WATCHDOG
        smt_synth._WATCHDOG = wd
        script = (
            "import json, subprocess, sys, time; "
            "child = subprocess.Popen([sys.executable, '-c', "
            "'import time; time.sleep(120)']); "
            "open(sys.argv[1], 'w').write(str(child.pid)); "
            "print(json.dumps({'ready': True}), flush=True); "
            "time.sleep(120)"
        )
        try:
            with mock.patch.object(wd, "_worker_cmd",
                                   return_value=[sys.executable, "-c", script,
                                                 pidfile]):
                self.assertTrue(wd._spawn())
                with open(pidfile, encoding="ascii") as handle:
                    child_pid = int(handle.read())
                smt_synth._shutdown_watchdog()
                deadline = time.time() + 5
                while time.time() < deadline:
                    try:
                        with open(f"/proc/{child_pid}/stat",
                                  encoding="ascii") as handle:
                            state = handle.read().split()[2]
                    except (FileNotFoundError, ProcessLookupError):
                        break
                    if state == "Z":
                        break
                    time.sleep(0.05)
                else:
                    self.fail("le processus enfant a survécu au watchdog")
        finally:
            smt_synth._WATCHDOG = previous_watchdog
            wd._kill()
            if child_pid is not None:
                try:
                    os.kill(child_pid, 9)
                except (OSError, ProcessLookupError):
                    pass
            shutil.rmtree(tmp, ignore_errors=True)

    @unittest.skipUnless(sys.platform.startswith("linux"),
                         "inspection POSIX via /proc")
    def test_lean_completion_kills_its_child_process_group(self):
        tmp = tempfile.mkdtemp(prefix="aegis_lean_complete_")
        pidfile = os.path.join(tmp, "child.pid")
        child_pid = None
        script = (
            "import subprocess, sys; "
            "child = subprocess.Popen([sys.executable, '-c', "
            "'import time; time.sleep(120)'], stdout=subprocess.DEVNULL, "
            "stderr=subprocess.DEVNULL); "
            "open(sys.argv[1], 'w').write(str(child.pid))"
        )
        try:
            lean_judge._run_lean_process(
                [sys.executable, "-c", script, pidfile], 5)
            with open(pidfile, encoding="ascii") as handle:
                child_pid = int(handle.read())
            deadline = time.time() + 5
            while time.time() < deadline:
                try:
                    with open(f"/proc/{child_pid}/stat",
                              encoding="ascii") as handle:
                        state = handle.read().split()[2]
                except (FileNotFoundError, ProcessLookupError):
                    break
                if state == "Z":
                    break
                time.sleep(0.05)
            else:
                self.fail("le processus enfant Lean a survécu à sa completion")
        finally:
            if child_pid is not None:
                try:
                    os.kill(child_pid, 9)
                except (OSError, ProcessLookupError):
                    pass
            shutil.rmtree(tmp, ignore_errors=True)

    @unittest.skipUnless(sys.platform.startswith("linux"),
                         "inspection POSIX via /proc")
    def test_lean_timeout_kills_its_child_process_group(self):
        tmp = tempfile.mkdtemp(prefix="aegis_lean_process_group_")
        pidfile = os.path.join(tmp, "child.pid")
        child_pid = None
        script = (
            "import subprocess, sys, time; "
            "child = subprocess.Popen([sys.executable, '-c', "
            "'import time; time.sleep(120)']); "
            "open(sys.argv[1], 'w').write(str(child.pid)); "
            "time.sleep(120)"
        )
        try:
            with self.assertRaises(subprocess.TimeoutExpired):
                lean_judge._run_lean_process(
                    [sys.executable, "-c", script, pidfile], 1)
            with open(pidfile, encoding="ascii") as handle:
                child_pid = int(handle.read())
            deadline = time.time() + 5
            while time.time() < deadline:
                try:
                    with open(f"/proc/{child_pid}/stat",
                              encoding="ascii") as handle:
                        state = handle.read().split()[2]
                except (FileNotFoundError, ProcessLookupError):
                    break
                if state == "Z":
                    break
                time.sleep(0.05)
            else:
                self.fail("le processus enfant Lean a survécu au timeout")
        finally:
            if child_pid is not None:
                try:
                    os.kill(child_pid, 9)
                except (OSError, ProcessLookupError):
                    pass
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
