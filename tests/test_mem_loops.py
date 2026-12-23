import os
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for path in (AEGIS, ROOT):
    if path not in sys.path:
        sys.path.insert(0, path)

import ll_ast
import mem_sym
from mem_loops import (bounded_memory_pass, rewrite_bounded_memory_function,
                       scan_bounded_memory_loops)


HAVE_LEAN = shutil.which("lean") is not None


def loop_module(index="%i", width=32, trip=4, guarded=True, noalias=True):
    type_name = "i32" if width == 32 else "i8"
    align = 4 if width == 32 else 1
    pointer = "ptr noalias %buf" if noalias else "ptr %buf"
    guard = (f"  %bound = icmp eq i64 %len, {trip}\n"
             f"  br i1 %bound, label %loop, label %exit\n") if guarded else \
            "  br label %loop\n"
    params = pointer + ", i64 %len"
    return f"""define void @f({params}) {{
entry:
{guard}loop:
  %i = phi i64 [ 0, %entry ], [ %inc, %loop ]
  %p = getelementptr inbounds {type_name}, ptr %buf, i64 {index}
  %v = load {type_name}, ptr %p, align {align}
  %next = add {type_name} %v, 1
  store {type_name} %next, ptr %p, align {align}
  %inc = add i64 %i, 1
  %cond = icmp ult i64 %inc, {trip}
  br i1 %cond, label %loop, label %exit
exit:
  ret void
}}
"""


def accept(_code, names):
    return {name: ("OK", name, 0.0) for name in names}


def reject(_code, names):
    return {name: ("FAIL", "injected", 0.0) for name in names}


class TestBoundedMemoryLoops(unittest.TestCase):
    def test_guarded_i32_loop_is_unrolled(self):
        text = loop_module()
        plans = scan_bounded_memory_loops(text)
        self.assertEqual(len(plans), 1)
        self.assertEqual(plans[0]["trip"], 4)
        out = rewrite_bounded_memory_function(text, plans[0])
        self.assertNotIn("phi i64", out)
        self.assertEqual(out.count("getelementptr inbounds i32"), 4)
        self.assertIn("label %exit", out)

    def test_constant_index_enables_inter_iteration_forwarding(self):
        text = loop_module(index="0")
        plans = scan_bounded_memory_loops(text)
        self.assertEqual(len(plans), 1)
        out, report = bounded_memory_pass(text, certifier=accept)
        self.assertEqual(report["status"], "OK")
        func = ll_ast.parse_module(out).functions[0]
        candidates = mem_sym.memory_candidates(func)
        self.assertEqual(len(candidates), 3)
        self.assertTrue(all(c["kind"] == "forward" for c in candidates))
        rewritten, applied = mem_sym.rewrite_memory(
            out, {"f": (func.line_first, func.line_last, candidates)})
        self.assertEqual(len(applied), 3)
        self.assertIn("%next.u1 = add i32 %next.u0 , 1", rewritten)

    def test_failed_certificate_keeps_original(self):
        text = loop_module()
        out, report = bounded_memory_pass(text, certifier=reject)
        self.assertEqual(out, text)
        self.assertEqual(report["status"], "FAIL")
        self.assertEqual(report["unrolled"], 0)

    def test_disabled_certification_keeps_original(self):
        text = loop_module()
        out, report = bounded_memory_pass(text, certifier=False)
        self.assertEqual(out, text)
        self.assertEqual(report["status"], "SKIPPED")
        self.assertEqual(report["unrolled"], 0)

    def test_multiple_functions_have_distinct_certificates(self):
        text = loop_module() + loop_module().replace("@f(", "@g(")

        def certifier(code, names):
            self.assertEqual(len(names), len(set(names)))
            self.assertEqual(code.count("import Std.Tactic.BVDecide"), 1)
            return {name: ("OK", name, 0.0) for name in names}

        out, report = bounded_memory_pass(text, certifier=certifier)
        self.assertEqual(report["status"], "OK")
        self.assertEqual(report["unrolled"], 2)
        self.assertNotIn("phi i64", out)

    def test_missing_guard_or_noalias_is_refused(self):
        self.assertEqual(scan_bounded_memory_loops(loop_module(guarded=False)), [])
        self.assertEqual(scan_bounded_memory_loops(loop_module(noalias=False)), [])

    def test_flags_and_metadata_are_refused(self):
        for old, new in (("%next = add i32", "%next = add nsw i32"),
                         ("%next = add i32", "%next = add nuw i32"),
                         ("getelementptr inbounds i32",
                          "getelementptr inbounds inrange i32"),
                         ("br i1 %cond, label %loop, label %exit",
                          "br i1 %cond, label %loop, label %exit, !prof !0")):
            self.assertEqual(scan_bounded_memory_loops(
                loop_module().replace(old, new)), [], new)

    def test_dynamic_or_excessive_bounds_are_refused(self):
        dynamic = loop_module().replace("icmp ult i64 %inc, 4",
                                        "icmp ult i64 %inc, %len")
        self.assertEqual(scan_bounded_memory_loops(dynamic), [])
        excessive = loop_module(trip=17).replace("icmp eq i64 %len, 17",
                                                  "icmp eq i64 %len, 17")
        self.assertEqual(scan_bounded_memory_loops(excessive), [])

    def test_uint8_and_sixteen_iterations_are_supported_by_the_scan(self):
        text = loop_module(index="%i", width=8, trip=16)
        plans = scan_bounded_memory_loops(text)
        self.assertEqual(len(plans), 1)
        self.assertEqual(plans[0]["width"], 8)
        self.assertEqual(plans[0]["trip"], 16)
        out, report = bounded_memory_pass(text, certifier=accept)
        self.assertEqual(report["status"], "OK")
        self.assertEqual(out.count("getelementptr inbounds i8"), 16)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4.28 absent")
    def test_lean_final_buffer_certificate(self):
        for index in ("%i", "0"):
            text = loop_module(index=index)
            out, report = bounded_memory_pass(text)
            self.assertEqual(report["status"], "OK", report)
            self.assertEqual(report["unrolled"], 1)
            self.assertTrue(all(value == "OK" for value in report["proofs"].values()))
            self.assertNotIn("phi i64", out)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4.28 absent")
    def test_lean_uint8_sixteen_iteration_certificate(self):
        text = loop_module(index="%i", width=8, trip=16)
        out, report = bounded_memory_pass(text)
        self.assertEqual(report["status"], "OK", report)
        self.assertEqual(out.count("getelementptr inbounds i8"), 16)


if __name__ == "__main__":
    unittest.main()
