"""Tests dédiés mem_sym — forwarding, lectures redondantes, invalidation.

La passe mémoire (store-load forwarding + élimination de lectures
redondantes) repose sur le modèle mémoire Lean 4 `store_load_fwd` ;
ici on verrouille la collecte des candidats et la réécriture, côté
Python, y compris les refus conservateurs (call, aliasing, largeurs,
multi-blocs, commentaires).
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

import ll_ast  # noqa: E402
import mem_sym  # noqa: E402


def func_of(text):
    return ll_ast.parse_module(text).functions[0]


def candidates(body, params="ptr %p, ptr %q"):
    text = f"define i64 @f({params}) {{\n{body}\n}}\n"
    return mem_sym.memory_candidates(func_of(text))


FWD = ("  store i64 %x, ptr %p, align 8\n"
       "  %v = load i64, ptr %p, align 8\n"
       "  %r = add i64 %v, 1\n"
       "  ret i64 %r\n")


class TestMemoryCandidates(unittest.TestCase):
    def test_store_load_forward(self):
        c = candidates(FWD)
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["dst"], "v")
        self.assertEqual(c[0]["repl"], "%x")
        self.assertEqual(c[0]["w"], "64")

    def test_redundant_load_eliminated(self):
        c = candidates("  %a = load i64, ptr %p, align 8\n"
                       "  %b = load i64, ptr %p, align 8\n"
                       "  %r = add i64 %a, %b\n"
                       "  ret i64 %r\n")
        self.assertEqual([x["kind"] for x in c], ["redundant"])
        self.assertEqual(c[0]["dst"], "b")
        self.assertEqual(c[0]["repl"], "%a")

    def test_chain_forward_then_redundant(self):
        c = candidates("  store i64 %x, ptr %p, align 8\n"
                       "  %a = load i64, ptr %p, align 8\n"
                       "  %b = load i64, ptr %p, align 8\n"
                       "  %r = add i64 %a, %b\n"
                       "  ret i64 %r\n")
        self.assertEqual([x["kind"] for x in c], ["forward", "forward"])
        self.assertEqual([x["repl"] for x in c], ["%x", "%x"])

    def test_gep_equal_constant_offset_forwards(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n", params="ptr %data, i64 %x")
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%x")

    def test_gep_offset_uses_element_size(self):
        c = candidates("  %p = getelementptr inbounds i32, ptr %data, i64 1\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n", params="ptr %data, i64 %x")
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%x")

    def test_gep_equal_address_redundant_load(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  %a = load i64, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  %b = load i64, ptr %q, align 8\n"
                       "  %r = add i64 %a, %b\n"
                       "  ret i64 %r\n", params="ptr %data")
        self.assertEqual([x["kind"] for x in c], ["redundant"])
        self.assertEqual(c[0]["repl"], "%a")

    def test_gep_different_constant_offset_refused(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 8\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n", params="ptr %data, i64 %x")
        self.assertEqual(c, [])

    def test_gep_chain_equal_offset_forwards(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 4\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %p, i64 0\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n", params="ptr %data, i64 %x")
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%x")

    def test_gep_same_symbolic_index_forwards(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n",
                       params="ptr %data, i64 %x, i64 %idx")
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%x")

    def test_gep_different_symbolic_indices_refused(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 %jdx\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n",
                       params="ptr %data, i64 %x, i64 %idx, i64 %jdx")
        self.assertEqual(c, [])

    def test_gep_symbolic_index_type_mismatch_refused(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i32 %idx\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n",
                       params="ptr %data, i64 %x, i64 %idx")
        self.assertEqual(c, [])

    def test_gep_symbolic_flags_mismatch_refused(self):
        c = candidates("  %p = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                       "  store i64 %x, ptr %p, align 8\n"
                       "  %q = getelementptr i8, ptr %data, i64 %idx\n"
                       "  %v = load i64, ptr %q, align 8\n"
                       "  ret i64 %v\n",
                       params="ptr %data, i64 %x, i64 %idx")
        self.assertEqual(c, [])

    def test_call_barrier_blocks_forward(self):
        c = candidates("  store i64 %x, ptr %p, align 8\n"
                       "  call void @ext()\n"
                       "  %v = load i64, ptr %p, align 8\n"
                       "  ret i64 %v\n", params="ptr %p")
        self.assertEqual(c, [])

    def test_second_store_updates_forward_value(self):
        c = candidates("  store i64 %x, ptr %p, align 8\n"
                       "  store i64 %y, ptr %p, align 8\n"
                       "  %v = load i64, ptr %p, align 8\n"
                       "  ret i64 %v\n", params="ptr %p, i64 %y")
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%y")

    def test_store_to_other_ptr_invalidates(self):
        c = candidates("  store i64 %x, ptr %p, align 8\n"
                       "  store i64 %y, ptr %q, align 8\n"
                       "  %v = load i64, ptr %p, align 8\n"
                       "  ret i64 %v\n", params="ptr %p, ptr %q, i64 %y")
        self.assertEqual(c, [])

    def test_noalias_store_keeps_other_base_forward(self):
        text = ("define i64 @f(ptr noalias %p, ptr noalias %q, "
                "i64 %x, i64 %y) {\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  store i64 %y, ptr %q, align 8\n"
                "  %v = load i64, ptr %p, align 8\n"
                "  ret i64 %v\n"
                "}\n")
        c = mem_sym.memory_candidates(func_of(text))
        self.assertEqual([x["kind"] for x in c], ["forward"])
        self.assertEqual(c[0]["repl"], "%x")

    def test_width_mismatch_no_forward(self):
        c = candidates("  store i64 %x, ptr %p, align 8\n"
                       "  %v = load i32, ptr %p, align 4\n"
                       "  %r = zext i32 %v to i64\n"
                       "  ret i64 %r\n")
        self.assertEqual(c, [])

    def test_cross_block_refused(self):
        text = ("define i64 @f(ptr %p, i64 %x, i1 %c) {\n"
                "entry:\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  br i1 %c, label %a, label %b\n"
                "a:\n"
                "  %v = load i64, ptr %p, align 8\n"
                "  ret i64 %v\n"
                "b:\n"
                "  ret i64 0\n"
                "}\n")
        self.assertEqual(mem_sym.memory_candidates(func_of(text)), [])


class TestRewriteMemory(unittest.TestCase):
    def test_forward_rewrite_end_to_end(self):
        text = f"define i64 @f(ptr %p, i64 %x) {{\n{FWD}}}\n"
        f = func_of(text)
        cands = mem_sym.memory_candidates(f)
        new, applied = mem_sym.rewrite_memory(
            text, {"f": (f.line_first, f.line_last, cands)})
        self.assertEqual(applied, [("f", "forward")])
        self.assertNotIn("load i64", new)
        self.assertIn("add i64 %x, 1", new)

    def test_chain_of_forwards_compose(self):
        text = ("define i64 @f(ptr %p, i64 %x) {\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  %a = load i64, ptr %p, align 8\n"
                "  %b = load i64, ptr %p, align 8\n"
                "  %r = add i64 %a, %b\n"
                "  ret i64 %r\n"
                "}\n")
        f = func_of(text)
        cands = mem_sym.memory_candidates(f)
        new, applied = mem_sym.rewrite_memory(
            text, {"f": (f.line_first, f.line_last, cands)})
        self.assertEqual(applied, [("f", "forward"), ("f", "forward")])
        self.assertNotIn("load i64", new)
        self.assertIn("add i64 %x, %x", new)

    def test_gep_forward_rewrite_end_to_end(self):
        text = ("define i64 @f(ptr %data, i64 %x) {\n"
                "  %p = getelementptr inbounds i8, ptr %data, i64 4\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  %q = getelementptr inbounds i8, ptr %data, i64 4\n"
                "  %v = load i64, ptr %q, align 8\n"
                "  ret i64 %v\n"
                "}\n")
        f = func_of(text)
        cands = mem_sym.memory_candidates(f)
        new, applied = mem_sym.rewrite_memory(
            text, {"f": (f.line_first, f.line_last, cands)})
        self.assertEqual(applied, [("f", "forward")])
        self.assertNotIn("load i64", new)
        self.assertIn("store i64 %x, ptr %p", new)
        self.assertIn("ret i64 %x", new)

    def test_gep_symbolic_forward_rewrite_end_to_end(self):
        text = ("define i64 @f(ptr %data, i64 %x, i64 %idx) {\n"
                "  %p = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  %q = getelementptr inbounds i8, ptr %data, i64 %idx\n"
                "  %v = load i64, ptr %q, align 8\n"
                "  ret i64 %v\n"
                "}\n")
        f = func_of(text)
        cands = mem_sym.memory_candidates(f)
        new, applied = mem_sym.rewrite_memory(
            text, {"f": (f.line_first, f.line_last, cands)})
        self.assertEqual(applied, [("f", "forward")])
        self.assertNotIn("load i64", new)
        self.assertIn("ret i64 %x", new)

    def test_comment_in_function_refused(self):
        text = ("define i64 @f(ptr %p, i64 %x) {\n"
                "  ; commentaire\n"
                "  store i64 %x, ptr %p, align 8\n"
                "  %v = load i64, ptr %p, align 8\n"
                "  ret i64 %v\n"
                "}\n")
        f = func_of(text)
        cands = mem_sym.memory_candidates(f)
        new, applied = mem_sym.rewrite_memory(
            text, {"f": (f.line_first, f.line_last, cands)})
        self.assertEqual(applied, [])
        self.assertEqual(new, text)


class TestMemoryPass(unittest.TestCase):
    def test_pass_end_to_end_certified(self):
        text = f"define i64 @f(ptr %p, i64 %x) {{\n{FWD}}}\n"
        new, rep = mem_sym.memory_pass(text, certify=True)
        self.assertEqual(rep["cert"], "OK")
        self.assertEqual(rep["forward"], 1)
        self.assertNotIn("load i64", new)
        self.assertIn("add i64 %x, 1", new)

    def test_pass_fail_closed_when_certificate_fails(self):
        text = f"define i64 @f(ptr %p, i64 %x) {{\n{FWD}}}\n"
        with mock.patch.object(mem_sym, "certify_memory_model",
                               return_value=("FAIL", "boom", 0.1)):
            new, rep = mem_sym.memory_pass(text)
        self.assertEqual(rep["cert"], "FAIL")
        self.assertEqual(new, text)

    def test_pass_no_candidates_keeps_text(self):
        text = ("define i64 @f(i64 %x) {\n"
                "  %r = add i64 %x, 1\n"
                "  ret i64 %r\n"
                "}\n")
        new, rep = mem_sym.memory_pass(text, certify=True)
        self.assertEqual(new, text)
        self.assertEqual(rep["forward"], 0)
        self.assertEqual(rep["redundant"], 0)


if __name__ == "__main__":
    unittest.main()
