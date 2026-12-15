"""Tests du parseur AST LLVM (ll_ast) — couverture syntaxique 0.5.1+.

Le frontend sémantique (frontend.parse_ll) n'accepte qu'un sous-ensemble
SSA linéaire ; ll_ast.parse_module est le parseur TOLÉRANT utilisé par
les passes (inlining, SROA, boucles symboliques, mémoires, SLP). Ces
tests verrouillent sa couverture des constructs émis par clang -S
-emit-llvm : attributs, métadonnées, types composés, hex, phi/br/gep.
"""

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ll_ast  # noqa: E402


def mod(body, params="i64 %x", header="define i64 @f({params}) {{"):
    text = header.format(params=params) + "\n" + body + "\n}\n"
    return ll_ast.parse_module(text)


def first_func(text):
    return ll_ast.parse_module(text).functions[0]


class TestParseType(unittest.TestCase):
    def test_int_widths(self):
        for w in (1, 8, 16, 32, 64, 128):
            ty = ll_ast.parse_type(f"i{w}")
            self.assertEqual(ty.kind, "int")
            self.assertEqual(ty.size, w)
            self.assertEqual(ty.scalar_bits, w)
            self.assertTrue(ty.is_integer_like)

    def test_vectors(self):
        for txt, lanes in (("<4 x i32>", 4), ("<8 x i32>", 8),
                           ("<16 x i8>", 16), ("<2 x i64>", 2)):
            ty = ll_ast.parse_type(txt)
            self.assertEqual(ty.kind, "vec")
            self.assertEqual(ty.size, lanes)
            self.assertEqual(ty.scalar_bits,
                             8 if "i8" in txt else (64 if "i64" in txt else 32))

    def test_nested_vector(self):
        ty = ll_ast.parse_type("<4 x <2 x i8>>")
        self.assertEqual(ty.kind, "vec")
        self.assertEqual(ty.size, 4)
        self.assertEqual(ty.inner.kind, "vec")
        self.assertEqual(ty.scalar_bits, 8)

    def test_array(self):
        ty = ll_ast.parse_type("[16 x i8]")
        self.assertEqual(ty.kind, "array")
        self.assertEqual(ty.size, 16)
        self.assertIsNone(ty.scalar_bits)

    def test_struct_literal(self):
        ty = ll_ast.parse_type("{ i32, i64, ptr }")
        self.assertEqual(ty.kind, "struct")
        self.assertEqual([t.kind for t in ty.inner], ["int", "int", "ptr"])

    def test_nested_struct(self):
        ty = ll_ast.parse_type("{ i32, { i8, i8 } }")
        self.assertEqual(ty.inner[1].kind, "struct")
        self.assertEqual(len(ty.inner[1].inner), 2)

    def test_named_and_opaque(self):
        for txt in ("%struct.S", "%s"):
            ty = ll_ast.parse_type(txt)
            self.assertEqual(ty.kind, "named")
            self.assertEqual(ty.name, txt)

    def test_special_types(self):
        for txt in ("ptr", "void", "label", "token", "float", "double",
                    "half", "fp128"):
            self.assertEqual(ll_ast.parse_type(txt).kind, txt)

    def test_unknown_type_rejected(self):
        with self.assertRaises(ValueError):
            ll_ast.parse_type("baguette")
        with self.assertRaises(ValueError):
            ll_ast.parse_type("[broken")


class TestParseModuleHeaders(unittest.TestCase):
    def test_attributes_on_define(self):
        """noundef, local_unnamed_addr, #0, align — ignorés sémantiquement,
        acceptés syntaxiquement (sortie rustc/clang standard)."""
        f = first_func(
            "define noundef i64 @g(i64 noundef %x) local_unnamed_addr #0 {\n"
            "  %m = mul i64 %x, 315\n"
            "  ret i64 %m\n"
            "}\n")
        self.assertEqual(f.name, "g")
        self.assertEqual(f.ret_type.kind, "int")
        self.assertEqual(f.params[0][0], "x")

    def test_param_attrs_and_noalias(self):
        f = first_func(
            "define void @h(ptr noalias nocapture %dst, ptr %src, "
            "i32 noundef %n) {\n"
            "  ret void\n"
            "}\n")
        self.assertEqual(f.noalias_params, {"dst"})
        self.assertEqual([p[0] for p in f.params], ["dst", "src", "n"])

    def test_declares_collected(self):
        m = ll_ast.parse_module(
            "declare i64 @ext(i64)\n"
            "define i64 @f(i64 %x) {\n"
            "  %r = call i64 @ext(i64 %x)\n"
            "  ret i64 %r\n"
            "}\n")
        self.assertEqual(len(m.declares), 1)
        self.assertIn("@ext", m.declares[0])

    def test_vector_return_type(self):
        f = first_func(
            "define <4 x i32> @v(<4 x i32> %a, <4 x i32> %b) {\n"
            "  %s = add <4 x i32> %a, %b\n"
            "  ret <4 x i32> %s\n"
            "}\n")
        self.assertEqual(f.ret_type.kind, "vec")
        self.assertEqual(f.ret_type.size, 4)


class TestParseInstructions(unittest.TestCase):
    def test_binary_flags(self):
        i = mod("  %a = add nsw nuw i64 %x, 1\n  ret i64 %a"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "add")
        self.assertEqual(i.flags, ["nsw", "nuw"])
        self.assertEqual(i.type.size, 64)
        self.assertEqual(i.ops, ["%x", "1"])

    def test_hex_constants_preserved(self):
        i = mod("  %a = xor i64 %x, -6148914691236517206\n  ret i64 %a"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.ops[1], "-6148914691236517206")

    def test_icmp_pred(self):
        i = mod("  %c = icmp ult i64 %x, 10\n"
                "  %r = zext i1 %c to i64\n"
                "  ret i64 %r").functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "icmp")
        self.assertEqual(i.ops[0], "ult")
        self.assertEqual(i.type.size, 1)

    def test_select(self):
        i = mod("  %c = icmp ult i64 %x, 10\n"
                "  %r = select i1 %c, i64 %x, i64 0\n"
                "  ret i64 %r").functions[0].blocks[0].insts[0:2][1]
        self.assertEqual(i.op, "select")
        self.assertEqual(i.ops, ["%c", "%x", "0"])

    def test_conversions(self):
        f = mod("  %a = trunc i64 %x to i32\n"
                "  %b = zext i32 %a to i64\n"
                "  %c = bitcast i64 %x to double\n"
                "  ret i64 %b").functions[0]
        convs = {i.op: i for i in f.blocks[0].insts if i.dst}
        self.assertEqual(set(convs), {"trunc", "zext", "bitcast"})
        self.assertEqual(convs["trunc"].type.size, 32)
        self.assertEqual(convs["trunc"].extra.size, 64)

    def test_load_store(self):
        f = mod("  %v = load i64, ptr %p, align 8\n"
                "  store i64 %v, ptr %p, align 8\n"
                "  ret void", params="ptr %p").functions[0]
        load, store = f.blocks[0].insts[0], f.blocks[0].insts[1]
        self.assertEqual(load.op, "load")
        self.assertEqual(load.type.size, 64)
        self.assertTrue(load.ops[0].startswith("ptr %p"), load.ops)
        self.assertEqual(store.op, "store")
        self.assertEqual(store.ops[0], "%v")
        self.assertTrue(store.ops[1].startswith("ptr %p"), store.ops)

    def test_getelementptr(self):
        i = mod("  %q = getelementptr inbounds i32, ptr %p, i64 3\n"
                "  ret void", params="ptr %p").functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "getelementptr")
        self.assertEqual(i.flags, ["inbounds"])
        self.assertEqual(i.type.size, 32)
        self.assertEqual(i.ops, ["ptr %p", "i64 3"])

    def test_call(self):
        i = mod("  %r = call i64 @helper(i64 %x)\n  ret i64 %r"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "call")
        self.assertEqual(i.ops[0], "@helper")

    def test_tail_call_falls_back_to_generic_barrier(self):
        """`tail call` : le mot-clé de tête est `tail` → barrière générique
        (fail-closed conservateur, l'op reste hors des segments purs)."""
        i = mod("  %r = tail call i64 @helper(i64 %x)\n  ret i64 %r"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "other")
        self.assertIn("@helper", i.ops[0])

    def test_phi(self):
        i = mod("  %m = phi i64 [ 0, %entry ], [ %x, %entry ]\n  ret i64 %m"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "phi")
        self.assertEqual(i.type.size, 64)

    def test_freeze_and_extractvalue(self):
        f = mod("  %a = freeze i64 %x\n"
                "  %b = extractvalue { i32, i32 } undef, 0\n"
                "  ret i64 %a").functions[0]
        self.assertEqual(f.blocks[0].insts[0].op, "freeze")
        self.assertEqual(f.blocks[0].insts[1].op, "extractvalue")

    def test_unknown_inst_keeps_keyword_as_barrier(self):
        i = mod("  %a = landingpad { ptr, i32 } cleanup\n  ret i64 %x"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "landingpad")
        self.assertNotIn(i.op, ll_ast.PURE_OPS)

    def test_metadata_stripped(self):
        """!dbg / !annotation ne doivent pas laisser de virgule parasite."""
        i = mod("  %a = add i64 %x, 1, !dbg !7\n  ret i64 %a, !dbg !7"
                ).functions[0].blocks[0].insts[0]
        self.assertEqual(i.op, "add")
        self.assertEqual(i.ops, ["%x", "1"])
        self.assertFalse(i.text.rstrip().endswith(","))

    def test_volatile_and_atomic_prefixes(self):
        f = mod("  %v = load volatile i64, ptr %p\n"
                "  store atomic i64 %v, ptr %p seq_cst\n"
                "  ret void", params="ptr %p").functions[0]
        self.assertEqual(f.blocks[0].insts[0].op, "load")
        self.assertEqual(f.blocks[0].insts[1].op, "store")

    def test_line_numbers(self):
        text = ("define i64 @f(i64 %x) {\n"
                "  %a = add i64 %x, 1\n"
                "  ret i64 %a\n"
                "}\n")
        f = ll_ast.parse_module(text).functions[0]
        self.assertEqual(f.line_first, 1)
        self.assertEqual(f.line_last, 4)
        inst = f.blocks[0].insts[0]
        self.assertEqual(inst.line_first, 2)
        self.assertEqual(inst.line_last, 2)


class TestBlocksAndScans(unittest.TestCase):
    def test_multiple_blocks(self):
        f = first_func(
            "define i64 @f(i64 %x) {\n"
            "entry:\n"
            "  %c = icmp ult i64 %x, 10\n"
            "  br i1 %c, label %then, label %else\n"
            "then:\n"
            "  br label %merge\n"
            "else:\n"
            "  br label %merge\n"
            "merge:\n"
            "  %p = phi i64 [ 1, %then ], [ 2, %else ]\n"
            "  ret i64 %p\n"
            "}\n")
        self.assertEqual([b.label for b in f.blocks],
                         ["entry", "entry", "then", "else", "merge"])
        self.assertEqual(f.blocks[-1].insts[0].op, "phi")
        self.assertEqual(f.blocks[1].insts[-1].op, "br")

    def test_pure_segments_reject_barriers(self):
        f = first_func(
            "define i64 @f(i64 %x, ptr %p) {\n"
            "  %a = add i64 %x, 1\n"
            "  %b = mul i64 %a, 3\n"
            "  %v = load i64, ptr %p\n"
            "  %c = add i64 %b, %v\n"
            "  ret i64 %c\n"
            "}\n")
        segs = ll_ast.pure_segments(f)
        self.assertEqual(len(segs), 2)
        self.assertEqual([i.op for i in segs[0]["insts"]], ["add", "mul"])
        self.assertEqual([i.op for i in segs[1]["insts"]], ["add"])
        self.assertNotIn("load", segs[0]["lines"][0])

    def test_pure_islands_carry_free_uses(self):
        f = first_func(
            "define i64 @f(i64 %x, i64 %y) {\n"
            "  %a = add i64 %x, 1\n"
            "  %b = mul i64 %a, %y\n"
            "  ret i64 %b\n"
            "}\n")
        islands = ll_ast.pure_islands(f)
        self.assertEqual(len(islands), 1)
        isl = islands[0]
        self.assertEqual(isl["uses"], ["x", "y"])
        self.assertEqual(isl["from_params"], ["x", "y"])
        self.assertEqual(sorted(isl["defs"]), ["a", "b"])

    def test_cfg_opportunities_counted(self):
        opps, _others = ll_ast.count_cfg_opportunities(
            "define i64 @f(i64 %x) {\n"
            "entry:\n"
            "  %c = icmp ult i64 %x, 10\n"
            "  br i1 %c, label %t, label %e\n"
            "t:\n"
            "  br label %m\n"
            "e:\n"
            "  br label %m\n"
            "m:\n"
            "  %p = phi i64 [ 1, %t ], [ 2, %e ]\n"
            "  ret i64 %p\n"
            "}\n")
        self.assertGreaterEqual(opps, 1)

    def test_diamond_lifted(self):
        text = (
            "define i64 @f(i64 %x) {\n"
            "entry:\n"
            "  %c = icmp ult i64 %x, 10\n"
            "  br i1 %c, label %t, label %e\n"
            "t:\n"
            "  %a = add i64 %x, 1\n"
            "  br label %m\n"
            "e:\n"
            "  %b = add i64 %x, 2\n"
            "  br label %m\n"
            "m:\n"
            "  %p = phi i64 [ %a, %t ], [ %b, %e ]\n"
            "  ret i64 %p\n"
            "}\n")
        f = ll_ast.parse_module(text).functions[0]
        lifted = ll_ast.lift_diamonds(f)
        self.assertGreaterEqual(len(lifted), 1)
        self.assertEqual(lifted[0]["kind"], "diamond")
        plan = " ".join(lifted[0]["lines"])
        self.assertIn("select i1 %c", plan)
        self.assertIn("%a.4t", plan)
        self.assertNotIn("br i1", plan)


if __name__ == "__main__":
    unittest.main()
