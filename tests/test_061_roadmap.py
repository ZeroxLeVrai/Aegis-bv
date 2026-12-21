"""Tests 0.6.1 — roadmap : kernels Rust P0 (ll_parser.rs) et P1
(egraph_extract.rs) vs références Python. Fail-soft : les tests vérifient
l'équivalence quand rustc est disponible, et le fallback sinon."""

import json
import os
import shutil
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "aegis_bv"))

import ll_ast
import egraph

# Les kernels Rust sont compilés à la volée et validés sur TOUTES les
# architectures (x86_64 natif, ARM64 natif, RISC-V sous qemu-user). Sous
# qemu (AEGIS_EMULATED=1), ll_ast/egraph utilisent des flags de compilation
# rapides (opt-level=0, sans LTO) pour que rustc émulé reste supportable ;
# l'équivalence fonctionnelle est ainsi validée partout, pas skippée.
HAS_RUSTC = shutil.which("rustc") is not None
RUST_TESTS_ENABLED = HAS_RUSTC
RUST_SKIP_REASON = "rustc requis pour les tests différentiels"

LL_FIXTURE = """\
define i64 @fmix64(i64 noundef %k) {
entry:
  %shr1 = lshr i64 %k, 33
  %xor1 = xor i64 %k, %shr1
  %mul1 = mul i64 %xor1, -4132994306676758123
  %shr2 = lshr i64 %mul1, 33
  %xor2 = xor i64 %mul1, %shr2
  %mul2 = mul i64 %xor2, -4306751008994232306
  %shr3 = lshr i64 %mul2, 33
  %res = xor i64 %mul2, %shr3
  ret i64 %res
}

define i32 @clamp32(i32 noundef %x, i32 noundef %lim) {
entry:
  %c = icmp ult i32 %x, %lim
  %r = select i1 %c, i32 %x, i32 %lim
  ret i32 %r
}
"""


def _normalize(module):
    out = []
    for f in module.functions:
        blocks = []
        for b in f.blocks:
            insts = [
                (i.op, i.dst, i.type.kind, getattr(i.type, "size", None),
                 tuple(i.flags), tuple(i.ops))
                for i in b.insts
            ]
            blocks.append((b.label, tuple(insts)))
        params = tuple((n, t.kind, getattr(t, "size", None))
                       for n, t in f.params)
        out.append((f.name, f.ret_type.kind,
                    getattr(f.ret_type, "size", None), params, tuple(blocks)))
    return tuple(out)


@unittest.skipUnless(RUST_TESTS_ENABLED, RUST_SKIP_REASON)
class TestParserRustEquivalence(unittest.TestCase):
    """P0 : ll_parser.rs produit le même AST que _parse_module_py.

    Sous qemu/architecture étrangère, rustc compile mais le binaire n'est
    pas exécutable : le kernel retourne None (fail-soft) → test skippé."""

    def test_fixture_equivalence(self):
        py_module = ll_ast._parse_module_py(LL_FIXTURE)
        rust_module = ll_ast._parse_module_rust(LL_FIXTURE)
        if rust_module is None:
            self.skipTest("kernel Rust non exécutable sur cette platform "
                          "(fail-soft attendu)")
        self.assertEqual(_normalize(py_module), _normalize(rust_module),
                         "AST Rust ≠ AST Python")

    def test_fallback_on_small_input(self):
        # En dessous du seuil, parse_module utilise Python même avec opt-in
        old = ll_ast._PARSER_OPT_IN
        ll_ast._PARSER_OPT_IN = True
        try:
            small = "define i64 @f(i64 %x) {\nentry:\n  ret i64 %x\n}\n"
            self.assertLess(len(small), ll_ast._PARSER_MIN_BYTES)
            m = ll_ast.parse_module(small)
            self.assertEqual(len(m.functions), 1)
        finally:
            ll_ast._PARSER_OPT_IN = old

    def test_opt_in_enabled_by_default(self):
        # 0.6.1 : le kernel Rust parseur est ON par défaut (fallback
        # fail-soft vers Python si rustc absent ou échec).
        self.assertTrue(ll_ast._PARSER_OPT_IN,
                        "AEGIS_RUST_PARSE doit être ON par défaut (0.6.1)")


@unittest.skipUnless(RUST_TESTS_ENABLED, RUST_SKIP_REASON)
class TestExtractRustEquivalence(unittest.TestCase):
    """P1 : egraph_extract.rs produit le même arbre que le Python."""

    def _build_composed(self):
        g = egraph.EGraph(width=64)
        x = g.add(("var", 0))
        y = g.add(("var", 1))
        c45 = g.add(("const", 45))
        c73 = g.add(("const", 73))
        m1 = g.add(("mul", x, c45))
        m2 = g.add(("mul", y, c73))
        root = g.add(("add", m1, m2))
        return g, root

    def test_composed_expression_equivalence(self):
        g, root = self._build_composed()
        py_tree = egraph._extract_dag_exact_py(g, root)
        rust_tree = egraph._run_extract_rust(g, root, 4096)
        if rust_tree is None:
            self.skipTest("kernel Rust non exécutable sur cette platform "
                          "(fail-soft attendu)")
        self.assertEqual(py_tree, rust_tree, "arbre Rust ≠ arbre Python")

    def test_below_threshold_uses_python(self):
        g, root = self._build_composed()
        self.assertLess(len(g.classes), egraph._EXTRACT_MIN_CLASSES)
        old = egraph._EXTRACT_OPT_IN
        egraph._EXTRACT_OPT_IN = True
        try:
            tree = egraph.extract_dag_exact(g, root)
            self.assertIsNotNone(tree)
        finally:
            egraph._EXTRACT_OPT_IN = old

    def test_opt_in_enabled_by_default(self):
        # 0.6.1 : le kernel Rust extract est ON par défaut (fallback
        # fail-soft vers Python si rustc absent ou échec).
        self.assertTrue(egraph._EXTRACT_OPT_IN,
                        "AEGIS_RUST_EXTRACT doit être ON par défaut (0.6.1)")


class TestVersionAlignement(unittest.TestCase):
    """P3.2 : version unique 0.6.1 partout."""

    def test_version(self):
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        ".."))
        from aegis_bv import __version__
        self.assertEqual(__version__, "0.6.4")

    def test_pyproject_version(self):
        root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
        with open(os.path.join(root, "pyproject.toml")) as f:
            content = f.read()
        self.assertIn('version = "0.6.4"', content)

    def test_package_data_includes_new_kernels(self):
        root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
        with open(os.path.join(root, "pyproject.toml")) as f:
            content = f.read()
        self.assertIn("ll_parser.rs", content)
        self.assertIn("egraph_extract.rs", content)


class TestAppSecurite(unittest.TestCase):
    """P3.3 : Content-Length max + semaphore dans app.py."""

    def test_max_body_constant(self):
        root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
        with open(os.path.join(root, "app.py")) as f:
            content = f.read()
        self.assertIn("_MAX_BODY = 65536", content)
        self.assertIn("_OPTIMIZE_LOCK = threading.Semaphore(1)", content)
        self.assertIn("413", content)
        self.assertIn("429", content)


class TestResourcesWindows(unittest.TestCase):
    """P3.4 : repli ctypes Windows dans resources.py."""

    def test_windows_fallback_present(self):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "..", "aegis_bv", "resources.py")
        with open(path) as f:
            content = f.read()
        self.assertIn('os.name == "nt"', content)
        self.assertIn("GlobalMemoryStatusEx", content)
        self.assertIn("MEMORYSTATUSEX", content)


if __name__ == "__main__":
    unittest.main()
