import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for path in (AEGIS, ROOT):
    if path not in sys.path:
        sys.path.insert(0, path)

import cli
import egraph
import opt_aegis
import uarch_twin as ut
from tests.test_uops_info import XML


class TestUarchPortsAndCLI(unittest.TestCase):
    def setUp(self):
        fd, self.xml_path = tempfile.mkstemp(suffix=".xml")
        os.close(fd)
        with open(self.xml_path, "w", encoding="utf-8") as handle:
            handle.write(XML)
        ut.reset_uops_info()

    def tearDown(self):
        ut.reset_uops_info()
        egraph._stop_extract_worker()
        os.unlink(self.xml_path)

    def test_cli_and_opt_aegis_report_unavailable_xml(self):
        missing = self.xml_path + ".missing"
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            status = cli.main(["--expr", "x+1", "--uarch-xml", missing])
        self.assertEqual(status, 2)
        self.assertIn("UNAVAILABLE", output.getvalue())
        fd, module = tempfile.mkstemp(suffix=".ll")
        os.close(fd)
        try:
            with open(module, "w", encoding="utf-8") as handle:
                handle.write("define i64 @f(i64 %x) {\n  ret i64 %x\n}\n")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                status = opt_aegis.main([module, "--uarch-xml", missing])
            self.assertEqual(status, 2)
            self.assertIn("UNAVAILABLE", output.getvalue())
        finally:
            os.unlink(module)

    def test_valid_xml_is_loaded(self):
        self.assertTrue(cli._load_uarch_xml(self.xml_path))
        self.assertIsNotNone(ut._UOPS_TABLE)

    def test_port_pressure_is_charged_to_each_shared_port_user(self):
        ut.load_uops_info(self.xml_path)
        graph = egraph.EGraph(64)
        x = graph.add(("var", 0))
        y = graph.add(("var", 1))
        one = graph.add(("const", 1))
        first = graph.add(("add", x, y))
        root = graph.add(("add", first, one))
        costs = egraph._uarch_costs(graph)
        ports = egraph._uarch_ports(graph, root)
        scaled = egraph._uarch_scaled_costs(graph, root, costs, ports)
        first_node = next(node for node in egraph._reachable_nodes(graph, root)
                          if node[0] == "add" and node[1] == x)
        self.assertEqual(ports[first_node], {"p01": 1000, "p05": 1000})
        self.assertEqual(scaled[first_node], 2500)
        self.assertGreater(scaled[first_node], egraph._protocol_cost(0.5))

    @unittest.skipUnless(shutil.which("rustc"), "rustc absent")
    def test_python_and_rust_port_aware_extraction_match(self):
        ut.load_uops_info(self.xml_path)
        graph = egraph.EGraph(64)
        x = graph.add(("var", 0))
        y = graph.add(("var", 1))
        one = graph.add(("const", 1))
        first = graph.add(("add", x, y))
        root = graph.add(("add", first, one))
        costs = egraph._uarch_costs(graph)
        ports = egraph._uarch_ports(graph, root)
        scaled = egraph._uarch_scaled_costs(graph, root, costs, ports)
        python_tree = egraph._extract_dag_exact_py(
            graph, root, uarch_costs=scaled)
        rust_tree = egraph._run_extract_rust(graph, root, 4096, uarch=True)
        if rust_tree is None:
            self.skipTest("kernel Rust non exécutable (fail-soft)")
        self.assertEqual(rust_tree, python_tree)


if __name__ == "__main__":
    unittest.main()
