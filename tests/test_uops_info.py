import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for path in (PKG, ROOT):
    if path not in sys.path:
        sys.path.insert(0, path)

import egraph
import uarch_twin as ut
import uops_info


XML = """<?xml version="1.0"?>
<root date="2026-03-29">
  <extension name="BASE">
    <instruction asm="ADD" iform="ADD_GPRv_GPRv_GPRv" isa-set="BASE" eosz="3">
      <operand idx="1" name="REG0" type="reg" width="64">RAX</operand>
      <operand idx="2" name="REG1" type="reg" width="64">RBX</operand>
      <architecture name="ZEN4">
        <measurement TP_loop="0.50" uops="1" ports="1*p01+1*p05">
          <latency start_op="1" target_op="1" cycles="1"/>
        </measurement>
      </architecture>
    </instruction>
    <instruction asm="SUB" iform="SUB_GPRv_GPRv_GPRv" isa-set="BASE" eosz="3">
      <operand idx="1" name="REG0" type="reg" width="64">RAX</operand>
      <operand idx="2" name="REG1" type="reg" width="64">RBX</operand>
      <architecture name="ZEN4">
        <IACA version="3.0" TP="0.50" latency="1" uops="1" ports="1*p01"/>
      </architecture>
    </instruction>
  </extension>
</root>
"""


class TestUopsInfo(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.NamedTemporaryFile("w", suffix=".xml", delete=False)
        self.tmp.write(XML)
        self.tmp.close()
        ut.reset_uops_info()

    def tearDown(self):
        ut.reset_uops_info()
        os.unlink(self.tmp.name)

    def test_parse_measurements_and_iaca(self):
        data = uops_info.parse_uops_xml(self.tmp.name)
        self.assertEqual(data["date"], "2026-03-29")
        self.assertEqual(len(data["records"]), 2)
        add = uops_info.lookup_uops(data, "add", "x86_64_zen4", width=64)
        self.assertIsNotNone(add)
        self.assertEqual(add["source"], "measurement")
        self.assertIsNotNone(uops_info.lookup_uops(
            data, "add", "X86_64_ZEN4", width=64))
        self.assertEqual(add["latency"], 1.0)
        self.assertEqual(add["throughput"], 0.5)
        self.assertEqual(add["ports"], {"p01": 1.0, "p05": 1.0})
        sub = uops_info.lookup_uops(data, "sub", "ZEN4", width=64)
        self.assertIsNone(sub)
        sub_iaca = uops_info.lookup_uops(data, "sub", "ZEN4", width=64,
                                         measured_only=False)
        self.assertIsNotNone(sub_iaca)
        self.assertEqual(sub_iaca["source"], "IACA")

    def test_missing_measurement_is_not_replaced_by_an_estimate(self):
        data = uops_info.parse_uops_xml(self.tmp.name)
        self.assertIsNone(uops_info.lookup_uops(data, "sub", "ZEN4"))
        self.assertIsNone(uops_info.lookup_uops(data, "add", "ZEN3"))
        self.assertIsNone(uops_info.lookup_uops(data, "add", "ZEN4", width=32))

    def test_uarch_cost_and_egraph_use_loaded_measurements(self):
        ut.load_uops_info(self.tmp.name)
        self.assertEqual(ut.op_uarch_cost("add", "x86_64_zen4", width=64), 0.5)
        self.assertEqual(ut.op_uarch_port_usage("add", "x86_64_zen4"),
                         {"p01": 1.0, "p05": 1.0})
        self.assertIsNone(ut.op_uarch_cost("sub", "x86_64_zen4", width=64))
        graph = egraph.EGraph(64)
        x = graph.add(("var", 0))
        one = graph.add(("const", 1))
        node = graph.add(("add", x, one))
        add_node = next(e for e in graph.classes[graph.find(node)]
                        if e[0] == "add")
        costs = egraph._uarch_costs(graph)
        self.assertEqual(egraph._uarch_node_cost(add_node, costs), 0.5)
        ut.reset_uops_info()
        self.assertEqual(ut.op_uarch_cost("add", "x86_64_zen4"),
                         ut.op_uarch_latency("add", "x86_64_zen4"))


if __name__ == "__main__":
    unittest.main()
