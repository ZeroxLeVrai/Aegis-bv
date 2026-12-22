"""Import fail-soft des mesures XML publiées par uops.info.

Le module ne produit aucune preuve et ne mesure pas le silicium lui-même. Il
convertit les enregistrements XML en données inspectables, puis les lookup
retournent uniquement des mesures ``measurement`` (matériel) lorsqu'on demande
un coût materialisé. Les entrées IACA restent visibles dans les données mais
ne peuvent pas être confondues avec une mesure physique.
"""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from typing import Any, Dict, Iterable, List, Optional


_ARCH_ALIASES = {
    "x86_64_zen4": frozenset({"ZEN4"}),
    "x86_64_golden_cove": frozenset({"GOLDEN_COVE", "GOLDENCOVE"}),
}

_OP_ASM = {
    "add": "ADD",
    "sub": "SUB",
    "mul": "IMUL",
    "mulhu": "MUL",
    "xor": "XOR",
    "and": "AND",
    "or": "OR",
    "shl": "SHL",
    "lshr": "SHR",
    "ashr": "SAR",
    "rotl": "ROL",
    "rotr": "ROR",
    "udiv": "DIV",
    "urem": "DIV",
    "icmpeq": "CMP",
    "icmpult": "CMP",
    "icmpslt": "CMP",
    "pext": "PEXT",
    "pdep": "PDEP",
    "bzhi": "BZHI",
    "vadd32": "VPADDD",
    "vsub32": "VPSUBD",
    "vadd8": "VPADDB",
    "vsub8": "VPSUBB",
    "vadd16": "VPADDW",
    "vsub16": "VPSUBW",
    "vxor128": "VPXOR",
    "vxor256": "VPXOR",
    "vxor512": "VPXOR",
}

_EOSZ_WIDTH = {0: 8, 1: 16, 2: 32, 3: 64}
_PORT_RE = re.compile(r"(\d+(?:\.\d+)?)\*([A-Za-z0-9_]+)")


def _tag(element: ET.Element) -> str:
    return element.tag.rsplit("}", 1)[-1]


def _float(value: Any) -> Optional[float]:
    if value is None:
        return None
    try:
        result = float(value)
    except (TypeError, ValueError):
        return None
    return result if result == result and abs(result) != float("inf") else None


def _ports(value: Optional[str]) -> Dict[str, float]:
    if not value:
        return {}
    out: Dict[str, float] = {}
    for count, port in _PORT_RE.findall(value):
        number = _float(count)
        if number is not None:
            out[port] = out.get(port, 0.0) + number
    return out


def _operands(instruction: ET.Element) -> List[Dict[str, Any]]:
    out = []
    for child in instruction:
        if _tag(child) != "operand":
            continue
        out.append({
            "name": child.attrib.get("name"),
            "type": child.attrib.get("type"),
            "width": _float(child.attrib.get("width")),
            "text": (child.text or "").strip(),
        })
    return out


def _latency(architecture: ET.Element, source: ET.Element) -> Optional[float]:
    candidates = [child for child in source if _tag(child) == "latency"]
    register = [child for child in candidates
                if child.attrib.get("cycles") is not None
                and child.attrib.get("start_op") == "1"
                and child.attrib.get("target_op") == "1"]
    if not register:
        register = [child for child in candidates
                    if child.attrib.get("cycles") is not None]
    if register:
        return _float(register[0].attrib.get("cycles"))
    return _float(source.attrib.get("latency"))


def _throughput(source: ET.Element) -> Optional[float]:
    for key in ("TP_loop", "TP_unrolled", "TP_ports", "TP"):
        value = _float(source.attrib.get(key))
        if value is not None:
            return value
    return None


def _record(instruction: ET.Element, architecture: ET.Element,
            source: ET.Element, source_kind: str) -> Dict[str, Any]:
    measurement = source.attrib
    raw_asm = instruction.attrib.get("asm", "")
    base_asm = re.sub(r"^(?:\{[^}]+\}\s*)+", "", raw_asm).upper()
    return {
        "asm": base_asm,
        "asm_raw": raw_asm,
        "fusion": base_asm != raw_asm,
        "iform": instruction.attrib.get("iform", ""),
        "opcode": instruction.attrib.get("opcode"),
        "isa_set": instruction.attrib.get("isa-set", ""),
        "string": instruction.attrib.get("string", ""),
        "architecture": architecture.attrib.get("name", ""),
        "source": source_kind,
        "latency": _latency(architecture, source),
        "throughput": _throughput(source),
        "uops": _float(measurement.get("uops")),
        "ports": _ports(measurement.get("ports")
                        or measurement.get("ports_indexed")),
        "operands": _operands(instruction),
        "eosz": _float(instruction.attrib.get("eosz")),
    }


def parse_uops_xml(path: str) -> Dict[str, Any]:
    """Parse un fichier ``instructions.xml`` uops.info en flux.

    Les éléments ``instruction`` sont libérés après traitement pour éviter de
    conserver le gros XML en mémoire. Une erreur XML est propagée : l'appelant
    doit choisir explicitement son repli fail-soft.
    """
    records: List[Dict[str, Any]] = []
    date = None
    for _event, element in ET.iterparse(path, events=("start", "end")):
        if _event == "start" and _tag(element) == "root" and date is None:
            date = element.attrib.get("date")
        if _event != "end" or _tag(element) != "instruction":
            continue
        for architecture in element:
            if _tag(architecture) != "architecture":
                continue
            measurement = next((child for child in architecture
                                if _tag(child) == "measurement"), None)
            iaca = next((child for child in architecture
                         if _tag(child) == "IACA"), None)
            if measurement is not None:
                records.append(_record(element, architecture, measurement,
                                       "measurement"))
            elif iaca is not None:
                records.append(_record(element, architecture, iaca, "IACA"))
        element.clear()
    return {"date": date, "records": records}


def _architecture_names(architecture: str) -> frozenset:
    value = architecture.upper()
    return _ARCH_ALIASES.get(architecture.lower(), frozenset({value}))


def _assembly(op: str) -> Optional[str]:
    value = op.upper()
    if value in _OP_ASM.values():
        return value
    return _OP_ASM.get(op.lower())


def _score(record: Dict[str, Any], width: Optional[int], memory: bool) -> int:
    score = 0
    operands = record.get("operands") or []
    if width is not None:
        if record.get("eosz") in _EOSZ_WIDTH \
                and int(record["eosz"]) in _EOSZ_WIDTH \
                and _EOSZ_WIDTH[int(record["eosz"])] == width:
            score += 4
        if any(item.get("width") == width for item in operands):
            score += 3
    has_mem = any(item.get("type") == "mem" for item in operands)
    has_imm = any(item.get("type") == "imm" for item in operands)
    reg_count = sum(item.get("type") == "reg" for item in operands)
    if memory and has_mem and not has_imm:
        score += 6
    if not memory and not has_mem and not has_imm and reg_count >= 2:
        score += 8
    if has_mem and not memory:
        score -= 4
    if has_imm and not memory:
        score -= 3
    if memory and has_mem:
        score += 5
    if not memory and not has_mem:
        score += 2
    form = record.get("iform", "")
    if not memory and "GPRv_GPRv_GPRv" in form:
        score += 4
    if memory and "GPRv_GPRv_MEMv" in form:
        score += 4
    if "APX" in record.get("isa_set", ""):
        score -= 2
    return score


def lookup_uops(data: Dict[str, Any], op: str, architecture: str,
                width: Optional[int] = 64, memory: bool = False,
                measured_only: bool = True) -> Optional[Dict[str, Any]]:
    """Choisit la forme la plus compatible, sans extrapoler une mesure absente."""
    assembly = _assembly(op)
    if assembly is None:
        return None
    names = _architecture_names(architecture)
    candidates = []
    for record in data.get("records", []):
        if record.get("asm") != assembly:
            continue
        if record.get("architecture", "").upper() not in names:
            continue
        if measured_only and record.get("source") != "measurement":
            continue
        if width is not None:
            eosz = record.get("eosz")
            if eosz in _EOSZ_WIDTH:
                known_widths = {_EOSZ_WIDTH[int(eosz)]}
            else:
                known_widths = {int(item["width"]) for item in record.get("operands", [])
                                if item.get("width") is not None}
            if known_widths and width not in known_widths:
                continue
        score = _score(record, width, memory)
        if score < 0:
            continue
        candidates.append((score, record.get("iform", ""), record))
    if not candidates:
        return None
    candidates.sort(key=lambda item: (-item[0], item[1]))
    return candidates[0][2]


def port_usage(record: Optional[Dict[str, Any]]) -> Dict[str, float]:
    """Retourne une copie des ports d'une mesure, ou un dictionnaire vide."""
    return dict(record.get("ports", {})) if record else {}


__all__ = ["parse_uops_xml", "lookup_uops", "port_usage"]
