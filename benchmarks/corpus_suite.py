#!/usr/bin/env python3
"""Harnais reproductible pour un corpus LLVM/C et des mesures aegis_bench.

Le rapport sépare trois choses : classification du frontend, preuves Lean
réellement obtenues et temps machine. Une fonction non prouvée n'est jamais
comptée comme une régression ou comme une optimisation. Les gains en
nanosecondes sont calculés uniquement entre deux sorties aegis_bench baseline
et candidate fournies explicitement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, Iterable, List, Optional

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _path in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _path not in sys.path:
        sys.path.insert(0, _path)

SCHEMA = "aegis_corpus_suite/1"
PROVED_STATUSES = {"PROVED", "CACHED", "CACHED_EXHAUSTIVE"}
DEFAULT_PLAN = {"smt_budget": 5, "node_budget": 200000, "threads": 1}
SOURCE_EXTENSIONS = (".ll", ".c", ".cc", ".cpp", ".cxx")


def _sha256(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _source_files(paths: Iterable[str]) -> List[str]:
    files = []
    for path in paths:
        if os.path.isdir(path):
            for directory, _dirs, names in os.walk(path):
                for name in sorted(names):
                    if name.endswith(SOURCE_EXTENSIONS):
                        files.append(os.path.join(directory, name))
        elif os.path.isfile(path) and path.endswith(SOURCE_EXTENSIONS):
            files.append(path)
        else:
            raise ValueError(f"source absente ou format non supporté : {path}")
    return sorted(set(os.path.abspath(path) for path in files))


def _llvm_source(path: str, clang: str, directory: str) -> str:
    if path.endswith(".ll"):
        return path
    output = os.path.join(
        directory, os.path.basename(path) + "-" + _sha256(path)[:12] + ".ll")
    proc = subprocess.run([clang, "-S", "-emit-llvm", "-O1", "-o", output, path],
                          capture_output=True, text=True, timeout=120)
    if proc.returncode != 0:
        raise RuntimeError(f"clang a refusé {path}: {proc.stderr[-2000:]}")
    return output


def collect_corpus(paths: Iterable[str], prove: bool = False,
                   plan: Optional[Dict[str, Any]] = None,
                   clang: str = "clang", limit: Optional[int] = None) -> List[Dict[str, Any]]:
    """Collecte les fonctions et, sur demande, les preuves réellement exécutées."""
    from benchmarks.spec_extract import extract_text, run_prove

    plan = plan or DEFAULT_PLAN
    files = _source_files(paths)
    if limit is not None:
        files = files[:limit]
    rows = []
    with tempfile.TemporaryDirectory(prefix="aegis_corpus_") as directory:
        for path in files:
            llvm = _llvm_source(path, clang, directory)
            with open(llvm, encoding="utf-8") as handle:
                text = handle.read()
            relative = os.path.relpath(path, ROOT)
            for function in extract_text(text, relative):
                blocks = function.get("blocks", [])
                results = run_prove(blocks, function["name"], plan) \
                    if prove and blocks and function.get("reason") is None else []
                proven = [result for result in results
                          if result.get("status") in PROVED_STATUSES]
                regressions = [result for result in proven
                               if result.get("cost") is not None
                               and result.get("spec_cost") is not None
                               and result["cost"] > result["spec_cost"]]
                rows.append({
                    "file": relative,
                    "sha256": _sha256(path),
                    "name": function["name"],
                    "reason": function.get("reason"),
                    "blocks": len(blocks),
                    "results": results,
                    "proven_blocks": len(proven),
                    "regression_blocks": len(regressions),
                    "proof_requested": prove,
                })
    return rows


def summarize_functions(rows: Iterable[Dict[str, Any]]) -> Dict[str, Any]:
    rows = list(rows)
    total_blocks = sum(row.get("blocks", 0) for row in rows)
    proven_blocks = sum(row.get("proven_blocks", 0) for row in rows)
    regression_blocks = sum(row.get("regression_blocks", 0) for row in rows)
    rejected = sum(row.get("reason") is not None for row in rows)
    proof_requested = any(row.get("proof_requested", True) for row in rows)
    return {
        "functions": len(rows),
        "rejected_functions": rejected,
        "candidate_functions": len(rows) - rejected,
        "blocks": total_blocks,
        "proven_blocks": proven_blocks,
        "unproven_blocks": total_blocks - proven_blocks,
        "regression_blocks": regression_blocks,
        "proof_requested": proof_requested,
        "proof_rate": (proven_blocks / total_blocks)
        if total_blocks and proof_requested else None,
    }


def _kernel_index(document: Dict[str, Any]) -> Dict[str, Dict[str, Any]]:
    return {kernel.get("name"): kernel for kernel in document.get("kernels", [])
            if kernel.get("name")}


def compare_benchmarks(baseline: Dict[str, Any],
                       candidate: Dict[str, Any]) -> Dict[str, Any]:
    """Compare deux documents aegis_bench sans inventer de mesure manquante."""
    before = _kernel_index(baseline)
    after = _kernel_index(candidate)
    rows = []
    for name in sorted(set(before) | set(after)):
        old = before.get(name, {}).get("median_ns")
        new = after.get(name, {}).get("median_ns")
        gain = old - new if old is not None and new is not None else None
        rows.append({
            "name": name,
            "baseline_median_ns": old,
            "candidate_median_ns": new,
            "gain_ns": gain,
            "regression": gain is not None and gain < 0,
            "status": "MEASURED" if gain is not None else "MISSING_MEASUREMENT",
        })
    measured = [row for row in rows if row["gain_ns"] is not None]
    return {
        "schema": "aegis_bench_comparison/1",
        "kernels": rows,
        "measured_kernels": len(measured),
        "regressions": sum(row["regression"] for row in measured),
        "mean_gain_ns": (sum(row["gain_ns"] for row in measured) / len(measured))
        if measured else None,
    }


def run_aegis_bench(binary: str, samples: int = 20,
                    kernel_filter: Optional[str] = None,
                    timeout: int = 300) -> Dict[str, Any]:
    """Exécute aegis_bench et retourne son JSON, sans shell."""
    binary = shutil.which(binary) or binary
    if not os.path.isfile(binary) or not os.access(binary, os.X_OK):
        raise ValueError(f"binaire aegis_bench invalide : {binary}")
    with tempfile.TemporaryDirectory(prefix="aegis_bench_json_") as directory:
        output = os.path.join(directory, "bench.json")
        command = [binary, "--samples", str(samples), "--json", output]
        if kernel_filter:
            command += ["--filter", kernel_filter]
        proc = subprocess.run(command, capture_output=True, text=True,
                              timeout=timeout)
        if proc.returncode != 0:
            raise RuntimeError(f"aegis_bench a échoué: {proc.stderr[-2000:]}")
        with open(output, encoding="utf-8") as handle:
            return json.load(handle)


def _load_json(path: str) -> Dict[str, Any]:
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def build_report(rows: List[Dict[str, Any]], comparison: Optional[Dict[str, Any]],
                 meta: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    return {
        "schema": SCHEMA,
        "meta": meta or {},
        "corpus": summarize_functions(rows),
        "functions": rows,
        "benchmark": comparison or {
            "status": "UNAVAILABLE",
            "codes": ["baseline_and_candidate_aegis_bench_json_required"],
        },
    }


def report_markdown(report: Dict[str, Any]) -> str:
    corpus = report["corpus"]
    lines = [
        "# Aegis-bv — rapport de corpus reproductible",
        "",
        f"- Fonctions : {corpus['functions']}",
        f"- Blocs : {corpus['blocks']}",
        f"- Blocs prouvés : {corpus['proven_blocks']} "
        f"(taux : {corpus['proof_rate'] if corpus['proof_rate'] is not None else 'n/a'})",
        f"- Régressions de coût prouvées : {corpus['regression_blocks']}",
        "",
        "| fonction | fichier | rejet | blocs | prouvés | régressions |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for row in report["functions"]:
        lines.append(f"| `{row['name']}` | `{row['file']}` | "
                     f"{row['reason'] or '—'} | {row['blocks']} | "
                     f"{row['proven_blocks']} | {row['regression_blocks']} |")
    benchmark = report["benchmark"]
    lines += ["", "## Mesures aegis_bench", ""]
    if benchmark.get("status") == "UNAVAILABLE":
        lines.append("Mesures non comparées : fournir deux JSON aegis_bench "
                     "baseline et candidate. Aucun gain en nanosecondes n'est affirmé.")
    else:
        lines += ["| kernel | baseline ns | candidate ns | gain ns | régression |",
                  "|---|---:|---:|---:|:---:|"]
        for row in benchmark.get("kernels", []):
            lines.append(f"| `{row['name']}` | {row['baseline_median_ns']} | "
                         f"{row['candidate_median_ns']} | {row['gain_ns']} | "
                         f"{'oui' if row['regression'] else 'non'} |")
    return "\n".join(lines) + "\n"


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="append", required=True,
                        help="fichier .ll/.c/.cc/.cpp/.cxx ou répertoire (répétable)")
    parser.add_argument("--prove", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--aegis-bench", help="binaire aegis_bench à exécuter")
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--kernel-filter")
    parser.add_argument("--baseline-json", help="JSON aegis_bench baseline")
    parser.add_argument("--candidate-json", help="JSON aegis_bench candidate")
    parser.add_argument("--json", dest="json_path")
    parser.add_argument("--md", dest="md_path")
    args = parser.parse_args(argv)

    if bool(args.baseline_json) != bool(args.candidate_json):
        parser.error("--baseline-json et --candidate-json sont requis ensemble")
    plan = dict(DEFAULT_PLAN)
    rows = collect_corpus(args.corpus, prove=args.prove, plan=plan,
                          clang=args.clang, limit=args.limit)
    comparison = None
    current = None
    if args.aegis_bench:
        current = run_aegis_bench(args.aegis_bench, args.samples,
                                  args.kernel_filter)
    if args.baseline_json:
        comparison = compare_benchmarks(_load_json(args.baseline_json),
                                        _load_json(args.candidate_json))
    meta = {
        "platform": platform.platform(),
        "python": platform.python_version(),
        "prove": args.prove,
        "current_aegis_bench": current,
    }
    report = build_report(rows, comparison, meta)
    if args.json_path:
        with open(args.json_path, "w", encoding="utf-8") as handle:
            json.dump(report, handle, ensure_ascii=False, indent=1)
            handle.write("\n")
    if args.md_path:
        with open(args.md_path, "w", encoding="utf-8") as handle:
            handle.write(report_markdown(report))
    corpus = report["corpus"]
    print(f"{corpus['proven_blocks']}/{corpus['blocks']} blocs prouvés ; "
          f"{corpus['regression_blocks']} régression(s) de coût prouvée(s)")
    if comparison is None:
        print("gains ns : non calculés (deux JSON aegis_bench requis)")
    else:
        print(f"kernels mesurés : {comparison['measured_kernels']} ; "
              f"régressions ns : {comparison['regressions']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
