"""0.4.8 (roadmap 4) — Rapport comparatif Markdown `clang -O3` vs Aegis-bv.

Fonction PURE : report_md(rows, meta) → texte Markdown reproductible.
Une ligne par benchmark ; verdict par comparaison des cycles llvm-mca
(fail-soft : mesure absente → n/a, comptée honnêtement). Aucun calcul
d'E/S ici — le runner (benchmarks/run.py) écrit le fichier.
"""

__all__ = ["report_md"]


def _fmt_cycles(m):
    if not m:
        return "n/a"
    return f"{m[1]:.2f}"


def _verdict(row):
    before = row.get("aegis_before")
    after = row.get("aegis_after")
    clang = row.get("clang")
    if not after or not before:
        return "n/a"
    gain = before[1] - after[1]
    if gain > 1e-9:
        verdict = "victoire"
    elif gain < -1e-9:
        verdict = "défaite"
    else:
        verdict = "égalité"
    if clang:
        caegis = after[1]
        cclang = clang[1]
        if caegis < cclang - 1e-9:
            verdict += " (< clang)"
        elif caegis > cclang + 1e-9:
            verdict += " (> clang)"
    return verdict


def report_md(rows, meta=None):
    """Tableau Markdown reproductible + décompte des victoires/égalités.

    rows : sortie de benchmarks.suite.run_suite (liste de dicts name/
    family/clang/aegis_before/aegis_after/aegis_cost/spec_cost/lean_s).
    meta : dict optionnel (arch, cpu, date, version…).
    """
    meta = meta or {}
    lines = []
    title = meta.get("title", "Aegis-bv vs clang -O3 — rapport comparatif")
    lines.append(f"# {title}")
    lines.append("")
    infos = [f"{k} : {v}" for k, v in meta.items() if k != "title"]
    if infos:
        lines.append("- " + "; ".join(infos))
        lines.append("")
    lines.append("| bench | famille | clang -O3 (cycles) | Aegis avant | "
                 "Aegis après | gain | coût IR (spec → Aegis) | latence "
                 "critique | preuve Lean (s) | verdict |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    wins = ties = losses = na = 0
    for r in rows:
        before = r.get("aegis_before")
        after = r.get("aegis_after")
        if after and before:
            gain = f"{before[1] - after[1]:+.2f}"
        else:
            gain = "n/a"
        cost = r.get("aegis_cost")
        spec = r.get("spec_cost")
        cost_s = (f"{spec} → {cost}" if cost is not None and spec is not None
                  else "n/a")
        lat = r.get("latency")
        spec_lat = r.get("spec_latency")
        lat_s = (f"{spec_lat} → {lat}"
                 if lat is not None and spec_lat is not None else "n/a")
        lean_s = r.get("lean_s")
        lean_s = f"{lean_s:.1f}" if isinstance(lean_s, (int, float)) else "n/a"
        v = _verdict(r)
        if v == "n/a":
            na += 1
        elif v.startswith("victoire"):
            wins += 1
        elif v.startswith("égalité"):
            ties += 1
        else:
            losses += 1
        lines.append(
            f"| {r['name']} | {r.get('family', '')} "
            f"| {_fmt_cycles(r.get('clang'))} "
            f"| {_fmt_cycles(before)} | {_fmt_cycles(after)} | {gain} "
            f"| {cost_s} | {lat_s} | {lean_s} | {v} |")
    lines.append("")
    lines.append(f"**Décompte** : {wins} victoire(s), {ties} égalité(s), "
                 f"{losses} défaite(s), {na} non mesuré(s) — "
                 f"{len(rows)} benchmark(s).")
    lines.append("")
    lines.append("Réplicable : `python3 benchmarks/run.py --report "
                 "benchmarks/report.md` — mesures llvm-mca fail-soft "
                 "(outil absent → n/a) ; l'équivalence de chaque ligne "
                 "Aegis reste prouvée par les oracles du pipeline "
                 "(Lean 4 inclus).")
    lines.append("")
    return "\n".join(lines)
