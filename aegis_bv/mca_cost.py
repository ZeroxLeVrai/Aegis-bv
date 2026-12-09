# Aegis-bv V24 « Beyond Minotaur & Souper » — Modèle de coût matériel réel
# via llvm-mca (Machine Code Analyzer).
#
# PRINCIPE (fail-soft strict) :
#   - Compile un programme IR candidat en LLVM IR minimal (un bloc
#     arithmétique pur, mêmes opérations, même largeur) puis interroge
#     `llvm-mca -mcpu=<cpu>` (timeout 5 s par défaut).
#   - Extrait (block_rthroughput, total_cycles, uops) de la section Summary.
#   - TOUT échec (llvm-mca absent, cpu inconnue, opcode non mappé, parsing
#     impossible, timeout) renvoie None → l'appelant retombe proprement sur
#     le modèle abstrait (prog_cost, prog_latency). Aucune exception ne
#     remonte jamais vers le pipeline.
#
# SONORITÉ : ce module n'est qu'une CLÉ DE CLASSEMENT des candidats déjà
# valides — les oracles Bitwuzla + Lean 4 restent les juges finaux, à
# l'identique. Il ne produit jamais de candidat et ne modifie aucune preuve.

import os
import shutil
import subprocess

MCA_TIMEOUT_S = 5.0

# Résolution « native » : uname -m → cpu générique de repli si llc ne peut
# pas trancher (llvm-mca n'accepte pas toujours -mcpu=native).
_UNAME_CPU = {
    "x86_64": "x86-64",
    "amd64": "x86-64",
    "aarch64": "generic",
    "arm64": "generic",
}

# Cache processus : (llvm_ir, cpu) -> metrics. Les candidats répétés
# (même programme re-classé) ne relancent pas llvm-mca.
_memo = {}


def _resolve_cpu(cpu):
    """Retourne le nom de cpu à passer à llvm-mca, ou None (fail-soft).

    'native' : essaie d'abord llvm-mca -mcpu=native (supporté par les LLVM
    récents) ; sinon valide via `llc -mcpu=native` ; sinon retombe sur une
    cpu générique déduite de uname -m.
    """
    if cpu != "native":
        return cpu
    if shutil.which("llvm-mca"):
        # Sondage : 1 instruction triviale ; si -mcpu=native est rejeté,
        # llvm-mca quitte != 0 → on tente llc, puis uname.
        probe = ("define i64 @f(i64 %a) {\n"
                 "  %r = add i64 %a, 1\n"
                 "  ret i64 %r\n"
                 "}\n")
        try:
            r = subprocess.run(
                ["llvm-mca", "-mcpu=native"], input=probe,
                capture_output=True, text=True, timeout=MCA_TIMEOUT_S)
            if r.returncode == 0:
                return "native"
        except Exception:
            pass
    if shutil.which("llc"):
        try:
            r = subprocess.run(
                ["llc", "-mcpu=native", "--version"],
                capture_output=True, text=True, timeout=MCA_TIMEOUT_S)
            # llc -mcpu=native --version : exit 0 ssi la cpu hôte est connue
            # du backend ; on retombe alors sur la cpu générique de uname
            # (le nom exact de la cpu hôte n'est pas imprimé par llc).
            if r.returncode == 0:
                return _UNAME_CPU.get(os.uname().machine.lower())
        except Exception:
            pass
    return _UNAME_CPU.get(os.uname().machine.lower())


# IR op → (llvm opcode, type scalair ou vectoriel <4 x i32>)
_SCALAR_MAP = {
    "add": "add", "sub": "sub", "mul": "mul",
    "and": "and", "or": "or", "xor": "xor",
    "shl": "shl", "lshr": "lshr", "ashr": "ashr",
    "udiv": "udiv", "urem": "urem",
}
_VEC_MAP = {  # width == 128 : lanes 32 bits (<4 x i32>)
    "vadd32": "add", "vsub32": "sub", "vxor128": "xor", "vshl32": "shl",
}


def _ty(width):
    return "i" + str(width)


def emit_llvm(prog, consts, n_inputs, width):
    """Émet un bloc LLVM IR minimal équivalent au programme IR candidat.

    Retourne (texte_ir, None) ou (None, raison) — fail-soft : toute
    opération non mappée invalide la mesure (None), jamais une erreur.
    """
    if width not in (8, 16, 32, 64, 128):
        return None, f"largeur non supportée: {width}"
    vec = (width == 128)
    ty = "<4 x i32>" if vec else _ty(width)
    args = ", ".join(f"{ty} %x{i}" for i in range(n_inputs)) or f"{ty} %x0"
    lines = [f"define {ty} @aegis_mca({args}) {{", "entry:"]
    n_base = n_inputs + len(consts)
    regs = {i: f"%x{i}" for i in range(n_inputs)}
    for k, c in enumerate(consts):
        regs[n_inputs + k] = str(c)
    for idx, inst in enumerate(prog):
        op, d1, d2 = inst[0], inst[1], inst[2]
        if op not in (_VEC_MAP if vec else _SCALAR_MAP):
            return None, f"opcode non mappé: {op}"
        if d1 not in regs or d2 not in regs:
            return None, f"registre hors portée: {d1},{d2}"
        dest = f"%t{idx}"
        llvm_op = (_VEC_MAP if vec else _SCALAR_MAP)[op]
        if op == "vshl32":
            amt = (consts[d2 - n_inputs] & 31) if d2 >= n_inputs else 0
            lines.append(f"  {dest} = shl {ty} {regs[d1]}, {ty} {amt}")
        else:
            lines.append(f"  {dest} = {llvm_op} {ty} {regs[d1]}, {regs[d2]}")
        regs[n_base + idx] = dest
    if not prog:
        return None, "programme vide"
    ret = regs.get(n_base + len(prog) - 1)
    if ret is None:
        return None, "registre de retour introuvable"
    lines.append(f"  ret {ty} {ret}")
    lines.append("}")
    return "\n".join(lines) + "\n", None


def parse_mca_output(text):
    """Extrait (block_rthroughput, total_cycles, uops) de la section Summary.

    Retourne None si une métrique manque (fail-soft).
    """
    rtp = cycles = uops = None
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("Block RThroughput:"):
            try:
                rtp = float(s.split(":", 1)[1].strip())
            except ValueError:
                return None
        elif s.startswith("Total Cycles:"):
            try:
                cycles = int(s.split(":", 1)[1].strip())
            except ValueError:
                return None
        elif s.startswith("Total uOps:"):
            try:
                uops = int(s.split(":", 1)[1].strip())
            except ValueError:
                return None
    if rtp is None or cycles is None or uops is None:
        return None
    return (rtp, cycles, uops)


def mca_metrics(prog, consts, n_inputs, width, cpu, timeout=MCA_TIMEOUT_S):
    """Interroge llvm-mca → (block_rthroughput, total_cycles, uops) ou None.

    Fail-soft strict :llvm-mca absent, cpu non résolue, IR non émissible,
    erreur/timeout du sous-processus, parsing incomplet → None.
    """
    ir_text, err = emit_llvm(prog, consts, n_inputs, width)
    if ir_text is None:
        return None
    rcpu = _resolve_cpu(cpu)
    if rcpu is None:
        return None
    if shutil.which("llvm-mca") is None:
        return None
    key = (ir_text, rcpu)
    if key in _memo:
        return _memo[key]
    try:
        r = subprocess.run(
            ["llvm-mca", f"-mcpu={rcpu}", "-iterations=3"],
            input=ir_text, capture_output=True, text=True, timeout=timeout)
    except Exception:
        return None
    if r.returncode != 0:
        return None
    metrics = parse_mca_output(r.stdout)
    if metrics is not None:
        _memo[key] = metrics
    return metrics


def bench_before_after(spec_prog, spec_consts, cand_prog, cand_consts,
                       n_inputs, width, cpu=None, timeout=MCA_TIMEOUT_S):
    """V25 — benchmark matériel avant/après via llvm-mca (fail-soft).

    Retourne un dict {before, after, gain_rthroughput, gain_cycles}
    ou None si llvm-mca est indisponible ou une des mesures échoue.
    Le gain est (avant − après) : positif = l'optimisation accélère.
    """
    cpu = cpu or _UNAME_CPU.get(os.uname().machine.lower())
    before = mca_metrics(spec_prog, spec_consts, n_inputs, width, cpu,
                         timeout=timeout)
    if before is None:
        return None
    after = mca_metrics(cand_prog, cand_consts, n_inputs, width, cpu,
                        timeout=timeout)
    if after is None:
        return None
    return {"before": before, "after": after,
            "gain_rthroughput": round(before[0] - after[0], 4),
            "gain_cycles": before[1] - after[1],
            "gain_uops": before[2] - after[2],
            "cpu": cpu}


def rank_key_fn(mca_cpu, n_inputs, width):
    """Retourne une fonction de classement pour le pipeline, ou None.

    Clé : (block_rthroughput, total_cycles, coût abstrait) — le modèle
    matériel réel prime sur le coût abstrait quand llvm-mca répond. Les
    candidats sans métrique (llvm-mca absent/erreur) sont classés APRÈS
    tous les candidats mesurés, sur leur coût abstrait : repli propre.
    """
    if not mca_cpu:
        return None

    def key(cand):
        _stage, prog, cconsts, cost = cand
        met = mca_metrics(prog, cconsts, n_inputs, width, mca_cpu)
        if met is None:
            return (float("inf"), float("inf"), cost)
        return (met[0], met[1], cost)

    return key


if __name__ == "__main__":
    # Auto-test : parsing d'une sortie llvm-mca synthétique + fail-soft.
    sample = """
Total Cycles:      12
Total uOps:        9

Block RThroughput: 1.5
"""
    print("parse:", parse_mca_output(sample))
    print("sans llvm-mca:", mca_metrics([("add", 0, 1, 0, 0)], [5], 1, 64,
                                        "x86-64"))
    # consts occupent les regs n_inputs..n_inputs+len(consts)-1 : 45 == reg 1
    ir, e = emit_llvm([("mul", 0, 1, 0, 0)], [45], 1, 64)
    print("IR:", ir, "| err:", e)
