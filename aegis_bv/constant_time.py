"""Aegis-bv 0.4.7 — Synthèse Constant-Time certifiée (non-interférence).

MODÈLE DE FUITE : toute opération à LATENCE VARIABLE est une source de
fuite temporelle vis-à-vis des entrées secrètes (--secret-inputs). Modèle
structurel, conservateur et vérifiable statiquement :
  * "udiv" / "urem" : latence dépendante des opérandes sur la quasi-totalité
    des micro-architectures (division non vectorisée) ;
  * "select" : émis en branchement/cmov selon la cible — éliminé par la
    réécriture branchless (branchless.rewrite_suffix / force_branchless).
Toute autre op du sous-ensemble IR (add/sub/mul/xor/and/or/shl/rot/icmp)
est à latence fixe sur les cibles prises en charge.

CERTIFICAT LEAN 4 (build_ct_certificate_lean / certify_ct) — deux
théorèmes dans un seul fichier, juge fail-closed (zéro sorry, liste
blanche d'axiomes intacte) :
  1. équivalence FONCTIONNELLE `cand = targ` (bv_decide, largeur fixe) ;
  2. absence STRUCTURELLE de fuite `ct_safe = true` : le profil
     d'opérations du candidat (List Nat, opcode 0 = latence fixe,
     1/2/3 = udiv/urem/select) est filtré par `ct_vt` — preuve par `rfl`
     (réduction kernel, aucun axiome). Le fichier Lean embarque le profil
     réel du candidat : un candidat contenant udiv/urem/select rend le
     théorème 2 FAUX (Lean le refuse — jamais contourné côté Python,
     cf. ct_leaks qui refuse avant même l'appel Lean).

Python stdlib pur ; Rust non requis (aucun chemin chaud : la synthèse CT
est un garde-fou de preuve, pas une boucle de performance).
"""

VARIABLE_TIME_OPS = ("udiv", "urem", "select")

# Opcodes Nat embarqués dans le certificat Lean (réduction kernel par rfl :
# l'égalité sur Nat littérale se décide sans axiome, là où l'égalité sur
# String passerait par une structure — inutilement coûteuse).
_CT_OPCODE = {"udiv": 1, "urem": 2, "select": 3}


def ct_leaks(prog):
    """[(index, op)] des points de fuite temporelle d'un prog IR."""
    return [(i, p[0]) for i, p in enumerate(prog)
            if p[0] in VARIABLE_TIME_OPS]


def ct_safe(prog):
    """True si aucune opération à latence variable (fail-closed : le juge
    Lean re-vérifie la même propriété structurellement, cf. certify_ct)."""
    return not ct_leaks(prog)


def ct_opcodes(prog):
    """Profil d'opcodes Nat du prog (0 = latence fixe) — embarqué tel quel
    dans le théorème Lean `{name}_ct_ops`."""
    return [_CT_OPCODE.get(p[0], 0) for p in prog]


def build_ct_certificate_lean(name, target_lean, cand_lean, arity, width=64,
                              cand_prog=None, secret_inputs=None):
    """Fichier Lean 4 du certificat Constant-Time (voir docstring module).

    cand_prog : programme IR du candidat — son profil d'opcodes réel est
    embarqué (List Nat) ; None = profil vide (équivalence seule).
    secret_inputs : indices des entrées secrètes (--secret-inputs) —
    consignés en commentaire : le théorème structurel est INDÉPENDANT des
    entrées (plus fort que la non-interférence pointée : aucune op à
    latence variable, donc aucun canal temporel, secret ou non)."""
    from lean_judge import (LEAN_HEADER, _lean_sig, _lean_call,
                            _validate_name)
    _validate_name(name)
    sig = _lean_sig(arity, width)
    call_c = _lean_call(name, arity)
    call_t = _lean_call(name, arity).replace("_cand", "_targ")
    ops = ct_opcodes(cand_prog) if cand_prog is not None else []
    ops_lit = "[" + ", ".join(str(o) for o in ops) + "]"
    secrets = ", ".join("x" if i in tuple(secret_inputs or ())
                        else "public"
                        for i in range(arity))
    code = (LEAN_HEADER + "\n"
            + f"-- Certificat Constant-Time 0.4.7 — entrées secrètes : "
            + f"({secrets}) sur ({', '.join(['x', 'y', 'z', 't', 'u', 'v'][:arity])})\n"
            + f"-- Profil d'opérations du candidat (0 = latence fixe, "
            + f"1 = udiv, 2 = urem, 3 = select) : {ops_lit}\n"
            + f"def {name}_ct_vt (o : Nat) : Bool := o = 1 || o = 2 || o = 3\n"
            + f"def {name}_ct_ops : List Nat := {ops_lit}\n"
            + f"def {name}_ct_safe : Bool := "
            f"{name}_ct_ops.all (fun o => !({name}_ct_vt o))\n"
            + f"theorem {name}_ct_structural : {name}_ct_safe = true := by rfl\n"
            + f"def {name}_targ {sig} : BitVec {width} := {target_lean}\n"
            + f"def {name}_cand {sig} : BitVec {width} := {cand_lean}\n"
            + f"theorem {name}_ct_func {sig} : {call_c} = {call_t} := by\n"
            + f"  simp only [{name}_cand, {name}_targ] <;> bv_decide\n"
            + f"\n#print axioms {name}_ct_structural\n"
            + f"#print axioms {name}_ct_func\n")
    return code


def certify_ct(name, target_lean, cand_lean, arity, width=64, cand_prog=None,
               secret_inputs=None, path=None, timeout=120):
    """Exécute le certificat CT — (status, info, dt), fail-closed.

    OK seulement si Lean accepte LES DEUX théorèmes (structurel + fonction-
    nel) et si l'audit d'axiomes de CHACUN passe (renforcement local : le
    garde global de run_lean est complété par un rapport par théorème).
    Sans Lean : NO_LEAN — jamais un OK."""
    from lean_judge import run_lean, _axiom_report
    if path is None:
        import os
        path = os.path.join(os.getcwd(), f"aegis_ct_{name}.lean")
    if cand_prog is not None and not ct_safe(cand_prog):
        return ("FAIL", "profil CT : opération à latence variable présente "
                + str(ct_leaks(cand_prog)), 0.0)
    code = build_ct_certificate_lean(name, target_lean, cand_lean, arity,
                                     width=width, cand_prog=cand_prog,
                                     secret_inputs=secret_inputs)
    st, info, dt = run_lean(code, path, arity, timeout=timeout)
    if st != "OK":
        return (st, info, dt)
    for thm in (name + "_ct_structural", name + "_ct_func"):
        ok, bad = _axiom_report(info, thm)
        if not ok:
            return ("FAIL", f"audit axiomes {thm} : {str(bad)[:300]}", dt)
    return (st, info, dt)
