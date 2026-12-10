"""V19.1 — Multiplication par constante : chaînes addition/soustraction/décalage.

Technique (Hacker's Delight ch. 10-2, ADD/SUB chains ; référence croisée
LLVM `TargetTransformInfo` / Souper const-mul rewrite) : remplacer
`x * C` (coût 5) par une séquence shl/add/sub (coût 1 par instruction)
qui construit le coefficient C depuis 1.

Le coefficient évolue dans Z/2^w exactement comme la valeur `(c·x) mod 2^w`
dans le programme : add/sub/shl sont des opérations d'anneau compatibles avec
l'arithmétique modulaire, donc une chaîne de coefficients prouvée sur les
coefficients l'est sur TOUTES les entrées x (l'équivalence finale reste
vérifiée par les oracles du pipeline — Bitwuzla + Lean 4 — comme tout
candidat ; ce module n'est qu'un GÉNÉRATEUR, jamais un juge).

Recherche : BFS sur les états (ensemble de coefficients disponibles dans des
registres), chaque instruction ajoute un registre `vi+vj`, `vi-vj` ou
`vi<<a`. Budget de nœuds borné : au-delà, on abandonne honnêtement (les
étages rust/SMT restent disponibles) — aucune promesse de complétude.
"""

import json
import os
import threading

from ir import MASK, OP_COST, ir_eval, prog_cost, prog_on_tests

CHAIN_MAX_OPS = 4          # strictement moins cher que mul (coût 5)
CHAIN_NODE_BUDGET = 300_000

# ─── V23 : cache persistant des chaînes const_mul ──────────────────────
# Mémoire (width, target) -> chaîne d'étapes. Fichier JSON léger, écrit
# ATOMIQUEMENT (mkstemp + os.replace) sous verrou thread. Le cache ne fait
# qu'ACCÉLÉRER la redécouverte : chaque chaîne rejouée est de toute façon
# re-vérifiée par les oracles du pipeline (jamais un juge).
_CM_LOCK = threading.Lock()
_CM_MEMO = {}          # mémo processus : (width, target) -> chaîne ou None


def _cache_path():
    """Chemin du cache const_mul. Respecte AEGIS_CACHE (puis V13_CACHE) :
    le fichier est posé à côté du cache de vérification existant."""
    d = os.environ.get("AEGIS_CACHE") or os.environ.get("V13_CACHE")
    if d:
        return os.path.join(os.path.dirname(os.path.abspath(d)),
                            "const_mul_cache.json")
    return os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        ".cache", "const_mul_cache.json")


def cache_lookup(width, target):
    """Retourne la chaîne ((kind, vi, vj, a), ...) mémorisée, ou None.
    Silencieux en cas de fichier absent/corrompu (fail-soft : le BFS peut
    toujours relancer). Mémo processus devant l'E/S : les constantes déjà
    vues se résolvent en < 0.1 ms. Une entrée `False` sur disque (marqueur
    d'échec V25.1) est un RÉSULTAT : absence de chaîne à ce budget,
    re-chercher serait refaire le même BFS."""
    key = (int(width), int(target))
    if key in _CM_MEMO:
        v = _CM_MEMO[key]
        return None if v is False else v
    try:
        with _CM_LOCK:
            with open(_cache_path(), "r", encoding="utf-8") as f:
                data = json.load(f)
        raw = data.get(f"{int(width)}:{int(target)}")
        if raw is False:
            # marqueur d'échec persistant : résultat connu, pas une absence
            _CM_MEMO[key] = False
            return None
        if not isinstance(raw, list):
            chain = None
        else:
            chain = []
            for st in raw:
                if (not isinstance(st, list) or len(st) != 4
                        or st[0] not in ("add", "sub", "shl")):
                    chain = None
                    break
                chain.append((str(st[0]), int(st[1]), int(st[2]), int(st[3])))
            else:
                chain = tuple(chain)
    except (OSError, ValueError, TypeError):
        chain = None
    _CM_MEMO[key] = chain
    return chain


def cache_store(width, target, chain):
    """Mémorise (width, target) -> chaîne. Écriture atomique, silencieuse
    sur toute erreur d'E/S (le cache est un accélérateur, jamais requis)."""
    key = f"{int(width)}:{int(target)}"
    entry = [[str(k), int(vi), int(vj), int(a)] for k, vi, vj, a in chain]
    _CM_MEMO[(int(width), int(target))] = tuple(
        (str(k), int(vi), int(vj), int(a)) for k, vi, vj, a in chain)
    try:
        with _CM_LOCK:
            path = _cache_path()
            os.makedirs(os.path.dirname(path), exist_ok=True)
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if not isinstance(data, dict):
                    data = {}
            except (OSError, ValueError):
                data = {}
            data[key] = entry
            import tempfile
            fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path),
                                       suffix=".tmp")
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    json.dump(data, f)
                os.replace(tmp, path)
            except BaseException:
                try:
                    os.unlink(tmp)
                except OSError:
                    pass
                raise
    except OSError:
        pass


def warmup(spec_prog, consts, n_inputs, width=64, max_targets=12):
    """V25.1 — pré-résout en PARALLÈLE les chaînes const-mul probables.

    Cibles : les constantes multiplicatives distinctes de `spec_prog`
    (c > 1, non puissance de 2) D'ABORD, puis les autres constantes de la
    spec — la saturation e-graph crée des mul par factorisation bien au-delà
    des mul littéraux. Résolution par `_chain_for` (BFS Rust natif, repli
    Python) en threads, mémorisée : l'e-graph, `synthesize` et les scans
    multi-blocs consomment ensuite le mémo processus (0 subprocess sur
    constantes déjà vues, échecs compris).

    Générateur pur — chaque chaîne reste re-vérifiée par les oracles du
    pipeline. Fail-soft : retourne le nombre de chaînes résolues, jamais
    d'exception vers l'appelant (accélérateur, jamais requis)."""
    if width not in (8, 16, 32, 64) or not spec_prog:
        return 0
    m = (1 << width) - 1
    n_base = n_inputs + len(consts)
    mul_targets, other = [], []
    seen = set()
    for inst in spec_prog:
        if inst[0] == "mul":
            for rx, rc in ((inst[1], inst[2]), (inst[2], inst[1])):
                if 0 <= rx < n_inputs and n_inputs <= rc < n_base:
                    c = consts[rc - n_inputs] & m
                    if c > 1 and (c & (c - 1)) != 0 and c not in seen:
                        seen.add(c)
                        mul_targets.append(c)
    for c in consts:
        c &= m
        if c > 1 and (c & (c - 1)) != 0 and c not in seen:
            seen.add(c)
            other.append(c)
    targets = (mul_targets + other)[:max_targets]
    if not targets:
        return 0
    pending = [t for t in targets if cache_lookup(width, t) is None]
    if not pending:
        return len(targets)
    try:
        import engine
        engine.compile_engine()
    except Exception:
        pass  # _chain_for retombera sur le BFS Python pur
    resolved = len(targets) - len(pending)
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=min(8, len(pending))) as ex:
        futs = {ex.submit(_chain_for, t, width): t for t in pending}
        for fut, t in futs.items():
            try:
                chain = fut.result()
            except Exception:
                continue
            if chain:
                cache_store(width, t, chain)
                resolved += 1
    return resolved


def _mul_const_of_spec(spec_prog, consts, n_inputs, width=64):
    """Si la spec est exactement `x * C` (un seul mul, l'autre opérande est un
    registre constant), retourne (reg_x, C), sinon None."""
    if width not in (8, 16, 32, 64) or len(spec_prog) != 1:
        return None
    op, r1, r2 = spec_prog[0][0], spec_prog[0][1], spec_prog[0][2]
    if op != "mul":
        return None
    n_base = n_inputs + len(consts)
    for rx, rc in ((r1, r2), (r2, r1)):
        if 0 <= rx < n_inputs and n_inputs <= rc < n_base:
            return rx, consts[rc - n_inputs]
    return None


def _shortest_chain(target, width, max_ops=CHAIN_MAX_OPS,
                    node_budget=CHAIN_NODE_BUDGET):
    """Plus courte séquence d'ops {+,-,<<a} transformant (1,) en un état
    contenant `target` (mod 2^width). Retourne la liste d'étapes
    ("add"|"sub"|"shl", i, j, a) ou None. i/j indexent les coefficients
    disponibles au moment de l'étape ; a est le montant de shift.

    Les étapes sont indexées par VALEUR de coefficient (jamais par position) :
    le replay de `synthesize` résout chaque opérande par sa valeur. Deux états
    de même ENSEMBLE de coefficients atteignent exactement les mêmes valeurs
    futures ; le premier (le moins profond) est gardé. La cible est normalisée
    par le masque de largeur avant toute comparaison.

    V20 : même ORDRE d'exploration que le BFS frozenset d'origine (chaînes
    identiques), mais la clé de dédup est un tuple trié des valeurs DISTINCTES
    (hash plus rapide), les candidats déjà présents dans l'état sont écartés
    sans allocation, et les chaînes sont reconstruites par pointeurs parent
    (mémoire O(nœuds) au lieu de O(nœuds × profondeur))."""
    m = MASK if width == 64 else (1 << width) - 1
    target &= m
    start = (1 & m,)
    if target == start[0] or target == 0 or target == 1:
        return None  # identité ou trivial : pas de gain d'une instruction
    shifts = tuple(range(1, width))
    k0 = tuple(sorted(start))
    # clé (tuple trié des valeurs distinctes) -> (clé_parent, étape)
    best = {k0: (None, None)}
    frontier = [(start, k0)]
    nodes = 0

    def rebuild(key):
        steps = []
        while True:
            parent, step = best[key]
            if parent is None:
                break
            steps.append(step)
            key = parent
        steps.reverse()
        return tuple(steps)

    for depth in range(1, max_ops + 1):
        nxt = []
        for state, skey in frontier:
            n = len(state)
            for i in range(n):
                vi = state[i]
                for j in range(n):
                    if i != j:
                        vj = state[j]
                        v = (vi - vj) & m
                        if v == target:
                            return rebuild(skey) + (("sub", vi, vj, 0),)
                        if v not in skey:
                            key = tuple(sorted(skey + (v,)))
                            if key not in best:
                                nodes += 1
                                if nodes > node_budget:
                                    return None
                                best[key] = (skey, ("sub", vi, vj, 0))
                                nxt.append((state + (v,), key))
                        if i < j:
                            v = (vi + vj) & m
                            if v == target:
                                return rebuild(skey) + (("add", vi, vj, 0),)
                            if v not in skey:
                                key = tuple(sorted(skey + (v,)))
                                if key not in best:
                                    nodes += 1
                                    if nodes > node_budget:
                                        return None
                                    best[key] = (skey, ("add", vi, vj, 0))
                                    nxt.append((state + (v,), key))
            for i in range(n):
                vi = state[i]
                for a in shifts:
                    v = (vi << a) & m
                    if v == target:
                        return rebuild(skey) + (("shl", vi, 0, a),)
                    if v not in skey:
                        key = tuple(sorted(skey + (v,)))
                        if key not in best:
                            nodes += 1
                            if nodes > node_budget:
                                return None
                            best[key] = (skey, ("shl", vi, 0, a))
                            nxt.append((state + (v,), key))
        frontier = nxt
        if not frontier:
            return None
    return None


def remember_miss(width, target):
    """V25.1 — mémorise l'ABSENCE de chaîne (width, target) à ce budget.

    Un BFS épuisé (Rust NO_CHAIN / BUDGET_EXHAUSTED, ou repli Python en
    échec) est un RÉSULTAT déterministe : le re-jouer à chaque passe
    d'optimisation coûterait des secondes pour le même verdict. Mémo
    processus (None) + marqueur `False` sur disque, écriture atomique,
    fail-soft intégral."""
    key = (int(width), int(target))
    _CM_MEMO[key] = False
    try:
        with _CM_LOCK:
            path = _cache_path()
            os.makedirs(os.path.dirname(path), exist_ok=True)
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if not isinstance(data, dict):
                    data = {}
            except (OSError, ValueError):
                data = {}
            if f"{int(width)}:{int(target)}" in data:
                return
            data[f"{int(width)}:{int(target)}"] = False
            import tempfile
            fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path),
                                       suffix=".tmp")
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    json.dump(data, f)
                os.replace(tmp, path)
            except BaseException:
                try:
                    os.unlink(tmp)
                except OSError:
                    pass
                raise
    except OSError:
        pass


def _chain_for(target, width):
    """V21.1 : chaîne via BFS Rust natif si disponible, repli Python pur.

    Le moteur ne produit JAMAIS d'IR : uniquement des étapes par valeur,
    rejouées ci-dessous puis re-vérifiées par les oracles du pipeline.
    V25.1 : mémo des échecs — un target déjà résolu INTROUVABLE retourne
    None instantanément ; et quand le BFS Rust a tranché définitivement
    (NO_CHAIN : profondeur épuisée, ou BUDGET_EXHAUSTED : 2M nœuds contre
    300k au repli Python), le repli Python est sauté — il ne peut que
    répéter le même verdict (même ordre d'exploration, budget inférieur)."""
    key = (int(width), int(target))
    if _CM_MEMO.get(key) is False:
        return None
    chain = None
    definitive = False
    if os.environ.get("AEGIS_CONST_MUL_PY") != "1":
        try:
            import engine
            import shutil
            if shutil.which("rustc") is not None or os.path.exists(engine.ENGINE_BIN):
                chain, status = engine.run_const_mul(
                    target, width=width, max_ops=CHAIN_MAX_OPS)
                if chain is not None:
                    return chain
                definitive = status in ("NO_CHAIN", "BUDGET_EXHAUSTED")
        except Exception:
            pass
    if not definitive:
        chain = _shortest_chain(target, width)
    if chain is None:
        remember_miss(width, target)
    return chain


def _replay_chain(chain, rx, n_inputs, width):
    """Rejoue une chaîne indexée par VALEUR en IR SSA (logique V20 intacte).

    Lève KeyError si une étape référence un coefficient absent (fail-closed).
    Retourne (prog, cconsts, dernier_coefficient).
    """
    m = MASK if width == 64 else (1 << width) - 1
    amounts = sorted({step[3] & (width - 1) for step in chain if step[0] == "shl"})
    cconsts = list(amounts)
    amt_reg = {a: n_inputs + k for k, a in enumerate(amounts)}
    n_base = n_inputs + len(cconsts)
    coef_reg = {1 & m: rx}
    prog = []
    last = 1 & m
    for k, (kind, vi, vj, a) in enumerate(chain):
        dest = n_base + k
        if kind == "shl":
            prog.append(("shl", coef_reg[vi], amt_reg[a & (width - 1)], 0, 0))
            v = (vi << (a & (width - 1))) & m
        elif kind == "add":
            prog.append(("add", coef_reg[vi], coef_reg[vj], 0, 0))
            v = (vi + vj) & m
        elif kind == "sub":
            prog.append(("sub", coef_reg[vi], coef_reg[vj], 0, 0))
            v = (vi - vj) & m
        else:
            raise ValueError(f"étape inconnue : {kind!r}")
        coef_reg[v] = dest
        last = v
    return prog, cconsts, last


def synthesize(spec_prog, consts, n_inputs, width=64):
    """Retourne (prog, consts, cost) équivalent à `x * C` via chaîne
    add/sub/shl, ou None si aucun gain strict. V21.1 : chaîne Rust native
    si disponible, repli Python ; replay unique ; garde last == target.
    Le programme émis est SSA (dest = n_base + i, opérandes < dest) et se
    termine par le registre contenant `x * C`."""
    hit = _mul_const_of_spec(spec_prog, consts, n_inputs, width)
    if hit is None:
        return None
    rx, target = hit
    m = MASK if width == 64 else (1 << width) - 1
    target &= m  # x·C ≡ x·(C mod 2^w)
    chain = cache_lookup(width, target)  # V23 : reprise instantanée
    from_cache = chain is not None
    if chain is None:
        chain = _chain_for(target, width)
    if chain is None or len(chain) >= OP_COST["mul"]:
        return None
    try:
        prog, cconsts, last = _replay_chain(chain, rx, n_inputs, width)
    except (KeyError, ValueError):
        if from_cache:
            # chaîne mémorisée incohérente (fail-closed) : recalcul honnête
            chain = _shortest_chain(target, width)
            if chain is None or len(chain) >= OP_COST["mul"]:
                return None
            from_cache = False
        else:
            chain = _shortest_chain(target, width)
        if chain is None or len(chain) >= OP_COST["mul"]:
            return None
        prog, cconsts, last = _replay_chain(chain, rx, n_inputs, width)
    if last != target:
        return None
    if not from_cache:
        cache_store(width, target, chain)
    return prog, cconsts, prog_cost(prog)


def check_equiv(spec_prog, spec_consts, cand_prog, cand_consts, n_inputs,
                tests, width=64):
    """Évaluation différentielle locale (génération seulement — le pipeline
    revalide par Bitwuzla + Lean 4)."""
    want = prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests, width)
    return all(a == b for a, b in zip(want, got))


if __name__ == "__main__":
    for c in (45, 73, 7, 105, 21, 315, 255):
        ch = _shortest_chain(c, 64)
        print(c, "->", len(ch) if ch else None, ch)
