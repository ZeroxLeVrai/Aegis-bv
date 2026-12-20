// Aegis-bv 0.6.1 — extraction e-graph DAG-aware en Rust (chantier P1).
//
// Port FIDÈLE de l'algorithme optimisé d'egraph.py (extract_dag_exact) :
//   1. fermeture descendante des classes atteignables ;
//   2. Dijkstra sur dépendances AND → borne inférieure lb[] par classe
//      (élagage précoce, comme le Python) ;
//   3. solve() mémoïsé avec onstack anti-cycle et budget max_states.
// En Python, la copie des frozenset et la récursion pèsent lourd sur les
// gros e-graphs saturés ; en Rust, les vecteurs plats et le BinaryHeap
// rendent chaque branchement quasi instantané. Le Rust PROPOSE l'extraction
// (paires cid, node_idx) ; Python reconstruit l'arbre et Lean dispose — ce
// kernel n'est PAS dans la TCB.
//
// Activation : AEGIS_RUST_EXTRACT=1, seuil len(g.classes) >= 12.
// Fail-soft : BUDGET_EXHAUSTED, erreur de protocole ou sortie malformée →
// repli sur extract_dag_exact Python (qui gère déjà le repli glouton).
//
// Protocole stdin (texte) :
//   ligne 1 : <n_classes> <root_cid> <max_states>
//   ligne 2 : <n_enodes>
//   puis n_enodes lignes : <cid> <node_idx> <op_cost> <n_children> <child_cid>...
//   (op_cost = 0 pour les feuilles var/const)
//
// Protocole stdout :
//   OK <cost> <n_chosen>\n puis n_chosen lignes <cid> <node_idx>\n
//   ou BUDGET_EXHAUSTED\n
// Toute entrée mal formée → exit(2) sans sortie.
use std::collections::BinaryHeap;
use std::io::{Read, Write};

fn bail() -> ! { std::process::exit(2) }

const INF: u64 = u64::MAX;

#[derive(Clone, Debug)]
struct ENode {
    node_idx: usize,
    op_cost: u64,
    children: Vec<usize>,
    is_leaf: bool, // var/const : coût 0, pas d'enfants
}

/// File de priorité min pour Dijkstra : (coût, cid).
#[derive(Clone, Copy, PartialEq, Eq)]
struct State(u64, usize);
impl PartialOrd for State {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(other.0.cmp(&self.0).then(other.1.cmp(&self.1)))
    }
}
impl Ord for State {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.partial_cmp(other).unwrap()
    }
}

struct Extractor {
    classes: Vec<Vec<ENode>>,
    lb: Vec<u64>,               // borne inférieure par classe (INF = morte)
    chosen: Vec<Option<usize>>, // index du e-nœud choisi par classe
    onstack: Vec<bool>,
    states: u64,
    max_states: u64,
}

impl Extractor {
    /// Dijkstra sur dépendances AND : borne inférieure optimiste lb[].
    /// Une classe est extractible depuis un nœud quand toutes ses classes
    /// enfant ont une borne finie ; le max des bornes enfants reste une
    /// borne inférieure même si leurs DAG se recoupent.
    fn compute_lower_bounds(&mut self, root: usize) {
        let n = self.classes.len();
        // Fermeture descendante des classes atteignables.
        let mut rel = vec![false; n];
        let mut stack = vec![root];
        while let Some(cid) = stack.pop() {
            if rel[cid] { continue; }
            rel[cid] = true;
            for node in &self.classes[cid] {
                if !node.is_leaf {
                    for &c in &node.children {
                        if !rel[c] { stack.push(c); }
                    }
                }
            }
        }
        self.lb = vec![INF; n];
        // parents[child] = liste des (parent_cid, node_idx)
        let mut parents: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
        let mut pending: std::collections::HashMap<(usize, usize), usize> =
            std::collections::HashMap::new();
        let mut child_max: std::collections::HashMap<(usize, usize), u64> =
            std::collections::HashMap::new();

        for cid in 0..n {
            if !rel[cid] { continue; }
            for (idx, node) in self.classes[cid].iter().enumerate() {
                if node.is_leaf {
                    self.lb[cid] = 0;
                    continue;
                }
                // enfants uniques (tri + dedup, allocation unique par nœud)
                let mut kids = node.children.clone();
                kids.sort_unstable();
                kids.dedup();
                let ref_key = (cid, idx);
                pending.insert(ref_key, kids.len());
                child_max.insert(ref_key, 0);
                for &child in &kids {
                    parents[child].push((cid, idx));
                }
            }
        }

        let mut ready: BinaryHeap<State> = BinaryHeap::new();
        for cid in 0..n {
            if rel[cid] && self.lb[cid] == 0 {
                ready.push(State(0, cid));
            }
        }
        while let Some(State(cost, child)) = ready.pop() {
            if cost != self.lb[child] { continue; }
            for &(parent, idx) in &parents[child] {
                let ref_key = (parent, idx);
                let p = pending.get_mut(&ref_key).unwrap();
                *p -= 1;
                let cm = child_max.entry(ref_key).or_insert(0);
                if cost > *cm { *cm = cost; }
                if *p == 0 {
                    let node = &self.classes[parent][idx];
                    let candidate = node.op_cost.saturating_add(*cm);
                    if candidate < self.lb[parent] {
                        self.lb[parent] = candidate;
                        ready.push(State(candidate, parent));
                    }
                }
            }
        }
    }

    /// solve(cid) : coût minimal de la classe (mémoïsé, anti-cycle).
    fn solve(&mut self, cid: usize) -> u64 {
        if self.chosen[cid].is_some() {
            return self.lb[cid];
        }
        if self.onstack[cid] {
            return INF; // cycle
        }
        self.states += 1;
        if self.states > self.max_states {
            return INF; // budget épuisé → mort (repli glouton côté Python)
        }
        self.onstack[cid] = true;
        let mut best = INF;
        let mut best_idx: Option<usize> = None;
        // Candidats triés par coût croissant → bonne borne sup dès le début.
        let mut order: Vec<usize> = (0..self.classes[cid].len()).collect();
        order.sort_by_key(|&i| self.classes[cid][i].op_cost);
        for idx in order {
            // Extraire les données du nœud sans tenir de borrow de self à
            // travers l'appel récursif solve() (qui borrow self mutably).
            let (node_idx, op_cost, is_leaf, kids) = {
                let node = &self.classes[cid][idx];
                let mut kids = node.children.clone();
                kids.sort_unstable();
                kids.dedup();
                (node.node_idx, node.op_cost, node.is_leaf, kids)
            };
            if is_leaf {
                if best > 0 {
                    best = 0;
                    best_idx = Some(node_idx);
                }
                continue;
            }
            // Fidèle au Python : si un enfant a une borne INF (mort), on skip
            // le nœud entier.
            if kids.iter().any(|&c| self.lb[c] == INF && self.chosen[c].is_none()) {
                continue;
            }
            let mut total = op_cost;
            let mut ok = true;
            for &c in &kids {
                // Coût EXACT récursif (mémoïsé), jamais la borne lb[] :
                // la borne Dijkstra est optimiste et peut sous-estimer le
                // coût réel quand des sous-graphes sont partagés.
                let ccost = self.solve(c);
                if ccost == INF {
                    ok = false;
                    break;
                }
                if total.saturating_add(ccost) >= best {
                    ok = false;
                    break;
                }
                total = total.saturating_add(ccost);
            }
            if ok && total < best {
                best = total;
                best_idx = Some(node_idx);
            }
        }
        self.onstack[cid] = false;
        self.lb[cid] = best;
        self.chosen[cid] = best_idx;
        best
    }
}

fn main() {
    let mut input = String::new();
    if std::io::stdin().read_to_string(&mut input).is_err() {
        bail();
    }
    let mut lines = input.lines();

    let header = lines.next().unwrap_or("");
    let hp: Vec<&str> = header.split_whitespace().collect();
    if hp.len() != 3 { bail(); }
    let n_classes: usize = hp[0].parse().unwrap_or_else(|_| bail());
    let root: usize = hp[1].parse().unwrap_or_else(|_| bail());
    let max_states: u64 = hp[2].parse().unwrap_or_else(|_| bail());
    if root >= n_classes { bail(); }

    let ne_line = lines.next().unwrap_or("");
    let n_enodes: usize = ne_line.trim().parse().unwrap_or_else(|_| bail());

    let mut classes: Vec<Vec<ENode>> = vec![Vec::new(); n_classes];
    for _ in 0..n_enodes {
        let line = lines.next().unwrap_or_else(|| bail());
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() < 4 { bail(); }
        let cid: usize = p[0].parse().unwrap_or_else(|_| bail());
        let node_idx: usize = p[1].parse().unwrap_or_else(|_| bail());
        let op_cost: u64 = p[2].parse().unwrap_or_else(|_| bail());
        let n_children: usize = p[3].parse().unwrap_or_else(|_| bail());
        if p.len() != 4 + n_children || cid >= n_classes { bail(); }
        let mut children = Vec::with_capacity(n_children);
        for i in 0..n_children {
            let c: usize = p[4 + i].parse().unwrap_or_else(|_| bail());
            if c >= n_classes { bail(); }
            children.push(c);
        }
        let is_leaf = n_children == 0;
        classes[cid].push(ENode { node_idx, op_cost, children, is_leaf });
    }

    let mut ex = Extractor {
        classes,
        lb: vec![INF; n_classes],
        chosen: vec![None; n_classes],
        onstack: vec![false; n_classes],
        states: 0,
        max_states,
    };

    ex.compute_lower_bounds(root);
    let cost = ex.solve(root);

    let mut stdout = std::io::stdout();
    if cost == INF {
        if writeln!(stdout, "BUDGET_EXHAUSTED").is_err() { bail(); }
    } else {
        // Reconstruire les paires (cid, node_idx) choisies atteignables.
        let mut chosen_pairs = Vec::new();
        let mut stack = vec![root];
        let mut visited = vec![false; n_classes];
        while let Some(cid) = stack.pop() {
            if visited[cid] { continue; }
            visited[cid] = true;
            if let Some(idx) = ex.chosen[cid] {
                chosen_pairs.push((cid, idx));
                for node in &ex.classes[cid] {
                    if node.node_idx == idx {
                        for &c in &node.children {
                            if !visited[c] { stack.push(c); }
                        }
                        break;
                    }
                }
            }
        }
        if writeln!(stdout, "OK {} {}", cost, chosen_pairs.len()).is_err() { bail(); }
        for (cid, idx) in chosen_pairs {
            if writeln!(stdout, "{} {}", cid, idx).is_err() { bail(); }
        }
    }
    if stdout.flush().is_err() { bail(); }
}
