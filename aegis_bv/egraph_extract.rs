// Aegis-bv 0.6.1 — extraction e-graph DAG-aware en Rust (chantier P1).
//
// Port FIDÈLE et OPTIMISÉ de l'algorithme d'egraph.py (extract_dag_exact) :
//   1. fermeture descendante des classes atteignables ;
//   2. Dijkstra sur dépendances AND → borne inférieure lb[] par classe ;
//   3. solve() mémoïsé anti-cycle avec coûts EXACTS récursifs (jamais la
//      borne optimiste, qui sous-estime quand des sous-graphes sont
//      partagés).
// Optimisations kernel : e-nœuds numérotés globalement (node_gid), compteurs
// pending/child_max en vecteurs plats (pas de HashMap dans la boucle chaude),
// enfants triés/dédupliqués UNE FOIS au parsing (pas de clone/tri dans
// solve). Le Rust PROPOSE l'extraction (paires cid, node_idx) ; Python
// reconstruit l'arbre et Lean dispose — ce kernel n'est PAS dans la TCB.
//
// Activation : AEGIS_RUST_EXTRACT=1, au-delà d'un seuil de classes mesuré
// (_EXTRACT_MIN_CLASSES côté Python) pour amortir le subprocess fixe.
// Fail-soft : BUDGET_EXHAUSTED, erreur de protocole ou sortie malformée →
// repli sur extract_dag_exact Python (qui gère déjà le repli glouton).
//
// Protocole stdin (texte) :
//   ligne 1 : <n_classes> <root_cid> <max_states>
//   ligne 2 : <n_enodes>
//   puis n_enodes lignes : <cid> <node_idx> <op_cost> <n_children> <child_cid>...
//   (op_cost = 0 pour les feuilles var/const ; les enfants sont triés et
//   dédupliqués en interne au parsing)
// Avec l'argument --uarch-extract, chaque ligne contient en plus
// <uarch_cost> entre <op_cost> et <n_children>. Le coût uarch est une
// heuristique de latence fournie par uarch_twin, jamais un oracle de preuve.
//
// Protocole stdout :
//   OK <cost> <n_chosen>\n puis n_chosen lignes <cid> <node_idx>\n
//   ou BUDGET_EXHAUSTED\n
// Toute entrée mal formée → exit(2) sans sortie.
use std::collections::{BinaryHeap, HashMap};
use std::io::{Read, Write};

fn bail() -> ! { std::process::exit(2) }

const INF: u64 = u64::MAX;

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

struct Graph {
    n_classes: usize,
    // Vecteurs plats indexés par node_gid.
    node_cid: Vec<usize>,       // classe du e-nœud
    node_idx: Vec<usize>,       // index du e-nœud dans sa classe (pour la sortie)
    node_cost: Vec<u64>,
    node_ports: Vec<Vec<(String, u64)>>,
    node_kids: Vec<Vec<usize>>, // enfants triés + dédupliqués (parsing)
    node_leaf: Vec<bool>,
    class_nodes: Vec<Vec<usize>>, // node_gid par classe
}

struct Extractor<'a> {
    g: &'a Graph,
    lb: Vec<u64>,               // borne inférieure / coût exact par classe
    chosen: Vec<Option<usize>>, // node_gid choisi par classe
    onstack: Vec<bool>,
    states: u64,
    max_states: u64,
}

impl<'a> Extractor<'a> {
    /// Dijkstra sur dépendances AND : borne inférieure optimiste lb[].
    fn compute_lower_bounds(&mut self, root: usize) {
        let n = self.g.n_classes;
        let ne = self.g.node_cid.len();
        // Fermeture descendante des classes atteignables.
        let mut rel = vec![false; n];
        let mut stack = vec![root];
        while let Some(cid) = stack.pop() {
            if rel[cid] { continue; }
            rel[cid] = true;
            for &gid in &self.g.class_nodes[cid] {
                if !self.g.node_leaf[gid] {
                    for &c in &self.g.node_kids[gid] {
                        if !rel[c] { stack.push(c); }
                    }
                }
            }
        }
        self.lb = vec![INF; n];
        // Compteurs par node_gid (vecteur plat, pas de HashMap).
        let mut pending = vec![0usize; ne];
        let mut child_max = vec![0u64; ne];
        // parents[child_cid] = node_gid des nœuds qui référencent child.
        let mut parents: Vec<Vec<usize>> = vec![Vec::new(); n];

        for cid in 0..n {
            if !rel[cid] { continue; }
            for &gid in &self.g.class_nodes[cid] {
                if self.g.node_leaf[gid] {
                    self.lb[cid] = 0;
                    continue;
                }
                let kids = &self.g.node_kids[gid];
                pending[gid] = kids.len();
                child_max[gid] = 0;
                for &child in kids {
                    parents[child].push(gid);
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
            for &gid in &parents[child] {
                pending[gid] -= 1;
                if cost > child_max[gid] { child_max[gid] = cost; }
                if pending[gid] == 0 {
                    let parent = self.g.node_cid[gid];
                    let candidate = self.g.node_cost[gid].saturating_add(child_max[gid]);
                    if candidate < self.lb[parent] {
                        self.lb[parent] = candidate;
                        ready.push(State(candidate, parent));
                    }
                }
            }
        }
    }

    /// solve(cid) : coût minimal EXACT de la classe (mémoïsé, anti-cycle).
    fn solve(&mut self, cid: usize) -> u64 {
        if let Some(gid) = self.chosen[cid] {
            let _ = gid;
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
        let mut best_gid: Option<usize> = None;
        // Candidats triés par coût croissant → borne sup tôt. Les node_gid
        // d'une classe sont déjà dans l'ordre dinsertion ; on trie les refs.
        let mut order = self.g.class_nodes[cid].clone();
        order.sort_by_key(|&gid| self.g.node_cost[gid]);
        for gid in order {
            if self.g.node_leaf[gid] {
                if best > 0 {
                    best = 0;
                    best_gid = Some(gid);
                }
                continue;
            }
            let kids = &self.g.node_kids[gid];
            // Fidèle au Python : si un enfant est mort (borne INF et non
            // résolu), on skip le nœud entier.
            if kids.iter().any(|&c| self.lb[c] == INF && self.chosen[c].is_none()) {
                continue;
            }
            let mut total = self.g.node_cost[gid];
            let mut ok = true;
            for &c in kids {
                // Coût EXACT récursif (mémoïsé) — jamais la borne lb[].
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
                best_gid = Some(gid);
            }
        }
        self.onstack[cid] = false;
        self.lb[cid] = best;
        self.chosen[cid] = best_gid;
        best
    }
}

fn run_once(input: &str, uarch_extract: bool) -> Vec<u8> {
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

    let mut node_cid = Vec::with_capacity(n_enodes);
    let mut node_idx = Vec::with_capacity(n_enodes);
    let mut node_cost = Vec::with_capacity(n_enodes);
    let mut node_ports: Vec<Vec<(String, u64)>> = Vec::with_capacity(n_enodes);
    let mut node_kids: Vec<Vec<usize>> = Vec::with_capacity(n_enodes);
    let mut node_leaf = Vec::with_capacity(n_enodes);
    let mut class_nodes: Vec<Vec<usize>> = vec![Vec::new(); n_classes];

    for gid in 0..n_enodes {
        let line = lines.next().unwrap_or_else(|| bail());
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() < 4 { bail(); }
        let cid: usize = p[0].parse().unwrap_or_else(|_| bail());
        let idx: usize = p[1].parse().unwrap_or_else(|_| bail());
        let abstract_cost: u64 = p[2].parse().unwrap_or_else(|_| bail());
        let (cost, n_children, kids_start, ports) = if uarch_extract {
            if p.len() < 6 { bail(); }
            let cost: u64 = p[3].parse().unwrap_or_else(|_| bail());
            let n_ports: usize = p[4].parse().unwrap_or_else(|_| bail());
            let children_at = 5 + n_ports;
            if p.len() <= children_at { bail(); }
            let mut ports = Vec::with_capacity(n_ports);
            for index in 0..n_ports {
                let token = p[5 + index];
                let (port, weight) = token.split_once(':').unwrap_or_else(|| bail());
                if port.is_empty() { bail(); }
                let weight: u64 = weight.parse().unwrap_or_else(|_| bail());
                if ports.iter().any(|(seen, _)| seen == port) { bail(); }
                ports.push((port.to_string(), weight));
            }
            let n_children: usize = p[children_at].parse().unwrap_or_else(|_| bail());
            (cost, n_children, children_at + 1, ports)
        } else {
            let n_children: usize = p[3].parse().unwrap_or_else(|_| bail());
            (abstract_cost, n_children, 4, Vec::new())
        };
        if p.len() != kids_start + n_children || cid >= n_classes { bail(); }
        let mut kids = Vec::with_capacity(n_children);
        for i in 0..n_children {
            let c: usize = p[kids_start + i].parse().unwrap_or_else(|_| bail());
            if c >= n_classes { bail(); }
            kids.push(c);
        }
        // Tri + dédup UNE FOIS au parsing.
        kids.sort_unstable();
        kids.dedup();
        let is_leaf = kids.is_empty();
        node_cid.push(cid);
        node_idx.push(idx);
        node_cost.push(if is_leaf { 0 } else { cost });
        node_ports.push(ports);
        node_kids.push(kids);
        node_leaf.push(is_leaf);
        class_nodes[cid].push(gid);
    }

    let mut g = Graph {
        n_classes,
        node_cid,
        node_idx,
        node_cost,
        node_ports,
        node_kids,
        node_leaf,
        class_nodes,
    };

    let mut port_count: HashMap<String, u64> = HashMap::new();
    for ports in &g.node_ports {
        for (port, _weight) in ports {
            *port_count.entry(port.clone()).or_insert(0) += 1;
        }
    }
    for gid in 0..g.node_cost.len() {
        if g.node_leaf[gid] {
            continue;
        }
        let mut penalty = 0u64;
        for (port, weight) in &g.node_ports[gid] {
            let pressure = port_count.get(port).copied().unwrap_or(0)
                .saturating_sub(1);
            penalty = penalty.saturating_add(weight.saturating_mul(pressure));
        }
        g.node_cost[gid] = g.node_cost[gid].saturating_add(penalty);
    }

    let mut ex = Extractor {
        g: &g,
        lb: vec![INF; n_classes],
        chosen: vec![None; n_classes],
        onstack: vec![false; n_classes],
        states: 0,
        max_states,
    };

    ex.compute_lower_bounds(root);
    let cost = ex.solve(root);

    let mut output = Vec::new();
    if cost == INF {
        if writeln!(output, "BUDGET_EXHAUSTED").is_err() { bail(); }
    } else {
        // Reconstruire les paires (cid, node_idx) choisies atteignables.
        let mut chosen_pairs = Vec::new();
        let mut stack = vec![root];
        let mut visited = vec![false; n_classes];
        while let Some(cid) = stack.pop() {
            if visited[cid] { continue; }
            visited[cid] = true;
            if let Some(gid) = ex.chosen[cid] {
                chosen_pairs.push((cid, g.node_idx[gid]));
                for &c in &g.node_kids[gid] {
                    if !visited[c] { stack.push(c); }
                }
            }
        }
        if writeln!(output, "OK {} {}", cost, chosen_pairs.len()).is_err() { bail(); }
        for (cid, idx) in chosen_pairs {
            if writeln!(output, "{} {}", cid, idx).is_err() { bail(); }
        }
    }
    output
}

fn main() {
    let mut uarch_extract = false;
    let mut server = false;
    for arg in std::env::args().skip(1) {
        if arg == "--uarch-extract" {
            uarch_extract = true;
        } else if arg == "--server" {
            server = true;
        } else {
            bail();
        }
    }
    if !server {
        let mut input = String::new();
        if std::io::stdin().read_to_string(&mut input).is_err() { bail(); }
        let output = run_once(&input, uarch_extract);
        let mut stdout = std::io::stdout();
        if stdout.write_all(&output).and_then(|_| stdout.flush()).is_err() {
            bail();
        }
        return;
    }

    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut input = stdin.lock();
    let mut output = stdout.lock();
    loop {
        let mut len_bytes = [0u8; 8];
        if input.read_exact(&mut len_bytes).is_err() { break; }
        let len = u64::from_le_bytes(len_bytes);
        if len > 64 * 1024 * 1024 { bail(); }
        let mut payload = vec![0u8; len as usize];
        if input.read_exact(&mut payload).is_err() { break; }
        let text = String::from_utf8(payload).unwrap_or_else(|_| bail());
        let response = run_once(&text, uarch_extract);
        let response_len = (response.len() as u64).to_le_bytes();
        if output.write_all(&response_len)
            .and_then(|_| output.write_all(&response))
            .and_then(|_| output.flush())
            .is_err()
        {
            bail();
        }
    }
}
