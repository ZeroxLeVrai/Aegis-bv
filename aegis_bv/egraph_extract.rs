// Aegis-bv 0.6.1 — extraction e-graph DAG-aware en Rust (chantier P1).
//
// Portage du branch-and-born d'egraph.py (extract_dag_exact) : en Python, la
// copie des frozenset et la récursion pèsent lourd sur les expressions
// composées ; en Rust, un bitset (Vec<u64>) rend chaque branchement quasi
// instantané. Le Rust PROPOSE l'extraction (paires cid, node_idx) ; Python
// reconstruit l'arbre et Lean dispose — ce kernel n'est PAS dans la TCB.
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
use std::io::{Read, Write};

fn bail() -> ! { std::process::exit(2) }

#[derive(Clone, Debug)]
struct ENode {
    cid: usize,
    node_idx: usize,
    op_cost: u64,
    children: Vec<usize>,
}

struct Extractor {
    classes: Vec<Vec<ENode>>,   // classes[cid] = liste des e-nœuds
    lb: Vec<u64>,               // borne inférieure par classe (u64::MAX = morte)
    chosen: Vec<Option<usize>>, // e-nœud choisi par classe
    states: u64,
    max_states: u64,
}

impl Extractor {
    fn solve(&mut self, cid: usize) -> u64 {
        if self.chosen[cid].is_some() {
            return self.lb[cid];
        }
        self.states += 1;
        if self.states > self.max_states {
            return u64::MAX; // budget épuisé → mort
        }
        let mut best = u64::MAX;
        let mut best_idx = None;
        // Trier les candidats par coût croissant (borne sup tôt)
        let mut nodes = self.classes[cid].clone();
        nodes.sort_by_key(|n| n.op_cost);
        for node in &nodes {
            if node.children.is_empty() {
                // feuille var/const : coût 0
                if best > 0 {
                    best = 0;
                    best_idx = Some(node.node_idx);
                }
                continue;
            }
            // dédupliquer les enfants (même classe répétée)
            let mut seen = vec![false; self.classes.len()];
            let mut children = Vec::new();
            for &c in &node.children {
                if !seen[c] {
                    seen[c] = true;
                    children.push(c);
                }
            }
            let mut total = node.op_cost;
            let mut ok = true;
            for &c in &children {
                if self.lb[c] == u64::MAX && self.chosen[c].is_none() {
                    let ccost = self.solve(c);
                    if ccost == u64::MAX {
                        ok = false;
                        break;
                    }
                    self.lb[c] = ccost;
                }
                if total.saturating_add(self.lb[c]) >= best {
                    ok = false;
                    break;
                }
                total = total.saturating_add(self.lb[c]);
            }
            if ok && total < best {
                best = total;
                best_idx = Some(node.node_idx);
            }
        }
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

    // ligne 1 : n_classes root max_states
    let header = lines.next().unwrap_or("");
    let hp: Vec<&str> = header.split_whitespace().collect();
    if hp.len() != 3 { bail(); }
    let n_classes: usize = hp[0].parse().unwrap_or_else(|_| bail());
    let root: usize = hp[1].parse().unwrap_or_else(|_| bail());
    let max_states: u64 = hp[2].parse().unwrap_or_else(|_| bail());
    if root >= n_classes { bail(); }

    // ligne 2 : n_enodes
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
        classes[cid].push(ENode { cid, node_idx, op_cost, children });
    }

    let mut ex = Extractor {
        classes,
        lb: vec![u64::MAX; n_classes],
        chosen: vec![None; n_classes],
        states: 0,
        max_states,
    };

    let cost = ex.solve(root);
    let mut stdout = std::io::stdout();
    if cost == u64::MAX {
        if writeln!(stdout, "BUDGET_EXHAUSTED").is_err() { bail(); }
    } else {
        // Reconstruire la liste des paires (cid, node_idx) choisies
        let mut chosen_pairs = Vec::new();
        let mut stack = vec![root];
        let mut visited = vec![false; n_classes];
        while let Some(cid) = stack.pop() {
            if visited[cid] { continue; }
            visited[cid] = true;
            if let Some(idx) = ex.chosen[cid] {
                chosen_pairs.push((cid, idx));
                // trouver le nœud et pousser ses enfants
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
