# Aegis-bench v0 — banc ouvert maison

SPEC CPU 2017 est **propriétaire** : sans licence, aucun chiffre SPEC
publiable. Aegis-bench comble ce trou avec un banc **ouvert,
reproductible et cross-platform** (x86_64, ARM64, RISC-V — partout où
rustc existe), en std pur : zéro dépendance crates.io, un seul binaire.

## Kernels (implémentations standard du domaine public)

| kernel | source | ce que ça mesure |
|---|---|---|
| `fnv1a64_256b` | FNV-1a 64 bits | hachage octet par octet (dépendance mémoire) |
| `fmix64_chain` | MurmurHash3 x64 finalizer | bit-twiddling mul/xor pur |
| `speck64_round` | Speck64/128 (RSA Labs) | rotations + add modulaire |
| `chacha20_quarter` | ChaCha20 | SIMD-friendly 32 bits, 10 doubles tours |
| `crc32_256b` | CRC32 IEEE 802.3 | boucle bit à bit (branche : mask XOR) |
| `base64_192b` | Base64 RFC 4648 | tables + packing |
| `lehmer64_x32` | Lehmer64 | multiply-high u128 |
| `xxh64_avalanche` | xxHash64 | mixeurs 64 bits |

## Protocole de mesure (publié — reproductible)

1. Données d'entrée générées par un **LCG à graine fixe** (pas d'heure,
   pas d'aléa système) — les entrées sont identiques d'un run à l'autre.
2. Calibration du nombre d'itérations par échantillon (~5 ms).
3. Préchauffage (`--warmup-ms`, 100 ms par défaut).
4. `--samples N` échantillons chronométrés (`std::time::Instant`),
   résultats black-boxés (`std::hint::black_box`) — rien n'est éliminé
   par le compilateur.
5. Statistiques : **médiane ± MAD et minimum** — robustes au bruit des
   runners partagés ; le minimum borne la vraie coût du kernel.

## Usage

```bash
cargo build --release
./target/release/aegis-bench                     # table console
./target/release/aegis-bench --samples 200       # protocole par défaut
./target/release/aegis-bench --json out.json --md out.md
./target/release/aegis-bench --filter xxh64      # sous-ensemble
```

Sortie JSON : schéma `aegis_bench/1` (`schema`, `target_arch`, `rustc`,
`samples`, `warmup_ms`, `kernels[{name, median_ns, mad_ns, min_ns}]`).
Le Markdown reprend la même table — même esprit que le rapport SPEC
d'Aegis (`spec_extract --md`).

## Ce que ce banc n'est PAS

- Ce n'est **pas** une mesure du coût statique Aegis (IR) : le temps
  réel ne prédit pas la performance (leçon Minotaur/llvm-mca). Les deux
  mesures sont complémentaires — le banc Aegis mesure la longueur du
  programme optimisé, Aegis-bench mesure le temps machine réel des
  kernels réels.
- Ce n'est pas une suite de certification : aucune preuve n'est
  impliquée. Les kernels servent de cibles réalistes pour les chiffres
  publics du projet.

## Intégration Aegis (à venir)

- `spec_extract --md` produit le coût statique des mêmes kernels (via
  `clang -S -emit-llvm`) : croiser `median_ns` (ici) et `coût spec`
  (Aegis) dans un rapport unique.
- Cross-compil CI : metadata riscv64 déjà typecheckée dans le job
  `riscv64-core` ; binaires natifs à suivre (qemu + runners ARM64).
