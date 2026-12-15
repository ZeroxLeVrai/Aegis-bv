/* Corpus synthétique type-SPEC — kernels de calcul pur 64 bits
 * rencontrés dans les charges réelles (hash, chiffrement par blocs,
 * bit-twiddling). Sans licence externe : implémentations standard du
 * domaine public écrites pour le banc, en uint64_t (le périmètre
 * certifié d'Aegis-bv est i64 — les opérations iN ≠ 64 sont refusées
 * fail-closed depuis le garde « largeur »). Fonctions volontairement
 * variées : majorité de candidates acycliques sans mémoire, plus deux
 * rejets réalistes (table de CRC = load, boucle d'accumulation).
 * Les rotations sont des MACROS : à -O0 clang n'inline pas, un appel
 * rendererait chaque fonction candidate rejetée « appel ». */

#include <stdint.h>

#define ROTL64(x, r) (((x) << (r)) | ((x) >> (64 - (r))))

/* Speck64/128 — une ronde du chiffrement par blocs (RSA Labs) :
 * addition modulaire, XOR et rotations, 100 % pur. */
uint64_t speck_round(uint64_t x, uint64_t y, uint64_t k) {
    x = ROTL64(x, 8);
    x += y;
    x ^= k;
    y = ROTL64(y, 3);
    y ^= x;
    return (x << 32) | (y & 0xffffffffull);
}

/* MurmurHash3 x64 — finalizer fmix64, mélange non-linéaire pur. */
uint64_t fmix64(uint64_t k) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdull;
    k ^= k >> 33;
    k *= 0xc4ceb9fe1a85ec53ull;
    k ^= k >> 33;
    return k;
}

/* xxHash64 — avalanche finale. */
uint64_t xxh64_avalanche(uint64_t h) {
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdull;
    h ^= h >> 29;
    h *= 0xc4ceb9fe1a85ec53ull;
    h ^= h >> 32;
    return h;
}

/* splitmix64 — finalizer (le mixeur le plus court de sa catégorie). */
uint64_t splitmix64_fin(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

/* FNV-1a 64 bits, deux itérations déroulées (sans boucle). */
uint64_t fnv1a_2(uint64_t h, uint64_t b1, uint64_t b2) {
    h ^= b1; h *= 0x100000001b3ull;
    h ^= b2; h *= 0x100000001b3ull;
    return h;
}

/* Feistel 64 — une ronde, clé en constante. */
uint64_t feistel1(uint64_t l, uint64_t r) {
    uint64_t f = (ROTL64(r, 13) + r) ^ 0x9e3779b97f4a7c15ull;
    return (r << 32) | ((l ^ f) & 0xffffffffull);
}

/* xoshiro-style — mélange xorshift/mul déroulé, pur. */
uint64_t xorshift_mix(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x * 0x2545f4914f6cdd1dull;
}

/* CRC64 — lecture de table : rejet mémoire attendu (réaliste :
 * la plupart des implémentations CRC passent par une table). */
uint64_t crc64_step(uint64_t crc, const uint64_t *table) {
    return (crc >> 8) ^ table[crc & 0xffull];
}

/* Somme de contrôle avec boucle : rejet boucle attendu. */
uint64_t checksum_loop(const uint64_t *t, uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s = ROTL64(s ^ t[i], 3) + 1;
    return s;
}
