#include <stdint.h>

uint64_t arith(uint64_t a, uint64_t b) {
    return (a * 3 + b) ^ (a >> 2) - (b & 7);
}

uint64_t diamond(uint64_t a, uint64_t b) {
    uint64_t x = a > b ? a * 5 : b + 1;
    uint64_t y = (x ^ a) == 0 ? x - 2 : x | 3;
    return x + y;
}

uint64_t sum_loop(uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s += i;
    return s;
}

uint64_t read_array(const uint64_t *t, uint64_t i) {
    return t[i] * 2;
}

uint64_t helper(uint64_t x) { return x + 42; }
uint64_t caller(uint64_t x) { return helper(x) * 2; }
