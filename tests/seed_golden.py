"""Seed des sources .ll canoniques de la fixture golden — idiomats clang
-O0 + mem2reg (SSA sans allocas, nsw/nuw conservés, zext/trunc réels).
Couvre chaque verdict : extrait i64, extrait iN fidèle (#75), rejets
largeur (ashr, icmp signé, i128), boucle, mémoire, appel.
Exécuté une fois : python3 tests/seed_golden.py
"""
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

CLANG_IDIOMS = """\
define i64 @fmix64(i64 noundef %k) {
entry:
  %shr1 = lshr i64 %k, 33
  %xor1 = xor i64 %k, %shr1
  %mul1 = mul i64 %xor1, -4132994306676758123
  %shr2 = lshr i64 %mul1, 33
  %xor2 = xor i64 %mul1, %shr2
  %mul2 = mul i64 %xor2, -4306751008994232306
  %shr3 = lshr i64 %mul2, 33
  %res = xor i64 %mul2, %shr3
  ret i64 %res
}

define i64 @speck_round(i64 noundef %x, i64 noundef %y, i64 noundef %k) {
entry:
  %x.rot = shl i64 %x, 8
  %x.rot2 = lshr i64 %x, 56
  %x.r = or i64 %x.rot, %x.rot2
  %x.add = add i64 %x.r, %y
  %x.x = xor i64 %x.add, %k
  %y.rot = shl i64 %y, 3
  %y.rot2 = lshr i64 %y, 61
  %y.r = or i64 %y.rot, %y.rot2
  %y.x = xor i64 %y.r, %x.x
  %lo = and i64 %y.x, 4294967295
  %x.hi = shl i64 %x.x, 32
  %res = or i64 %x.hi, %lo
  ret i64 %res
}

define i32 @clamp32(i32 noundef %x, i32 noundef %lim) {
entry:
  %c = icmp ult i32 %x, %lim
  %r = select i1 %c, i32 %x, i32 %lim
  ret i32 %r
}

define i32 @mul32_const(i32 noundef %x) {
entry:
  %r = mul i32 %x, -2057702213
  ret i32 %r
}

define i32 @sar32(i32 noundef %x) {
entry:
  %r = ashr i32 %x, 3
  ret i32 %r
}

define i32 @cmp_slt32(i32 noundef %x, i32 noundef %y) {
entry:
  %c = icmp slt i32 %x, %y
  %r = select i1 %c, i32 1, i32 0
  ret i32 %r
}

define i128 @hash128(i128 noundef %x) {
entry:
  %r = mul i128 %x, 3
  ret i128 %r
}

define i64 @sum_loop(i64 noundef %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %i.next = add i64 %i, 1
  %c = icmp ult i64 %i.next, %n
  br i1 %c, label %loop, label %exit
exit:
  %s = mul i64 %i.next, %i.next
  ret i64 %s
}

define i64 @load_add(ptr noundef %p) {
entry:
  %v = load i64, ptr %p, align 8
  %r = add i64 %v, 1
  ret i64 %r
}

define i64 @call_helper(i64 noundef %x) {
entry:
  %r = call i64 @fmix64(i64 noundef %x)
  ret i64 %r
}
"""

SPEC_LIKE = """\
define i64 @xxh64_avalanche(i64 noundef %h) {
entry:
  %shr1 = lshr i64 %h, 33
  %x1 = xor i64 %h, %shr1
  %m1 = mul i64 %x1, -4132994306676758123
  %shr2 = lshr i64 %m1, 33
  %x2 = xor i64 %m1, %shr2
  %m2 = mul i64 %x2, -4306751008994232306
  %shr3 = lshr i64 %m2, 33
  %res = xor i64 %m2, %shr3
  ret i64 %res
}

define i64 @feistel1(i64 noundef %v) {
entry:
  %l = trunc i64 %v to i32
  %l.z = zext i32 %l to i64
  %r = lshr i64 %v, 32
  %f = mul i64 %r, 2654435761
  %f.m = and i64 %f, 4294967295
  %nr = xor i64 %l.z, %f.m
  %nr.hi = shl i64 %nr, 32
  %res = or i64 %nr.hi, %r
  ret i64 %res
}

define i64 @crc_table_step(ptr noundef %tab, i64 noundef %crc) {
entry:
  %idx = and i64 %crc, 255
  %slot = getelementptr inbounds [256 x i64], ptr %tab, i64 0, i64 %idx
  %e = load i64, ptr %slot, align 8
  %shr = lshr i64 %crc, 8
  %res = xor i64 %e, %shr
  ret i64 %res
}

define i64 @crc_loop(i64 noundef %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %acc = phi i64 [ 4294967295, %entry ], [ %acc.next, %loop ]
  %acc.shl = shl i64 %acc, 1
  %i.next = add i64 %i, 1
  %c = icmp ult i64 %i.next, %n
  br i1 %c, label %loop, label %exit
exit:
  ret i64 %acc
}
"""


def write(fixpath=None):
    from benchmarks.golden import update
    fixpath = fixpath or os.path.join(
        ROOT, "benchmarks", "golden_verdicts.json")
    tmp = tempfile.mkdtemp()
    paths = []
    for nm, txt in (("clang_idioms.ll", CLANG_IDIOMS),
                    ("spec_like.ll", SPEC_LIKE)):
        p = os.path.join(tmp, nm)
        with open(p, "w") as fh:
            fh.write(txt)
        paths.append(p)
    out = update(fixpath, paths, prove=False, plan=None)
    n = sum(len(v["functions"]) for v in out["verdicts"].values())
    print(f"fixture écrite : {len(out['sources'])} sources, {n} fonctions")


if __name__ == "__main__":
    write()
