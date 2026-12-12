#!/usr/bin/env python3
"""Exact falsification checks for old_card_tight at w=11 (k=12).

Questions, in order:
1. Does the planting term break the tight per-level bound at w=11?
   Planting: |P| <= 9*kappa (9 = w-2), level choice eq.(1) at w=11:
   2^256 * (1+o)^13 * (1+kappa)^11 <= 2^(m+1), planting at level m+1.
   Worst kappa given m is computed exactly (binary search).
2. Is the naive stage invariant (no top-level jump) preserved under
   saturating per-level additions? (Expected: NO, factor ~2.)
3. Is it preserved with a jump i' >= i+1 in exponent-(i+2) form?
4. Does (N1) close with the delivered coefficient o <= 2742*K?
5. Level-ratio condition for (N1) at a phase level j below top level:
   approximate minimal j/top (exact condition is in OLD-CARD-TIGHT.md).
"""
import math

print("== 1. planting vs per-level allowance 64^(m+1) ==")
for m in (256, 512, 1024, 4096):
    t = m + 1
    # exact max kappa with (1+kappa)^11 <= 2^(t-256)
    lo, hi = 0, 1
    while (1 + hi) ** 11 <= 2 ** (t - 256):
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (1 + mid) ** 11 <= 2 ** (t - 256):
            lo = mid
        else:
            hi = mid
    kap = lo
    ratio = math.log2(9 * kap) - 6 * t if kap else float("-inf")
    print(f"m={m} max_kappa_bits={kap.bit_length()} "
          f"9kap<=64^(m+1): {9 * kap <= 64 ** t} log2(ratio)={ratio:.1f}")
print("crude bound (drop ^11 and C1): 9*2^t<=64^t for t=1..5:",
      [9 * 2 ** t <= 64 ** t for t in range(1, 6)])

print("== 2. naive invariant, no jump, saturating additions ==")
C = 1042
for i in (1, 2, 10, 256):
    O = (C * 64 ** (i + 1) - C) // 63
    add = sum(C * 64 ** j for j in range(1, i + 1))
    lhs, rhs = 63 * (O + add) + C, C * 64 ** (i + 1)
    print(f"i={i} preserved={lhs <= rhs} lhs/rhs={lhs / rhs:.4f}")

print("== 3. exponent-(i+2) invariant with jump i'>=i+1 ==")
for i, ip in ((256, 257), (256, 1000)):
    O = (C * 64 ** (i + 2) - C) // 63
    add = sum(C * 64 ** j for j in range(1, ip + 1))
    print(f"i={i} i'={ip} preserved={63 * (O + add) + C <= C * 64 ** (ip + 2)}")

print("== 4. (N1) 8*(o+16K+1)^10<=E, K=2^(6i), E=2^(64i-7), o=c*K ==")
def n1(c, i):
    K = 2 ** (6 * i)
    return 8 * (c * K + 16 * K + 1) ** 10 <= 2 ** (64 * i - 7)
for c in (2145, 2742, 68818):
    print(f"c={c} i=256: {n1(c, 256)} min_i={[i for i in range(1, 300) if n1(c, i)][0]}")

print("== 5. phase level j vs top (o<=1700*64^top), approx j_min ==")
for top in (256, 1024, 100000):
    jmin = math.ceil((3 + 10 * (6 * top + math.log2(1716)) + 7) / 64)
    print(f"top={top} j_min~{jmin} j_min/top={jmin / top:.5f} (15/16=0.9375)")
