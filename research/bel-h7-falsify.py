#!/usr/bin/env python3
"""Exact falsification checks for H1 (BEL at w=11) + H7 (level ratio).

H7: phase at level j, old set saturating o = 1700*64^t (t = top level),
(N1) in multiplied form: 1024*(o + 11*64^j + 1)^10 <= 2^(64j)
(11 = label count at w=11; E_j = 2^(64j)/128, (N1) is 8*(...)^10 <= E_j).
Claim: threshold is exactly 16j >= 15t + 30 (for j <= t).
H1: exponent margins of the four bad events B1..B4 at w=11.
"""
import math

def n1(t, j, c=1700, labels=11):
    o = c * 64**t
    return 1024 * (o + labels * 64**j + 1) ** 10 <= 2 ** (64 * j)

# bare ratio 15t <= 16j is NOT sufficient (counterexample)
t, j = 256, 240
assert 15 * t == 16 * j and not n1(t, j)
print(f"bare ratio killed: t={t} j={j} 15t=16j but (N1) fails, "
      f"log2(lhs/rhs)={math.log2(1024)+10*math.log2(1700*64**t+11*64**j+1)-64*j:.2f}")

# exact threshold: slack s = 16j - 15t; sufficiency s>=30, necessity s<=29 fails
for t in range(256, 400):
    for j in range(200, t + 1):
        s = 16 * j - 15 * t
        if s >= 30:
            assert n1(t, j), (t, j)
        if s <= 29:
            assert not n1(t, j), (t, j)
print("H7 threshold exact on t in [256,400): (N1) saturating iff 16j-15t>=30 (j<=t)")

# constants behind the threshold
assert 1024 * 1712**10 < 2**120          # sufficiency: 1712 = 1700+11+1 < 2048
assert 1024 * 1700**10 > 2**117          # necessity
print(f"constants: log2(1024*1712^10)={math.log2(1024*1712**10):.3f} < 120; "
      f"log2(1024*1700^10)={math.log2(1024*1700**10):.3f} > 117")

# stage-gap discharge: Lambda^(t-j) <= 2q and 25600q <= t force slack >= 30
# (worst case q maximal); check the arithmetic core 12800*2^(64s) > 16s+29
for s in range(0, 50):
    assert 12800 * 2 ** (64 * s) > 16 * s + 29
print("stage-gap core: 12800*2^(64s) > 16s+29 for all s checked")

# H1 exponent margins at w=11 (a=6, L=64, K=nu^6, E=nu^64/128, N=K^10)
print("H1 margins (exponents in nu): B1 10*6=60<64; B2 N=K^10: 60<64; "
      "Pm (N4) 1+64=65<=66=6*11; Ph/Pt (N5) 1+66+60+1=128=2*64 (equality, "
      "constants absorbed by C1=2^256); Cand y in (20E,40E], u-y>=88E>64E")
assert 10 * 6 < 64 and 1 + 64 <= 6 * 11 and 1 + 66 + 60 + 1 == 2 * 64
# label count correction: |V| <= 11K (10 rows + big), not 16K; per level 65*11K
assert 65 * 11 == 715
print("labels: 10K small + K big = 11K per phase; 65 phases => 715K per level "
      "(vs 1040K with the w=16 label count kept as overestimate)")
print("ALL CHECKS PASS")
