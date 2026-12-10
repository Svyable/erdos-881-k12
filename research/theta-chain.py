#!/usr/bin/env python3
"""Lemma 0 recomputation: (N1)-(N8) for theta=a vs theta=a+1, w=11,12,13.
Fresh code, exact integer arithmetic. Paper: arXiv:2612.07791v1 App. A.
Generalization to w follows scaffold research/FEASIBILITY.md sec.3.
i=512 (nu=2^512), a=6, L=6w-2, K=nu^6, lo=nu^L, E=lo/128, C1=2^256.
o_tight = 16(L+1)(64^(i+1)-1)/63  (total_bound form, theta=6)
o_med  = nu^7                    (theta=7, paper's theta>=beta+1)
o_loose= nu^8                    (paper's Prop 4.2 hypothesis, theta=8)
(N8) is conditional on the planting hypothesis, discharged by level choice
(stage cond. (1)); we check the implication's RHS bound from the hypothesis.
"""
import math

def check(w):
    a = 6
    L = 6 * w - 2
    i = 512
    nu = 2 ** i
    K = nu ** a
    lo = nu ** L
    E = lo // 128
    C1 = 2 ** 256
    o_tight = 16 * (L + 1) * (64 ** (i + 1) - 1) // 63
    o_med = nu ** 7
    o_loose = nu ** 8
    N = K ** (w - 1)
    c = 2 * E // 1024 + 1
    x4 = 2 ** L * lo            # hi(i)
    g = 3040 * K
    sigma = nu // C1
    x7 = 3200 * K
    kap = nu                    # local |K| <= nu (Prop 5.1 proof)

    def ratio(lhs, rhs):
        # log2(lhs/rhs) rounded to 1dp; negative => passes
        return round(math.log2(lhs) - math.log2(rhs), 1) if lhs > 0 else float('-inf')

    out = {}
    for name, o in [('tight(th=6)', o_tight), ('med(th=7)', o_med), ('loose(th=8)', o_loose)]:
        out[f'N1[{name}]'] = (8 * (o + 16 * K + 1) ** 10 <= E,
                              ratio(8 * (o + 16 * K + 1) ** 10, E))
        out[f'N7[{name}]'] = (32 * (o + x7 + 14 * kap + 1) ** 10 <= lo,
                              ratio(32 * (o + x7 + 14 * kap + 1) ** 10, lo))
        out[f'St2[{name}]'] = (64 * (o + o * o) <= lo,
                               ratio(64 * (o + o * o), lo))
    out['N2'] = (32 * N <= E, ratio(32 * N, E))
    out['N3'] = (128 * (N * E + N * N * c) <= N * N * E,
                 ratio(128 * (N * E + N * N * c), N * N * E))
    out['N4[scaffold K^w]'] = (32 * nu * x4 <= K ** w, ratio(32 * nu * x4, K ** w))
    out['N4[paper K^16]'] = (32 * nu * x4 <= K ** 16, ratio(32 * nu * x4, K ** 16))
    out['N5'] = (32 * nu * K ** w * w * (g + w * K + 1) ** (w - 1) * sigma <= E ** 2,
                 ratio(32 * nu * K ** w * w * (g + w * K + 1) ** (w - 1) * sigma, E ** 2))
    # (N8) via planting hypothesis: (o+1)^(w+2)(14k+1)^w <= 14^w * nu/C1
    out['N8[via plant hyp]'] = (
        32 * 14 ** w * (nu // C1) * (x7 + 1) ** (w - 1) <= lo,
        ratio(32 * 14 ** w * (nu // C1) * (x7 + 1) ** (w - 1), lo))
    # exponent-level chain
    out['chain paper b(w-10)>=13'] = (6 * (w - 10) >= 13, 6 * (w - 10) - 13)
    out['chain scaffold a(w-10)>=3'] = (6 * (w - 10) >= 3, 6 * (w - 10) - 3)
    print(f'--- w={w} k={w+1} L={L} ---')
    for k, (ok, m) in out.items():
        print(f'  {k:24s} {"PASS" if ok else "FAIL"}  margin={m}')
    return out

# sanity: paper sec 1.3 at w=16 (N4 needs 6w>=96; N5 needs 6(2w-1)+2<=188)
print('sanity w=16: N4 needs 6*16=96>=96:', 6 * 16 >= 96,
      '| N5 needs 6*(2*16-1)+2=188<=188:', 6 * (2 * 16 - 1) + 2 <= 188)
for w in (11, 12, 13):
    check(w)
# (St3) absorption check: quadratic needs j >= 2*i_a + ceil(log64(14*(17(L+1))^2))
# (St3)+q>=1024 gives j >= i_a + 25600*1024
for w in (11,):
    L = 6 * w - 2
    need_extra = math.ceil(math.log(14 * (17 * (L + 1)) ** 2, 64))
    print(f'w={w}: quadratic absorption needs j >= 2*i_a + {need_extra}; '
          f'(St3) gives j >= i_a + {25600 * 1024}; holds for i_a <= {25600 * 1024 - need_extra}')
