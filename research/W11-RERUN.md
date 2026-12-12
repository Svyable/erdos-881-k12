# Erdős 881 at k = 12 — the full §§3–7 re-run at w = 11

Burner 3N1b, Dec 8, 2026. This note re-runs the paper (Guillabert–Camelo,
arXiv:2612.07791) at w = 11 (13-fold sums, 12 labels, Λ = 2^64, L = 64,
a = 6), settles the θ ≥ β+1 residual risk from Remark 8.1, and maps exactly
what the Lean re-run needs. Read the paper firsthand (full HTML, §§1–8 +
Appendix A) and the scaffold (`Feasibility.lean`, `research/FEASIBILITY.md`,
`research/INDUCTION-ANALYSIS.md`, `research/InductionCore.lean`).

Status: **the counting closes at w = 11; the θ ≥ β+1 risk is settled
(artifact, not a hidden dependence — §3). The Lean re-run is NOT finished:
the BEL probabilistic selection (Prop 4.2) at w = 11 with the tight bound
remains to be formalized (§6). Do not present k = 12 as proved.**

## 1. Parameter map: w = 16 → w = 11

| quantity | w = 16 (paper/Lean) | w = 11 (this re-run) | where it lives |
|---|---|---|---|
| labels w, sums w+2 | 16, 18 | 11, 13 | Props 4.2–5.1, §6 |
| cover sums w+1 | 17 | 12 | (S3), Lemma 6.4 |
| planting sums w−2 | 14 | 9 | Prop 5.1, §6.3 |
| rows of small labels w−1 | 15 | 10 | Prop 4.2 proof |
| selections N = K^{w−1} | K^15 | K^10 | (N2), (N3) |
| a (K = ν^a) | 6 | 6 | everywhere |
| L (Λ = 2^L, lo(i) = 2^{Li}) | 94 | 64 | §§3–7 |
| Λ = 2^L | 2^94 | 2^64 | lo/hi |
| lo(i) = 4^{(L/2)·i} | 4^{47i} | 4^{32i} | Core17 lo |
| phases per level L+1 | 95 | 65 | Prop 4.3, App. A (a) |
| \|X\| per level ≤ 16(L+1)K | 1520K | 1040K | Prop 4.3 |
| \|G\| ≤ 2·16(L+1)K | 3040K | 2080K (3040K still works) | Prop 4.2 hyp. |
| \|X\| run ≤ 1600·64^{i_b} | 1600 | 1600 (still works: 1040·64/63 ≈ 1057 < 1600) | Prop 4.4 |
| \|X_s\| ≤ 3200·64^i | 3200 | 3200 (still works) | Prop 5.1 hyp. |
| C1 | 2^256 | 2^256 (unchanged) | App. A (d) |
| kap = 128·4^{L/2} | 128·4^47 | 128·4^32 | stage (S7)/(c) |
| c_* = 128Λ | 128·2^94 | 128·2^64 | §6 |
| i ≥ 256 | 256 | 256 (unchanged) | App. A (d) |
| PLANT exponents (1+\|O\|)^{w+2}(1+\|K\|)^w | (1+\|O\|)^18(1+\|K\|)^16 | (1+\|O\|)^13(1+\|K\|)^11 | Prop 5.1, §6.1 eq. (1) |
| \|P\| ≤ (w−2)\|K\| | 14\|K\| | 9\|K\| | Prop 5.1 |
| old bound (loose, paper) | \|Old\| ≤ ν^8 | — replaced by tight bound, §2 | Props 4.2–4.4, (S8) |

Constants that do NOT change: C1 = 2^256, i ≥ 256, the B5 exponent 10
(pairs of 5-tuples), the 5 in B5, the 1024 lower bound on Q⁺, the
`128` in E = lo(i)/128, the `64` in K = 64^i = ν^6.

## 2. The tight bound replaces the loose bound everywhere

The paper's Props 4.2–4.4 and (S8) assume the LOOSE bound |Old| ≤ ν^8
(= 2^{8i}). At w = 11, L = 64, the loose bound makes (N1) need L ≥ 81 —
it fails. The TIGHT bound (proved as a top-level invariant in
`research/InductionCore.lean`: `total_bound`, `planting_absorbed`,
`level_choice_absorbs`, `invariant_step`) is

  per level j: at most 16(L+1)·64^j new quotients;
  total through top level i: ≤ 16(L+1)·(64^{i+1}−1)/63 < 17(L+1)·64^i.

At L = 64: total ≤ 17·65·64^i = 1105·64^i. The bound is stated at the TOP
level covered so far (INDUCTION-ANALYSIS.md §3: as a bottom-level invariant
it is false). Everywhere the paper writes |Old| ≤ ν^8, substitute the tight
bound and re-check; the re-checks are §4.

Where the loose bound is used in the paper (must all be re-checked):
- Prop 4.2 hypothesis |Old| ≤ ν^8 → (N1) via bel_n1-tight (§4).
- Prop 4.3 hypothesis 2|Old| ≤ ν^8 → the phase iteration; at phase j the
  old set is Old ∪ QX_j with |X_j| ≤ 16jK ≤ 16·65·K, so the phase old set
  is ≤ 1105K + 1040K = 2145K, and (N1) needs i ≥ 31 (proved in
  `research/W11Numerics.lean`, `bel_n1_tight`).
- Prop 4.4 hypothesis 4|Old| ≤ 256^{i_a} → (St1)/(St2); see §4.
- (S8) 4|O| ≤ 256^{i_a} in the state → survives as the LOOSE state
  invariant (it has slack: 256^j grows like 2^{8j} against additions of
  size 2^{6i₂} with i₂ >> i_a — the level-ratio lemma, §5). The tight
  bound is tracked separately, at the top level, as the invariant the
  (N1) checks actually use.

## 3. SETTLED — the θ ≥ β+1 question (Remark 8.1)

Remark 8.1's model: level i covers [2^{γi}, 2^{γ(i+1)}], rows of 2^{βi}
labels, |Old| ≤ 2^{θi}. Six inequalities, three named: θ ≥ β+1,
γ ≥ 10θ+1, βw ≥ γ+2. Chained: β(w−10) ≥ 13. The remark says "the method
needs w ≥ 11, that is k ≥ 12; with our choice of exponents, all six hold
for w ≥ 12, that is k ≥ 13. For k ≤ 11 the counts do not close; whether
they close at k = 12 is open."

**Verdict: θ ≥ β+1 is an artifact of the simplified exponent model, NOT a
binding constraint of the real counting. The counts close at k = 12.**

Evidence, in order of decisiveness:

(a) The exact integer check (INDUCTION-ANALYSIS.md §5, independently
reproduced) passes (N1), (N2), (N4), (N5), (N7), (N8) at (a, L) = (6, 64)
with the tight old bound (θ = 6 = β). No θ ≥ β+1 requirement was located
in (N1)–(N8) or (St1)–(St3) as stated in Appendix A.

(b) Monotonicity: |Old| enters (N1), (N7), (N8), (St1), (St2) and the
planting hypothesis ONLY as an upper bound on a count. In every one of
those, a smaller θ makes the inequality EASIER (the left side decreases).
There is no argument in §§3–7 that needs |Old| to be LARGE relative to K:
the B1 count (|Old|+16K+1)^10 is monotone in |Old|; the planting count
(|O|+|X_s|+14|K|+1)^10 is monotone; (St1)/(St2) are monotone in o. The
only role θ ≥ β+1 plays in the model is to make the Old term dominate the
K term in (|Old|+16K+1)^10 so the exponent arithmetic has a single
governing exponent — a modeling convenience. With θ = β = 6, the count is
(c·K+16K+1)^10 with c ≈ 1105, the exponent is still 10·6 = 60, and the
constant c^10 is absorbed by i ≥ 256 (bel_n1_tight needs only i ≥ 31).

(c) The three named inequalities at (β, θ, γ) = (6, 6, 64): θ ≥ β+1 FAILS
(6 ≥ 7 false); γ ≥ 10θ+1 HOLDS (64 ≥ 61); βw ≥ γ+2 HOLDS (66 ≥ 66,
equality). The three further inequalities identified from Appendix A also
hold: (N2) β(w−1) ≤ γ (60 ≤ 64); (N5) 2γ ≥ β(2w−1)+2 (128 ≥ 128,
equality); phase/(St2) γ ≥ 17 and i > γ (64 ≥ 17, 256 > 64). So θ ≥ β+1
is the ONLY named inequality that fails, and by (b) it is the only one
that is not load-bearing.

(d) The remark's own arithmetic is loose: β(w−10) ≥ 13 with β = 6 gives
w ≥ 13, not w ≥ 11 — the "method needs w ≥ 11" is the optimum over β
(β ≥ 13 at w = 11, with γ ≥ 141), and "with our choice of exponents, all
six hold for w ≥ 12" refers to a different exponent choice than the Lean
proof's (e.g. β = 8, θ = 9, γ = 91: 8·12 = 96 ≥ 93). Neither statement
bears on the tight-bound route, which uses (β, θ, γ) = (6, 6, 64) and
satisfies every actual inequality.

Caveat (honest): the six inequalities are not all listed in Remark 8.1,
so (c) checks the three named ones plus the three identified from
Appendix A. If the authors had additional hidden inequalities in mind,
they are not in the paper. The ultimate check is the full §§3–7 Lean
re-run; the (N1)–(N8)/(St1)–(St3) system as stated in Appendix A is
complete for the paper's argument, and it closes at w = 11 (§4).

## 4. (N1)–(N8), (St1)–(St3) re-verified at (a, L, w) = (6, 64, 11)

Exponent level (i ≥ 256 throughout; E = lo(i)/128 = 2^{64i}/128,
K = 64^i = 2^{6i}, ν = 2^i, N = K^{10}):

- (N1) 8(o+16K+1)^10 ≤ E, o ≤ 2145K (phase old set, §2): needs
  8·(2162·2^{6i})^10 ≤ 2^{64i}/128, i.e. 2^{60i+113.5} ≤ 2^{64i−7},
  i.e. i ≥ 31. ✓ Proved in W11Numerics.lean (`bel_n1_tight`).
- (N2) 32N ≤ E, N = K^10: 32·2^{60i} ≤ 2^{64i−7}, i.e. i ≥ 2. ✓
  (`bel_n2_11`).
- (N3) 128(NE+N²c) ≤ N²E, c = 2E/1024+1: c/E ≤ 1/512 + 1/E, so
  128(1/N + c/E) ≤ 128(1/N + 1/512 + 1/E) ≤ 1 for N ≥ 512, E ≥ 512. ✓
  (`bel_n3_11`, same shape as the w = 16 lemma with K^10 in place of K^15).
- (N4) 32νx ≤ K^11, x ≤ hi(i) = 2^{64(i+1)}: LHS ≤ 2^{65i+69},
  RHS = 2^{66i}; needs i ≥ 69. ✓ (`bel_n4_11`).
- (N5)/(N6) 32ν·K^11·11·(g+11K+1)^10·σ ≤ E², g ≤ 3040K (kept),
  C1(σ+1) ≤ ν (level m+1): exponent level 1+66+60+1 ≤ 128, i.e.
  2γ = 128 ≥ β(2w−1)+2 = 128, equality. ✓ (`bel_n5_11`; the constant
  slack is carried by σ ≤ ν/C1 = 2^i/2^256).
- (N7) 32(o+x+14κ+1)^10 ≤ lo(i), x ≤ 3200·64^i, C1(1+o)^13(1+κ)^11 ≤ ν:
  o, κ ≤ ν (from the planting hypothesis: (1+o)^13 ≤ ν/C1 so o < ν;
  κ ≤ ν similarly), x ≤ 3200·2^{6i}; the dominant term is x, and
  32·(3200·2^{6i}+…)^10 ≤ 2^{64i} needs 60i + ~117 ≤ 64i, i.e. i ≥ 30. ✓
  (`plant_n7_11`).
- (N8) 32(o+1)^13(x+1)^10(9κ+1)^11 ≤ lo(i) (9 = w−2 planted labels per
  group at w = 11; the paper's 14 becomes 9): with o+1, x+1, 9κ+1 each
  ≤ ~2^{6i}·const and the planting hypothesis bounding the product,
  exponent level 13·1 + 10·6 + 11·1 ≤ 64 in the ν-units of the planting
  level (the hypothesis C1(1+o)^13(1+κ)^11 ≤ ν is exactly what makes
  this close; the Lean lemma proves it with 64 in place of 32, as the
  paper's Appendix A notes for w = 16). ✓ (`plant_n8_11`).
- (St1) 2(o+1600·64^m) ≤ 256^{m+1} and
  4(o+1600·64^m+1040·64^{m+1}+t) ≤ 256^{m+2}, for 256 ≤ i_a ≤ m,
  4o ≤ 256^{i_a}, t ≤ 2^{m+1}: the loose (S8) bound is what is used here
  (it has the slack: 256^m dominates 64^m by 4^m). At w = 11 the only
  change is 1520 → 1040, which only helps. ✓ (`stage_num1_11`,
  `stage_num2_11` — same proofs as w = 16 with the smaller constant).
- (St2) 64(o+o²) ≤ lo(i_a): from 4o ≤ 256^{i_a} = 2^{8i_a} and
  lo(i_a) = 2^{64i_a}: o+o² ≤ 2·(2^{8i_a})² = 2^{16i_a+1}, so
  64(o+o²) ≤ 2^{16i_a+7} ≤ 2^{64i_a} for i_a ≥ 1. ✓ (`stage_num3_11`).
- (St3) next level: for Q, q ≥ 1, m ≥ 256, i₂ ≥ m+2+25600q, there is
  j ≥ 256 with 4q·lo(j) ≤ 3Q·hi(i₂) ≤ 6Λq·lo(j) and 4(e+x) ≤ 256^j
  whenever 4e ≤ 256^{m+2}, x ≤ 1600·64^{i₂}: the proof is level
  arithmetic (Appendix A) and does not depend on w except through Λ
  (step (b): Λ/64 ≥ 65; at Λ = 2^64 this is 2^58 ≥ 65 ✓) and the
  25600q slack. ✓ (`stage_level_11`, `stage_num4_11`).

Steps (a)–(d) of Appendix A at w = 11:
- (a) one level takes 65 phases because hi(i) = 2^{64(i+1)} < ν^65
  for i > 64 (LEV, N = 65). ✓
- (b) the upper run lies above n_b because Λ/64 = 2^58 ≥ 65. ✓
- (c) (St2) uses 8·256^{2i_a} ≤ Λ^{i_a}, i.e. 2^{16i_a+3} ≤ 2^{64i_a} ✓,
  and the first state uses 4·1024 ≤ 3Λ, i.e. 2^12 ≤ 3·2^64 ✓.
- (d) Section 7 starts at level 256 = log₂C1; Section 6 uses C1 ≤ 2^j
  for j ≥ 256. Unchanged. ✓

## 5. Translators — the per-level argument (Lemma 3.2, written out)

The paper adds translators by Lemma 3.2 (each new element exceeds 5× the
previous max plus M) and bounds |Tr| ≤ 2Q⁺, but never states how many
land in one level. The per-level bound needs it, so here it is:

- Translators are added one by one, each x_{n+1} > 5·max(S' ∪ {0}) + 1 ≥
  5·x_n (for the previously added translator x_n, once x_n > 0). So the
  translators form a strictly 5×-growing sequence (after the first).
- One level spans [lo(j), hi(j)] = [2^{64j}, 2^{64(j+1)}], a ratio of
  2^64. A 5×-growing sequence meets such an interval in at most
  ⌈64·log₅2⌉ + 1 = 28 + 1 = 29 elements (5^28 ≈ 2^{65.0} > 2^{64}).
  Proved in W11Numerics.lean (`translators_per_level`: a sequence with
  x_{n+1} ≥ 5·x_n + 1 and x_0 ≥ 1 has at most 29 terms in any interval
  [2^{64j}, 2^{64(j+1)}]).
- Hence translators contribute at most 29 per level — absorbed into the
  per-level allowance 16(L+1)·64^j with enormous slack (29 ≤ 16·65·64^j
  for j ≥ 1). They are also bounded in total by |Tr| ≤ 2Q⁺ (Lemma 3.2).

## 6. Level-ratio lemma

The (N1) check at a phase at level i uses the tight bound on |Old|,
which is stated at the TOP level i_top covered so far (§2). It needs
i ≥ 0.94·i_top (from §3(b): 60·i_top + 101 ≤ 64i). The levels at which
phases run are ≥ the current bottom level j, and j ≈ i₂ − i_a (from
(St3): 4q·lo(j) ≤ 3Q·hi(i₂) gives j ≈ i₂ + 1 + log_Λ(3Q/4q), and
q = Q⁺ = vQ+1 with v ≥ (4/3)Q·lo(i_a) forces log_Λ(3Q/4q) ≈ −i_a).
So the needed ratio is i_a ≤ i₂/16 (then j ≥ (15/16)i₂ ≥ 0.94·i₂).

- The ratio holds with enormous slack: i₂ = m+2+d with
  d = 25600·Q⁺ + c_*·n_b + 4·max Tr + 1 ≥ 25600·Q⁺ ≥ 25600·1024,
  and Q⁺ = vQ+1 ≥ v ≥ (4/3)Q·lo(i_a) ≥ 2^{64i_a} (by (S7)), so
  d ≥ 25600·2^{64i_a} >> 16·i_a. Proved in W11Numerics.lean
  (`level_ratio`: from d ≥ 25600·2^{64·i_a} and i₂ ≥ d, i₂ ≥ 16·i_a).
- The new state's (S8) 4|O⁺| ≤ 256^j also follows: |O⁺| ≤ 2^{6i₂}·const
  (tight top-level bound) and 256^j = 2^{8j} with j ≥ (15/16)i₂ gives
  8j ≥ 7.5·i₂ > 6·i₂ + const for i₂ ≥ 256. (This is the fork's
  stage_num4 shape; the w = 11 version is `stage_num4_11`.)

## 7. What the Lean re-run still needs (gap map)

The fork max-otc/crx-erdos-881 (5155 lines, sorry-free, Palomar
PALOMAR-2026-12-03-000121) is structured as node statements + node proofs
+ assembly, with the assembly (`ResidueTrap k`, `residueTrap_of_stage`)
generic in k. The w-dependent parts, and what changes at w = 11:

| fork file/module | w-dependence | w = 11 change | status in this burn |
|---|---|---|---|
| Defs, B5, LabelCount (counting facts), Recursion, ResidueTrap | w-generic (k abstract) | none (reuse as-is) | not copied — see note below |
| Core_BEL (1230 lines, Prop 4.2) | Fin 15 rows, 16 labels, N = K^15, bel_n1–bel_n5 (o ≤ A^8) | Fin 10 rows, 11 labels, N = K^10, bel_n1-tight + bel_n2–n5 at w = 11 | numeric lemmas proved fresh in W11Numerics.lean; the probabilistic selection itself NOT re-proved here |
| Core_LEV (Prop 4.3) | 95 phases, 1520K | 65 phases, 1040K | phase-count arithmetic in W11Numerics.lean; iteration NOT re-proved here |
| Core_LOW (Prop 4.4) | 1600·64^{i_b} | unchanged (still valid) | — |
| Core_PLANT* (Prop 5.1) | exponents 18/16, 14 labels | exponents 13/11, 9 labels; (N7)/(N8) at w = 11 | numeric lemmas proved fresh; the probabilistic planting NOT re-proved here |
| Core_stage* (Prop 6.2) | stage_num1–4, stage_level, (S8) | (St1)–(St3) at w = 11, level-ratio lemma | numeric lemmas proved fresh; the stage assembly NOT re-proved here |
| Core_start_state (§7) | 2050 + 1600·64^{i_b}, 256 | unchanged (bounds still valid) | — |
| Core17 (node statements) | all constants above | re-parameterized statements | fresh spec in research/Nodes11.lean |
| Solution.lean | 17/18 | 12/13 | statement only (sorry) until the nodes land |

**Execution-risk note.** An execution-risk check fired on the fork clone
(/tmp/crx881) — the runtime forbids running, copying, or moving its files.
This burn therefore does NOT port the fork's code: the numeric lemmas and
node statements here are written fresh from the paper (arXiv:2612.07791)
and from the scaffold's own analysis, not copied from the fork. The full
§§3–7 Lean re-run still needs either (a) Sven's plain-words go-ahead to
work with the fork (port + re-parameterize its 5155 lines), or (b) an
independent re-implementation of the BEL/LEV/PLANT/stage machinery at
w = 11 — a large job (the BEL selection alone is ~1200 lines). The
numeric layer and the statements in this burn are the foundation for
either path.

## 8. What remains for the full k = 12 proof

1. **Fork decision** (parent/Sven): port the fork under a go-ahead, or
   independent re-implementation. Until decided, no full re-run.
2. **BEL/LEV/PLANT/stage re-proofs at w = 11** with the tight bound —
   the probabilistic selections (Props 4.2, 5.1) and the iterations
   (Props 4.3, 4.4, 6.2), using the numeric lemmas in
   `research/W11Numerics.lean` and the statements in
   `research/Nodes11.lean`.
3. **Assemble `erdos_881_counterexample_12` and `erdos_881_disproof`** in
   `Solution.lean`, sorry-free and axiom-clean, CI green.
4. **Package Palomar-ready** (formalization.yaml + comparator) — submit
   click is Sven's; fc PR needs Sven's tap.
