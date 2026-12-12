# Erdős 881 at k = 12 — H1 (BEL at w = 11) + H7 (level ratio)

Status: **H7 settled at the counting level with an exact threshold;
H1 re-run on paper at w = 11 with no break found, abstract core
Lean-checked. k = 12 is NOT proved.** Lean: `research/BelH7.lean`
(exit 0, standard axioms `propext / Classical.choice / Quot.sound`,
zero `sorry`). Exact falsification: `research/bel-h7-falsify.py`
(output `.out`). This is a reduction/conditional layer on top of
`OLD-CARD-TIGHT.md`; nothing here is submission-ready.

Parameters: w = 11, L = 64, a = 6, Λ = 2^64, K_j = 64^j,
E_j = 2^(64j)/128, C1 = 2^256, levels ≥ 256. Paper: Guillabert–Camelo,
arXiv:2612.07791, Prop 4.2 (one phase), §6.4 + Appendix A (St3).

## 1. Falsification first

Two cheap exact tests, both run before any Lean:

- **H7 bare ratio is false.** The ledger stated H7 as
  `j/top > 15/16 + O(1/top)`. With a saturating old set
  `o = 1700·64^t` (the invariant coefficient), (N1) at phase level
  `j ≤ t`, `1024·(o + 11·64^j + 1)^10 ≤ 2^(64j)`, holds **iff**
  `16j − 15t ≥ 30` (verified exactly for t ∈ [256, 400), all j ≤ t).
  At `t = 256, j = 240` the bare ratio `15t = 16j` holds with
  equality and (N1) fails by ≈ 2^117. The `O(1/top)` term is not
  cosmetic: the exact constant is slack 30 in units of `16j − 15t`.
- **H1 exponent margins at w = 11** (ν-exponents): B1 `60 < 64`;
  B2 `60 < 64`; P_m/(N4) `65 ≤ 66`; P_h,P_t/(N5) `128 = 2·64`
  (equality — constants absorbed by C1 = 2^256, as at w = 16).
  No margin goes negative; the only tight lines are the two already
  known equalities (N4)/(N5) at a = 6.

## 2. H1: Prop 4.2 re-run at w = 11 (paper level)

Beginners-backwards: a phase must output V with `|V| ≤ 11K`,
B5 preserved, FF(H,T,G∪V) with **11** in place of 16
(no `< 11` multiset of G∪V sums into T, no `= 11` multiset into H),
Bad shrunk by ν, and `U∖Bad ⊆ 11V`. Labels: 10 rows of K small
labels (range J_s = allowed in (2E, 4E], |J_s| ≥ E, class count
c = 2E/1024 + 1) + K big labels (J_b = allowed in (64E, hi],
|J_b| ≥ E). **11K labels total, so |V| ≤ 11K** — the 16K in the
ledger and earlier files is the w = 16 label count kept as an
overestimate. Selections ρ: 10 rows, N = K^10; representation =
10 small + 1 big = 11 labels. y(ρ) ∈ (20E, 40E], so for u ∈ U,
u − y ∈ [88E, hi) ⊂ (64E, hi] with more slack than at w = 16
(there y ≤ 60E, u − y ≥ 68E).

Four bad events, each P ≤ 1/8 (union bound + Markov: Lean
`bel_exists_good`, `bel_markov`):

- **B1** (B5 codes): ≤ (o + 11K + 1)^10 pairs, each a nonzero linear
  equation, P ≤ (o + 11K + 1)^10/E ≤ 1/8 by (N1) — cross-level form
  is §3 below; same-level form is Lean `bel_n1_sharp`.
- **B2** (collisions): E[coll] ≤ N²/E, Markov at N/4, P ≤ 4N/E ≤ 1/8
  by (N2) `32N ≤ E`, N = K^10.
- **B3** (congruences): E[cong] ≤ N + N²c/E, Markov at N²/16,
  P ≤ 16(1/N + c/E) ≤ 1/8 by (N3).
- **Candidates**: outside B2∪B3, e² ≤ cong < N²/16 gives e < N/4,
  coll < N/4, so |Cand(u)| > N/2 (Lean `bel_cand_gt_half`).
- **B4/P_m**: big labels avoiding Cand: P ≤ 2|J_b|/K^11 ≤ 1/(16ν)
  by (N4) `32ν|J_b| ≤ K^11` (exponent w = 11, exact).
- **B4/P_h, P_t**: data (ρ, a, o, c′, h): ≤ 11·NK·(|G| + 11K + 1)^10·σ
  choices (c′ now 10 slots); 2×2-minor argument unchanged in shape:
  β constant t ≥ 1 on the 11 representation labels with Σβ ≤ 11
  forces t = 1 and u = h ∈ H, excluded; P_t has a ∅ slot, Σβ ≤ 10,
  impossible (Lean `bel_minor_forcing`, `bel_minor_forcing_pt`).
  Otherwise P ≤ 1/E² each, total ≤ 1/(32ν) by (N5)
  `32νK^11·11·(g + 11K + 1)^10σ ≤ E²` — already Lean-checked in the
  prior burn (`bel_n5_11`, W11Numerics, not in this repo).
- **Choice/filter**: V = label values in no violating multiset
  (≤ 11 elements); (i)–(vi) follow as in the paper with 11 for 16.
  (i) lo < 64z ≤ 64hi is w-independent.

**Verdict: no step breaks at w = 11.** Per level: 65 phases × 11K
= 715K ordinary (Lean `per_level_sharp_w11`: ≤ 717·64^j with
translators + planting, vs 1042·64^j before — the 1700 invariant
gains slack). What is NOT done: B1–B4 as statements about the real
labelling space in Lean (LabelCount facts: linear-form, minor,
congruence, avoidance counts over Ω = J^labels). That is the
remaining H1 formalization, ~the Core_BEL re-parameterization;
the numerics (N1)–(N5) and the abstract core above are checked.

## 3. H7: exact threshold, and discharge from the stage gap

Lean (`BelH7.lean`), all conditional on the invariant
`o ≤ 1700·64^t` from `OldCardTight.lean`:

- `h7_n1_of_slack`: `j ≤ t`, `15t + 30 ≤ 16j` ⟹ (N1) at level j.
  Constant: o + 11·64^j + 1 ≤ 1712·64^t, `1024·1712^10 < 2^120`.
- `h7_n1_fails_of_slack`: saturating o, `16j ≤ 15t + 29` ⟹ ¬(N1).
  `1024·1700^10 > 2^117`. **Slack 30 is exact.**
- `h7_bare_ratio_counterexample`: t = 256, j = 240 kills the bare
  ratio as a sufficient hypothesis.
- `h7_slack_of_stage_gap`: the construction supplies the slack.
  (St3) sandwich `3Q·hi(t) ≤ 6Λq·lo(j)` (q = Q⁺, Q ≥ 1) gives
  `Λ^t ≤ 2q·Λ^j`; stage gap `t = m+2+d`, `d ≥ 25600Q⁺` gives
  `25600q ≤ t`. Together: `12800·2^(64(t−j)) ≤ t`, while slack
  failure would force `t ≤ 16(t−j) + 29` — impossible. So
  `15t + 30 ≤ 16j`, with margin ~t, not ~30.
- `h7_phase_n1`: assembled cross-level (N1) for a phase at any
  level p ∈ [j, t] — the exact input BEL's B1 needs when the phase
  level sits below the previous top.

Caveat, exact: the two hypotheses of `h7_slack_of_stage_gap` are
the (St3)/stage outputs as stated in the paper; formalizing that
the stage machinery produces them at w = 11 is H6/stage assembly,
still open. H7 as a *counting* hypothesis is discharged; it is no
longer an independent flip candidate.

## 4. Ledger update (vs OLD-CARD-TIGHT.md §5)

| # | Status after this burn |
|---|---|
| H1 | Paper re-run closes at w = 11, sharp \|V\| ≤ 11K (ledger's 16K corrected); numerics (N1)–(N5) + abstract core (Markov, union bound, Cand, minor forcing) Lean-checked. OPEN: B1–B4 over the real labelling space in Lean (LabelCount reparam). |
| H7 | **Settled at counting level**: exact slack threshold 30, bare ratio killed, discharge from (St3) sandwich + stage gap proved. Residual is only H6 (stage produces those outputs). |
| H2–H6, H8 | Unchanged, OPEN. Per-level allowance improves 1042 → 717·64^j, so H5's slack question gets easier, not harder. |

## 5. Verdict

- **Killed:** bare level ratio `j/t ≥ 15/16` as a sufficient (N1)
  hypothesis; 16K as the w = 11 per-phase label count.
- **Proved (conditional, Lean exit 0, standard axioms, 0 sorry):**
  exact H7 threshold (both directions), H7 discharge from stage-gap
  hypotheses, cross-level (N1); BEL abstract core (Markov, 4-event
  union bound, Cand > N/2, minor forcing at 11/10 slots); sharp
  per-level 717·64^j; same-level (N1) with 11K.
- **Residual / next flip:** H1's labelling-space counting in Lean
  (LabelCount at Fin 10 rows / 11 labels, N = K^10) is now the
  single largest piece; after it, LEV iteration (H2) consuming
  `per_level_sharp_w11`. k = 12 remains unproved; the flip lemma is
  BEL's B1–B4 formalization, not counting.
