# `old_card_tight` at w = 11 — planting falsified as a break, invariant proved conditional on node outputs

Status: **counting-level reduction, Lean-checked (`research/OldCardTight.lean`,
exit 0, standard axioms, zero `sorry`). k = 12 is NOT proved.** The remaining
work is discharging the hypotheses below for the real stage machinery
(§§3–7 re-run at w = 11 / fork re-parameterization). Nothing here is
submission-ready; the publication gate (full unconditional proof) is untouched.

Parameters: w = 11 (13-fold sums, 12 labels), L = 64, a = 6, K_j = 64^j,
Λ = 2^64, C1 = 2^256, levels i ≥ 256. Backwards spec: k = 12 theorem ←
residue-trap stages at w = 11 ← (N1)–(N8) [exact-comp pass, FEASIBILITY.md]
← only (N1) binds, only via |Old| ← tight invariant below.

## 1. Falsification first: planting does not break the bound

Exact computation (`research/planting-falsify.py`, output `.out`):

- At w = 11 the planting coefficient is **9 = w − 2**, not the paper's
  14 = 16 − 2. |P| ≤ 9κ, κ = |𝒦| ≤ |O| + |O|², planting at level m+1.
- Level choice eq. (1) at w = 11: 2^256·(1+o)^13·(1+κ)^11 ≤ 2^(m+1).
  Worst-case κ given m (exact binary search): m = 512 ⇒ κ < 2^24,
  log2(9κ / 64^(m+1)) ≈ **−3051**; m = 4096 ⇒ ≈ −24230. Even dropping
  the ^11 and C1 entirely, κ ≤ 2^(m+1) gives 9κ ≤ 64^(m+1).
- **Verdict: planting fits in one extra unit of per-level coefficient**
  (`planting_absorbed_w11`). The kill condition "planting absorption
  fails at w = 11" is **not triggered**; it fails to be close.

## 2. The old formulation was unprovable; the obstruction is exact

`Feasibility.lean`'s `old_card_tight` is about an **opaque**
`stageAdded`, which carries no information: the same statement over an
arbitrary addition-count function is false
(`opaque_old_card_tight_unprovable`, counterexample f = bound + 1).
The lemma must be restated with the stage machinery's outputs as
hypotheses. That restatement is what is proved here.

## 3. What is proved (Lean, conditional)

- `per_level_w11`: ordinary ≤ 1040·64^j (65 phases × 16K, Prop 4.3)
  + translators ≤ 29 (≤ 64^j, j ≥ 1) + planting ≤ 64^j
  ⇒ per-level total **≤ 1042·64^j**.
- `invariant_step_jump`: invariant `63·O + 1042 ≤ 1042·64^(i+2)`
  (i = top level covered, O ≲ 1059·64^(i+1)) is preserved by a stage
  with per-level additions ≤ 1042·64^j **provided the top jumps**,
  i + 1 ≤ i'.
- `invariant_step_stage_total`: coefficient form `O ≤ 1700·64^i`
  preserved if stage-total additions ≤ 1602·64^i' (Prop 4.4 run bound
  1600·64^i' + 2·64^i' slack) and i + 1 ≤ i'
  (1700/64 + 1602 = 1628.6 ≤ 1700).
- `bel_n1_coeff_2742`: (N1) closes with phase old set o ≤ 2742·K
  (= 1700K invariant + 1042K within-level), needing only i ≥ 32
  (construction: i ≥ 256). Exact check: min i = 32 at c = 2742,
  vs 31 at the earlier c = 2145.

## 4. The one real subtlety: the jump is load-bearing

`naive_no_jump_counterexample` (exact, `decide`): saturating old set
plus saturating additions at the **same** top level breaks the
exponent-(i+1) invariant by a factor ~2 (exact computation §2 of the
script: lhs/rhs → 2.0000). Per-level bounds alone do not preserve the
tight invariant; one of these must be discharged in the re-run:

(a) **top-level jump** i' ≥ i + 1 per stage (used above; in the paper
    i₂ ≫ i_a since d ≥ 25600·Q⁺, so this holds with massive slack), or
(b) support restriction (new additions only above the old top), or
(c) bounded overlap of stage level-ranges (each level charged by O(1)
    stages), which would recover the exponent-(i+1) / 1105-coefficient
    form.

Related ledger item — **level ratio for (N1)**: at a phase level j
below the top, o ≤ 1700·64^top needs (exact form)
8·(1700·64^top + 16·64^j + 1)^10 ≤ 2^(64j−7), i.e. asymptotically
j/top > 15/16 + O(1/top) (script §5: j_min/top ≈ 0.945 at top = 256,
→ 0.9375). The paper's j ≈ i₂ − i_a with i_a ≪ i₂ gives j/top → 1,
but this ratio lemma is **not yet formalized** and is the next flip
candidate after the node outputs.

## 5. Constraint ledger — hypotheses still to discharge (the §§3–7 re-run)

| # | Hypothesis (as used above) | Source | Status |
|---|---|---|---|
| H1 | per-phase additions ≤ 16K (BEL selection, Prop 4.2(ii)) at w = 11 | Core_BEL reparam: Fin 10 rows, 11 labels, N = K^10 | OPEN — largest piece (~1200 lines at w = 16) |
| H2 | 65 phases per level (LEV iteration, Prop 4.3) | Core_LEV reparam | OPEN |
| H3 | translators ≤ 29 per level | Lemma 3.2 growth; numeric lemma exists in prior burn (W11Numerics, not in this repo) | OPEN (small) |
| H4 | planting |P| ≤ 9κ + eq. (1) level choice at exponents 13/11 | Core_PLANT reparam | OPEN; absorption given H4 is PROVED here |
| H5 | stage-total additions ≤ 1602·64^i' | Prop 4.4 run bound 1600·64^i' + slack | OPEN — slack 2·64^i' must absorb planting + translator totals per stage, verify |
| H6 | top-level jump i' ≥ i + 1 per stage | stage construction, d ≥ 25600·Q⁺ | OPEN (expected easy) |
| H7 | level ratio j/top > 15/16 + O(1/top) at phase levels | (St3) + i_a ≪ i₂ | OPEN — next flip |
| H8 | (N2)–(N8), (St1)–(St3) at w = 11 in Lean | numerics done in prior burn (W11Numerics.lean, not in this repo); exact-comp here | OPEN in-repo |

Fork scale (API inspection only, no clone — flagged): max-otc/crx-erdos-881
is ~5155 lines Lean; Core_BEL alone 59,877 bytes. Assembly is generic in k;
w-dependence concentrated in Core_BEL / Core_LEV / Core_PLANT* / Core_stage*
/ Core17 constants. Re-parameterization w = 16 → 11 is a large refactor if
17/18 are hardcoded in node statements, not a constant tweak.

## 6. Verdict

- **Killed:** planting-break kill condition; opaque formulation of
  `old_card_tight`; no-jump invariant preservation.
- **Proved (conditional, Lean):** planting absorption at w = 11 with
  coefficient 9, per-level allowance 1042·64^j, invariant preservation
  under jump (two forms), (N1) at coefficient 2742.
- **Residual:** H1–H8 above. The flip lemma is no longer
  `old_card_tight` as a counting statement — it is H1 (BEL at w = 11)
  plus H7 (level ratio). Until those land, k = 12 remains a
  counting-feasible target, not a theorem.
