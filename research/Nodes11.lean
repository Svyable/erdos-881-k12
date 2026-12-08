import Init

/-
  Erdős 881 at k = 12 — the w = 11 node statements and the per-level bound
  for the real stage machinery (Props 4.3/4.4 + planting).

  Pure Lean, `import Init` only (checked with the rc2 `lean` binary).
  Parameters: w = 11 (13-fold sums, 12 labels), L = 64, a = 6, Λ = 2^64,
  K_j = 64^j, C1 = 2^256, i ≥ 256. See `research/W11-RERUN.md` for the
  full §§3–7 re-run and `research/W11Numerics.lean` for the (N1)–(N8) /
  (St1)–(St3) numeric checks this file consumes.

  What this file proves (counting level, from the paper):
  * `sum_const_bound` — per-phase bounds sum to a level bound.
  * `per_level_ordinary_11` — one level's phase additions (65 phases × 16K)
    plus translators (≤ 29) fit 1040·K + 29. This is Prop 4.3's per-level
    bound at w = 11, with the translator argument of W11-RERUN.md §5.
  * `per_level_with_translators` — 1040·64^j + 29 ≤ 1041·64^j (j ≥ 1).
  * `planting_level_bound_11` — the planting term 14(|O|+|O|²) is absorbed
    by the per-level allowance at the planting level (Prop 5.1 + §6.1 eq. (1),
    the `planting_absorbed` of `research/InductionCore.lean` at L = 64).
  * `total_bound_translators` — the geometric-sum half with the translator
    term carried explicitly (the `total_bound` of InductionCore.lean, with
    per-level bound 16(L+1)·64^j + 29).
  * `stage_preserves_tight_bound_11` — one stage preserves the tight Old
    bound at the TOP level (the `invariant_step` of InductionCore.lean,
    with translators). This is the per-level bound for the real stage
    machinery, conditional on the node outputs below.
  * `phase_old_set_11` — the (N1) input bound o ≤ 2145·K survives the
    translator term, so `bel_n1_tight` in W11Numerics.lean still applies.

  What this file does NOT prove (the remaining fork work): the node OUTPUTS
  themselves — the BEL probabilistic selection (Prop 4.2, the 16K-per-phase
  bound and the (N1)/(N2) checks), the LEV/LOW iterations (Props 4.3/4.4),
  and the PLANT probabilistic patch (Prop 5.1) — are HYPOTHESES here
  (`hphase`, `hplant` in the statements above, `hadd` in
  `stage_preserves_tight_bound_11`). Formalizing them is the fork
  re-parameterization (or independent re-implementation) of §§3–6. The
  numeric checks they need are all proved in W11Numerics.lean.
-/

/-- Total number of quotients added through level `i`, given per-level counts
    `f` (sums `f 1 + … + f i`). Same definition as in
    `research/InductionCore.lean` / `Feasibility.lean`. -/
def totalAdded : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, i + 1 => totalAdded f i + f (i + 1)

/-- A constant per-index bound sums to `n * c`. -/
theorem sum_const_bound (g : Nat → Nat) (c : Nat) :
    ∀ n : Nat, (∀ j, 1 ≤ j → j ≤ n → g j ≤ c) → totalAdded g n ≤ n * c := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro hg
    have hg' : ∀ j, 1 ≤ j → j ≤ n → g j ≤ c := by
      intro j h1 h2; exact hg j h1 (by omega)
    have hih := ih hg'
    have hgn : g (n + 1) ≤ c := hg (n + 1) (by omega) (by omega)
    have e : (n + 1) * c = n * c + c := by rw [Nat.add_mul, Nat.one_mul]
    show totalAdded g n + g (n + 1) ≤ (n + 1) * c
    rw [e]
    omega

/-- Prop 4.3 at w = 11, counting level: 65 phases (L+1 = 65), each adding at
    most 16K (Prop 4.2(ii)), plus at most 29 translators (Lemma 3.2,
    `translators_per_level` in W11Numerics.lean), fit 1040·K + 29. -/
theorem per_level_ordinary_11 {K : Nat} (phase : Nat → Nat)
    (hphase : ∀ p, 1 ≤ p → p ≤ 65 → phase p ≤ 16 * K) (htr : Nat)
    (htr29 : htr ≤ 29) :
    totalAdded phase 65 + htr ≤ 1040 * K + 29 := by
  have hsum := sum_const_bound phase (16 * K) 65 hphase
  have e : 65 * (16 * K) = 1040 * K := by
    rw [← Nat.mul_assoc, show (65 : Nat) * 16 = 1040 from by decide]
  omega

/-- The translator term is absorbed into the coefficient: for j ≥ 1,
    1040·64^j + 29 ≤ 1041·64^j. -/
theorem per_level_with_translators {j : Nat} (hj : 1 ≤ j) :
    1040 * 64 ^ j + 29 ≤ 1041 * 64 ^ j := by
  have h : 29 ≤ 64 ^ j := by
    calc 29 ≤ 64 ^ 1 := by decide
      _ ≤ 64 ^ j := Nat.pow_le_pow_right (by omega) hj
  omega

/-- Planting absorption at w = 11 (Prop 5.1 + §6.1 eq. (1)): if the level
    choice forces `|O| + |O|² ≤ 2^(m+1)`, the planting term
    `14(|O|+|O|²)` fits the per-level allowance `1040·64^(m+1)`. -/
theorem planting_level_bound_11 {O m : Nat} (h : O + O ^ 2 ≤ 2 ^ (m + 1)) :
    14 * (O + O ^ 2) ≤ 1040 * 64 ^ (m + 1) := by
  have h64 : 2 ^ (m + 1) ≤ 64 ^ (m + 1) := by
    have e : (64 : Nat) = 2 ^ 6 := by decide
    rw [e, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2)
      (by omega : m + 1 ≤ 6 * (m + 1))
  calc 14 * (O + O ^ 2) ≤ 14 * 2 ^ (m + 1) := Nat.mul_le_mul_left _ h
    _ ≤ 14 * 64 ^ (m + 1) := Nat.mul_le_mul_left _ h64
    _ ≤ 1040 * 64 ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)

/-- Geometric-sum half with translators: per-level bounds
    `f j ≤ 16(L+1)·64^j + 29` imply the total through level `i` satisfies
    `63·total + 16(L+1) ≤ 16(L+1)·64^(i+1) + 29·63·i`. The translator slack
    grows only linearly in the number of levels, against the geometric
    `64^i` term. -/
theorem total_bound_translators (f : Nat → Nat) (L : Nat) (i : Nat)
    (hf : ∀ j, f j ≤ 16 * (L + 1) * 64 ^ j + 29) :
    63 * totalAdded f i + 16 * (L + 1)
      ≤ 16 * (L + 1) * 64 ^ (i + 1) + 29 * 63 * i := by
  induction i with
  | zero =>
    have h1 : totalAdded f 0 = 0 := rfl
    have h2 : (64 : Nat) ^ (0 + 1) = 64 := rfl
    rw [h1, h2]
    omega
  | succ i ih =>
    have hfi : f (i + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1) + 29 := hf (i + 1)
    have hY : 16 * (L + 1) * 64 ^ (i + 2)
        = 64 * (16 * (L + 1) * 64 ^ (i + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_comm _ _
    show 63 * (totalAdded f i + f (i + 1)) + 16 * (L + 1)
        ≤ 16 * (L + 1) * 64 ^ (i + 2) + 29 * 63 * (i + 1)
    omega

/-- One-stage preservation of the tight Old bound with translators, stated
    at the TOP level covered so far (the `invariant_step` of
    InductionCore.lean, with the translator term). `O` is the old-set size
    at the start of the stage, bounded by the geometric sum through top
    level `i` (with translator slack `29·63·i`); `add j` is the number of
    new quotients the stage adds at level `j` — the node output bound
    (Props 4.3/4.4 per-level bound + translators + planting absorbed);
    `i'` is the new top level (`i ≤ i'`). Then the new total fits the
    geometric sum through `i'+2` with translator slack `29·63·(i+i')`. -/
theorem stage_preserves_tight_bound_11 (L O i i' : Nat) (add : Nat → Nat)
    (hO : 63 * O + 16 * (L + 1)
      ≤ 16 * (L + 1) * 64 ^ (i + 1) + 29 * 63 * i)
    (hadd : ∀ j, add j ≤ 16 * (L + 1) * 64 ^ j + 29)
    (_hi : i ≤ i') :
    63 * (O + totalAdded add i') + 16 * (L + 1)
      ≤ 16 * (L + 1) * 64 ^ (i' + 2) + 29 * 63 * (i + i') := by
  have htot := total_bound_translators add L i' hadd
  have h1 : 16 * (L + 1) * 64 ^ (i + 1) ≤ 16 * (L + 1) * 64 ^ (i' + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64)
      (by omega : i + 1 ≤ i' + 1))
  have h2 : 2 * (16 * (L + 1) * 64 ^ (i' + 1))
      ≤ 16 * (L + 1) * 64 ^ (i' + 2) := by
    have e : 16 * (L + 1) * 64 ^ (i' + 2)
        = (16 * (L + 1) * 64 ^ (i' + 1)) * 64 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
    rw [e]
    omega
  omega

/-- The (N1) input bound survives translators: the old total through top
    level `i` (translator-aware geometric sum) plus one phase's additions
    (≤ 1040·64^i + 29) is at most 2145·64^i — the `o ≤ 2145·K` hypothesis
    of `bel_n1_tight` in W11Numerics.lean. -/
theorem phase_old_set_11 {O i : Nat} (hi : 1 ≤ i)
    (hO : 63 * O + 1040 ≤ 1040 * 64 ^ (i + 1) + 29 * 63 * i)
    (hp : Nat) (hph : hp ≤ 1040 * 64 ^ i + 29) :
    O + hp ≤ 2145 * 64 ^ i := by
  have hi64 : i ≤ 64 ^ i := by
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    have h3 : 2 ^ i ≤ 64 ^ i := Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 64) i
    omega
  have h64 : 64 ^ (i + 1) = 64 * 64 ^ i := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have key : 63 * (O + hp) ≤ 63 * (2145 * 64 ^ i) := by
    rw [h64] at hO
    omega
  exact Nat.le_of_mul_le_mul_left key (by omega : (0 : Nat) < 63)

#print axioms sum_const_bound
#print axioms per_level_ordinary_11
#print axioms per_level_with_translators
#print axioms planting_level_bound_11
#print axioms total_bound_translators
#print axioms stage_preserves_tight_bound_11
#print axioms phase_old_set_11
