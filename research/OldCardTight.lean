import Init

/-
  Erdős 881 at k = 12 — `old_card_tight`, settled at the counting level.

  Pure Lean (`import Init` only). Parameters: w = 11 (13-fold sums,
  12 labels), L = 64, a = 6, K_j = 64^j, C1 = 2^256, levels i ≥ 256.
  See `research/OLD-CARD-TIGHT.md` for the paper argument, the exact
  falsification computation, and the constraint ledger.

  What this file proves (all conditional on the named node-output
  hypotheses — this is a reduction, NOT a proof of k = 12):

  * `opaque_old_card_tight_unprovable` — the scaffold's `old_card_tight`
    about the opaque `stageAdded` cannot be proved as stated: the same
    statement quantified over an arbitrary addition-count function is
    false. The lemma must be restated with the stage machinery's
    per-level outputs as hypotheses. This is the exact obstruction to
    the old formulation, not to the mathematics.
  * `planting_absorbed_w11` — falsification of the planting break:
    at w = 11 the planting coefficient is w − 2 = 9 (not 14), and the
    level choice eq. (1), `2^256·(1+o)^13·(1+κ)^11 ≤ 2^(m+1)`, already
    gives `(1+κ)^11 ≤ 2^(m+1)`, whence `9κ ≤ 64^(m+1)`: planting fits
    in ONE extra unit of per-level coefficient, with enormous slack.
  * `per_level_w11` — ordinary additions (65 phases × 16K = 1040·64^j)
    + translators (≤ 29 ≤ 64^j) + planting (≤ 64^j, only at level m+1)
    fit the per-level allowance `1042·64^j` (j ≥ 1).
  * `invariant_step_jump` — the tight invariant
    `63·O + 1042 ≤ 1042·64^(i+2)` (i = top level covered) is preserved
    by a stage whose per-level additions fit `1042·64^j` PROVIDED the
    top level jumps: `i + 1 ≤ i'`.
  * `naive_no_jump_counterexample` — without the jump the invariant is
    FALSE in the worst case allowed by the per-level bounds (saturating
    additions at the same top level double the total). The jump
    hypothesis is load-bearing and must be discharged in the §§3–7
    re-run (in the paper i₂ ≫ i_a, so it holds with massive slack).
  * `invariant_step_stage_total` — the coefficient form: `O ≤ 1700·64^i`
    is preserved if the stage's TOTAL additions are `≤ 1602·64^i'`
    (Prop 4.4's run bound 1600·64^i' + planting/translator slack 2·64^i')
    and `i + 1 ≤ i'`. Then a phase old set is `≤ (1700+1042)·K = 2742·K`.
  * `bel_n1_coeff_2742` — (N1) still closes with the looser coefficient
    2742 (vs 2145 in the earlier numerics): needs only A = 2^i, i ≥ 32.

  What remains open (ledger in OLD-CARD-TIGHT.md): discharging the
  hypotheses for the real stage machinery — BEL per-phase bound,
  translator count, planting bound, Prop 4.4 run total, top-level jump,
  and the level-ratio condition for (N1) at a phase level below the top.
  That is the w = 16 → 11 re-parameterization / independent re-run of
  §§3–7. Nothing here is submission-ready.
-/

/-- Total number of quotients added through level `i`, given per-level
    counts `f` (sums `f 1 + … + f i`). -/
def totalAdded : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, i + 1 => totalAdded f i + f (i + 1)

/-- The exact obstruction to the scaffold formulation: quantified over an
    arbitrary addition-count function, the per-level bound is false.
    An opaque `stageAdded` carries no information, so `old_card_tight`
    about it is unprovable; the per-level node outputs must enter as
    hypotheses (as below). -/
theorem opaque_old_card_tight_unprovable :
    ¬ ∀ f : Nat → Nat → Nat, ∀ L j : Nat,
      f L j ≤ 16 * (L + 1) * 64 ^ j := by
  intro h
  have hbad := h (fun L j => 16 * (L + 1) * 64 ^ j + 1) 64 1
  omega

/-- Geometric-sum half, general coefficient: per-level bounds
    `f j ≤ C·64^j` imply `63·total + C ≤ C·64^(i+1)`. -/
theorem total_bound_coeff (C : Nat) (f : Nat → Nat) (i : Nat)
    (hf : ∀ j, f j ≤ C * 64 ^ j) :
    63 * totalAdded f i + C ≤ C * 64 ^ (i + 1) := by
  induction i with
  | zero =>
    show 63 * 0 + C ≤ C * 64 ^ (0 + 1)
    have h64 : (64 : Nat) ^ (0 + 1) = 64 := rfl
    rw [h64]
    omega
  | succ i ih =>
    have hfi : f (i + 1) ≤ C * 64 ^ (i + 1) := hf (i + 1)
    have hY : C * 64 ^ (i + 2) = 64 * (C * 64 ^ (i + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_comm _ _
    show 63 * (totalAdded f i + f (i + 1)) + C ≤ C * 64 ^ (i + 2)
    rw [hY]
    omega

/-- Planting absorption at w = 11. The level choice eq. (1) at w = 11,
    `2^256·(1+o)^13·(1+κ)^11 ≤ 2^(m+1)`, implies `(1+κ)^11 ≤ 2^(m+1)`
    (drop the other factors, each ≥ 1); the hypothesis below is that
    consequence with `t = m + 1`. Then the planting term `9κ`
    (9 = w − 2 labels per planted group) fits one unit of per-level
    coefficient at the planting level: `9κ ≤ 64^t`. In fact the exact
    computation (`research/planting-falsify.py`) shows the ratio
    `9κ / 64^(m+1)` is below `2^(-3000)` already at m = 512: planting
    does not break the tight bound. -/
theorem planting_absorbed_w11 {κ t : Nat} (ht : 1 ≤ t)
    (h : (1 + κ) ^ 11 ≤ 2 ^ t) :
    9 * κ ≤ 64 ^ t := by
  have hκ : κ ≤ 2 ^ t := by
    have h1 : κ ≤ (1 + κ) ^ 11 := by
      have hbase : (1 + κ) ^ 1 ≤ (1 + κ) ^ 11 :=
        Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 1 + κ) (by omega : 1 ≤ 11)
      rw [Nat.pow_one] at hbase
      omega
    omega
  have h9 : 9 * 2 ^ t ≤ 64 ^ t := by
    have e : (64 : Nat) ^ t = 2 ^ t * 2 ^ (5 * t) := by
      rw [← Nat.pow_add]
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      rw [h64, ← Nat.pow_mul]
      congr 1
      omega
    rw [e]
    have h32 : 32 ≤ 2 ^ (5 * t) := by
      calc (32 : Nat) = 2 ^ 5 := by decide
        _ ≤ 2 ^ (5 * t) :=
          Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2) (by omega : 5 ≤ 5 * t)
    calc 9 * 2 ^ t ≤ 32 * 2 ^ t := Nat.mul_le_mul_right _ (by omega : 9 ≤ 32)
      _ = 2 ^ t * 32 := Nat.mul_comm _ _
      _ ≤ 2 ^ t * 2 ^ (5 * t) := Nat.mul_le_mul_left _ h32
  calc 9 * κ ≤ 9 * 2 ^ t := Nat.mul_le_mul_left 9 hκ
    _ ≤ 64 ^ t := h9

/-- Per-level allowance at w = 11, all contributions: ordinary additions
    `≤ 1040·64^j` (65 phases × 16K, Prop 4.3), translators `≤ 29`
    (Lemma 3.2 geometric growth, ≤ 29 per level), planting `≤ 64^j`
    (`planting_absorbed_w11`, nonzero only at the planting level).
    Total `≤ 1042·64^j` for `j ≥ 1`. -/
theorem per_level_w11 {j ordinary translators planting : Nat} (hj : 1 ≤ j)
    (hord : ordinary ≤ 1040 * 64 ^ j)
    (htr : translators ≤ 29)
    (hplant : planting ≤ 64 ^ j) :
    ordinary + translators + planting ≤ 1042 * 64 ^ j := by
  have h29 : 29 ≤ 64 ^ j := by
    calc (29 : Nat) ≤ 64 ^ 1 := by decide
      _ ≤ 64 ^ j := Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64) hj
  omega

/-- One-stage preservation of the tight invariant, with the load-bearing
    top-level jump made explicit. Invariant at top level `i`:
    `63·O + 1042 ≤ 1042·64^(i+2)` (so `O ≲ 1059·64^(i+1)`).
    A stage adding `add j ≤ 1042·64^j` per level through new top `i'`
    preserves it provided `i + 1 ≤ i'`. -/
theorem invariant_step_jump {O i i' : Nat} (add : Nat → Nat)
    (hO : 63 * O + 1042 ≤ 1042 * 64 ^ (i + 2))
    (hadd : ∀ j, add j ≤ 1042 * 64 ^ j)
    (hjump : i + 1 ≤ i') :
    63 * (O + totalAdded add i') + 1042 ≤ 1042 * 64 ^ (i' + 2) := by
  have htot := total_bound_coeff 1042 add i' hadd
  have h1 : 1042 * 64 ^ (i + 2) ≤ 1042 * 64 ^ (i' + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64)
      (by omega : i + 2 ≤ i' + 1))
  have h2 : 2 * (1042 * 64 ^ (i' + 1)) ≤ 1042 * 64 ^ (i' + 2) := by
    have e : 1042 * 64 ^ (i' + 2) = (1042 * 64 ^ (i' + 1)) * 64 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
    rw [e]
    omega
  omega

/-- Without the jump, the invariant is false in the worst case allowed
    by the per-level bounds: at top level 1, a saturating old set
    (`O = 67730`, `63·O + 1042 = 1042·64^2`, the exponent-(i+1) form
    with coefficient ~1059·64^i) plus saturating additions at the
    same top level (`1042·64`) breaks it by a factor of ~2. The
    exponent-(i+2) form proved above is the one preserved under a
    jump; recovering exponent i+1 needs a support restriction or
    bounded stage-range overlap, not per-level bounds alone. Exact counterexample; the jump hypothesis cannot be dropped
    from `invariant_step_jump` without a stronger per-level input
    (e.g. support restriction or bounded stage-range overlap). -/
theorem naive_no_jump_counterexample :
    63 * 67730 + 1042 ≤ 1042 * 64 ^ (1 + 1) ∧
    ¬ (63 * (67730 + totalAdded (fun j => 1042 * 64 ^ j) 1) + 1042
        ≤ 1042 * 64 ^ (1 + 1)) := by
  decide

/-- Coefficient form of the invariant, via the stage-total (run) bound
    instead of per-level sums: `O ≤ 1700·64^i` is preserved by a stage
    whose total additions are `≤ 1602·64^i'` (Prop 4.4 run bound
    `1600·64^i'` plus planting and translator slack `2·64^i'`, to be
    discharged in the re-run) provided the top level jumps,
    `i + 1 ≤ i'`. Arithmetic: `1700/64 + 1602 = 1628.6 ≤ 1700`. -/
theorem invariant_step_stage_total {O i i' addTotal : Nat}
    (hO : O ≤ 1700 * 64 ^ i)
    (hadd : addTotal ≤ 1602 * 64 ^ i')
    (hjump : i + 1 ≤ i') :
    O + addTotal ≤ 1700 * 64 ^ i' := by
  have hpow : 64 * 64 ^ i ≤ 64 ^ i' := by
    have h1 : 64 ^ (i + 1) ≤ 64 ^ i' :=
      Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64) hjump
    have e : 64 ^ (i + 1) = 64 * 64 ^ i := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  omega

/-- (N1) at w = 11 with the coefficient this file's invariant delivers:
    a phase old set `o ≤ 2742·K` (1700·K invariant + 1042·K within-level
    additions), `K = A^6`, `E = A^64/128`, `A = 2^i`. Needs only
    `i ≥ 32`; the construction runs at `i ≥ 256`. -/
theorem bel_n1_coeff_2742 {A E o : Nat} (hA : 2 ^ 32 ≤ A)
    (hE : A ^ 64 = 128 * E) (ho : o ≤ 2742 * A ^ 6) :
    8 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ E := by
  have hA6 : 1 ≤ A ^ 6 :=
    Nat.one_le_pow 6 A (Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 32) hA)
  have hsum : o + 16 * A ^ 6 + 1 ≤ 2759 * A ^ 6 := by omega
  have hpow : (o + 16 * A ^ 6 + 1) ^ 10 ≤ (2759 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (2759 * A ^ 6) ^ 10 = 2759 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hconst : 1024 * 2759 ^ 10 ≤ A ^ 4 := by
    have h1 : 1024 * 2759 ^ 10 ≤ (2 ^ 32) ^ 4 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 4)
  have hstep : 1024 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ A ^ 64 := by
    have e : A ^ 64 = A ^ 4 * A ^ 60 := by rw [← Nat.pow_add]
    rw [e]
    calc 1024 * (o + 16 * A ^ 6 + 1) ^ 10
        ≤ 1024 * ((2759 * A ^ 6) ^ 10) := Nat.mul_le_mul_left _ hpow
      _ = 1024 * (2759 ^ 10 * A ^ 60) := by rw [hexpand]
      _ = (1024 * 2759 ^ 10) * A ^ 60 := (Nat.mul_assoc _ _ _).symm
      _ ≤ A ^ 4 * A ^ 60 := Nat.mul_le_mul_right _ hconst
  have hmain : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * E := by
    have e : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10)
        = 1024 * (o + 16 * A ^ 6 + 1) ^ 10 := by
      rw [← Nat.mul_assoc, show (128 : Nat) * 8 = 1024 from by decide]
    rw [e, ← hE]
    exact hstep
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

#print axioms opaque_old_card_tight_unprovable
#print axioms total_bound_coeff
#print axioms planting_absorbed_w11
#print axioms per_level_w11
#print axioms invariant_step_jump
#print axioms naive_no_jump_counterexample
#print axioms invariant_step_stage_total
#print axioms bel_n1_coeff_2742
