import Init

/-
  Erdős 881 at k = 12 — the stage-invariant induction core.

  Independent implementation (written from the paper, arXiv:2612.07791, and
  the constraint analysis in FEASIBILITY.md). Pure Lean, `import Init` only.

  What this file proves:
  * `total_bound` — the geometric-sum half: per-level additions
    `f j ≤ 16(L+1)·64^j` imply the total through level `i` is at most
    `16(L+1)·(64^(i+1) − 1)/63` (subtraction-free form).
  * `planting_absorbed` — the planting term `|P| ≤ 14(|O|+|O|²)` is absorbed
    by the per-level allowance at the planting level `m+1`, because the
    level choice (paper §6.1, eq. (1)) forces `2^(m+1)` to dominate
    `(1+|O|)^18·(1+|O|+|O|²)^16`, hence `|O|+|O|² ≤ 2^(m+1)`.
  * `level_choice_absorbs` — eq. (1) indeed gives `|O|+|O|² ≤ 2^(m+1)`.
  * `invariant_step` — the one-stage preservation of the tight Old bound,
    stated at the TOP level covered so far (see the comment below).
  * `w10_impossible`, `w11_feasible` — the exponent-level floor and the
    w = 11 working point (a = 6, L = 64).

  What this file does NOT prove (and why):
  * The per-level bound itself (`f j ≤ 16(L+1)·64^j` for the actual stage
    machinery) is a HYPOTHESIS here. It is Prop 4.3/4.4 of the paper, and
    proving it for the real machinery means formalizing §§3–6 — i.e. the
    fork of max-otc/crx-erdos-881, re-parameterized w = 16 → 11. That is the
    remaining work, not a lemma in this file.
  * The translator contribution needs a small geometric-growth argument
    (Lemma 3.2 adds elements each > 5× the previous max, so only O(1) land
    in any one level); it is not in the paper explicitly and is folded into
    the per-level hypothesis here.

  TOP LEVEL vs BOTTOM LEVEL (important): the tight bound must be stated with
  `i` = the highest level covered so far, NOT the state's bottom level `i_a`.
  The stage adds ~64^{i₂} new elements (X₃ spans levels up to i₂) while the
  next bottom level `j` from (St3) satisfies `j < i₂` (roughly `j ≈ i₂ − i_a`,
  since `lo(j) ≈ hi(i₂)/v`). So `|O⁺| ≤ 16(L+1)·(64^{j+1}−1)/63` is FALSE as
  a bottom-level invariant. As a top-level invariant it is preserved by
  `invariant_step`: the old total plus the new per-level additions through
  the new top level `i'` fit in the geometric sum through `i'+1`, and the
  planting term is absorbed by the level choice. The paper's own (S8),
  `4|O| ≤ 256^{i_a}`, survives at the bottom level only because `256^j`
  grows like `2^{8j}` against additions of size `2^{6i₂}` with `i₂ >> i_a` —
  the tight bound has no such slack at the bottom level, so it must be
  tracked at the top.
-/

/-- Total number of quotients added through level `i`, given per-level counts `f`
    (sums `f 1 + … + f i`). -/
def totalAdded : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, i + 1 => totalAdded f i + f (i + 1)

/-- Geometric-sum half of the tight Old bound. -/
theorem total_bound (f : Nat → Nat) (L : Nat) (i : Nat)
    (hf : ∀ j, f j ≤ 16 * (L + 1) * 64 ^ j) :
    63 * totalAdded f i + 16 * (L + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1) := by
  induction i with
  | zero =>
    have h1 : totalAdded f 0 = 0 := rfl
    have h2 : (64 : Nat) ^ (0 + 1) = 64 := rfl
    rw [h1, h2]
    omega
  | succ i ih =>
    have hfi : f (i + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1) := hf (i + 1)
    have hY : 16 * (L + 1) * 64 ^ (i + 2)
        = 64 * (16 * (L + 1) * 64 ^ (i + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_comm _ _
    show 63 * (totalAdded f i + f (i + 1)) + 16 * (L + 1)
        ≤ 16 * (L + 1) * 64 ^ (i + 2)
    omega

/-- The planting term is absorbed by the per-level allowance at the planting
    level: if `|O| + |O|² ≤ 2^(m+1)` then `14(|O|+|O|²) ≤ 16(L+1)·64^(m+1)`.
    The hypothesis is what the level choice (paper §6.1, eq. (1)) delivers;
    see `level_choice_absorbs`. -/
theorem planting_absorbed (L O m : Nat)
    (h : O + O ^ 2 ≤ 2 ^ (m + 1)) :
    14 * (O + O ^ 2) ≤ 16 * (L + 1) * 64 ^ (m + 1) := by
  have h64 : 2 ^ (m + 1) ≤ 64 ^ (m + 1) := by
    have e : (64 : Nat) = 2 ^ 6 := by decide
    rw [e, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2)
      (by omega : m + 1 ≤ 6 * (m + 1))
  have h1 : 14 * (O + O ^ 2) ≤ 14 * 2 ^ (m + 1) := Nat.mul_le_mul_left 14 h
  have h2 : 14 * 2 ^ (m + 1) ≤ 14 * 64 ^ (m + 1) := Nat.mul_le_mul_left 14 h64
  have h3 : 14 * 64 ^ (m + 1) ≤ 16 * (L + 1) * 64 ^ (m + 1) :=
    Nat.mul_le_mul_right _ (by omega : 14 ≤ 16 * (L + 1))
  omega

/-- The level choice (paper §6.1, eq. (1)) forces `2^(m+1)` to dominate
    `(1+|O|)^18·(1+|O|+|O|²)^16`; in particular it dominates `|O|+|O|²`. -/
theorem level_choice_absorbs (O m : Nat)
    (h : (1 + O + O ^ 2) ^ 16 ≤ 2 ^ (m + 1)) :
    O + O ^ 2 ≤ 2 ^ (m + 1) := by
  have h1 : O + O ^ 2 ≤ (1 + O + O ^ 2) ^ 16 := by
    have hbase : (1 + O + O ^ 2) ^ 1 ≤ (1 + O + O ^ 2) ^ 16 :=
      Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 1 + O + O ^ 2)
        (by omega : 1 ≤ 16)
    rw [Nat.pow_one] at hbase
    omega
  omega

/-- One-stage preservation of the tight Old bound, stated at the TOP level
    covered so far. `O` is the old-set size at the start of the stage, bounded
    by the geometric sum through top level `i`; `add j` is the number of new
    quotients the stage adds at level `j` (per-level bound from Props 4.3/4.4,
    with the planting term already absorbed into it via `planting_absorbed`);
    `i'` is the new top level (`i ≤ i'`). Then the new total fits in the
    geometric sum through `i'+1` — i.e. the invariant survives the stage. -/
theorem invariant_step (L O i i' : Nat) (add : Nat → Nat)
    (hO : 63 * O + 16 * (L + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1))
    (hadd : ∀ j, add j ≤ 16 * (L + 1) * 64 ^ j)
    (hi : i ≤ i') :
    63 * (O + totalAdded add i') + 16 * (L + 1)
      ≤ 16 * (L + 1) * 64 ^ (i' + 2) := by
  have htot := total_bound add L i' hadd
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

/-- (N4)+(N5) force `a ≥ 6`: (N4) `L + 2 ≤ a*w`, (N5) `a*(2*w) + 2 ≤ 2*L + a`. -/
theorem n4_n5_force_a_ge_six (a L w : Nat)
    (h4 : L + 2 ≤ a * w) (h5 : a * (2 * w) + 2 ≤ 2 * L + a) :
    6 ≤ a := by
  have e : a * (2 * w) = 2 * (a * w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
  omega

/-- `w = 10` is impossible for every `a`: (N1)-tight needs `L ≥ 10a+1` while
    (N4) caps `L ≤ 10a−2`. -/
theorem w10_impossible (a L : Nat)
    (h4 : L + 2 ≤ a * 10) (h1 : 10 * a + 1 ≤ L) : False := by
  omega

/-- `w = 11` works at `a = 6, L = 64`: (N4) `66 ≥ 66`; (N5) `128 ≥ 128`;
    (N1)-tight `64 ≥ 61`. -/
theorem w11_feasible :
    (64 + 2 ≤ 6 * 11) ∧ (6 * (2 * 11) + 2 ≤ 2 * 64 + 6) ∧ (10 * 6 + 1 ≤ 64) := by
  decide
#print axioms total_bound
#print axioms planting_absorbed
#print axioms level_choice_absorbs
#print axioms invariant_step
#print axioms w10_impossible
#print axioms w11_feasible
