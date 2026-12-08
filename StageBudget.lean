module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos881.StageBudget

/-- Partial geometric sums cost less than two copies of the last term. -/
theorem geom_budget (B : ℕ) (hB : 2 ≤ B) (i : ℕ) :
    ∑ j ∈ Finset.range (i+1), B^j ≤ 2*B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (B^i) hB
    nlinarith only [ih, h]

/-- Uniform old-set budget when a run adds at most C times the level size.
The factor four leaves room both for intermediate work and for stage reset. -/
theorem prefix_budget (B G C O i₀ i : ℕ) (hB : 2 ≤ B) (hG : 1 ≤ G)
    (hii : i₀ ≤ i) (hOld : 4*O ≤ (B*G)^i₀) (hslack : 8*C ≤ G^i) :
    2*(O + C*(∑ j ∈ Finset.range (i+1), B^j)) ≤ (B*G)^i := by
  have ha := hOld.trans (Nat.pow_le_pow_right (by positivity : 0 < B*G) hii)
  have hb := Nat.mul_le_mul_left C (geom_budget B hB i)
  have hc := Nat.mul_le_mul_right (B^i) hslack
  rw [mul_pow] at ha ⊢
  nlinarith only [ha, hb, hc]

/-- After any fixed level setback D, the larger budget base still absorbs
any fixed inherited overhead E and any fixed per-level constant C. -/
theorem reset_budget (B G C E D : ℕ) (hB : 2 ≤ B) (hG : 2 ≤ G) :
    ∃ I₀ : ℕ, ∀ I ≥ I₀, D ≤ I ∧ 4*(E+C*B^I) ≤ (B*G)^(I-D) := by
  have hbase : 0 < B*G := by positivity
  have hgrow : ∀ i : ℕ, i+1 ≤ G^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hx := Nat.mul_le_mul_right G ih
      have hy := Nat.mul_le_mul_left (i+1) hG
      omega
  refine ⟨max D (4*(E+C)*(B*G)^D), ?_⟩
  intro I hI
  have hd : D ≤ I := (le_max_left _ _).trans hI
  have hcoef : 4*(E+C)*(B*G)^D ≤ G^I :=
    ((le_max_right _ _).trans hI).trans (by have hh := hgrow I; omega)
  have hb0 : 0 < B^I := by positivity
  have hb : 1 ≤ B^I := by omega
  refine ⟨hd, ?_⟩
  have hs : 4*(E+C*B^I) ≤ 4*(E+C)*B^I := by
    have ht := Nat.mul_le_mul_left E hb
    nlinarith only [ht]
  have hprod : 4*(E+C*B^I)*(B*G)^D ≤ (B*G)^(I-D)*(B*G)^D := by
    calc
      4*(E+C*B^I)*(B*G)^D ≤ (4*(E+C)*B^I)*(B*G)^D :=
        Nat.mul_le_mul_right _ hs
      _ = B^I * (4*(E+C)*(B*G)^D) := by ring
      _ ≤ B^I * G^I := Nat.mul_le_mul_left _ hcoef
      _ = (B*G)^(I-D)*(B*G)^D := by rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hd]
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

/-- A nonzero constant multiplicity difference on a planted group of nine
labels cannot occur between codes of length at most five on either side. -/
theorem nine_label_kernel (x y : Fin 9 → ℕ)
    (hx : ∑ i, x i ≤ 5) (hy : ∑ i, y i ≤ 5)
    (d : ℤ) (hd : ∀ i, (x i : ℤ) - (y i : ℤ) = d) : d = 0 := by
  have he : (∑ i, (x i : ℤ)) - (∑ i, (y i : ℤ)) = 9*d := by
    rw [← Finset.sum_sub_distrib]
    simp [hd]
  have hx' : (∑ i, (x i : ℤ)) ≤ 5 := by
    rw [← Nat.cast_sum]; exact_mod_cast hx
  have hy' : (∑ i, (y i : ℤ)) ≤ 5 := by
    rw [← Nat.cast_sum]; exact_mod_cast hy
  have hxp : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hyp : 0 ≤ ∑ i, (y i : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

theorem slack_parameters :
    let w := 11
    let β := 20
    let θ := 21
    let γ := 215
    β < θ ∧ 10*θ < γ ∧ (w-1)*β < γ ∧ γ+1 < w*β ∧
      (2*w-1)*β+2 < 2*γ ∧ 10*β+1 < γ := by decide

theorem unchanged_old_count_impossible_w10 (β θ γ : ℕ)
    (h : β ≤ θ) (h1 : 10*θ < γ) (h4 : γ+1 < 10*β) : False := by omega

#print axioms slack_parameters
#print axioms unchanged_old_count_impossible_w10
#print axioms geom_budget
#print axioms prefix_budget
#print axioms reset_budget
#print axioms nine_label_kernel
end Erdos881.StageBudget
