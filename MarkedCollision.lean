module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Erdos881.MarkedCollision

/-- Two padded five-slot codes cannot give a nonzero constant signed
difference on all ten labels of a proposed representation. -/
theorem ten_label_minor {L : Type*} (sel : Fin 10 → L)
    (a : L → ℤ) (x y : L → ℕ) (o : L)
    (ha : ∀ i, a (sel i) = 1) (ho : a o = 1)
    (hx : ∑ i, x (sel i) ≤ 5) (hy : ∑ i, y (sel i) ≤ 5)
    (hne : x o ≠ y o) :
    ∃ i, a o * ((x (sel i) : ℤ) - (y (sel i) : ℤ)) ≠
      a (sel i) * ((x o : ℤ) - (y o : ℤ)) := by
  classical
  by_contra hh
  push Not at hh
  have he : (∑ i, (x (sel i) : ℤ)) - (∑ i, (y (sel i) : ℤ)) =
      10 * ((x o : ℤ) - (y o : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    have hd (i : Fin 10) : (x (sel i) : ℤ) - (y (sel i) : ℤ) =
        (x o : ℤ) - (y o : ℤ) := by simpa only [ha i, ho, one_mul] using hh i
    simp [hd]
    ring
  have hx' : (∑ i, (x (sel i) : ℤ)) ≤ 5 := by
    rw [← Nat.cast_sum]; exact_mod_cast hx
  have hy' : (∑ i, (y (sel i) : ℤ)) ≤ 5 := by
    rw [← Nat.cast_sum]; exact_mod_cast hy
  have hxp : 0 ≤ ∑ i, (x (sel i) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hyp : 0 ≤ ∑ i, (y (sel i) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

/-- Marked codes have one of ten prescribed slots, so the count has power nine. -/
theorem marked_codes_card {A : Type*} [Fintype A] [DecidableEq A] (o : A) :
    (Finset.univ.filter (fun f : Fin 10 → A => ∃ i, f i = o)).card ≤
      10 * (Fintype.card A)^9 := by
  classical
  let fill : Fin 10 × (Fin 9 → A) → (Fin 10 → A) := fun v => v.1.insertNth o v.2
  let codes : Finset (Fin 10 → A) := Finset.univ.filter (fun f => ∃ i, f i = o)
  have hsub : codes ⊆ Finset.univ.image fill := by
    intro f hf
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hf).2
    apply Finset.mem_image.mpr
    refine ⟨(i, i.removeNth f), Finset.mem_univ _, ?_⟩
    exact Fin.insertNth_eq_iff.mpr ⟨hi.symm, rfl⟩
  change codes.card ≤ _
  calc
    codes.card ≤ (Finset.univ.image fill).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 10 × (Fin 9 → A))).card := Finset.card_image_le
    _ = _ := by simp

/-- A planting group of eight still cannot be the signed constant kernel
of two five-slot codes. -/
theorem eight_label_kernel (x y : Fin 8 → ℕ)
    (hx : ∑ i, x i ≤ 5) (hy : ∑ i, y i ≤ 5)
    (d : ℤ) (hd : ∀ i, (x i : ℤ) - (y i : ℤ) = d) : d = 0 := by
  have he : (∑ i, (x i : ℤ)) - (∑ i, (y i : ℤ)) = 8*d := by
    rw [← Finset.sum_sub_distrib]
    simp [hd]
  have hx' : (∑ i, (x i : ℤ)) ≤ 5 := by rw [← Nat.cast_sum]; exact_mod_cast hx
  have hy' : (∑ i, (y i : ℤ)) ≤ 5 := by rw [← Nat.cast_sum]; exact_mod_cast hy
  have hxp : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hyp : 0 ≤ ∑ i, (y i : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

theorem localized_parameters :
    let w := 10
    let β := 40
    let θ := 41
    let γ := 390
    β < θ ∧ (w-1)*β < γ ∧ γ+1 < w*β ∧
     (2*w-1)*β+2 < 2*γ ∧ w*β+9*θ+1 < 2*γ ∧ 9*β+1 < γ := by decide

/-- With all other choices fixed, a nonzero minor gives at most one pair. -/
theorem two_variable_fiber_unique {K : Type*} [Field K]
    (a b c d x y X Y : K) (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x + b*y = a*X + b*Y) (h₂ : c*x + d*y = c*X + d*Y) :
    x = X ∧ y = Y := by
  have hx : (a*d-b*c)*(x-X) = 0 := by linear_combination d*h₁-b*h₂
  have hy : (a*d-b*c)*(y-Y) = 0 := by linear_combination a*h₂-c*h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩

theorem localized_w9_margin_impossible (β θ γ : ℕ)
    (ht : β ≤ θ) (hcover : γ+1 < 9*β) (hmarked : 9*β+9*θ+1 < 2*γ) :
    False := by omega

#print axioms two_variable_fiber_unique
#print axioms localized_w9_margin_impossible
#print axioms ten_label_minor
#print axioms marked_codes_card
#print axioms eight_label_kernel
#print axioms localized_parameters
end Erdos881.MarkedCollision
