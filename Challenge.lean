module public import Mathlib

/-! # Erdős Problem 881 at order 12: the answer is no

Order-12 analogue of Guillabert–Camelo, arXiv:2612.07791, Thm 1.1 / Cor 1.2
(their order is 17; this scaffold targets 12 — see `research/FEASIBILITY.md`
for the exact feasibility computation and the one unproved lemma it needs).

Let ‘A‘ be an additive basis of order ‘k‘ that is minimal: if ‘B ⊆ A‘ is
infinite, then ‘A \ B‘ is not a basis of order ‘k‘. The question asks whether
there must exist an infinite ‘B ⊆ A‘ such that ‘A \ B‘ is a basis of order
‘k + 1‘ (https://www.erdosproblems.com/881). "Basis" means asymptotic basis:
every sufficiently large natural number is a sum of exactly ‘k‘ elements,
repetition allowed. This is the reading of ‘Erdos881.erdos_881‘ in Formal
Conjectures.
-/

@[expose] public section

open Filter

namespace Erdos881K12

/-- ‘A‘ is an asymptotic additive basis of order ‘k‘: every sufficiently large
natural number is a sum of exactly ‘k‘ elements of ‘A‘, repetition allowed. -/
def IsAsymptoticAddBasisOfOrder (A : Set Nat) (k : Nat) : Prop :=
  ∀ᶠ n in atTop, ∃ f : Fin k → Nat, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

/-- ‘A‘ is an asymptotic additive basis of order ‘k‘, and ‘A \ B‘ is not one
for any infinite ‘B ⊆ A‘. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : Nat) (A : Set Nat) : Prop :=
  IsAsymptoticAddBasisOfOrder A k ∧
    ∀ ⦃B : Set Nat⦄, B ⊆ A → B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) k

/-- The answer to Erdős Problem 881 is no. -/
theorem erdos_881_disproof :
    ¬ ∀ (k : Nat) (A : Set Nat), IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set Nat), B ⊆ A ∧ B.Infinite ∧
        IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  sorry

/-- The counterexample has order ‘12‘ and contains ‘0‘, so it also answers
the question with "a sum of at most ‘k‘ elements" in place of "a sum of
exactly ‘k‘ elements". -/
theorem erdos_881_counterexample_12 :
    ∃ A : Set Nat, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder 12 A ∧
      ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) 13 := by
  sorry

end Erdos881K12

end
