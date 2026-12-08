module import Mathlib

/-! # Erdős 881 at order 12 — solution skeleton (NOT proved)

Target: Guillabert–Camelo's residue-trap construction (arXiv:2612.07791)
re-run at w = 11 (13-fold sums, 12 labels, Λ = 2^64, L = 64, a = 6).

Proof plan (see `research/FEASIBILITY.md` for the full backwards skeleton):
  1. Prove `old_card_tight`: the stage machinery adds at most 16(L+1)·64^j
     new quotients at level j. This is the ONE new lemma; its counting half
     (`total_bound`) is proved in `Feasibility.lean`.
  2. Re-run §§3–7 of the paper at w = 11, re-checking every (N1)–(N8)
     constant. The argument is w-generic except for the explicit numbers.
  3. Fork max-otc/crx-erdos-881 (sorry-free w = 16 development) and
     re-parameterize w = 16 → 11. Scale unknown until the fork is inspected.

Everything below is sorry-marked. Do NOT present any of it as proved.
-/

import Erdos881K12.Challenge

namespace Erdos881K12

/-- The order-12 counterexample, from the residue trap. -/
theorem erdos_881_counterexample_12_proof :
    ∃ A : Set Nat, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder 12 A ∧
      ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) 13 := by
  sorry

/-- The negation of the question, from the order-12 counterexample. -/
theorem erdos_881_disproof_proof :
    ¬ ∀ (k : Nat) (A : Set Nat), IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set Nat), B ⊆ A ∧ B.Infinite ∧
        IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  sorry

end Erdos881K12
