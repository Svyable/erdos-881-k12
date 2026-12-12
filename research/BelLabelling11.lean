import Mathlib.Tactic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Erdős 881 at k = 12 — H1: BEL bad events B1–B4 over the real labelling space (w = 11)

Status: **the four bad-event counts of Prop 4.2, formalized over the actual
labelling space `Ω = Fintype.piFinset J`, `J : Lab11 K → Finset ℕ`,
`Lab11 K = (Fin 10 × Fin K) ⊕ Fin K` (10 rows of K small labels + K big
labels, `|Lab11 K| = 11K`). k = 12 is NOT proved.** This discharges the
"OPEN: B1–B4 over the real labelling space" item of `research/BEL-H7.md` §4.
`bel_abstract_w11` assembles B1–B4 with numeric hypotheses (n1)–(n6)
into the full Prop 4.2 phase statement at w = 11 (V with `#V ≤ 11K`,
B5 preserved, ForbFree11, Bad shrink `A * #Bad ≤ #U`, `IsSum11 V u` off
Bad), and `LEV_iterate_phase` iterates a phase N times (H2 core).
What remains open after this file: discharging (n1)–(n6) + the hcand
geometry at the actual level parameters, the LEV level statement
(65 phases, Bad emptying), then LOW/PLANT/stage assembly.
Nothing here is submission-ready (publication gate: full unconditional proof).

Provenance / attribution: the counting architecture (LabelCount primitives
L1–L5 and the Core_BEL event counts) is adapted from
`max-otc/crx-erdos-881` (`Erdos881/LabelCount.lean`, `Erdos881/Core_BEL.lean`),
Apache License 2.0, inspected via the GitHub API only (flagged repo not
cloned), and re-parameterized from w = 16 (`Fin 15` rows, 16 labels,
`N = K^15`) to w = 11 (`Fin 10` rows, 11 labels, `N = K^10`). Every
statement below is re-checked by Lean in this repo; no fork code is imported.

The four events, with `D ≤ #(J l)` for every label `l` (in the phase,
`D = E = 2^(64j)/128`, `|J_s|, |J_b| ≥ E`):

* **B1** `bel_bad_B5_w11`: labellings breaking B5 via a pair of 5-fold
  atom sums with differing label multiplicities:
  `#Bad * D ≤ (#Old + 11K + 1)^10 * #Ω`. With (N1)
  `8*(o + 11K + 1)^10 ≤ E ≤ D` this is `#Bad ≤ #Ω/8`.
* **B2** `bel_sum_coll`: first moment of collisions between the
  `N = K^10` small-label selection sums:
  `(∑ z ∈ Ω, bcoll z) * D ≤ K^20 * #Ω` (Markov at `N/4` + (N2)
  `32K^10 ≤ E` gives the `1/8` bound; Markov is `bel_markov`).
* **B3** `bel_sum_cong`: first moment of congruent selection pairs:
  `(∑ z ∈ Ω, bcong q' z) * D ≤ (K^10 * D + K^20 * c) * #Ω`, where `c`
  bounds each residue class in a small-label set (phase: `c = 2E/1024 + 1`).
* **B4** two halves. `bel_miss_total` (P_m): big labels avoiding a
  candidate set with `K^10 ≤ 2*|Cand|` (`bel_cand_card`, from
  B2/B3-good labellings): `#Bad * (K * K^10) ≤ 2 * #Jb * #Ω`, i.e. (N4)
  `32ν|Jb| ≤ K^11` gives `≤ #Ω/(16ν)`. `bel_rs_card` (P_h/P_t):
  spoiled representations, two independent linear forms / 2×2 minor:
  `#Bad * D^2 ≤ K^11 * (11 * ((#G + 11K + 1)^10 * #X)) * #Ω`, i.e. (N5)
  gives `≤ #Ω/(32ν)` per target set `X = H` resp. `T`.

`bel_exists_good_labelling_w11` then combines any four bad sets each
`≤ #Ω/8` into a good labelling. `lev_level_bound_w11` /
`lev_cumulative_bound_w11` are the H2 (LEV) counting iteration consuming
the per-phase `|V| ≤ 11K`: 65 phases add `≤ 715K` per level, and the
cumulative per-level allowance `717*64^j` sums to `≤ 729*64^t` — strictly
inside the `1700*64^t` invariant of `OldCardTight.lean`/`BelH7.lean`.
-/

open Finset

namespace Bel11

/-- Value of an atom: `none` is padding (0), `some (inl x)` is an old/ground
    element `x`, `some (inr l)` is the label value `val l`. -/
def atomVal {ι : Type*} {G : Finset ℕ} (val : ι → ℕ) : Option (G ⊕ ι) → ℕ
  | none => 0
  | some (Sum.inl x) => (x : ℕ)
  | some (Sum.inr l) => val l


open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Finset ℕ)

/-- L1: a linear form with a nonzero coefficient at `a` takes a given value rarely. -/
theorem card_linear_mul_le (α : ι → ℤ) {a : ι} (ha : α a ≠ 0) (τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = τ} * #(J a) ≤ #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 a p.2) ?_ ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
    have hz := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    have hz' := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → z i = z' i := fun i hi => by simpa [hi] using congrFun heq i
    have ht : t = t' := by simpa using congrFun heq a
    have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z' i : ℤ) :=
      sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a)] at hz hz'
    have hmul : α a * (z a : ℤ) = α a * (z' a : ℤ) := by linarith
    have hza : z a = z' a := by exact_mod_cast mul_left_cancel₀ ha hmul
    have hzz : z = z' := funext fun i => by
      by_cases hi : i = a
      · rw [hi]; exact hza
      · exact hoff i hi
    rw [hzz, ht]

/-- L2: two independent linear forms. -/
theorem card_two_linear_mul_le (α β : ι → ℤ) {a b : ι} (hdet : α a * β b - α b * β a ≠ 0)
    (σ τ : ℤ) :
    #{z ∈ Fintype.piFinset J | ∑ i, α i * (z i : ℤ) = σ ∧ ∑ i, β i * (z i : ℤ) = τ} *
      (#(J a) * #(J b)) ≤ #(Fintype.piFinset J) := by
  have hab : a ≠ b := by
    rintro rfl
    exact hdet (by ring)
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun p => Function.update (Function.update p.1 a p.2.1) b p.2.2) ?_ ?_
  · rintro ⟨z, t, u⟩ h
    have h' := mem_product.mp (mem_coe.mp h)
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    have htu := mem_product.mp h'.2
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_)
    by_cases hib : i = b
    · subst hib
      simpa using htu.2
    · by_cases hia : i = a
      · subst hia
        simpa [hib] using htu.1
      · simpa [hia, hib] using hz i
  · rintro ⟨z, t, u⟩ h ⟨z', t', u'⟩ h' heq
    obtain ⟨hz1, hz2⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    obtain ⟨hz1', hz2'⟩ := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
    have hoff : ∀ i, i ≠ a → i ≠ b → z i = z' i := fun i hia hib => by
      simpa [hia, hib] using congrFun heq i
    have hu : u = u' := by simpa using congrFun heq b
    have ht : t = t' := by simpa [hab] using congrFun heq a
    have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    have hrest : ∀ γ : ι → ℤ, ∑ i ∈ (univ.erase a).erase b, γ i * (z i : ℤ) =
        ∑ i ∈ (univ.erase a).erase b, γ i * (z' i : ℤ) := fun γ =>
      sum_congr rfl fun i hi => by
        rw [hoff i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
    rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase _ _ hbm] at hz1 hz2 hz1' hz2'
    have e1 := hrest α
    have e2 := hrest β
    set x : ℤ := (z a : ℤ) - z' a with hx
    set y : ℤ := (z b : ℤ) - z' b with hy
    have f1 : α a * x + α b * y = 0 := by rw [hx, hy]; linarith
    have f2 : β a * x + β b * y = 0 := by rw [hx, hy]; linarith
    have hx0 : x = 0 := by
      have : (α a * β b - α b * β a) * x = 0 := by linear_combination β b * f1 - α b * f2
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hy0 : y = 0 := by
      have : (α a * β b - α b * β a) * y = 0 := by linear_combination α a * f2 - β a * f1
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hza : z a = z' a := by
      have : (z a : ℤ) = z' a := by linarith
      exact_mod_cast this
    have hzb : z b = z' b := by
      have : (z b : ℤ) = z' b := by linarith
      exact_mod_cast this
    have hzz : z = z' := funext fun i => by
      by_cases hia : i = a
      · rw [hia]; exact hza
      · by_cases hib : i = b
        · rw [hib]; exact hzb
        · exact hoff i hia hib
    rw [hzz, ht, hu]

/-- L3: a form with coefficient `±1` at `a`, modulo `q'`. -/
theorem card_congr_mul_le (α : ι → ℤ) {a : ι} (ha : α a = 1 ∨ α a = -1) (q' c : ℕ) (r : ℤ)
    (hc : ∀ t₀ : ℕ, #((J a).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} * #(J a) ≤
      c * #(Fintype.piFinset J) := by
  rw [← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun p => Function.update p.1 a p.2) ?_ c ?_
  · rintro ⟨z, t⟩ h
    have h' := mem_product.mp h
    have hz := Fintype.mem_piFinset.mp (mem_filter.mp h'.1).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = a
    · subst hi
      simpa using h'.2
    · simpa [hi] using hz i
  · intro w _
    rcases eq_empty_or_nonempty
      {p ∈ ({z ∈ Fintype.piFinset J | (q' : ℤ) ∣ ∑ i, α i * (z i : ℤ) - r} ×ˢ J a) |
        Function.update p.1 a p.2 = w} with h0 | ⟨⟨z₀, t₀⟩, h₀⟩
    · rw [h0]; simp
    · refine le_trans (card_le_card_of_injOn (fun p => p.1 a) ?_ ?_) (hc (z₀ a))
      · rintro ⟨z, t⟩ h
        obtain ⟨hp, hw⟩ := mem_filter.mp (mem_coe.mp h)
        obtain ⟨hp₀, hw₀⟩ := mem_filter.mp h₀
        obtain ⟨hzJ, hzd⟩ := mem_filter.mp (mem_product.mp hp).1
        have hzd₀ := (mem_filter.mp (mem_product.mp hp₀).1).2
        have hoff : ∀ i, i ≠ a → z i = z₀ i := fun i hi => by
          simpa [hi] using congrFun (hw.trans hw₀.symm) i
        refine mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mp hzJ a, ?_⟩)
        have hrest : ∑ i ∈ univ.erase a, α i * (z i : ℤ) = ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) :=
          sum_congr rfl fun i hi => by rw [hoff i (ne_of_mem_erase hi)]
        rw [← add_sum_erase univ _ (mem_univ a)] at hzd hzd₀
        have hd : (q' : ℤ) ∣ α a * ((z a : ℤ) - z₀ a) := by
          have := dvd_sub hzd hzd₀
          rw [hrest] at this
          have e : α a * ((z a : ℤ) - z₀ a) =
              α a * (z a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r -
                (α a * (z₀ a : ℤ) + ∑ i ∈ univ.erase a, α i * (z₀ i : ℤ) - r) := by ring
          rw [e]; exact this
        rcases ha with h1 | h1
        · simpa [h1] using hd
        · rw [h1, neg_one_mul] at hd
          exact (dvd_neg).mp hd
      · rintro ⟨z, t⟩ h ⟨z', t'⟩ h' heq
        have hw := (mem_filter.mp (mem_coe.mp h)).2
        have hw' := (mem_filter.mp (mem_coe.mp h')).2
        have hupd : Function.update z a t = Function.update z' a t' := hw.trans hw'.symm
        have ht : t = t' := by simpa using congrFun hupd a
        have hzz : z = z' := funext fun i => by
          by_cases hi : i = a
          · rw [hi]; exact heq
          · simpa [hi] using congrFun hupd i
        rw [hzz, ht]

/-- L4 (Bernoulli), with `D = J - c`. -/
theorem pow_mul_le_pow_succ (D c K : ℕ) : D ^ K * (D + c + K * c) ≤ (D + c) ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : D * (D + c + (K + 1) * c) ≤ (D + c) * (D + c + K * c) := by
      have : (D + c) * (D + c + K * c) = D * (D + c + (K + 1) * c) + (c * c + K * c * c) := by ring
      omega
    calc D ^ (K + 1) * (D + c + (K + 1) * c) = D ^ K * (D * (D + c + (K + 1) * c)) := by ring
      _ ≤ D ^ K * ((D + c) * (D + c + K * c)) := Nat.mul_le_mul_left _ h1
      _ = (D + c) * (D ^ K * (D + c + K * c)) := by ring
      _ ≤ (D + c) * (D + c) ^ (K + 1) := Nat.mul_le_mul_left _ ih
      _ = (D + c) ^ (K + 1 + 1) := by ring

/-- L4, second part: functions into `Jb` that avoid `C`. -/
theorem card_avoid {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} = (#Jb - #C) ^ K := by
  have : {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} =
      Fintype.piFinset (fun _ : Fin K => Jb \ C) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, mem_sdiff]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset hC]

/-- L5 (choice): at most seven bad sets, each at most an eighth, do not cover. -/
theorem exists_good {β κ : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (I : Finset κ) (hI : #I ≤ 7) (Bad : κ → Finset β) (hBad : ∀ i ∈ I, 8 * #(Bad i) ≤ #Ω) :
    ∃ z ∈ Ω, ∀ i ∈ I, z ∉ Bad i := by
  by_contra hcon
  push Not at hcon
  have hsub : Ω ⊆ I.biUnion Bad := fun z hz => by
    obtain ⟨i, hi, hb⟩ := hcon z hz
    exact mem_biUnion.mpr ⟨i, hi, hb⟩
  have h1 : #Ω ≤ ∑ i ∈ I, #(Bad i) := (card_le_card hsub).trans card_biUnion_le
  have h2 : 8 * ∑ i ∈ I, #(Bad i) ≤ #I * #Ω := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hBad
  have h3 : 0 < #Ω := card_pos.mpr hΩ
  have h4 : #I * #Ω ≤ 7 * #Ω := Nat.mul_le_mul_right _ hI
  omega


/-! ## Generic counting -/

theorem bel_markov {β : Type*} (Ω : Finset β) (f : β → ℕ) (M : ℕ) :
    #{z ∈ Ω | M ≤ f z} * M ≤ ∑ z ∈ Ω, f z :=
  calc #{z ∈ Ω | M ≤ f z} * M = ∑ z ∈ {z ∈ Ω | M ≤ f z}, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ {z ∈ Ω | M ≤ f z}, f z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Ω, f z := sum_le_sum_of_subset (filter_subset _ _)

theorem bel_union_bound {β γ : Type*} [Fintype γ] (Ω Bad : Finset β) (P : γ → β → Prop)
    (hBad : ∀ z ∈ Bad, z ∈ Ω ∧ ∃ i, P i z) (N D : ℕ)
    (hP : ∀ i, ∀ S : Finset β, (∀ z ∈ S, z ∈ Ω ∧ P i z) → #S * D ≤ N) :
    #Bad * D ≤ Fintype.card γ * N := by
  classical
  have h1 : Bad ⊆ (univ : Finset γ).biUnion fun i => Bad.filter (P i) := fun z hz => by
    obtain ⟨-, i, hi⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hz, hi⟩⟩
  calc #Bad * D ≤ (∑ i : γ, #(Bad.filter (P i))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ i : γ, #(Bad.filter (P i)) * D := sum_mul _ _ _
    _ ≤ ∑ _i : γ, N := sum_le_sum fun i _ => hP i _ fun z hz =>
        ⟨(hBad z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    _ = Fintype.card γ * N := by rw [sum_const, card_univ, smul_eq_mul]

theorem bel_sum_count_mul_le {β γ : Type*} [Fintype γ] (Ω : Finset β) (P : β → γ → Prop)
    [∀ z i, Decidable (P z i)] (D : ℕ) (N : γ → ℕ) (h : ∀ i, #{z ∈ Ω | P z i} * D ≤ N i) :
    (∑ z ∈ Ω, #{i | P z i}) * D ≤ ∑ i, N i := by
  have hs : ∑ z ∈ Ω, #{i | P z i} = ∑ i, #{z ∈ Ω | P z i} := by
    simp only [card_filter]
    exact sum_comm
  rw [hs, sum_mul]
  exact sum_le_sum fun i _ => h i

theorem bel_card_le_image_add {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    #S ≤ #(S.image f) + #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  classical
  have hrep : ∀ v, v ∈ S.image f → ∃ a, a ∈ S ∧ f a = v := fun v hv => by
    obtain ⟨a, ha, hv⟩ := mem_image.mp hv
    exact ⟨a, ha, hv⟩
  have hne : ∀ v : β, ∃ a : Option α, v ∈ S.image f → ∃ a', a = some a' ∧ a' ∈ S ∧ f a' = v := by
    intro v
    by_cases hv : v ∈ S.image f
    · obtain ⟨a, ha, hf⟩ := hrep v hv
      exact ⟨some a, fun _ => ⟨a, rfl, ha, hf⟩⟩
    · exact ⟨none, fun h => absurd h hv⟩
  choose g hg using hne
  have hg' : ∀ a ∈ S, ∃ a', g (f a) = some a' ∧ a' ∈ S ∧ f a' = f a := fun a ha =>
    hg (f a) (mem_image_of_mem f ha)
  refine (card_le_card_of_injOn (t := (S.image f).disjSum
    {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2})
    (fun a => if g (f a) = some a then Sum.inl (f a) else Sum.inr (a, (g (f a)).getD a))
    ?_ ?_).trans_eq (card_disjSum _ _)
  · intro a ha
    have haS : a ∈ S := mem_coe.mp ha
    obtain ⟨a', h1, h2, h3⟩ := hg' a haS
    refine mem_coe.mpr ?_
    by_cases h : g (f a) = some a
    · simp only [h, if_true]
      exact inl_mem_disjSum.mpr (mem_image_of_mem f haS)
    · simp only [h, if_false]
      refine inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, ?_⟩, ?_, ?_⟩)
      · simpa [h1] using h2
      · intro hEq
        apply h
        rw [h1] at hEq ⊢
        simp only [Option.getD_some] at hEq
        rw [← hEq]
      · simpa [h1] using h3.symm
  · intro a ha b hb hab
    by_cases h : g (f a) = some a
    · by_cases h' : g (f b) = some b
      · simp only [h, h', if_true, Sum.inl.injEq] at hab
        rw [hab] at h
        exact Option.some.inj (h.symm.trans h')
      · simp [h, h'] at hab
    · by_cases h' : g (f b) = some b
      · simp [h, h'] at hab
      · simp only [h, h', if_false, Sum.inr.injEq, Prod.mk.injEq] at hab
        exact hab.1

theorem bel_exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-! ## Linear forms -/

lemma bel_sum_label {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (g : κ → ι)
    (z : ι → ℤ) : ∑ i, z (g i) = ∑ l, (#{i | g i = l} : ℤ) * z l := by
  have h : ∀ i, z (g i) = ∑ l, if g i = l then z l else 0 := fun i => by simp
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

lemma bel_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

lemma bel_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => bel_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

lemma bel_ind_le (x : Option (Old ⊕ ι)) :
    (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
  rcases x with _ | (x | l0) <;> simp

lemma bel_ind_eq (x : Option (Old ⊕ ι))
    (h : (∑ l, if x = some (Sum.inr l) then 1 else 0) = 1) : ∃ l, x = some (Sum.inr l) := by
  rcases x with _ | (x | l0)
  · simp at h
  · simp at h
  · exact ⟨l0, rfl⟩

lemma bel_cnt_sum {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
  simp only [card_filter]
  exact sum_comm

/-- Event 1: the codes that break B5. -/
theorem bel_bad_B5 (J : ι → Finset ℕ) {D : ℕ} (hD : ∀ l, D ≤ #(J l)) {Q : ℕ} (hQ : 0 < Q)
    (Bad : Finset (ι → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧ ∃ p p' : Fin 5 → Option (Old ⊕ ι),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i)) :
    #Bad * D ≤ (#Old + Fintype.card ι + 1) ^ 10 * #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) =
      (#Old + Fintype.card ι + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 5 → Option (Old ⊕ ι)) × (Fin 5 → Option (Old ⊕ ι))) z =>
      (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (c.1 i) = ∑ i, atomVal (fun l => Q * z l) (c.2 i))
    (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, p, p', h2⟩ := hBad z hz
    exact ⟨h1, (p, p'), h2⟩
  · rintro ⟨p, p'⟩ S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    obtain ⟨l, hl⟩ := (hS z₀ hz₀).2.1
    simp only at hl
    refine (Nat.mul_le_mul ?_ (hD l)).trans (card_linear_mul_le J
      (fun l => (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
        (#{i | p' i = some (Sum.inr l)} : ℤ))) (a := l) ?_
      ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) - (∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hz1, -, hz2⟩ := hS z hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      simp only at hz2
      rw [bel_atomVal_sum (fun l => Q * z l) p, bel_atomVal_sum (fun l => Q * z l) p'] at hz2
      have e : ((∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) =
          ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add, hz2]
      have e2 : ∑ l, (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
          (#{i | p' i = some (Sum.inr l)} : ℤ)) * (z l : ℤ) =
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) -
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e2]
      linarith
    · have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      refine mul_ne_zero hQ' (sub_ne_zero.mpr ?_)
      exact_mod_cast hl

end atoms

/-! ## Labels of one phase -/

/-- Labels: `10` rows of `K` small ones and `K` big ones. -/
abbrev Lab11 (K : ℕ) : Type := (Fin 10 × Fin K) ⊕ Fin K

/-- The sum of a choice of small labels. -/
def ysum {K : ℕ} (y : Fin 10 × Fin K → ℕ) (ρ : Fin 10 → Fin K) : ℕ := ∑ r, y (r, ρ r)

/-- The eleven labels of a representation. -/
def rsLab {K : ℕ} (ρ : Fin 10 → Fin K) (a : Fin K) : Option (Fin 10) → Lab11 K
  | none => Sum.inr a
  | some r => Sum.inl (r, ρ r)

lemma rsLab_injective {K : ℕ} (ρ : Fin 10 → Fin K) (a : Fin K) :
    Function.Injective (rsLab ρ a) := by
  rintro (_ | r) (_ | r') h
  · rfl
  · simp [rsLab] at h
  · simp [rsLab] at h
  · simp only [rsLab, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- Number of collisions between sums. -/
def bcoll {K : ℕ} (y : Fin 10 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 10 → Fin K) × (Fin 10 → Fin K) | p.1 ≠ p.2 ∧ ysum y p.1 = ysum y p.2}

/-- Number of congruent pairs of sums. -/
def bcong {K : ℕ} (q' : ℕ) (y : Fin 10 × Fin K → ℕ) : ℕ :=
  #{p : (Fin 10 → Fin K) × (Fin 10 → Fin K) | (q' : ℤ) ∣ (ysum y p.1 : ℤ) - (ysum y p.2 : ℤ)}

/-- Big values that complete a choice of small labels to `u`. -/
def bcand {K : ℕ} (Jb : Finset ℕ) (u : ℕ) (y : Fin 10 × Fin K → ℕ) : Finset ℕ :=
  {w ∈ Jb | ∃ ρ : Fin 10 → Fin K, w + ysum y ρ = u}

/-- The form `ysum ρ - ysum ρ'`. -/
def pairForm {K : ℕ} (ρ ρ' : Fin 10 → Fin K) (l : Lab11 K) : ℤ :=
  (#{r : Fin 10 | (Sum.inl (r, ρ r) : Lab11 K) = l} : ℤ) -
    (#{r : Fin 10 | (Sum.inl (r, ρ' r) : Lab11 K) = l} : ℤ)

lemma ysum_sub_eq {K : ℕ} (z : Lab11 K → ℕ) (ρ ρ' : Fin 10 → Fin K) :
    (ysum (fun q => z (Sum.inl q)) ρ : ℤ) - (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ l, pairForm ρ ρ' l * (z l : ℤ) := by
  have h1 := bel_sum_label (fun r : Fin 10 => (Sum.inl (r, ρ r) : Lab11 K)) (fun l => (z l : ℤ))
  have h2 := bel_sum_label (fun r : Fin 10 => (Sum.inl (r, ρ' r) : Lab11 K)) (fun l => (z l : ℤ))
  have h3 : ∑ l, pairForm ρ ρ' l * (z l : ℤ) =
      ∑ l, (#{r : Fin 10 | (Sum.inl (r, ρ r) : Lab11 K) = l} : ℤ) * (z l : ℤ) -
      ∑ l, (#{r : Fin 10 | (Sum.inl (r, ρ' r) : Lab11 K) = l} : ℤ) * (z l : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [pairForm, sub_mul]
  have e1 : (ysum (fun q => z (Sum.inl q)) ρ : ℤ) = ∑ r : Fin 10, (z (Sum.inl (r, ρ r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  have e2 : (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ r : Fin 10, (z (Sum.inl (r, ρ' r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  rw [h3, e1, e2, ← h1, ← h2]

lemma pairForm_coeff {K : ℕ} {ρ ρ' : Fin 10 → Fin K} {r0 : Fin 10} (h : ρ r0 ≠ ρ' r0) :
    pairForm ρ ρ' (Sum.inl (r0, ρ r0)) = 1 := by
  have h1 : #{r : Fin 10 | (Sum.inl (r, ρ r) : Lab11 K) = Sum.inl (r0, ρ r0)} = 1 := by
    rw [card_eq_one]
    refine ⟨r0, ?_⟩
    ext r
    simp only [mem_filter, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have h2 : #{r : Fin 10 | (Sum.inl (r, ρ' r) : Lab11 K) = Sum.inl (r0, ρ r0)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r _ hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, h3⟩ := hr
    exact h h3.symm
  rw [pairForm, h1, h2]
  norm_num

lemma bel_card_choices (K : ℕ) : Fintype.card (Fin 10 → Fin K) = K ^ 10 := by
  simp only [Fintype.card_fun, Fintype.card_fin]

lemma bel_card_pairs (K : ℕ) :
    Fintype.card ((Fin 10 → Fin K) × (Fin 10 → Fin K)) = K ^ 20 := by
  rw [Fintype.card_prod, bel_card_choices, ← pow_add]

lemma bel_card_lab (K : ℕ) : Fintype.card (Lab11 K) = 11 * K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Event 2: collisions, first moment. -/
theorem bel_sum_coll {K D : ℕ} (J : Lab11 K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) :
    (∑ z ∈ Fintype.piFinset J, bcoll fun q => z (Sum.inl q)) * D ≤
      K ^ 20 * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab11 K → ℕ) (p : (Fin 10 → Fin K) × (Fin 10 → Fin K)) => p.1 ≠ p.2 ∧
      ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2) D
    (fun _ => #(Fintype.piFinset J)) ?_
  · rw [sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · have h0 : {z ∈ Fintype.piFinset J | p.1 ≠ p.2 ∧
          ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2} = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact hz.1 hp
      rw [h0]
      simp
    · obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_linear_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0)) ?_ 0)
      · refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hz1, ?_⟩
        rw [← ysum_sub_eq, hz2.2, sub_self]
      · rw [pairForm_coeff hr0]
        exact one_ne_zero

/-- Event 3: congruent pairs, first moment. -/
theorem bel_sum_cong {K D c q' : ℕ} (J : Lab11 K → Finset ℕ) (hD : ∀ l, D ≤ #(J l))
    (hc : ∀ q, ∀ t₀ : ℕ,
      #((J (Sum.inl q)).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    (∑ z ∈ Fintype.piFinset J, bcong q' fun q => z (Sum.inl q)) * D ≤
      (K ^ 10 * D + K ^ 20 * c) * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab11 K → ℕ) (p : (Fin 10 → Fin K) × (Fin 10 → Fin K)) =>
      (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
        (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)) D
    (fun p => ((if p.1 = p.2 then D else 0) + c) * #(Fintype.piFinset J)) ?_
  · have hd : ∑ p : (Fin 10 → Fin K) × (Fin 10 → Fin K), (if p.1 = p.2 then D else 0) =
        K ^ 10 * D := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin 10 → Fin K, ∑ b : Fin 10 → Fin K, (if a = b then D else 0) = D :=
        fun a => by simp
      simp only [this]
      rw [sum_const, card_univ, bel_card_choices, smul_eq_mul]
    rw [← sum_mul, sum_add_distrib, hd, sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]
      calc #{z ∈ Fintype.piFinset J | (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
            (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)} * D
          ≤ #(Fintype.piFinset J) * D := Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ = D * #(Fintype.piFinset J) := Nat.mul_comm _ _
        _ ≤ (D + c) * #(Fintype.piFinset J) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · rw [if_neg hp, zero_add]
      obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_congr_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0))
          (Or.inl (pairForm_coeff hr0)) q' c 0 (hc _))
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      rw [sub_zero, ← ysum_sub_eq]
      exact hz2

lemma bel_nat1 {N e s im c co cand : ℕ} (h1 : e + s = N) (h2 : 4 * e < N) (h3 : s ≤ im + c)
    (h4 : c ≤ co) (h5 : 4 * co < N) (h6 : im ≤ cand) : N ≤ 2 * cand := by omega

lemma bel_nat2 {N e co : ℕ} (h : e * e ≤ co) (h2 : 16 * co < N * N) : 4 * e < N := by
  by_contra hcon
  have hcon' : N ≤ 4 * e := not_lt.mp hcon
  have h3 : N * N ≤ 4 * e * (4 * e) := Nat.mul_le_mul hcon' hcon'
  have h4 : 4 * e * (4 * e) = 16 * (e * e) := by ring
  have h5 : 16 * (e * e) ≤ 16 * co := Nat.mul_le_mul_left 16 h
  rw [h4] at h3
  exact absurd (h3.trans h5) (not_le.mpr h2)

/-- The candidates are many. -/
theorem bel_cand_card {K q' : ℕ} (y : Fin 10 × Fin K → ℕ) (Jb : Finset ℕ) (u : ℕ)
    (hle : ∀ ρ, ysum y ρ ≤ u)
    (hbad : ∀ ρ ρ', u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hcoll : 4 * bcoll y < K ^ 10) (hcong : 16 * bcong q' y < K ^ 20) :
    K ^ 10 ≤ 2 * #(bcand Jb u y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 10 → Fin K), ∀ ρ, ρ ∈ S ↔ u - ysum y ρ ∈ Jb :=
    ⟨univ.filter fun ρ => u - ysum y ρ ∈ Jb, fun ρ => by simp⟩
  have hN : #Sᶜ + #S = K ^ 10 := by
    rw [card_compl_add_card, bel_card_choices]
  have hE : #Sᶜ * #Sᶜ ≤ bcong q' y := by
    rw [← card_product, bcong]
    refine card_le_card fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_univ _, hbad _ _ ?_ ?_⟩
    · exact fun h => (mem_compl.mp h1) ((hS _).mpr h)
    · exact fun h => (mem_compl.mp h2) ((hS _).mpr h)
  have h4 : 4 * #Sᶜ < K ^ 10 := bel_nat2 hE (by rw [← pow_add]; exact hcong)
  have hS2 := bel_card_le_image_add S fun ρ => u - ysum y ρ
  have hc2 : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ u - ysum y p.1 = u - ysum y p.2} ≤ bcoll y := by
    rw [bcoll]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
    have h3 := hle p.1
    have h5 := hle p.2
    omega
  have him : #(S.image fun ρ => u - ysum y ρ) ≤ #(bcand Jb u y) := by
    refine card_le_card fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨(hS ρ).mp hρ, ρ, ?_⟩
    have h3 := hle ρ
    omega
  exact bel_nat1 hN h4 hS2 hc2 hcoll him

/-- Big labels miss a large candidate set rarely. -/
theorem bel_miss_card {K : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) {M : ℕ} (hM : M ≤ 2 * #C) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ C} * (K * M) ≤
      2 * #Jb * #Jb ^ K := by
  rw [card_avoid Jb C hC]
  have h1 := pow_mul_le_pow_succ (#Jb - #C) #C K
  rw [Nat.sub_add_cancel (card_le_card hC)] at h1
  calc (#Jb - #C) ^ K * (K * M) ≤ (#Jb - #C) ^ K * (K * (2 * #C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
    _ = 2 * ((#Jb - #C) ^ K * (K * #C)) := by ring
    _ ≤ 2 * ((#Jb - #C) ^ K * (#Jb + K * #C)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ ≤ 2 * #Jb ^ (K + 1) := Nat.mul_le_mul_left 2 h1
    _ = 2 * #Jb * #Jb ^ K := by ring

theorem bel_miss_total {K M : ℕ} (JY : Fin 10 × Fin K → Finset ℕ) (Jb : Finset ℕ)
    (Cand : (Fin 10 × Fin K → ℕ) → Finset ℕ) (hC : ∀ y, Cand y ⊆ Jb)
    (good : (Fin 10 × Fin K → ℕ) → Prop)
    (hgood : ∀ y ∈ Fintype.piFinset JY, good y → M ≤ 2 * #(Cand y))
    (Bad : Finset (Lab11 K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb) ∧
      good (fun q => z (Sum.inl q)) ∧ ∀ a, z (Sum.inr a) ∉ Cand fun q => z (Sum.inl q)) :
    #Bad * (K * M) ≤ 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 10 × Fin K → ℕ),
      F = (Fintype.piFinset JY).filter good := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 10 × Fin K → ℕ) → Finset (Fin K → ℕ),
      ∀ y, X y = {x ∈ Fintype.piFinset (fun _ : Fin K => Jb) | ∀ a, x a ∉ Cand y} :=
    ⟨_, fun _ => rfl⟩
  have h1 : #Bad ≤ ∑ y ∈ F, #(X y) := by
    have h2 : #Bad ≤ #(F.biUnion fun y => ({y} : Finset _) ×ˢ X y) := by
      refine card_le_card_of_injOn
        (fun z => ((fun q => z (Sum.inl q)), (fun a => z (Sum.inr a)))) ?_ ?_
      · intro z hz
        obtain ⟨hΩ, hg, hm⟩ := hBad z (mem_coe.mp hz)
        have hΩ' := Fintype.mem_piFinset.mp hΩ
        refine mem_coe.mpr (mem_biUnion.mpr ⟨fun q => z (Sum.inl q), ?_, ?_⟩)
        · rw [hF]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => hΩ' (Sum.inl q), hg⟩
        · refine mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩
          rw [hX]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => hΩ' (Sum.inr a), hm⟩
      · intro z _ z' _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        funext l
        rcases l with q | a
        · exact congrFun e1 q
        · exact congrFun e2 a
    refine h2.trans (card_biUnion_le.trans (le_of_eq ?_))
    refine sum_congr rfl fun y _ => ?_
    rw [card_product, card_singleton, one_mul]
  have h2 : ∀ y ∈ F, #(X y) * (K * M) ≤ 2 * #Jb * #Jb ^ K := fun y hy => by
    rw [hF] at hy
    rw [hX]
    exact bel_miss_card Jb _ (hC y) (hgood y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  have hΩ : #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) =
      #(Fintype.piFinset JY) * #Jb ^ K := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fintype.prod_sum_type]
    simp
  have hFle : #F ≤ #(Fintype.piFinset JY) := by
    rw [hF]
    exact card_filter_le _ _
  calc #Bad * (K * M) ≤ (∑ y ∈ F, #(X y)) * (K * M) := Nat.mul_le_mul_right _ h1
    _ = ∑ y ∈ F, #(X y) * (K * M) := sum_mul _ _ _
    _ ≤ ∑ _y ∈ F, 2 * #Jb * #Jb ^ K := sum_le_sum h2
    _ = #F * (2 * #Jb * #Jb ^ K) := by rw [sum_const, smul_eq_mul]
    _ ≤ #(Fintype.piFinset JY) * (2 * #Jb * #Jb ^ K) := Nat.mul_le_mul_right _ hFle
    _ = 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K => Jb)) := by
        rw [hΩ]; ring

/-! ## Spoiled representations -/

theorem bel_rs_card {K D : ℕ} (J : Lab11 K → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) (G X : Finset ℕ)
    (u : ℕ) (E : (Fin 10 → Option (G ⊕ Lab11 K)) → Prop)
    (hE : ∀ c', E c' → (∀ i, ∃ l, c' i = some (Sum.inr l)) → u ∉ X)
    (Bad : Finset (Lab11 K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ c : ((Fin 10 → Fin K) × Fin K) × Option (Fin 10) × (Fin 10 → Option (G ⊕ Lab11 K)) × X,
        E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) :
    #Bad * (D * D) ≤
      (K ^ 11 * (11 * ((#G + 11 * K + 1) ^ 10 * #X))) * #(Fintype.piFinset J) := by
  have hcard : Fintype.card (((Fin 10 → Fin K) × Fin K) × Option (Fin 10) ×
      (Fin 10 → Option (G ⊕ Lab11 K)) × X) =
      K ^ 11 * (11 * ((#G + 11 * K + 1) ^ 10 * #X)) := by
    have h1 : Fintype.card (Option (G ⊕ Lab11 K)) = #G + 11 * K + 1 := by
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab]
    have h2 : Fintype.card (Fin 10 → Option (G ⊕ Lab11 K)) = (#G + 11 * K + 1) ^ 10 := by
      rw [Fintype.card_fun, h1, Fintype.card_fin]
    have h3 : Fintype.card (Option (Fin 10)) = 11 := by
      rw [Fintype.card_option, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      bel_card_choices, h2, h3, Fintype.card_fin, Fintype.card_coe, pow_succ K 10]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : ((Fin 10 → Fin K) × Fin K) × Option (Fin 10) ×
      (Fin 10 → Option (G ⊕ Lab11 K)) × X) z => E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) hBad _ _ ?_
  rintro ⟨⟨ρ, a⟩, o0, c', h⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  -- the two forms
  obtain ⟨α, hα⟩ : ∃ α : Lab11 K → ℤ, ∀ l, α l = (#{o | rsLab ρ a o = l} : ℤ) := ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Lab11 K → ℕ, ∀ l, n l = #{i | c' i = some (Sum.inr l)} := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Lab11 K → ℤ, ∀ l, β l = (if rsLab ρ a o0 = l then 1 else 0) + (n l : ℤ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab11 K => 0) (c' i) := ⟨_, rfl⟩
  have hαsum : ∀ z : Lab11 K → ℤ, ∑ o, z (rsLab ρ a o) = ∑ l, α l * z l := fun z => by
    rw [bel_sum_label (rsLab ρ a) z]
    exact sum_congr rfl fun l _ => by rw [hα]
  have hβsum : ∀ z : Lab11 K → ℤ,
      ∑ l, β l * z l = z (rsLab ρ a o0) + ∑ l, (n l : ℤ) * z l := fun z => by
    have : ∀ l, β l * z l = (if rsLab ρ a o0 = l then z l else 0) + (n l : ℤ) * z l := fun l => by
      rw [hβ, add_mul, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib]
    simp
  have hform1 : ∀ z ∈ S, ∑ l, α l * (z l : ℤ) = (u : ℤ) := fun z hz => by
    rw [← hαsum fun l => (z l : ℤ), ← Nat.cast_sum, (hS z hz).2.2.1]
  have hform2 : ∀ z ∈ S, ∑ l, β l * (z l : ℤ) = ((h : ℕ) : ℤ) - (C : ℤ) := fun z hz => by
    have e := (hS z hz).2.2.2
    rw [bel_atomVal_sum, ← hC] at e
    have e' : ((z (rsLab ρ a o0) : ℕ) : ℤ) + ((C : ℤ) + ∑ l, (n l : ℤ) * (z l : ℤ)) =
        ((h : ℕ) : ℤ) := by
      rw [← e, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 2
      exact sum_congr rfl fun l _ => by rw [hn, Nat.cast_mul]
    rw [hβsum fun l => (z l : ℤ)]
    linarith
  have hαℓ : α (rsLab ρ a o0) = 1 := by
    rw [hα]
    have : #{o | rsLab ρ a o = rsLab ρ a o0} = 1 := by
      rw [card_eq_one]
      refine ⟨o0, ?_⟩
      ext o
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => rsLab_injective ρ a h, fun h => by rw [h]⟩
    rw [this]
    norm_num
  by_cases hb : ∃ b, α (rsLab ρ a o0) * β b - α b * β (rsLab ρ a o0) ≠ 0
  · obtain ⟨b, hb⟩ := hb
    refine (Nat.mul_le_mul ?_ (Nat.mul_le_mul (hD (rsLab ρ a o0)) (hD b))).trans
      (card_two_linear_mul_le J α β hb (u : ℤ) (((h : ℕ) : ℤ) - (C : ℤ)))
    exact card_le_card fun z hz =>
      mem_filter.mpr ⟨(hS z hz).1, hform1 z hz, hform2 z hz⟩
  · exfalso
    have hb' : ∀ b, β b = α b * β (rsLab ρ a o0) := fun b => by
      by_contra hne
      refine hb ⟨b, ?_⟩
      rw [hαℓ, one_mul]
      exact sub_ne_zero.mpr hne
    have hβℓ : (1 : ℤ) ≤ β (rsLab ρ a o0) := by
      rw [hβ, if_pos rfl]
      have : (0 : ℤ) ≤ (n (rsLab ρ a o0) : ℤ) := Int.natCast_nonneg _
      linarith
    have hα1 : ∑ l, α l = 11 := by
      have := hαsum fun _ => 1
      simp only [mul_one] at this
      rw [← this, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
      norm_num
    have hβ1 : ∑ l, β l = 1 + ((∑ l, n l : ℕ) : ℤ) := by
      have := hβsum fun _ => 1
      simp only [mul_one] at this
      rw [this, Nat.cast_sum]
    have hβ2 : ∑ l, β l = 11 * β (rsLab ρ a o0) := by
      rw [sum_congr rfl fun l _ => hb' l, ← sum_mul, hα1]
    have hn1 : ∑ l, n l = ∑ i, ∑ l, if c' i = some (Sum.inr l) then 1 else 0 := by
      rw [← bel_cnt_sum c']
      exact sum_congr rfl fun l _ => hn l
    have hn2 : ∑ l, n l ≤ 10 := by
      rw [hn1]
      refine (sum_le_sum fun i _ => bel_ind_le (c' i)).trans ?_
      simp
    have hn3 : ∑ l, n l = 10 := by
      have h3 : ((∑ l, n l : ℕ) : ℤ) ≤ 10 := by exact_mod_cast hn2
      have h4 : (10 : ℤ) ≤ ((∑ l, n l : ℕ) : ℤ) := by linarith
      have h5 : 10 ≤ ∑ l, n l := by exact_mod_cast h4
      exact le_antisymm hn2 h5
    have hβ3 : β (rsLab ρ a o0) = 1 := by
      have : (11 : ℤ) * β (rsLab ρ a o0) = 11 := by
        rw [← hβ2, hβ1, hn3]
        norm_num
      linarith
    have hall : ∀ i, ∃ l, c' i = some (Sum.inr l) := by
      intro i
      refine bel_ind_eq (c' i) (le_antisymm (bel_ind_le _) ?_)
      by_contra hlt
      have hlt' : (∑ l, if c' i = some (Sum.inr l) then 1 else 0) < 1 := not_le.mp hlt
      have : ∑ i, ∑ l, (if c' i = some (Sum.inr l) then 1 else 0) < ∑ _i : Fin 10, 1 :=
        sum_lt_sum (fun i _ => bel_ind_le (c' i)) ⟨i, mem_univ i, hlt'⟩
      rw [← hn1, hn3] at this
      simp at this
    have hC0 : C = 0 := by
      rw [hC]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨l, hl⟩ := hall i
      rw [hl]
      rfl
    have hu : (u : ℤ) = ((h : ℕ) : ℤ) := by
      rw [← hform1 z₀ hz₀]
      have e := hform2 z₀ hz₀
      rw [hC0, Nat.cast_zero, sub_zero] at e
      rw [← e]
      exact sum_congr rfl fun l _ => by rw [hb' l, hβ3, mul_one]
    have hu' : u = (h : ℕ) := by exact_mod_cast hu
    exact hE c' (hS z₀ hz₀).2.1 hall (hu' ▸ h.2)

/-- Lift a multiset of at most ten values to atoms. -/
theorem bel_lift {K : ℕ} (G : Finset ℕ) (z : Lab11 K → ℕ) (t : Multiset ℕ)
    (ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x) (hcard : t.card ≤ 10) :
    ∃ c' : Fin 10 → Option (G ⊕ Lab11 K), ∑ i, atomVal z (c' i) = t.sum ∧
      (t.card < 10 → ∃ i, c' i = none) := by
  classical
  have hat : ∀ x : ℕ, ∃ o : Option (G ⊕ Lab11 K),
      (x ∈ G ∨ ∃ l, z l = x) → atomVal z o = x := by
    intro x
    by_cases hx : x ∈ G
    · exact ⟨some (Sum.inl ⟨x, hx⟩), fun _ => rfl⟩
    · by_cases hl : ∃ l, z l = x
      · obtain ⟨l, hl⟩ := hl
        exact ⟨some (Sum.inr l), fun _ => hl⟩
      · exact ⟨none, fun h => absurd h (by tauto)⟩
  choose at_ hat using hat
  obtain ⟨c', hc'⟩ := bel_exists_fin 10 (t.map at_ + Multiset.replicate (10 - t.card) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)
  refine ⟨c', ?_, ?_⟩
  · have h1 : ∑ i, atomVal z (c' i) = (((univ : Finset (Fin 10)).val.map c').map (atomVal z)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h1, hc', Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_map]
    have h2 : (t.map (atomVal z ∘ at_)) = t := by
      conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun x hx => hat x (ht x hx)
    have h3 : atomVal z (none : Option (G ⊕ Lab11 K)) = 0 := rfl
    rw [h2, h3, Multiset.sum_replicate, smul_zero, add_zero]
  · intro hlt
    have h1 : (none : Option (G ⊕ Lab11 K)) ∈ (univ : Finset (Fin 10)).val.map c' := by
      rw [hc']
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
      omega
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h1
    exact ⟨i, hi⟩


/-! ## Phase assembly (bel_abstract at w = 11) and LEV iteration -/

/-- B5 set: sums of at most five nonzero elements determine the multiset. -/
def B5 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
    s.card ≤ 5 → t.card ≤ 5 → s.sum = t.sum → s = t

lemma B5.mono {S S' : Set ℕ} (h : B5 S') (hSS : S ⊆ S') : B5 S := fun s t hs ht =>
  h s t (fun x hx => ⟨hSS (hs x hx).1, (hs x hx).2⟩) (fun x hx => ⟨hSS (ht x hx).1, (ht x hx).2⟩)

/-- No nonempty multiset of fewer than 11 elements of `G` sums into `Tt`,
    none of exactly 11 into `H` (ForbFree at w = 11). -/
def ForbFree11 (H Tt G : Finset ℕ) : Prop :=
  ∀ s : Multiset ℕ, s ≠ 0 → (∀ x ∈ s, x ∈ G) →
    (s.card < 11 → s.sum ∉ Tt) ∧ (s.card = 11 → s.sum ∉ H)

/-- `Old ∪ Q • X`. -/
def oldU (Q : ℕ) (Old X : Finset ℕ) : Finset ℕ := Old ∪ X.image (Q * ·)

/-- `u` is a sum of exactly 11 elements of `S`, repetition allowed. -/
def IsSum11 (S : Set ℕ) (u : ℕ) : Prop :=
  ∃ f : Fin 11 → ℕ, (∀ i, f i ∈ S) ∧ ∑ i, f i = u

lemma IsSum11.mono {S T : Set ℕ} (hST : S ⊆ T) {u : ℕ} (h : IsSum11 S u) :
    IsSum11 T u := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨f, fun i => hST (hf i), hs⟩

lemma exists_fin (m : ℕ) (u : Multiset ℕ) (h : u.card = m) :
    ∃ a : Fin m → ℕ, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-- A multiset of at most five naturals, padded with zeros to a function on `Fin 5`. -/
lemma exists_fin5 (s : Multiset ℕ) (hs : s.card ≤ 5) :
    ∃ a : Fin 5 → ℕ, (univ : Finset (Fin 5)).val.map a = s + Multiset.replicate (5 - s.card) 0 :=
  exists_fin 5 _ (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)

/-- L6: B5 from codes. -/
theorem B5_of_codes {Λ : Type*} [DecidableEq Λ] (Old : Finset ℕ) (hOld : B5 (Old : Set ℕ))
    (val : Λ → ℕ)
    (h : ∀ p p' : Fin 5 → Option (Old ⊕ Λ),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) →
        ∑ i, atomVal val (p i) ≠ ∑ i, atomVal val (p' i)) :
    B5 ((Old : Set ℕ) ∪ Set.range val) := by
  classical
  -- one fixed atom for each value
  let lift : ℕ → Option (Old ⊕ Λ) := fun x =>
    if hx : x ∈ Old then some (Sum.inl ⟨x, hx⟩)
    else if hr : ∃ l, val l = x then (if x = 0 then none else some (Sum.inr hr.choose)) else none
  have hlift0 : 0 ∉ Old → lift 0 = none := fun h0 => by
    simp only [lift, dif_neg h0]; split_ifs <;> rfl
  have hval : ∀ x, (x ∈ (Old : Set ℕ) ∪ Set.range val ∨ x = 0) → atomVal val (lift x) = x := by
    intro x hx
    by_cases hxO : x ∈ Old
    · simp [lift, hxO, atomVal]
    · by_cases h0 : x = 0
      · subst h0; rw [hlift0 hxO]; rfl
      · have hr : ∃ l, val l = x := by
          rcases hx with (hx | hx) | hx
          · exact absurd (mem_coe.mp hx) hxO
          · exact hx
          · exact absurd hx h0
        simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0, atomVal]
        exact hr.choose_spec
  -- the atom of a new value determines the value
  have hnew : ∀ x, x ∉ Old → x ≠ 0 → (∃ l, val l = x) →
      ∃ l, lift x = some (Sum.inr l) ∧ ∀ y, lift y = some (Sum.inr l) ↔ y = x := by
    intro x hxO h0 hr
    have hx : lift x = some (Sum.inr hr.choose) := by
      simp only [lift, dif_neg hxO, dif_pos hr, if_neg h0]
    refine ⟨hr.choose, hx, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
    have hyO : y ∉ Old := fun hyO => by simp [lift, hyO] at hy
    have hyr : ∃ l, val l = y := by
      by_contra hyr
      simp [lift, hyO, hyr] at hy
    have hy0 : y ≠ 0 := fun hy0 => by simp [lift, hyO, hyr, hy0] at hy
    have hy' : hyr.choose = hr.choose := by
      simpa only [lift, dif_neg hyO, dif_pos hyr, if_neg hy0, Option.some.injEq,
        Sum.inr.injEq] using hy
    rw [← hyr.choose_spec, hy', hr.choose_spec]
  intro s t hs ht hcs hct hst
  obtain ⟨a, ha⟩ := exists_fin5 s hcs
  obtain ⟨c, hc⟩ := exists_fin5 t hct
  -- every entry of the padded function has a value
  have mem_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (∀ x ∈ u, x ∈ (Old : Set ℕ) ∪ Set.range val ∧ x ≠ 0) →
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ i, f i ∈ (Old : Set ℕ) ∪ Set.range val ∨ f i = 0 := by
    intro u f hu hf i
    have : f i ∈ u + Multiset.replicate (5 - u.card) 0 := by
      rw [← hf]; exact Multiset.mem_map_of_mem f (mem_univ i)
    rcases Multiset.mem_add.mp this with h1 | h1
    · exact Or.inl (hu _ h1).1
    · exact Or.inr (Multiset.eq_of_mem_replicate h1)
  have sum_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∑ i, f i = u.sum := by
    intro u f hf
    have : ∑ i, f i = ((univ : Finset (Fin 5)).val.map f).sum := rfl
    rw [this, hf]; simp
  have count_of : ∀ (u : Multiset ℕ) (f : Fin 5 → ℕ),
      (univ : Finset (Fin 5)).val.map f = u + Multiset.replicate (5 - u.card) 0 →
      ∀ x, x ≠ 0 → #{i | f i = x} = u.count x := by
    intro u f hf x hx
    have h1 : ((univ : Finset (Fin 5)).val.map f).count x = u.count x := by
      rw [hf, Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hx), add_zero]
    rw [← h1, Multiset.count_map, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  have hsum : ∑ i, atomVal val (lift (a i)) = ∑ i, atomVal val (lift (c i)) := by
    rw [sum_congr rfl fun i _ => hval _ (mem_of s a hs ha i),
      sum_congr rfl fun i _ => hval _ (mem_of t c ht hc i), sum_of s a ha, sum_of t c hc, hst]
  have hcounts : ∀ x, x ∉ Old → x ≠ 0 → s.count x = t.count x := by
    intro x hxO h0
    by_cases hr : ∃ l, val l = x
    · obtain ⟨l, -, hl⟩ := hnew x hxO h0 hr
      by_contra hne
      refine h (fun i => lift (a i)) (fun i => lift (c i)) ⟨l, ?_⟩ hsum
      simp only [hl]
      rw [count_of s a ha x h0, count_of t c hc x h0]
      exact hne
    · have hxs : x ∉ s := fun hx => by
        rcases (hs x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      have hxt : x ∉ t := fun hx => by
        rcases (ht x hx).1 with h1 | h1
        · exact hxO (mem_coe.mp h1)
        · exact hr h1
      rw [Multiset.count_eq_zero_of_notMem hxs, Multiset.count_eq_zero_of_notMem hxt]
  have hnewpart : s.filter (· ∉ Old) = t.filter (· ∉ Old) := by
    ext x
    simp only [Multiset.count_filter]
    by_cases hxO : x ∈ Old
    · simp [hxO]
    · simp only [hxO, not_false_eq_true, if_true]
      by_cases h0 : x = 0
      · subst h0
        rw [Multiset.count_eq_zero_of_notMem fun hx => (hs 0 hx).2 rfl,
          Multiset.count_eq_zero_of_notMem fun hx => (ht 0 hx).2 rfl]
      · exact hcounts x hxO h0
  have es := Multiset.filter_add_not (· ∈ Old) s
  have et := Multiset.filter_add_not (· ∈ Old) t
  have hold : s.filter (· ∈ Old) = t.filter (· ∈ Old) := by
    refine hOld _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (hs x h1).2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (ht x h1).2⟩
    · have e1 := congrArg Multiset.sum es
      have e2 := congrArg Multiset.sum et
      rw [Multiset.sum_add] at e1 e2
      rw [hnewpart] at e1
      omega
  rw [← es, ← et, hold, hnewpart]


lemma bel_scale {x D N W m : ℕ} (hD : 0 < D) (h : x * D ≤ N * W) (h2 : m * N ≤ D) :
    m * x ≤ W := by
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc m * x * D = m * (x * D) := by ring
    _ ≤ m * (N * W) := Nat.mul_le_mul_left m h
    _ = m * N * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right W h2
    _ = W * D := Nat.mul_comm _ _

lemma bel_nat3 {a m h t W x : ℕ} (h1 : 16 * a * m ≤ W) (h2 : 32 * a * h ≤ W)
    (h3 : 32 * a * t ≤ W) (hx : x ≤ m + h + t) : 8 * a * x ≤ W := by
  have h4 : 8 * a * x ≤ 8 * a * (m + h + t) := Nat.mul_le_mul_left _ hx
  have e : 4 * (8 * a * (m + h + t)) = 2 * (16 * a * m) + 32 * a * h + 32 * a * t := by ring
  linarith

theorem bel_abstract_w11 {K D A c Q Q' : ℕ} (Js Jb U G H Tt Old : Finset ℕ) (hK : 0 < K)
    (hD0 : 0 < D) (hQ : 0 < Q) (hJs : D ≤ #Js) (hJb : D ≤ #Jb) (hOld : B5 (Old : Set ℕ))
    (hcls : ∀ t₀ : ℕ, #(Js.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c)
    (hcand1 : ∀ u ∈ U, ∀ y : Fin 10 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ u)
    (hcand2 : ∀ u ∈ U, ∀ y : Fin 10 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb → (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hUH : ∀ u ∈ U, u ∉ H) (hG : ForbFree11 H Tt G)
    (n1 : 8 * (#Old + 11 * K + 1) ^ 10 ≤ D) (n2 : 32 * K ^ 10 ≤ D)
    (n3 : 128 * (K ^ 10 * D + K ^ 20 * c) ≤ K ^ 20 * D) (n4 : 32 * (A * #Jb) ≤ K ^ 11)
    (n5 : 32 * (A * (K ^ 11 * (11 * ((#G + 11 * K + 1) ^ 10 * #H)))) ≤ D * D)
    (n6 : 32 * (A * (K ^ 11 * (11 * ((#G + 11 * K + 1) ^ 10 * #Tt)))) ≤ D * D) :
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, z ∈ Js ∪ Jb) ∧ #V ≤ 11 * K ∧
      B5 (oldU Q Old V : Set ℕ) ∧ ForbFree11 H Tt (G ∪ V) ∧ Bad ⊆ U ∧ A * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum11 (V : Set ℕ) u := by
  obtain ⟨J, hJ⟩ : ∃ J : Lab11 K → Finset ℕ, J = Sum.elim (fun _ => Js) (fun _ => Jb) := ⟨_, rfl⟩
  have hJl : ∀ q, J (Sum.inl q) = Js := fun q => by rw [hJ]; rfl
  have hJr : ∀ a, J (Sum.inr a) = Jb := fun a => by rw [hJ]; rfl
  have hDJ : ∀ l, D ≤ #(J l) := by
    rintro (q | a)
    · rw [hJl]; exact hJs
    · rw [hJr]; exact hJb
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Lab11 K → ℕ), Ω = Fintype.piFinset J := ⟨_, rfl⟩
  have hΩ0 : 0 < #Ω := by
    rw [hΩ, Fintype.card_piFinset]
    exact prod_pos fun l _ => lt_of_lt_of_le hD0 (hDJ l)
  -- the four bad events
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Lab11 K → ℕ) → Prop, ∀ z, P1 z ↔
      ∃ p p' : Fin 5 → Option (Old ⊕ Lab11 K),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℕ → (Lab11 K → ℕ) → Prop, ∀ u z, Pm u z ↔
      (4 * bcoll (fun q => z (Sum.inl q)) < K ^ 10 ∧
        16 * bcong Q' (fun q => z (Sum.inl q)) < K ^ 20) ∧
        ∀ a, z (Sum.inr a) ∉ bcand Jb u fun q => z (Sum.inl q) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph : ℕ → (Lab11 K → ℕ) → Prop, ∀ u z, Ph u z ↔
      ∃ c : ((Fin 10 → Fin K) × Fin K) × Option (Fin 10) × (Fin 10 → Option (G ⊕ Lab11 K)) × H,
        True ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ → (Lab11 K → ℕ) → Prop, ∀ u z, Pt u z ↔
      ∃ c : ((Fin 10 → Fin K) × Fin K) × Option (Fin 10) × (Fin 10 → Option (G ⊕ Lab11 K)) × Tt,
        (∃ i, c.2.2.1 i = none) ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  classical
  obtain ⟨P4, hP4⟩ : ∃ P4 : (Lab11 K → ℕ) → Prop, ∀ z, P4 z ↔
      #U < A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) := ⟨_, fun _ => Iff.rfl⟩
  -- event 1
  have b1 : 8 * #(Ω.filter P1) ≤ #Ω := by
    have h := bel_bad_B5 (Old := Old) J hDJ hQ (Ω.filter P1) (fun z hz => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      exact ⟨hΩ ▸ h1, (hP1 z).mp h2⟩)
    rw [bel_card_lab, ← hΩ] at h
    exact bel_scale hD0 h n1
  -- event 2
  have b2 : 8 * #(Ω.filter fun z => K ^ 10 ≤ 4 * bcoll fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 4 * bcoll fun q => z (Sum.inl q)) (K ^ 10)
    rw [← mul_sum] at h1
    have h2 := bel_sum_coll J hDJ
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 10 * D) (N := 4 * K ^ 20) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 10 ≤ 4 * bcoll fun q => z (Sum.inl q)) * K ^ 10 * D := by
            ring
        _ ≤ 4 * (∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 4 * ((∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 4 * (K ^ 20 * #Ω) := Nat.mul_le_mul_left 4 h2
        _ = 4 * K ^ 20 * #Ω := by ring
    · calc 8 * (4 * K ^ 20) = K ^ 10 * (32 * K ^ 10) := by ring
        _ ≤ K ^ 10 * D := Nat.mul_le_mul_left _ n2
  -- event 3
  have b3 : 8 * #(Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 16 * bcong Q' fun q => z (Sum.inl q)) (K ^ 20)
    rw [← mul_sum] at h1
    have h2 := bel_sum_cong (q' := Q') (c := c) J hDJ (fun q t₀ => by rw [hJl]; exact hcls t₀)
    rw [← hΩ] at h2
    refine bel_scale (D := K ^ 20 * D) (N := 16 * (K ^ 10 * D + K ^ 20 * c)) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) * K ^ 20 * D := by
            ring
        _ ≤ 16 * (∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 16 * ((∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 16 * ((K ^ 10 * D + K ^ 20 * c) * #Ω) := Nat.mul_le_mul_left 16 h2
        _ = 16 * (K ^ 10 * D + K ^ 20 * c) * #Ω := by ring
    · calc 8 * (16 * (K ^ 10 * D + K ^ 20 * c)) = 128 * (K ^ 10 * D + K ^ 20 * c) := by ring
        _ ≤ K ^ 20 * D := n3
  -- one target
  have bu : ∀ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) ≤ #Ω := by
    intro u hu
    have hm : 16 * A * #(Ω.filter (Pm u)) ≤ #Ω := by
      have h := bel_miss_total (M := K ^ 10) (fun _ => Js) Jb (bcand Jb u)
        (fun y => filter_subset _ _)
        (fun y => 4 * bcoll y < K ^ 10 ∧ 16 * bcong Q' y < K ^ 20)
        (fun y hy hg => by
          have hy' := Fintype.mem_piFinset.mp hy
          exact bel_cand_card y Jb u (hcand1 u hu y hy') (hcand2 u hu y hy') hg.1 hg.2)
        (Ω.filter (Pm u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          refine ⟨?_, (hPm u z).mp h2⟩
          rw [hΩ, hJ] at h1
          exact h1)
      rw [← hJ, ← hΩ] at h
      refine bel_scale (D := K * K ^ 10) (N := 2 * #Jb) (by positivity) h ?_
      calc 16 * A * (2 * #Jb) = 32 * (A * #Jb) := by ring
        _ ≤ K ^ 11 := n4
        _ = K * K ^ 10 := by ring
    have hh : 32 * A * #(Ω.filter (Ph u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G H u (fun _ => True) (fun _ _ _ => hUH u hu)
        (Ω.filter (Ph u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPh u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n5
    have ht : 32 * A * #(Ω.filter (Pt u)) ≤ #Ω := by
      have h := bel_rs_card J hDJ G Tt u (fun c' => ∃ i, c' i = none)
        (fun c' hc' hall => by
          obtain ⟨i, hi⟩ := hc'
          obtain ⟨l, hl⟩ := hall i
          rw [hi] at hl
          exact absurd hl (by simp))
        (Ω.filter (Pt u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPt u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n6
    refine bel_nat3 hm hh ht ?_
    have hsub : Ω.filter (fun z => Pm u z ∨ Ph u z ∨ Pt u z) ⊆
        Ω.filter (Pm u) ∪ (Ω.filter (Ph u) ∪ Ω.filter (Pt u)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      rcases h2 with h2 | h2 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩))
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter (Pm u)) (Ω.filter (Ph u) ∪ Ω.filter (Pt u))
    have c2 := card_union_le (Ω.filter (Ph u)) (Ω.filter (Pt u))
    omega
  -- event 4
  have b4 : 8 * #(Ω.filter P4) ≤ #Ω := by
    rcases U.eq_empty_or_nonempty with h0 | hne
    · have : Ω.filter P4 = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        rw [hP4, h0] at hz
        simp at hz
      rw [this]
      simp
    · have hU0 : 0 < #U := card_pos.mpr hne
      have h1 := bel_markov Ω (fun z => A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) #U
      have h2 : #(Ω.filter P4) ≤
          #(Ω.filter fun z => #U ≤ A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h3, h4⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h3, ((hP4 z).mp h4).le⟩
      have hs : ∑ z ∈ Ω, #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) =
          ∑ u ∈ U, #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
        simp only [card_filter]
        exact sum_comm
      refine Nat.le_of_mul_le_mul_right ?_ hU0
      calc 8 * #(Ω.filter P4) * #U = 8 * (#(Ω.filter P4) * #U) := by ring
        _ ≤ 8 * ∑ z ∈ Ω, A * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z) :=
            Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_right _ h2).trans h1)
        _ = ∑ u ∈ U, 8 * A * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z) := by
            rw [← mul_sum, hs, ← mul_sum]
            ring
        _ ≤ ∑ _u ∈ U, #Ω := sum_le_sum bu
        _ = #Ω * #U := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  -- a good labelling
  obtain ⟨z, hzΩ, hz1, hz2, hz3, hz4⟩ : ∃ z, z ∈ Ω ∧ ¬ P1 z ∧
      ¬ K ^ 10 ≤ 4 * bcoll (fun q => z (Sum.inl q)) ∧
      ¬ K ^ 20 ≤ 16 * bcong Q' (fun q => z (Sum.inl q)) ∧ ¬ P4 z := by
    by_contra hcon
    have hsub : Ω ⊆ Ω.filter P1 ∪
        ((Ω.filter fun z => K ^ 10 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)) := by
      intro z hz
      by_contra hz'
      rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hz'
      obtain ⟨q1, q2, q3, q4⟩ := hz'
      exact hcon ⟨z, hz, fun h => q1 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q2 (mem_filter.mpr ⟨hz, h⟩), fun h => q3 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q4 (mem_filter.mpr ⟨hz, h⟩)⟩
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter P1)
      ((Ω.filter fun z => K ^ 10 ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4))
    have c2 := card_union_le (Ω.filter fun z => K ^ 10 ≤ 4 * bcoll fun q => z (Sum.inl q))
          ((Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)
    have c3 := card_union_le (Ω.filter fun z => K ^ 20 ≤ 16 * bcong Q' fun q => z (Sum.inl q))
      (Ω.filter P4)
    omega
  have hzJ : ∀ l, z l ∈ J l := fun l => by
    rw [hΩ] at hzΩ
    exact Fintype.mem_piFinset.mp hzΩ l
  -- the new units
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = (univ.image z).filter fun v =>
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 11 ∧ s.sum ∈ Tt) ∨ (s.card = 11 ∧ s.sum ∈ H))) := ⟨_, rfl⟩
  have hVmem : ∀ v, v ∈ V ↔ (∃ l, z l = v) ∧
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s.card < 11 ∧ s.sum ∈ Tt) ∨ (s.card = 11 ∧ s.sum ∈ H))) := fun v => by
    rw [hV, mem_filter, mem_image]
    simp only [mem_univ, true_and]
  refine ⟨V, U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z, ?_, ?_, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
    rcases l with q | a
    · have h := hzJ (Sum.inl q)
      rw [hJl, hl] at h
      exact mem_union_left _ h
    · have h := hzJ (Sum.inr a)
      rw [hJr, hl] at h
      exact mem_union_right _ h
  · rw [hV]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, bel_card_lab]
  · have h5 : B5 ((Old : Set ℕ) ∪ Set.range fun l => Q * z l) :=
      B5_of_codes Old hOld _ fun p p' hl heq => hz1 ((hP1 z).mpr ⟨p, p', hl, heq⟩)
    refine h5.mono fun x hx => ?_
    have hx' : x ∈ Old ∪ V.image (Q * ·) := mem_coe.mp hx
    rcases mem_union.mp hx' with h | h
    · exact Or.inl (mem_coe.mpr h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
      refine Or.inr ⟨l, ?_⟩
      simp only [hl]
  · intro s hs0 hsG
    by_cases hall : ∀ x ∈ s, x ∈ G
    · exact hG s hs0 hall
    · obtain ⟨v, hvs, hvG⟩ : ∃ v, v ∈ s ∧ v ∉ G := by
        by_contra hc
        exact hall fun x hx => by
          by_contra hx'
          exact hc ⟨x, hx, hx'⟩
      have hvV : v ∈ V := (mem_union.mp (hsG v hvs)).resolve_left hvG
      have hns := ((hVmem v).mp hvV).2
      have hsv : ∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x := fun x hx =>
        (mem_union.mp (hsG x hx)).imp id fun h => ((hVmem x).mp h).1
      exact ⟨fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inl ⟨hc, hmem⟩⟩,
        fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inr ⟨hc, hmem⟩⟩⟩
  · exact not_lt.mp fun h => hz4 ((hP4 z).mpr h)
  · intro u hu huB
    have hnb : ¬ (Pm u z ∨ Ph u z ∨ Pt u z) := fun h => huB (mem_filter.mpr ⟨hu, h⟩)
    rw [not_or, not_or] at hnb
    obtain ⟨hnm, hnh, hnt⟩ := hnb
    have hcand : ∃ a, z (Sum.inr a) ∈ bcand Jb u fun q => z (Sum.inl q) := by
      by_contra hc
      exact hnm ((hPm u z).mpr ⟨⟨not_le.mp hz2, not_le.mp hz3⟩, fun a ha => hc ⟨a, ha⟩⟩)
    obtain ⟨a, ha⟩ := hcand
    rw [bcand] at ha
    obtain ⟨ρ, hρ⟩ := (mem_filter.mp ha).2
    have hsum : ∑ o, z (rsLab ρ a o) = u := by
      rw [Fintype.sum_option]
      exact hρ
    have hgood : ∀ o, z (rsLab ρ a o) ∈ V := by
      intro o
      rw [hVmem]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨-, s, hvs, hsv, hviol⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hvs
      have ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x := fun x hx => hsv x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, Multiset.sum_cons] at hviol
      rcases hviol with ⟨hc, hm⟩ | ⟨hc, hm⟩
      · obtain ⟨c', e1, e2⟩ := bel_lift G z t ht (by omega)
        refine hnt ((hPt u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), e2 (by omega), hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
      · obtain ⟨c', e1, -⟩ := bel_lift G z t ht (by omega)
        refine hnh ((hPh u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), trivial, hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
    refine ⟨fun i => z (rsLab ρ a (finSuccEquiv 10 i)), fun i => mem_coe.mpr (hgood _), ?_⟩
    rw [← hsum]
    exact Equiv.sum_comp (finSuccEquiv 10) fun o => z (rsLab ρ a o)


/-- `N` phases in a row. -/
theorem LEV_iterate_phase {R : ℕ → Prop} {Free : Finset ℕ → Prop} {Q A c cO cG N : ℕ}
    {Old G U₀ : Finset ℕ}
    (phase : ∀ Old' G' U : Finset ℕ, (∀ g ∈ G', Q * g ∈ Old') → B5 (Old' : Set ℕ) →
      #Old' ≤ cO → #G' ≤ cG → Free G' → U ⊆ U₀ →
      ∃ V W : Finset ℕ, (∀ z ∈ V, R z) ∧ #V ≤ c ∧ B5 (oldU Q Old' V : Set ℕ) ∧ Free (G' ∪ V) ∧
        W ⊆ U ∧ A * #W ≤ #U ∧ ∀ u ∈ U, u ∉ W → IsSum11 (V : Set ℕ) u)
    (hGO : ∀ g ∈ G, Q * g ∈ Old) (hB : B5 (Old : Set ℕ)) (hO : #Old + N * c ≤ cO)
    (hF : Free G) (hG : #G + N * c ≤ cG) :
    ∀ j ≤ N, ∃ X W : Finset ℕ, (∀ z ∈ X, R z) ∧ #X ≤ j * c ∧ B5 (oldU Q Old X : Set ℕ) ∧
      Free (G ∪ X) ∧ W ⊆ U₀ ∧ A ^ j * #W ≤ #U₀ ∧
      ∀ u ∈ U₀, u ∉ W → IsSum11 (X : Set ℕ) u := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, U₀, by simp, by simp, ?_, by simpa using hF, subset_rfl, by simp, ?_⟩
    · have e : oldU Q Old ∅ = Old := by simp [oldU]
      rw [e]
      exact hB
    · intro u hu hu'
      exact absurd hu hu'
  | succ j ih =>
    intro hj
    obtain ⟨X, W, hXR, hXc, hXB, hXF, hWU, hWc, hXs⟩ := ih (Nat.le_of_succ_le hj)
    have hXN : #X ≤ N * c := hXc.trans (Nat.mul_le_mul_right c (Nat.le_of_succ_le hj))
    have h1 : ∀ g ∈ G ∪ X, Q * g ∈ oldU Q Old X := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact mem_union_left _ (hGO g hg)
      · exact mem_union_right _ (mem_image_of_mem (Q * ·) hg)
    have h2 : #(oldU Q Old X) ≤ cO := by
      have a1 : #(oldU Q Old X) ≤ #Old + #(X.image (Q * ·)) := card_union_le _ _
      have a2 : #(X.image (Q * ·)) ≤ #X := card_image_le
      exact (a1.trans (Nat.add_le_add_left (a2.trans hXN) _)).trans hO
    have h3 : #(G ∪ X) ≤ cG :=
      ((card_union_le _ _).trans (Nat.add_le_add_left hXN _)).trans hG
    obtain ⟨V, W', hVR, hVc, hVB, hVF, hW', hW'c, hVs⟩ :=
      phase (oldU Q Old X) (G ∪ X) W h1 hXB h2 h3 hXF hWU
    refine ⟨X ∪ V, W', ?_, ?_, ?_, ?_, hW'.trans hWU, ?_, ?_⟩
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact hXR z hz
      · exact hVR z hz
    · calc #(X ∪ V) ≤ #X + #V := card_union_le _ _
        _ ≤ j * c + c := Nat.add_le_add hXc hVc
        _ = (j + 1) * c := by ring
    · have e : oldU Q Old (X ∪ V) = oldU Q (oldU Q Old X) V := by
        simp only [oldU, image_union, union_assoc]
      rw [e]
      exact hVB
    · rw [← union_assoc]
      exact hVF
    · calc A ^ (j + 1) * #W' = A ^ j * (A * #W') := by ring
        _ ≤ A ^ j * #W := Nat.mul_le_mul_left _ hW'c
        _ ≤ #U₀ := hWc
    · intro u hu hu'
      by_cases huW : u ∈ W
      · exact IsSum11.mono (by rw [coe_union]; exact Set.subset_union_right) (hVs u huW hu')
      · exact IsSum11.mono (by rw [coe_union]; exact Set.subset_union_left) (hXs u hu huW)


/-! ## w = 11 corollaries: B1 with the sharp label count, good labelling, LEV -/

/-- B1 at w = 11 with the sharp label count `|Lab11 K| = 11K` substituted:
    `#Bad * D ≤ (#Old + 11K + 1)^10 * #Ω`. This is the exact form (N1)
    consumes (`h7_phase_n1` / `bel_n1_sharp` in `BelH7.lean`). -/
theorem bel_bad_B5_w11 {K D Q : ℕ} (J : Lab11 K → Finset ℕ)
    (hD : ∀ l, D ≤ #(J l)) (hQ : 0 < Q) (Old : Finset ℕ)
    (Bad : Finset (Lab11 K → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ p p' : Fin 5 → Option (Old ⊕ Lab11 K),
        (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
          ∑ i, atomVal (fun l => Q * z l) (p i) =
            ∑ i, atomVal (fun l => Q * z l) (p' i)) :
    #Bad * D ≤ (#Old + 11 * K + 1) ^ 10 * #(Fintype.piFinset J) := by
  have h := bel_bad_B5 (Old := Old) J hD hQ Bad hBad
  rwa [bel_card_lab] at h

/-- Union bound over the four bad events B1–B4 on the real labelling space:
    if each bad set is at most an eighth of `Ω ≠ ∅`, some labelling in `Ω`
    avoids all four. (The `1/8` inputs are B1–B4 above plus (N1)–(N5).) -/
theorem bel_exists_good_labelling_w11 {K : ℕ} (J : Lab11 K → Finset ℕ)
    (hΩ : (Fintype.piFinset J).Nonempty)
    (B1 B2 B3 B4 : Finset (Lab11 K → ℕ))
    (h1 : 8 * #B1 ≤ #(Fintype.piFinset J))
    (h2 : 8 * #B2 ≤ #(Fintype.piFinset J))
    (h3 : 8 * #B3 ≤ #(Fintype.piFinset J))
    (h4 : 8 * #B4 ≤ #(Fintype.piFinset J)) :
    ∃ z ∈ Fintype.piFinset J, z ∉ B1 ∧ z ∉ B2 ∧ z ∉ B3 ∧ z ∉ B4 := by
  obtain ⟨z, hz, hgood⟩ := exists_good (Fintype.piFinset J) hΩ (univ : Finset (Fin 4))
    (by simp) ![B1, B2, B3, B4] (by
      intro i _
      fin_cases i
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4)
  exact ⟨z, hz, hgood 0 (mem_univ 0), hgood 1 (mem_univ 1),
    hgood 2 (mem_univ 2), hgood 3 (mem_univ 3)⟩

/-- H2 (LEV) counting iteration at w = 11: 65 phases at one level, each
    adding a set of at most `11K` new quotients (the BEL phase output
    `|V| ≤ 11K`), add at most `715K` in total. Conditional on the phase
    outputs; the phase-applicability machinery (Prop 4.3 hypotheses at
    w = 11) is the remaining LEV work. -/
theorem lev_level_bound_w11 {K : ℕ} (V : Fin 65 → Finset ℕ)
    (hV : ∀ p, #(V p) ≤ 11 * K) :
    #(univ.biUnion V) ≤ 715 * K := by
  refine (card_biUnion_le).trans ?_
  calc ∑ p : Fin 65, #(V p) ≤ ∑ _p : Fin 65, 11 * K :=
        sum_le_sum fun p _ => hV p
    _ = 715 * K := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Cumulative form: per-level additions `≤ 717 * 64^j` (65 phases × 11K
    + translators + planting, `per_level_sharp_w11` in `BelH7.lean`) over
    levels `j ≤ t` total `≤ 729 * 64^t`, strictly inside the
    `1700 * 64^t` old-set invariant. Exact constant: `717 * 64 / 63 < 729`. -/
theorem lev_cumulative_bound_w11 (add : ℕ → ℕ) :
    ∀ t : ℕ, (∀ j, j ≤ t → add j ≤ 717 * 64 ^ j) →
      ∑ j ∈ Finset.range (t + 1), add j ≤ 729 * 64 ^ t := by
  intro t
  induction t with
  | zero =>
    intro hadd
    rw [show (0 + 1) = 1 from rfl, Finset.sum_range_one]
    have h := hadd 0 (le_refl 0)
    exact le_trans h (by norm_num)
  | succ t ih =>
    intro hadd
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hadd j (Nat.le_succ_of_le hj))
    have h2 := hadd (t + 1) (le_refl _)
    have h64 : (64 : ℕ) ^ (t + 1) = 64 * 64 ^ t := by rw [pow_succ]; ring
    rw [h64] at h2 ⊢
    have hpos : 1 ≤ 64 ^ t := Nat.one_le_pow t 64 (by omega)
    nlinarith [h1, h2, hpos]

/-! ## Level parameters: (n2)–(n4) discharged, LEV level statement

At an actual level `j` the phase parameters are `K = 64^j`,
`D = E = 2^(64j)/128`, `A = 2^j` (BEL-H7.md).  The numeric
hypotheses (n2), (n3), (n4) of `bel_abstract_w11` are then pure
exponent arithmetic, discharged below with exact thresholds;
(n1) is H7's `h7_phase_n1` (BelH7.lean), and (n5)/(n6) plus
hcand geometry remain the residual.  `lev_level_w11` is the LEV
level statement: 65 phases, `#X ≤ 715K`, and the bad set empties
when `#U₀ < (2^j)^65`.  Conditional layer only; k = 12 is NOT
proved. -/

theorem pow2_le_pow2 {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

/-- `K^10` at level `j`: `(64^j)^10 = 2^(60j)`. -/
theorem level_K10 (j : ℕ) : (64 ^ j) ^ 10 = 2 ^ (60 * j) := by
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, ← pow_mul]
  congr 1; ring

theorem level_K20 (j : ℕ) : (64 ^ j) ^ 20 = 2 ^ (120 * j) := by
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, ← pow_mul]
  congr 1; ring

theorem level_K11 (j : ℕ) : (64 ^ j) ^ 11 = 2 ^ (66 * j) := by
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, ← pow_mul]
  congr 1; ring

/-- `E = 2^(64j)/128 = 2^(64j-7)` for `j ≥ 1`. -/
theorem level_E {j : ℕ} (hj : 1 ≤ j) :
    2 ^ (64 * j) / 128 = 2 ^ (64 * j - 7) := by
  rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.pow_div (by omega) (by norm_num)]

/-- **(n2) at level parameters**, exact threshold `j ≥ 3`:
`32 * K^10 ≤ E`, i.e. `2^(60j+5) ≤ 2^(64j-7)`. -/
theorem bel_n2_level {j : ℕ} (hj : 3 ≤ j) :
    32 * (64 ^ j) ^ 10 ≤ 2 ^ (64 * j) / 128 := by
  rw [level_K10, level_E (by omega),
    show (32 : ℕ) * 2 ^ (60 * j) = 2 ^ (60 * j + 5) from by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]; congr 1; ring]
  exact pow2_le_pow2 (by omega)

/-- **(n4) at level parameters**, exact threshold `j ≥ 4`:
given the big-label geometry bound `#Jb ≤ 64 * E` (Jb inside
`(64E, hi]`, `hi ≤ 128E`), `32 * (A * #Jb) ≤ K^11` with
`A = 2^j`, i.e. `2^(65j+4) ≤ 2^(66j)`. -/
theorem bel_n4_level {j Jb : ℕ} (hj : 4 ≤ j)
    (hJb : Jb ≤ 64 * (2 ^ (64 * j) / 128)) :
    32 * (2 ^ j * Jb) ≤ (64 ^ j) ^ 11 := by
  rw [level_K11, level_E (by omega)] at *
  calc 32 * (2 ^ j * Jb) ≤ 32 * (2 ^ j * (64 * 2 ^ (64 * j - 7))) :=
        Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ hJb)
    _ = 2 ^ (65 * j + 4) := by
        rw [show (32 : ℕ) = 2 ^ 5 from rfl,
          show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
    _ ≤ 2 ^ (66 * j) := pow2_le_pow2 (by omega)

/-- **(n3) at level parameters** for `j ≥ 1`, given the residue
class count bound `c ≤ 2^(64j-16) + 1` (the geometry
`c = 2E/1024 + 1 = E/512 + 1` of BEL-H7.md):
`128 * (K^10 * E + K^20 * c) ≤ K^20 * E`.  Exponents:
LHS terms `2^(124j)`, `2^(184j-9)`, `2^(120j+7)`, each
`≤ 2^(184j-9) = RHS / 4` at `j ≥ 1`. -/
theorem bel_n3_level {j c : ℕ} (hj : 1 ≤ j)
    (hc : c ≤ 2 ^ (64 * j - 16) + 1) :
    128 * ((64 ^ j) ^ 10 * (2 ^ (64 * j) / 128) + (64 ^ j) ^ 20 * c)
      ≤ (64 ^ j) ^ 20 * (2 ^ (64 * j) / 128) := by
  rw [level_K10, level_K20, level_E hj]
  have hRHS : 2 ^ (120 * j) * 2 ^ (64 * j - 7) = 4 * 2 ^ (184 * j - 9) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1; omega
  rw [hRHS]
  have ht1 : 128 * (2 ^ (60 * j) * 2 ^ (64 * j - 7)) ≤ 2 ^ (184 * j - 9) := by
    have e : 128 * (2 ^ (60 * j) * 2 ^ (64 * j - 7)) = 2 ^ (124 * j) := by
      rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add, ← pow_add]
      congr 1; omega
    rw [e]; exact pow2_le_pow2 (by omega)
  have ht2 : 128 * (2 ^ (120 * j) * c) ≤ 2 * 2 ^ (184 * j - 9) := by
    calc 128 * (2 ^ (120 * j) * c)
        ≤ 128 * (2 ^ (120 * j) * (2 ^ (64 * j - 16) + 1)) :=
          Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left _ hc)
      _ = 2 ^ (184 * j - 9) + 2 ^ (120 * j + 7) := by
          rw [mul_add, mul_one, mul_add, show (128 : ℕ) = 2 ^ 7 from rfl,
            ← pow_add, ← pow_add, ← pow_add]
          congr 1 <;> congr 1 <;> omega
      _ ≤ 2 ^ (184 * j - 9) + 2 ^ (184 * j - 9) :=
          Nat.add_le_add_left (pow2_le_pow2 (by omega)) _
      _ = 2 * 2 ^ (184 * j - 9) := by ring
  calc 128 * (2 ^ (60 * j) * 2 ^ (64 * j - 7) + 2 ^ (120 * j) * c)
      = 128 * (2 ^ (60 * j) * 2 ^ (64 * j - 7))
        + 128 * (2 ^ (120 * j) * c) := by ring
    _ ≤ 2 ^ (184 * j - 9) + 2 * 2 ^ (184 * j - 9) :=
        Nat.add_le_add ht1 ht2
    _ ≤ 4 * 2 ^ (184 * j - 9) := by omega

/-- **LEV level statement at w = 11.**  65 phases of the BEL
phase (each adding `≤ 11K` quotients, shrinking Bad by
`A = 2^j`) give `X` with `#X ≤ 715K`, B5 and freeness preserved,
and — when `#U₀ < (2^j)^65` — the bad set is empty, so every
`u ∈ U₀` is an 11-sum from `X`.  Conditional on the phase
hypothesis (whose numeric inputs (n2)–(n4) are discharged
above, (n1) is H7, (n5)/(n6) + hcand remain). -/
theorem lev_level_w11 {R : ℕ → Prop} {Free : Finset ℕ → Prop}
    {Q cO cG K j : ℕ} {Old G U₀ : Finset ℕ}
    (phase : ∀ Old' G' U : Finset ℕ, (∀ g ∈ G', Q * g ∈ Old') →
      B5 (Old' : Set ℕ) → #Old' ≤ cO → #G' ≤ cG → Free G' → U ⊆ U₀ →
      ∃ V W : Finset ℕ, (∀ z ∈ V, R z) ∧ #V ≤ 11 * K ∧
        B5 (oldU Q Old' V : Set ℕ) ∧ Free (G' ∪ V) ∧
        W ⊆ U ∧ 2 ^ j * #W ≤ #U ∧ ∀ u ∈ U, u ∉ W → IsSum11 (V : Set ℕ) u)
    (hGO : ∀ g ∈ G, Q * g ∈ Old) (hB : B5 (Old : Set ℕ))
    (hO : #Old + 65 * (11 * K) ≤ cO) (hF : Free G)
    (hG : #G + 65 * (11 * K) ≤ cG) (hU : #U₀ < (2 ^ j) ^ 65) :
    ∃ X : Finset ℕ, (∀ z ∈ X, R z) ∧ #X ≤ 715 * K ∧
      B5 (oldU Q Old X : Set ℕ) ∧ Free (G ∪ X) ∧
      ∀ u ∈ U₀, IsSum11 (X : Set ℕ) u := by
  obtain ⟨X, W, hXR, hXc, hXB, hXF, -, hWc, hXs⟩ :=
    LEV_iterate_phase (A := 2 ^ j) (c := 11 * K) (N := 65)
      phase hGO hB hO hF hG 65 le_rfl
  have hW : W = ∅ := by
    by_contra hne
    have h1 : 1 ≤ #W := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have h2 : (2 ^ j) ^ 65 ≤ (2 ^ j) ^ 65 * #W :=
      Nat.le_mul_of_pos_right _ h1
    omega
  refine ⟨X, hXR, by omega, hXB, hXF, fun u hu => hXs u hu ?_⟩
  simp [hW]


/-! ## Level parameters: (n5)/(n6) and hcand geometry discharged

(n5)/(n6) are the P_h/P_t numerics
`32 * (A * (K^11 * (11 * ((#G + 11K + 1)^10 * σ)))) ≤ D^2`
with `σ = #H` resp. `#Tt`.  At level parameters `K = 64^j`,
`D = E = 2^(64j)/128`, `A = 2^j`, the exponent count is tight
(`128j = 2 * 64j`: `j + 66j + 60j + j`), so the constants must be
absorbed by `C₁ = 2^256`: the stage inputs are `#G ≤ 3040K`
(FEASIBILITY.md (N5)/(N6)) and `σ ≤ ν/C₁`, i.e. `2^256 * σ ≤ 2^j`.
Under exactly those two geometry inputs, (n5)/(n6) are pure
exponent arithmetic: `#G + 11K + 1 ≤ 3052K`,
`32 * 11 * 3052^10 ≤ 2^125`, giving
`LHS ≤ 2^(127j+125) * σ ≤ 2^(128j-14) = E^2`, where the second
step multiplies through by `2^256` and uses `2^256 * σ ≤ 2^j`
(slack `2^117` to spare).  Whether the stage machinery supplies
`#G ≤ 3040K` and `2^256 * σ ≤ 2^j` at `w = 11` is H3/H5/H6
territory, still open; this discharges the numerics, not the stage.

hcand geometry: small labels lie in `Js ⊆ (2E, 4E]`, so every
selection sum satisfies `20E < ysum ≤ 40E`.  Hence (hcand1)
`ysum ≤ u` for targets `u ≥ 40E`, and for targets in the phase
window `128E ≤ u ≤ hi + 20E` the candidate `u - ysum` lies in
`[88E, hi) ⊆ (64E, hi]`.  So (hcand2) holds vacuously whenever
`Jb` covers the whole big-label window `(64E, hi]`
(`hcand2_of_range_cover`); if instead `Jb` is a proper "allowed"
subset of that window, the residue route
(`hcand2_of_residue`: all small labels in one class mod `Q'`)
is the alternative sufficient geometry.  Which of the two the
stage supplies is part of the H3/H6 residual; neither is claimed
here.  k = 12 is NOT proved. -/

/-- **(n5)/(n6) at level parameters** (one statement, `x = #H` for
(n5) and `x = #Tt` for (n6)), given the stage geometry inputs
`#G ≤ 3040 * 64^j` and `2^256 * x ≤ 2^j` (`σ ≤ ν/C₁`,
`C₁ = 2^256`).  Exponent-tight: `j + 66j + 60j + j = 128j`. -/
theorem bel_n56_level {j g x : ℕ} (hj : 1 ≤ j)
    (hg : g ≤ 3040 * 64 ^ j) (hx : 2 ^ 256 * x ≤ 2 ^ j) :
    32 * (2 ^ j * ((64 ^ j) ^ 11 * (11 * ((g + 11 * 64 ^ j + 1) ^ 10 * x))))
      ≤ (2 ^ (64 * j) / 128) * (2 ^ (64 * j) / 128) := by
  have hK : 1 ≤ 64 ^ j := Nat.one_le_pow j 64 (by norm_num)
  have hbase : g + 11 * 64 ^ j + 1 ≤ 3052 * 64 ^ j := by omega
  have hconst : 32 * 11 * 3052 ^ 10 ≤ 2 ^ 125 := by decide
  -- LHS ≤ 2^(127j+125) * x
  have hL : 32 * (2 ^ j * ((64 ^ j) ^ 11 * (11 * ((g + 11 * 64 ^ j + 1) ^ 10 * x))))
      ≤ 2 ^ (127 * j + 125) * x := by
    calc 32 * (2 ^ j * ((64 ^ j) ^ 11 * (11 * ((g + 11 * 64 ^ j + 1) ^ 10 * x))))
        ≤ 32 * (2 ^ j * ((64 ^ j) ^ 11 * (11 * ((3052 * 64 ^ j) ^ 10 * x)))) := by
          gcongr
      _ = (32 * 11 * 3052 ^ 10) * (2 ^ j * (2 ^ (66 * j) * (2 ^ (60 * j) * x))) := by
          rw [level_K11, mul_pow, level_K10]; ring
      _ ≤ 2 ^ 125 * (2 ^ j * (2 ^ (66 * j) * (2 ^ (60 * j) * x))) :=
          Nat.mul_le_mul_right _ hconst
      _ = 2 ^ (127 * j + 125) * x := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1 <;> ring
  have hR : (2 ^ (64 * j) / 128) * (2 ^ (64 * j) / 128) = 2 ^ (128 * j - 14) := by
    rw [level_E hj, ← pow_add]; congr 1; omega
  rw [hR]
  -- multiply through by 2^256 to consume hx
  refine Nat.le_of_mul_le_mul_left (a := 2 ^ 256) ?_ (by positivity)
  calc 2 ^ 256 * (32 * (2 ^ j * ((64 ^ j) ^ 11 * (11 * ((g + 11 * 64 ^ j + 1) ^ 10 * x)))))
      ≤ 2 ^ 256 * (2 ^ (127 * j + 125) * x) := Nat.mul_le_mul_left _ hL
    _ = 2 ^ (127 * j + 125) * (2 ^ 256 * x) := by ring
    _ ≤ 2 ^ (127 * j + 125) * 2 ^ j := Nat.mul_le_mul_left _ hx
    _ = 2 ^ (128 * j + 125) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (128 * j + 242) := pow2_le_pow2 (by omega)
    _ = 2 ^ 256 * 2 ^ (128 * j - 14) := by
        rw [← pow_add]; congr 1; omega

/-- Selection sums from small labels in `(2E, 4E]` lie in `(20E, 40E]`. -/
theorem ysum_bounds_of_geometry {K E : ℕ} {Js : Finset ℕ}
    (hJs : ∀ t ∈ Js, 2 * E < t ∧ t ≤ 4 * E)
    {y : Fin 10 × Fin K → ℕ} (hy : ∀ q, y q ∈ Js) (ρ : Fin 10 → Fin K) :
    20 * E < ysum y ρ ∧ ysum y ρ ≤ 40 * E := by
  constructor
  · calc 20 * E = ∑ _r : Fin 10, 2 * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ < ∑ r : Fin 10, y (r, ρ r) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun r _ => (hJs _ (hy (r, ρ r))).1)
      _ = ysum y ρ := rfl
  · calc ysum y ρ = ∑ r : Fin 10, y (r, ρ r) := rfl
      _ ≤ ∑ _r : Fin 10, 4 * E :=
          Finset.sum_le_sum fun r _ => (hJs _ (hy (r, ρ r))).2
      _ = 40 * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **(hcand1) from geometry**: targets `u ≥ 40E` dominate every
selection sum from `Js ⊆ (2E, 4E]`.  Exact form consumed by
`bel_abstract_w11`. -/
theorem hcand1_of_geometry {K E : ℕ} {Js U : Finset ℕ}
    (hJs : ∀ t ∈ Js, 2 * E < t ∧ t ≤ 4 * E)
    (hU : ∀ u ∈ U, 40 * E ≤ u) :
    ∀ u ∈ U, ∀ y : Fin 10 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ u :=
  fun u hu y hy ρ => le_trans (ysum_bounds_of_geometry hJs hy ρ).2 (hU u hu)

/-- **(hcand2) from range-cover geometry**: if `Jb` covers the whole
big-label window `(64E, hi]` and targets lie in the phase window
`128E ≤ u ≤ hi + 20E`, then every candidate `u - ysum` lies in
`[88E, hi) ⊆ (64E, hi]`, hence in `Jb`, and (hcand2) is vacuous.
Exact form consumed by `bel_abstract_w11`.  If the stage's `Jb` is
a proper "allowed" subset of the window this hypothesis is exactly
what must be supplied (or use `hcand2_of_residue`). -/
theorem hcand2_of_range_cover {K E hi Q' : ℕ} (hE : 0 < E)
    {Js Jb U : Finset ℕ}
    (hJs : ∀ t ∈ Js, 2 * E < t ∧ t ≤ 4 * E)
    (hJb : ∀ w : ℕ, 64 * E < w → w ≤ hi → w ∈ Jb)
    (hU : ∀ u ∈ U, 128 * E ≤ u ∧ u ≤ hi + 20 * E) :
    ∀ u ∈ U, ∀ y : Fin 10 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ) := by
  intro u hu y hy ρ _ hnot _
  exfalso
  exact hnot (hJb _ (by have h := ysum_bounds_of_geometry hJs hy ρ
                       have hu' := hU u hu; omega)
                    (by have h := ysum_bounds_of_geometry hJs hy ρ
                        have hu' := hU u hu; omega))

/-- **(hcand2) from residue geometry** (alternative route): if every
small label lies in one residue class `a` mod `Q'`, any two
selection sums are congruent mod `Q'`, with no condition on `Jb`. -/
theorem hcand2_of_residue {K Q' : ℕ} {Js Jb U : Finset ℕ} {a : ℤ}
    (hJs : ∀ t ∈ Js, (Q' : ℤ) ∣ (t : ℤ) - a) :
    ∀ u ∈ U, ∀ y : Fin 10 × Fin K → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ) := by
  intro u _ y hy ρ ρ' _ _
  have key : ∀ σ : Fin 10 → Fin K, (Q' : ℤ) ∣ (ysum y σ : ℤ) - 10 * a := by
    intro σ
    have h : (ysum y σ : ℤ) - 10 * a = ∑ r : Fin 10, ((y (r, σ r) : ℤ) - a) := by
      rw [ysum, Nat.cast_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_const, Finset.card_univ]
    rw [h]
    exact Finset.dvd_sum fun r _ => hJs _ (hy (r, σ r))
  have h1 := key ρ
  have h2 := key ρ'
  have := dvd_sub h1 h2
  rwa [sub_sub_sub_cancel_right] at this

end Bel11

#print axioms Bel11.bel_bad_B5_w11
#print axioms Bel11.bel_sum_coll
#print axioms Bel11.bel_sum_cong
#print axioms Bel11.bel_cand_card
#print axioms Bel11.bel_miss_total
#print axioms Bel11.bel_rs_card
#print axioms Bel11.bel_exists_good_labelling_w11
#print axioms Bel11.lev_level_bound_w11
#print axioms Bel11.lev_cumulative_bound_w11
#print axioms Bel11.bel_abstract_w11
#print axioms Bel11.LEV_iterate_phase
#print axioms Bel11.B5_of_codes

#print axioms Bel11.bel_n2_level
#print axioms Bel11.bel_n3_level
#print axioms Bel11.bel_n4_level
#print axioms Bel11.lev_level_w11

#print axioms Bel11.bel_n56_level
#print axioms Bel11.ysum_bounds_of_geometry
#print axioms Bel11.hcand1_of_geometry
#print axioms Bel11.hcand2_of_range_cover
#print axioms Bel11.hcand2_of_residue
