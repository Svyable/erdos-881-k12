import Init

/-
  Erdős 881 at k = 12 — H1 (BEL selection at w = 11) + H7 (level ratio).

  Pure Lean (`import Init` only). Parameters: w = 11 (13-fold sums,
  11 labels per representation: 10 small rows + 1 big), L = 64, a = 6,
  K_j = 64^j, Λ = 2^64, E_j = 2^(64j)/128, C1 = 2^256, levels ≥ 256.
  See `research/BEL-H7.md` for the paper-level re-run of Prop 4.2 at
  w = 11 and the exact falsification computation
  (`research/bel-h7-falsify.py`).

  Status: counting/abstract-core reduction. k = 12 is NOT proved.
  What this file proves:

  H7 — the level-ratio threshold is EXACT, and the bare ratio is false:
  * `h7_n1_of_slack` — phase at level `j ≤ t`, old set `o ≤ 1700·64^t`
    (the invariant coefficient of `OldCardTight.lean`), slack
    `15t + 30 ≤ 16j` ⟹ (N1) at level `j`:
    `1024·(o + 11·64^j + 1)^10 ≤ 2^(64j)` (11 = label count at w = 11).
  * `h7_n1_fails_of_slack` — necessity: saturating `o = 1700·64^t` and
    `16j ≤ 15t + 29` ⟹ (N1) fails. So slack 30 is the exact threshold;
    the ledger's bare `j/t > 15/16` is NOT sufficient as stated.
  * `h7_bare_ratio_counterexample` — `t = 256, j = 240`: `15t = 16j`
    yet (N1) fails for the saturating old set (by ≈ 2^117).
  * `h7_slack_of_stage_gap` — discharge from the stage construction:
    the (St3) sandwich gives `Λ^t ≤ 2q·Λ^j` (Λ = 2^64, `q = Q⁺`) and
    the stage gap gives `25600q ≤ t` (`i₂ = m+2+d`, `d ≥ 25600Q⁺`);
    together they force `15t + 30 ≤ 16j` with enormous margin.
  * `h7_phase_n1` — a phase at any level `p` with `j ≤ p ≤ t` then
    satisfies (N1), given the two stage-gap hypotheses.

  H1 — BEL at w = 11, abstract core + sharp label count:
  * `bel_markov` — Markov counting: `M · #{i < n : M ≤ f i} ≤ Σ f`.
  * `bel_exists_good` — union bound over the four bad events B1–B4:
    if each bad count satisfies `8·count ≤ n` and `n > 0`, some
    labelling `i < n` avoids all four. (The event-probability bounds
    themselves are the (N1)–(N5) numerics; see BEL-H7.md §2.)
  * `bel_cand_gt_half` — the candidate count: `4·coll < N`, `4e < N`
    and `cand + e + coll ≥ N` give `N < 2·cand` (so `|Cand| > N/2`,
    N = K^10 at w = 11).
  * `bel_minor_forcing` / `bel_minor_forcing_pt` — the 2×2-minor
    endgame at w = 11: β constant `= t ≥ 1` on the 11 representation
    labels with `Σβ ≤ 11` forces `t = 1` (the `u = h ∈ H` exclusion);
    with a `∅` slot (`Σβ ≤ 10`, the P_t case) it is impossible.
  * `per_level_sharp_w11` — sharp label count: 10K small + K big
    labels, so per phase `|V| ≤ 11K` (not the w = 16 count 16K kept
    as an overestimate in earlier files), 65 phases ⟹ ordinary
    additions `≤ 715·64^j`, and with translators + planting
    `≤ 717·64^j` (vs 1042·64^j before; the 1700 invariant therefore
    has strictly more slack than `OldCardTight.lean` used).
  * `bel_n1_sharp` — same-level (N1) with the sharp 11K label term:
    `o ≤ 2742·A^6`, `A ≥ 2^32` ⟹ `8·(o + 11A^6 + 1)^10 ≤ E`.

  What remains open: the BEL event bounds as statements about the real
  labelling space (B1–B4 counting over labellings, LabelCount facts),
  LEV/LOW/PLANT/stage assembly — i.e. discharging H1's hypotheses for
  the real machinery, exactly as ledgered in OLD-CARD-TIGHT.md.
  Nothing here is submission-ready.
-/

/-! ## H7: exact level-ratio threshold -/

/-- Sufficiency: slack `15t + 30 ≤ 16j` (phase level `j ≤ t`, old set
    within the invariant `o ≤ 1700·64^t`) gives (N1) at level `j`,
    in multiplied form `1024·(o + 11·64^j + 1)^10 ≤ 2^(64j)`
    (i.e. `8·(o + 11K_j + 1)^10 ≤ E_j`). The constant is exact:
    `o + 11·64^j + 1 ≤ 1712·64^t` and `1024·1712^10 < 2^120`. -/
theorem h7_n1_of_slack {o t j : Nat} (ht : 1 ≤ t) (hjt : j ≤ t)
    (ho : o ≤ 1700 * 64 ^ t) (hslack : 15 * t + 30 ≤ 16 * j) :
    1024 * (o + 11 * 64 ^ j + 1) ^ 10 ≤ 2 ^ (64 * j) := by
  have h64t : 1 ≤ 64 ^ t := Nat.one_le_pow t 64 (by omega)
  have h64jt : 64 ^ j ≤ 64 ^ t :=
    Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64) hjt
  have h11 : 11 * 64 ^ j ≤ 11 * 64 ^ t := Nat.mul_le_mul_left 11 h64jt
  have hsum : o + 11 * 64 ^ j + 1 ≤ 1712 * 64 ^ t := by omega
  have hpow : (o + 11 * 64 ^ j + 1) ^ 10 ≤ (1712 * 64 ^ t) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (1712 * 64 ^ t) ^ 10 = 1712 ^ 10 * 2 ^ (60 * t) := by
    have e64 : (64 : Nat) ^ t = 2 ^ (6 * t) := by
      have h : (64 : Nat) = 2 ^ 6 := by decide
      rw [h, ← Nat.pow_mul]
    rw [Nat.mul_pow, e64, ← Nat.pow_mul, show (6 * t) * 10 = 60 * t from by omega]
  have hconst : 1024 * 1712 ^ 10 ≤ 2 ^ 120 := by decide
  calc 1024 * (o + 11 * 64 ^ j + 1) ^ 10
      ≤ 1024 * (1712 ^ 10 * 2 ^ (60 * t)) := by
        rw [← hexpand]; exact Nat.mul_le_mul_left _ hpow
    _ = (1024 * 1712 ^ 10) * 2 ^ (60 * t) := by rw [Nat.mul_assoc]
    _ ≤ 2 ^ 120 * 2 ^ (60 * t) := Nat.mul_le_mul_right _ hconst
    _ = 2 ^ (120 + 60 * t) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (64 * j) :=
        Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2) (by omega)

/-- Necessity: with a saturating old set `o = 1700·64^t`, slack
    `16j ≤ 15t + 29` makes (N1) fail. `1024·1700^10 > 2^117`, so the
    threshold `15t + 30 ≤ 16j` of `h7_n1_of_slack` is exact. -/
theorem h7_n1_fails_of_slack {t j : Nat} (hslack : 16 * j ≤ 15 * t + 29) :
    ¬ 1024 * (1700 * 64 ^ t + 11 * 64 ^ j + 1) ^ 10 ≤ 2 ^ (64 * j) := by
  intro h
  have hsum : 1700 * 64 ^ t ≤ 1700 * 64 ^ t + 11 * 64 ^ j + 1 := by omega
  have hpow : (1700 * 64 ^ t) ^ 10
      ≤ (1700 * 64 ^ t + 11 * 64 ^ j + 1) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (1700 * 64 ^ t) ^ 10 = 1700 ^ 10 * 2 ^ (60 * t) := by
    have e64 : (64 : Nat) ^ t = 2 ^ (6 * t) := by
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      rw [h64, ← Nat.pow_mul]
    rw [Nat.mul_pow, e64, ← Nat.pow_mul, show (6 * t) * 10 = 60 * t from by omega]
  have hconst : 2 ^ 117 < 1024 * 1700 ^ 10 := by decide
  have hupper : 2 ^ (64 * j) ≤ 2 ^ (60 * t + 116) :=
    Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2) (by omega)
  have hlower : 2 ^ (60 * t + 117)
      < 1024 * (1700 * 64 ^ t + 11 * 64 ^ j + 1) ^ 10 := by
    calc 2 ^ (60 * t + 117) = 2 ^ 117 * 2 ^ (60 * t) := by
          rw [show 60 * t + 117 = 117 + 60 * t from by omega, Nat.pow_add]
      _ < (1024 * 1700 ^ 10) * 2 ^ (60 * t) :=
          Nat.mul_lt_mul_of_pos_right hconst (Nat.one_le_pow _ _ (by omega))
      _ = 1024 * (1700 * 64 ^ t) ^ 10 := by rw [hexpand, Nat.mul_assoc]
      _ ≤ 1024 * (1700 * 64 ^ t + 11 * 64 ^ j + 1) ^ 10 :=
          Nat.mul_le_mul_left _ hpow
  have hmono : 2 ^ (60 * t + 116) < 2 ^ (60 * t + 117) :=
    Nat.pow_lt_pow_right (by omega : (1 : Nat) < 2) (by omega)
  omega

/-- The bare ratio `15t ≤ 16j` (the ledger's `j/t ≥ 15/16`) does NOT
    suffice: at `t = 256, j = 240` it holds with equality, yet (N1)
    fails for the saturating old set. The `+30` slack is load-bearing
    as a hypothesis; `h7_slack_of_stage_gap` shows the construction
    supplies far more than 30. -/
theorem h7_bare_ratio_counterexample :
    15 * 256 ≤ 16 * 240 ∧
    ¬ 1024 * (1700 * 64 ^ 256 + 11 * 64 ^ 240 + 1) ^ 10 ≤ 2 ^ (64 * 240) :=
  ⟨by omega, h7_n1_fails_of_slack (t := 256) (j := 240) (by omega)⟩

/-- Discharge from the stage construction. Hypotheses, as produced by
    the stage at w = 11 (paper §6.4 + Appendix A (St3), Λ = 2^64):
    `Λ^t ≤ 2q·Λ^j` where `t = i₂` is the previous top level,
    `j = i_a⁺` the new bottom level, `q = Q⁺` — from the (St3)
    sandwich `3Q·hi(t) ≤ 6Λq·lo(j)` with `Q ≥ 1`, `hi(t) = Λ^(t+1)`,
    `lo(j) = Λ^j`; and `25600q ≤ t` — from `t = m+2+d`,
    `d = 25600Q⁺ + c_*n_b + 4·max Tr + 1`. Conclusion: the exact
    slack `15t + 30 ≤ 16j` holds. In fact `t - j` is at most
    `log_Λ(2q)`, so the margin over 30 is enormous. -/
theorem h7_slack_of_stage_gap {t j q : Nat} (hjt : j ≤ t)
    (hsandwich : 2 ^ (64 * t) ≤ 2 * q * 2 ^ (64 * j))
    (hgap : 25600 * q ≤ t) :
    15 * t + 30 ≤ 16 * j := by
  -- s = t - j; the sandwich gives 2^(64s) ≤ 2q, the gap 12800·2^(64s) ≤ t.
  obtain ⟨s, hs⟩ : ∃ s, t = j + s := ⟨t - j, by omega⟩
  subst hs
  have hpow : 2 ^ (64 * (j + s)) = 2 ^ (64 * j) * 2 ^ (64 * s) := by
    rw [show 64 * (j + s) = 64 * j + 64 * s from by omega, Nat.pow_add]
  rw [hpow] at hsandwich
  have hcancel : 2 ^ (64 * s) ≤ 2 * q := by
    have e : 2 * q * 2 ^ (64 * j) = 2 ^ (64 * j) * (2 * q) := Nat.mul_comm _ _
    rw [e] at hsandwich
    exact Nat.le_of_mul_le_mul_left hsandwich (Nat.one_le_pow _ _ (by omega))
  have hcore : 12800 * 2 ^ (64 * s) ≤ j + s := by omega
  have hslt : s < 2 ^ (64 * s) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : 2 ^ s ≤ 2 ^ (64 * s) :=
      Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2) (by omega)
    omega
  -- If slack failed, t = j + s ≤ 16s + 29, against 12800(s+1) ≤ t.
  by_cases hcon : 15 * (j + s) + 30 ≤ 16 * j
  · exact hcon
  · omega

/-- H7 assembled: a phase at level `p` between the new bottom `j` and
    the previous top `t`, with old set within the invariant, satisfies
    (N1) at level `p`, given the stage-gap hypotheses. This is the
    cross-level (N1) input BEL needs at w = 11. -/
theorem h7_phase_n1 {o t j p q : Nat} (ht : 1 ≤ t) (hjp : j ≤ p)
    (hpt : p ≤ t) (ho : o ≤ 1700 * 64 ^ t)
    (hsandwich : 2 ^ (64 * t) ≤ 2 * q * 2 ^ (64 * j))
    (hgap : 25600 * q ≤ t) :
    1024 * (o + 11 * 64 ^ p + 1) ^ 10 ≤ 2 ^ (64 * p) := by
  have hslack_j : 15 * t + 30 ≤ 16 * j :=
    h7_slack_of_stage_gap (Nat.le_trans hjp hpt) hsandwich hgap
  exact h7_n1_of_slack ht hpt ho (by omega)

/-! ## H1: BEL abstract core at w = 11 -/

/-- Count of `i < n` satisfying a decidable predicate (Init-only). -/
def countP (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | n + 1 => countP p n + (if p n then 1 else 0)

/-- Sum of `f` over `i < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- Markov counting (BEL's `bel_markov` shape): the number of
    labellings with `M ≤ f i`, times `M`, is at most the total. -/
theorem bel_markov (f : Nat → Nat) (M : Nat) :
    ∀ n : Nat, M * countP (fun i => M ≤ f i) n ≤ sumTo f n := by
  intro n
  induction n with
  | zero => simp [countP, sumTo]
  | succ n ih =>
    show M * (countP (fun i => M ≤ f i) n + (if M ≤ f n then 1 else 0))
        ≤ sumTo f n + f n
    by_cases h : M ≤ f n
    · rw [if_pos h, Nat.mul_add, Nat.mul_one]; omega
    · rw [if_neg h, Nat.add_zero]; omega

/-- Union bound over four bad events (B1–B4): if each bad count is at
    most an eighth of the labelling space (`8·count ≤ n`, `n > 0`),
    some labelling avoids all four. -/
theorem bel_exists_good (B1 B2 B3 B4 : Nat → Prop)
    [DecidablePred B1] [DecidablePred B2] [DecidablePred B3]
    [DecidablePred B4] {n : Nat} (hn : 0 < n)
    (h1 : 8 * countP B1 n ≤ n) (h2 : 8 * countP B2 n ≤ n)
    (h3 : 8 * countP B3 n ≤ n) (h4 : 8 * countP B4 n ≤ n) :
    ∃ i, i < n ∧ ¬ B1 i ∧ ¬ B2 i ∧ ¬ B3 i ∧ ¬ B4 i := by
  -- Count of a disjunction is at most the sum of counts.
  have hunion : ∀ (p q : Nat → Prop) [DecidablePred p] [DecidablePred q],
      ∀ m : Nat, countP (fun i => p i ∨ q i) m ≤ countP p m + countP q m := by
    intro p q _ _ m
    induction m with
    | zero => simp [countP]
    | succ m ih =>
      show countP (fun i => p i ∨ q i) m + (if p m ∨ q m then 1 else 0)
          ≤ (countP p m + (if p m then 1 else 0))
            + (countP q m + (if q m then 1 else 0))
      by_cases hp : p m <;> by_cases hq : q m <;>
        simp [hp, hq] <;> omega
  -- If every labelling were bad, the union count would be n.
  have hall : ∀ (p : Nat → Prop) [DecidablePred p], ∀ m : Nat,
      (∀ i, i < m → p i) → countP p m = m := by
    intro p _ m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show countP p m + (if p m then 1 else 0) = m + 1
      rw [ih (fun i hi => hm i (by omega)), if_pos (hm m (by omega))]
  apply Classical.byContradiction
  intro hcon
  have hbad : ∀ i, i < n → B1 i ∨ B2 i ∨ B3 i ∨ B4 i := by
    intro i hi
    by_cases hb1 : B1 i
    · exact Or.inl hb1
    · by_cases hb2 : B2 i
      · exact Or.inr (Or.inl hb2)
      · by_cases hb3 : B3 i
        · exact Or.inr (Or.inr (Or.inl hb3))
        · by_cases hb4 : B4 i
          · exact Or.inr (Or.inr (Or.inr hb4))
          · exact absurd ⟨i, hi, hb1, hb2, hb3, hb4⟩ hcon
  have hcount := hall (fun i => B1 i ∨ B2 i ∨ B3 i ∨ B4 i) n hbad
  have hle1 := hunion B1 (fun i => B2 i ∨ B3 i ∨ B4 i) n
  have hle2 := hunion B2 (fun i => B3 i ∨ B4 i) n
  have hle3 := hunion B3 B4 n
  omega

/-- Candidate count at w = 11 (N = K^10 selections): outside B2 ∪ B3,
    collisions `coll` and non-allowed selections `e` each satisfy
    `4·coll < N`, `4e < N` (from `coll < N/4` and `e² ≤ cong < N²/16`),
    and `cand + e + coll ≥ N`; hence `|Cand| > N/2`, the input to the
    P_m avoidance count (N4). -/
theorem bel_cand_gt_half {N e coll cand : Nat}
    (he : 4 * e < N) (hcoll : 4 * coll < N)
    (hcover : N ≤ cand + e + coll) :
    N < 2 * cand := by omega

/-- Minor endgame, P_h case at w = 11: β constant `= t ≥ 1` on the 11
    representation labels, `Σβ ≤ 11` (one `o` slot + 10 code slots),
    forces `t = 1` — then every code slot is a label and the two
    equations give `u = h ∈ H`, excluded by hypothesis. -/
theorem bel_minor_forcing {t sumβ : Nat} (ht : 1 ≤ t)
    (hconst : 11 * t ≤ sumβ) (hsum : sumβ ≤ 11) :
    t = 1 := by omega

/-- Minor endgame, P_t case at w = 11: a `∅` code slot gives
    `Σβ ≤ 10`, so β constant `= t ≥ 1` on 11 labels is impossible;
    the 2×2 minor is nonzero and the probability is `≤ 1/E²`. -/
theorem bel_minor_forcing_pt {t sumβ : Nat} (ht : 1 ≤ t)
    (hconst : 11 * t ≤ sumβ) (hsum : sumβ ≤ 10) :
    False := by omega

/-- Total additions over indices `1..n` (same convention as
    `OldCardTight.lean`). -/
def totalAdded : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, i + 1 => totalAdded f i + f (i + 1)

theorem sum_const_bound (g : Nat → Nat) (c : Nat) :
    ∀ n : Nat, (∀ j, 1 ≤ j → j ≤ n → g j ≤ c) → totalAdded g n ≤ n * c := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro hg
    have hih := ih (fun j h1 h2 => hg j h1 (by omega))
    have hgn : g (n + 1) ≤ c := hg (n + 1) (by omega) (by omega)
    have e : (n + 1) * c = n * c + c := by rw [Nat.add_mul, Nat.one_mul]
    show totalAdded g n + g (n + 1) ≤ (n + 1) * c
    rw [e]
    omega

/-- Sharp per-level allowance at w = 11. Labels: 10 rows of K small
    labels + K big labels, so a phase adds `|V| ≤ 11K` quotients
    (Prop 4.2(ii) at w = 11; the 16K in earlier files is the w = 16
    label count kept as an overestimate). 65 phases (L+1, L = 64)
    give ordinary `≤ 715·64^j`; translators `≤ 29 ≤ 64^j` and
    planting `≤ 64^j` (absorbed, `OldCardTight.lean`) give
    `≤ 717·64^j` per level, against 1042·64^j before. -/
theorem per_level_sharp_w11 {j ordinary translators planting : Nat}
    (hj : 1 ≤ j) (phase : Nat → Nat)
    (hphase : ∀ p, 1 ≤ p → p ≤ 65 → phase p ≤ 11 * 64 ^ j)
    (hord : ordinary ≤ totalAdded phase 65)
    (htr : translators ≤ 29) (hplant : planting ≤ 64 ^ j) :
    ordinary + translators + planting ≤ 717 * 64 ^ j := by
  have hsum := sum_const_bound phase (11 * 64 ^ j) 65 hphase
  have e65 : 65 * (11 * 64 ^ j) = 715 * 64 ^ j := by
    rw [← Nat.mul_assoc, show (65 : Nat) * 11 = 715 from by decide]
  have h29 : 29 ≤ 64 ^ j := by
    calc (29 : Nat) ≤ 64 ^ 1 := by decide
      _ ≤ 64 ^ j := Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 64) hj
  omega

/-- Same-level (N1) with the sharp 11K label term and the invariant
    coefficient: `o ≤ 2742·A^6` (1700 invariant + 1042 within-level,
    both now overestimates), `A = 2^j ≥ 2^32`, `E = A^64/128` gives
    `8·(o + 11A^6 + 1)^10 ≤ E`. -/
theorem bel_n1_sharp {A E o : Nat} (hA : 2 ^ 32 ≤ A)
    (hE : A ^ 64 = 128 * E) (ho : o ≤ 2742 * A ^ 6) :
    8 * (o + 11 * A ^ 6 + 1) ^ 10 ≤ E := by
  have hA6 : 1 ≤ A ^ 6 :=
    Nat.one_le_pow 6 A (Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 32) hA)
  have hsum : o + 11 * A ^ 6 + 1 ≤ 2754 * A ^ 6 := by omega
  have hpow : (o + 11 * A ^ 6 + 1) ^ 10 ≤ (2754 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (2754 * A ^ 6) ^ 10 = 2754 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hconst : 1024 * 2754 ^ 10 ≤ A ^ 4 := by
    have h1 : 1024 * 2754 ^ 10 ≤ (2 ^ 32) ^ 4 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 4)
  have hstep : 1024 * (o + 11 * A ^ 6 + 1) ^ 10 ≤ A ^ 64 := by
    have e : A ^ 64 = A ^ 4 * A ^ 60 := by rw [← Nat.pow_add]
    rw [e]
    calc 1024 * (o + 11 * A ^ 6 + 1) ^ 10
        ≤ 1024 * ((2754 * A ^ 6) ^ 10) := Nat.mul_le_mul_left _ hpow
      _ = 1024 * (2754 ^ 10 * A ^ 60) := by rw [hexpand]
      _ = (1024 * 2754 ^ 10) * A ^ 60 := (Nat.mul_assoc _ _ _).symm
      _ ≤ A ^ 4 * A ^ 60 := Nat.mul_le_mul_right _ hconst
  have hmain : 128 * (8 * (o + 11 * A ^ 6 + 1) ^ 10) ≤ 128 * E := by
    have e : 128 * (8 * (o + 11 * A ^ 6 + 1) ^ 10)
        = 1024 * (o + 11 * A ^ 6 + 1) ^ 10 := by
      rw [← Nat.mul_assoc, show (128 : Nat) * 8 = 1024 from by decide]
    rw [e, ← hE]
    exact hstep
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

#print axioms h7_n1_of_slack
#print axioms h7_n1_fails_of_slack
#print axioms h7_bare_ratio_counterexample
#print axioms h7_slack_of_stage_gap
#print axioms h7_phase_n1
#print axioms bel_markov
#print axioms bel_exists_good
#print axioms bel_cand_gt_half
#print axioms bel_minor_forcing
#print axioms bel_minor_forcing_pt
#print axioms per_level_sharp_w11
#print axioms bel_n1_sharp
