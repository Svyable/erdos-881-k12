import Init

/-
  Erdős 881 at k = 12 — parameter-feasibility lemmas.

  Pure Lean (only `import Init`), so this file elaborates on this cell with a
  bare `lean` invocation. It checks the EXPONENT-LEVEL content of the exact
  integer computation in `research/parameter-feasibility.py` (run at ν = 2^512):
  the (N4)+(N5) pair forces a ≥ 6 and L = 6w−2; (N1)-tight needs L ≥ 10a+1;
  hence w = 10 is impossible for every a, and w = 11 works at a = 6.

  The one lemma this file does NOT prove is the tight Old bound itself
  (`old_card_tight` below, sorry-marked): that the stage machinery really
  adds at most 16(L+1)·64^j new quotients at level j. The geometric-sum half
  of it (per-level bounds imply the total bound) IS proved here
  (`total_bound`); the per-level bound is the unproved input from Props 4.2–4.4.
-/

/-- Total number of quotients added through level `i`, given per-level counts `f`. -/
def totalAdded : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, i + 1 => totalAdded f i + f (i + 1)

/-- Geometric-sum half of the tight Old bound: per-level bounds
    `f j ≤ 16(L+1)·64^j` imply the total through level `i` is at most
    `16(L+1)·(64^(i+1) − 1)/63`, stated in the subtraction-free form
    `63 * total + 16(L+1) ≤ 16(L+1) * 64^(i+1)`. -/
theorem total_bound (f : Nat → Nat) (L : Nat) (i : Nat)
    (hf : ∀ j, f j ≤ 16 * (L + 1) * 64 ^ j) :
    63 * totalAdded f i + 16 * (L + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1) := by
  induction i with
  | zero =>
    show 63 * 0 + 16 * (L + 1) ≤ 16 * (L + 1) * 64
    omega
  | succ i ih =>
    have hfi : f (i + 1) ≤ 16 * (L + 1) * 64 ^ (i + 1) := hf (i + 1)
    have he : 16 * (L + 1) * (64 ^ (i + 1) * 64)
        = 64 * (16 * (L + 1) * 64 ^ (i + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
    show 63 * (totalAdded f i + f (i + 1)) + 16 * (L + 1)
        ≤ 16 * (L + 1) * (64 ^ (i + 1) * 64)
    rw [he]
    omega

/-- (N4)+(N5) force a ≥ 6. (N4): L + 2 ≤ a*w. (N5), cleared of the
    truncated subtraction: a*(2*w) + 2 ≤ 2*L + a. -/
theorem n4_n5_force_a_ge_six (a L w : Nat)
    (h4 : L + 2 ≤ a * w) (h5 : a * (2 * w) + 2 ≤ 2 * L + a) :
    6 ≤ a := by
  have e : a * (2 * w) = 2 * (a * w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
  rw [e] at h5
  omega

/-- w = 10 is impossible for every a: (N1)-tight needs L ≥ 10a+1 while (N4)
    caps L ≤ 10a−2. -/
theorem w10_impossible (a L : Nat)
    (h4 : L + 2 ≤ a * 10) (h1 : 10 * a + 1 ≤ L) : False := by
  omega

/-- w = 11 works at a = 6, L = 64: all three exponent-level constraints hold
    (N4: 66 ≥ 66; N5: 128 ≥ 128; N1-tight: 64 ≥ 61). -/
theorem w11_feasible :
    (64 + 2 ≤ 6 * 11) ∧ (6 * (2 * 11) + 2 ≤ 2 * 64 + 6) ∧ (10 * 6 + 1 ≤ 64) := by
  decide

/-- The per-level addition count of the actual stage machinery: opaque here,
    since the stage definitions (Props 4.2–4.4, §6) live in the full
    development, not in this file. `old_card_tight` below is the claim about
    it that the k = 12 extension needs. -/
opaque stageAdded : Nat → Nat → Nat

/-- THE unproved input for the k = 12 extension: the stage machinery really
    adds at most 16(L+1)·64^j new quotients at level j (Prop 4.3's per-level
    bound). Given this, `total_bound` above yields the tight Old bound
    |Old| ≲ 17(L+1)·K. Proved by induction over stages from Prop 4.3 + the
    (St3) level jumps — NOT done here (sorry). -/
theorem old_card_tight (L j : Nat) :
    stageAdded L j ≤ 16 * (L + 1) * 64 ^ j := by
  sorry
