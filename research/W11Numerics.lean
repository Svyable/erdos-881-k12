import Init

/-
  Erdős 881 at k = 12 — the w = 11 numeric lemmas (Appendix A at w = 11).

  Pure Lean, `import Init` only (checked with the rc2 `lean` binary).
  Parameters: a = 6, L = 64, w = 11 (13-fold sums, 12 labels), Λ = 2^64,
  K = 64^i = ν^6 with ν = 2^i, E = lo(i)/128 = 2^{64i}/128, C1 = 2^256,
  i ≥ 256. The Old bound used here is the TIGHT one (see
  `research/InductionCore.lean`): at a phase, the old set has at most
  2145·K elements (1105·K from previous levels + 16·65·K accumulated
  within the level); the total through top level `top` is at most
  1105·64^top. See `research/W11-RERUN.md` for the full re-run and the
  θ ≥ β+1 settlement.

  Conventions: `A` is ν = 2^i (so `A^64 = 128 * E` says E = lo(i)/128).
  All bounds are stated in multiplied form to avoid Nat division.
-/

/-- 256^m = 4^m · 64^m. -/
theorem pow256_eq (m : Nat) : (256 : Nat) ^ m = 4 ^ m * 64 ^ m := by
  rw [← Nat.mul_pow]

/-- The workhorse: a constant times 64^m is absorbed by 256^m. -/
theorem c_mul_pow64_le_pow256 {c m : Nat} (hc : c ≤ 4 ^ m) :
    c * 64 ^ m ≤ 256 ^ m := by
  rw [pow256_eq]
  exact Nat.mul_le_mul_right _ hc

/-- (N1) at w = 11 with the TIGHT old bound: if the phase old set has at
    most 2145·K elements, then 8·(o+16K+1)^10 ≤ E. Needs only i ≥ 31
    (the hypothesis i ≥ 256 gives massive slack). -/
theorem bel_n1_tight {A E o : Nat} (hA : 2 ^ 256 ≤ A) (hE : A ^ 64 = 128 * E)
    (ho : o ≤ 2145 * A ^ 6) :
    8 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ E := by
  have hA1 : 1 ≤ A := Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 256) hA
  have hA6 : 1 ≤ A ^ 6 := Nat.one_le_pow 6 A (by omega)
  have hsum : o + 16 * A ^ 6 + 1 ≤ 2162 * A ^ 6 := by omega
  have hpow : (o + 16 * A ^ 6 + 1) ^ 10 ≤ (2162 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (2162 * A ^ 6) ^ 10 = 2162 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hconst : 1024 * 2162 ^ 10 ≤ A ^ 4 := by
    have h1 : 1024 * 2162 ^ 10 ≤ (2 ^ 256) ^ 4 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 4)
  have hstep : 1024 * (o + 16 * A ^ 6 + 1) ^ 10 ≤ A ^ 64 := by
    have e : A ^ 64 = A ^ 4 * A ^ 60 := by rw [← Nat.pow_add]
    rw [e]
    calc 1024 * (o + 16 * A ^ 6 + 1) ^ 10
        ≤ 1024 * ((2162 * A ^ 6) ^ 10) := Nat.mul_le_mul_left _ hpow
      _ = 1024 * (2162 ^ 10 * A ^ 60) := by rw [hexpand]
      _ = (1024 * 2162 ^ 10) * A ^ 60 := (Nat.mul_assoc _ _ _).symm
      _ ≤ A ^ 4 * A ^ 60 := Nat.mul_le_mul_right _ hconst
  have hmain : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10) ≤ 128 * E := by
    have e : 128 * (8 * (o + 16 * A ^ 6 + 1) ^ 10)
        = 1024 * (o + 16 * A ^ 6 + 1) ^ 10 := by
      rw [← Nat.mul_assoc, show (128 : Nat) * 8 = 1024 from by decide]
    rw [e, ← hE]; exact hstep
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

/-- (N2) at w = 11: 32·N ≤ E with N = K^10. -/
theorem bel_n2_11 {A E : Nat} (hA : 2 ^ 256 ≤ A) (hE : A ^ 64 = 128 * E) :
    32 * (A ^ 6) ^ 10 ≤ E := by
  have hstep : 128 * (32 * (A ^ 6) ^ 10) ≤ A ^ 64 := by
    have e1 : (A ^ 6) ^ 10 = A ^ 60 := by rw [← Nat.pow_mul]
    have e2 : A ^ 64 = A ^ 4 * A ^ 60 := by rw [← Nat.pow_add]
    rw [e1, e2]
    have hconst : (4096 : Nat) ≤ A ^ 4 := by
      have h1 : (4096 : Nat) ≤ (2 ^ 256) ^ 4 := by decide
      exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 4)
    calc 128 * (32 * A ^ 60) = 4096 * A ^ 60 := by
          rw [← Nat.mul_assoc, show (128 : Nat) * 32 = 4096 from by decide]
      _ ≤ A ^ 4 * A ^ 60 := Nat.mul_le_mul_right _ hconst
  have hmain : 128 * (32 * (A ^ 6) ^ 10) ≤ 128 * E := by
    rw [← hE]; exact hstep
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

/-- (N3) at w = 11, in the fork's shape: 512·N ≤ N² and 512·c ≤ 2·E give
    128·(N·E + N²·c) ≤ N²·E. -/
theorem bel_n3_11 {N E c : Nat} (h1 : 512 * N ≤ N ^ 2) (h2 : 512 * c ≤ 2 * E) :
    128 * (N * E + N ^ 2 * c) ≤ N ^ 2 * E := by
  have ha : 4 * (128 * (N * E)) ≤ N ^ 2 * E := by
    have e : 4 * (128 * (N * E)) = (512 * N) * E := by
      rw [← Nat.mul_assoc, show (4 : Nat) * 128 = 512 from by decide,
        Nat.mul_assoc]
    rw [e]; exact Nat.mul_le_mul_right _ h1
  have hb : 4 * (128 * (N ^ 2 * c)) ≤ 2 * (N ^ 2 * E) := by
    have e : 4 * (128 * (N ^ 2 * c)) = N ^ 2 * (512 * c) := by
      rw [← Nat.mul_assoc, show (4 : Nat) * 128 = 512 from by decide]
      exact Nat.mul_left_comm _ _ _
    rw [e]
    have e2 : 2 * (N ^ 2 * E) = N ^ 2 * (2 * E) := Nat.mul_left_comm _ _ _
    rw [e2]; exact Nat.mul_le_mul_left _ h2
  have hmain : 4 * (128 * (N * E + N ^ 2 * c)) ≤ 4 * (N ^ 2 * E) := by
    have e : 4 * (128 * (N * E + N ^ 2 * c))
        = 4 * (128 * (N * E)) + 4 * (128 * (N ^ 2 * c)) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [e]
    omega
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

/-- (N4) at w = 11: 32·ν·x ≤ K^11 for x ≤ hi(i) = 2^64·A^64. Needs i ≥ 69. -/
theorem bel_n4_11 {A j : Nat} (hA : 2 ^ 256 ≤ A) (hj : j ≤ 2 ^ 64 * A ^ 64) :
    32 * A * j ≤ (A ^ 6) ^ 11 := by
  have e1 : (A ^ 6) ^ 11 = A ^ 66 := by rw [← Nat.pow_mul]
  rw [e1]
  have h1 : 32 * A * j ≤ 32 * A * (2 ^ 64 * A ^ 64) :=
    Nat.mul_le_mul_left _ hj
  have e2 : 32 * A * (2 ^ 64 * A ^ 64) = 2 ^ 69 * A ^ 65 := by
    have eA : A ^ 65 = A * A ^ 64 := by rw [← Nat.pow_succ']
    have h32 : (32 : Nat) * 2 ^ 64 = 2 ^ 69 := by decide
    rw [eA]
    rw [Nat.mul_assoc, Nat.mul_left_comm A (2 ^ 64) (A ^ 64), ← Nat.mul_assoc,
      h32]
  rw [e2] at h1
  have h2 : (2 : Nat) ^ 69 ≤ A := Nat.le_trans (by decide : (2 : Nat) ^ 69 ≤ 2 ^ 256) hA
  have e3 : A ^ 66 = A * A ^ 65 := by rw [← Nat.pow_succ']
  rw [e3]
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- (N5)/(N6) at w = 11: 32·ν·K^11·11·(g+11K+1)^10·σ ≤ E², with
    g ≤ 3040K and C1·(σ+1) ≤ ν (so 2^256·σ ≤ A). -/
theorem bel_n5_11 {A E g S0 : Nat} (hA : 2 ^ 256 * (S0 + 1) ≤ A)
    (hE : A ^ 64 = 128 * E) (hg : g ≤ 3040 * A ^ 6) :
    32 * A * (A ^ 6) ^ 11 * 11 * (g + 11 * A ^ 6 + 1) ^ 10 * S0 ≤ E ^ 2 := by
  have hA1 : 1 ≤ A := Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 256)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S0 + 1)) hA)
  have hA6 : 1 ≤ A ^ 6 := Nat.one_le_pow 6 A (by omega)
  have hS : 2 ^ 256 * S0 ≤ A := by
    have e : 2 ^ 256 * (S0 + 1) = 2 ^ 256 * S0 + 2 ^ 256 := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsum : g + 11 * A ^ 6 + 1 ≤ 3052 * A ^ 6 := by omega
  have hpow : (g + 11 * A ^ 6 + 1) ^ 10 ≤ (3052 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (3052 * A ^ 6) ^ 10 = 3052 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hK : (A ^ 6) ^ 11 = A ^ 66 := by rw [← Nat.pow_mul]
  -- Keep 32 and 11 separate (32 * 11) so the reordering below is pure AC.
  have hconst : 16384 * (32 * 11) * 3052 ^ 10 ≤ 2 ^ 256 := by decide
  -- Multiply through by 16384 to clear E² = A^128/16384.
  have hE2 : 16384 * E ^ 2 = A ^ 128 := by
    have e : (128 * E) ^ 2 = 16384 * E ^ 2 := by
      rw [Nat.mul_pow, show (128 : Nat) ^ 2 = 16384 from by decide]
    rw [← e, ← hE, ← Nat.pow_mul]
  have hLHS : 32 * A * (A ^ 6) ^ 11 * 11 * (g + 11 * A ^ 6 + 1) ^ 10 * S0
      ≤ 32 * 11 * 3052 ^ 10 * S0 * A ^ 127 := by
    have eP : 32 * A * (A ^ 6) ^ 11 * 11 * (g + 11 * A ^ 6 + 1) ^ 10 * S0
        = (32 * A * (A ^ 6) ^ 11 * 11 * S0) * (g + 11 * A ^ 6 + 1) ^ 10 :=
      Nat.mul_right_comm _ _ _
    rw [eP]
    have hle : (32 * A * (A ^ 6) ^ 11 * 11 * S0) * (g + 11 * A ^ 6 + 1) ^ 10
        ≤ (32 * A * (A ^ 6) ^ 11 * 11 * S0) * (3052 ^ 10 * A ^ 60) := by
      apply Nat.mul_le_mul_left
      rw [← hexpand]; exact hpow
    have eQ : (32 * A * (A ^ 6) ^ 11 * 11 * S0) * (3052 ^ 10 * A ^ 60)
        = 32 * 11 * 3052 ^ 10 * S0 * A ^ 127 := by
      have e2 : A ^ 66 * A ^ 60 = A ^ 126 := by rw [← Nat.pow_add]
      have e3 : A * A ^ 126 = A ^ 127 := by rw [← Nat.pow_succ']
      calc (32 * A * (A ^ 6) ^ 11 * 11 * S0) * (3052 ^ 10 * A ^ 60)
          = 32 * 11 * 3052 ^ 10 * S0 * (A * (A ^ 66 * A ^ 60)) := by
            rw [hK]; ac_rfl
        _ = 32 * 11 * 3052 ^ 10 * S0 * (A * A ^ 126) := by rw [e2]
        _ = 32 * 11 * 3052 ^ 10 * S0 * A ^ 127 := by rw [e3]
    exact Nat.le_trans hle (Nat.le_of_eq eQ)
  have hmain : 16384 * (32 * A * (A ^ 6) ^ 11 * 11 *
      (g + 11 * A ^ 6 + 1) ^ 10 * S0) ≤ 16384 * E ^ 2 := by
    rw [hE2]
    have e1 : 16384 * (32 * A * (A ^ 6) ^ 11 * 11 *
        (g + 11 * A ^ 6 + 1) ^ 10 * S0)
        ≤ (16384 * (32 * 11) * 3052 ^ 10) * S0 * A ^ 127 := by
      have e2 : 16384 * (32 * 11 * 3052 ^ 10 * S0 * A ^ 127)
          = (16384 * (32 * 11) * 3052 ^ 10) * S0 * A ^ 127 := by ac_rfl
      rw [← e2]
      exact Nat.mul_le_mul_left _ hLHS
    have e3 : (16384 * (32 * 11) * 3052 ^ 10) * S0 * A ^ 127
        ≤ (2 ^ 256) * S0 * A ^ 127 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst)
    have e4 : (2 ^ 256) * S0 * A ^ 127 ≤ A * A ^ 127 :=
      Nat.mul_le_mul_right _ hS
    have e5 : A * A ^ 127 = A ^ 128 := by rw [← Nat.pow_succ']
    exact Nat.le_trans e1 (Nat.le_trans e3 (Nat.le_trans e4 (Nat.le_of_eq e5)))
  exact Nat.le_of_mul_le_mul_left hmain (by decide)

#print axioms bel_n1_tight
#print axioms bel_n2_11
#print axioms bel_n3_11
#print axioms bel_n4_11
#print axioms bel_n5_11

/-! ## Planting and stage numerics at w = 11 (W11-RERUN.md §4–§6)

(N7)/(N8) are the Prop 5.1 planting checks; (St1)–(St3) are the Prop 6.2
stage checks; the translator and level-ratio lemmas are the two arguments
the paper leaves implicit (§5–§6 of the re-run note). All Init-only.
-/

/-- (N7) at w = 11: 32·(o+x+14κ+1)^10 ≤ lo(i), x ≤ 3200·64^i,
    o, κ ≤ ν. Needs only i ≥ 30. -/
theorem plant_n7_11 {A o x k : Nat} (hA : 2 ^ 256 ≤ A)
    (ho : o ≤ A) (hk : k ≤ A) (hx : x ≤ 3200 * A ^ 6) :
    32 * (o + x + 14 * k + 1) ^ 10 ≤ A ^ 64 := by
  have hA1 : 1 ≤ A := Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 256) hA
  have hA6 : 1 ≤ A ^ 6 := Nat.one_le_pow 6 A (by omega)
  have hAle : A ≤ A ^ 6 := by
    calc A = A ^ 1 := by rw [Nat.pow_one]
      _ ≤ A ^ 6 := Nat.pow_le_pow_right hA1 (by omega)
  have hsum : o + x + 14 * k + 1 ≤ 3216 * A ^ 6 := by omega
  have hpow : (o + x + 14 * k + 1) ^ 10 ≤ (3216 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum 10
  have hexpand : (3216 * A ^ 6) ^ 10 = 3216 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hconst : 32 * 3216 ^ 10 ≤ A ^ 4 := by
    have h1 : 32 * 3216 ^ 10 ≤ (2 ^ 256) ^ 4 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 4)
  have e : A ^ 64 = A ^ 4 * A ^ 60 := by rw [← Nat.pow_add]
  rw [e]
  calc 32 * (o + x + 14 * k + 1) ^ 10
      ≤ 32 * ((3216 * A ^ 6) ^ 10) := Nat.mul_le_mul_left _ hpow
    _ = 32 * (3216 ^ 10 * A ^ 60) := by rw [hexpand]
    _ = (32 * 3216 ^ 10) * A ^ 60 := by rw [← Nat.mul_assoc]
    _ ≤ A ^ 4 * A ^ 60 := Nat.mul_le_mul_right _ hconst

/-- (N8) at w = 11: 32·(o+1)^13·(x+1)^10·(9κ+1)^11 ≤ lo(i), with the
    planting hypothesis C1·(1+o)^13·(1+κ)^11 ≤ ν. The 9 is w−2. -/
theorem plant_n8_11 {A o x k : Nat} (hA : 2 ^ 256 ≤ A)
    (hx : x ≤ 3200 * A ^ 6)
    (hplant : 2 ^ 256 * ((o + 1) ^ 13 * (k + 1) ^ 11) ≤ A) :
    32 * (o + 1) ^ 13 * (x + 1) ^ 10 * (9 * k + 1) ^ 11 ≤ A ^ 64 := by
  have hA1 : 1 ≤ A := Nat.le_trans (by decide : (1 : Nat) ≤ 2 ^ 256) hA
  have hA6 : 1 ≤ A ^ 6 := Nat.one_le_pow 6 A (by omega)
  have hsum1 : x + 1 ≤ 3201 * A ^ 6 := by omega
  have hsum2 : 9 * k + 1 ≤ 10 * (k + 1) := by omega
  have hpow1 : (x + 1) ^ 10 ≤ (3201 * A ^ 6) ^ 10 :=
    Nat.pow_le_pow_left hsum1 10
  have hpow2 : (9 * k + 1) ^ 11 ≤ (10 * (k + 1)) ^ 11 :=
    Nat.pow_le_pow_left hsum2 11
  have hexpand1 : (3201 * A ^ 6) ^ 10 = 3201 ^ 10 * A ^ 60 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hexpand2 : (10 * (k + 1)) ^ 11 = 10 ^ 11 * (k + 1) ^ 11 := by
    rw [Nat.mul_pow]
  have hstep1 : (x + 1) ^ 10 ≤ 3201 ^ 10 * A ^ 60 := by
    rw [← hexpand1]; exact hpow1
  have hstep2 : (9 * k + 1) ^ 11 ≤ 10 ^ 11 * (k + 1) ^ 11 := by
    rw [← hexpand2]; exact hpow2
  have hbound : 32 * (o + 1) ^ 13 * (x + 1) ^ 10 * (9 * k + 1) ^ 11
      ≤ (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60) * ((o + 1) ^ 13 * (k + 1) ^ 11) := by
    have e : (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60) * ((o + 1) ^ 13 * (k + 1) ^ 11)
        = (32 * (o + 1) ^ 13) * (3201 ^ 10 * A ^ 60) * (10 ^ 11 * (k + 1) ^ 11) := by
      ac_rfl
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hstep1) hstep2
  have hC : 32 * 3201 ^ 10 * 10 ^ 11 ≤ A ^ 3 := by
    have h1 : 32 * 3201 ^ 10 * 10 ^ 11 ≤ (2 ^ 256) ^ 3 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hA 3)
  have hmain : 2 ^ 256 * (32 * (o + 1) ^ 13 * (x + 1) ^ 10 * (9 * k + 1) ^ 11)
      ≤ A ^ 64 := by
    have h1 : 2 ^ 256 * (32 * (o + 1) ^ 13 * (x + 1) ^ 10 * (9 * k + 1) ^ 11)
        ≤ 2 ^ 256 * ((32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60)
          * ((o + 1) ^ 13 * (k + 1) ^ 11)) :=
      Nat.mul_le_mul_left _ hbound
    have e2 : 2 ^ 256 * ((32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60)
          * ((o + 1) ^ 13 * (k + 1) ^ 11))
        = (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60)
          * (2 ^ 256 * ((o + 1) ^ 13 * (k + 1) ^ 11)) := by
      ac_rfl
    have h2 : (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60)
          * (2 ^ 256 * ((o + 1) ^ 13 * (k + 1) ^ 11))
        ≤ (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60) * A :=
      Nat.mul_le_mul_left _ hplant
    have e3 : (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60) * A
        = (32 * 3201 ^ 10 * 10 ^ 11) * A ^ 61 := by
      have eA : A ^ 60 * A = A ^ 61 := (Nat.pow_succ A 60).symm
      calc (32 * 3201 ^ 10 * 10 ^ 11 * A ^ 60) * A
          = (32 * 3201 ^ 10 * 10 ^ 11) * (A ^ 60 * A) := by ac_rfl
        _ = (32 * 3201 ^ 10 * 10 ^ 11) * A ^ 61 := by rw [eA]
    have h3 : (32 * 3201 ^ 10 * 10 ^ 11) * A ^ 61 ≤ A ^ 3 * A ^ 61 :=
      Nat.mul_le_mul_right _ hC
    have e4 : A ^ 3 * A ^ 61 = A ^ 64 := by rw [← Nat.pow_add]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq e2)
      (Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq e3)
        (Nat.le_trans h3 (Nat.le_of_eq e4)))))
  exact Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by decide : (0 : Nat) < 2 ^ 256)) hmain

/-- (St1) at w = 11: 2·(o+1600·64^m) ≤ 256^{m+1}, for 256 ≤ i_a ≤ m and
    4o ≤ 256^{i_a}. -/
theorem stage_num1_11 {o ia m : Nat} (hia : 256 ≤ ia) (him : ia ≤ m)
    (ho : 4 * o ≤ 256 ^ ia) :
    2 * (o + 1600 * 64 ^ m) ≤ 256 ^ (m + 1) := by
  have hm : 256 ≤ m := Nat.le_trans hia him
  have h1 : 4 * o ≤ 256 ^ m :=
    Nat.le_trans ho (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 256) him)
  have h2o : 2 * o ≤ 256 ^ m := by omega
  have h256 : (256 : Nat) ^ m = 4 ^ m * 64 ^ m := by rw [← Nat.mul_pow]
  have h4 : 3200 ≤ 255 * 4 ^ m := by
    have h41 : (3200 : Nat) ≤ 255 * 4 ^ 256 := by decide
    have h42 : 255 * 4 ^ 256 ≤ 255 * 4 ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 4) hm)
    exact Nat.le_trans h41 h42
  have h3 : 3200 * 64 ^ m ≤ 255 * 256 ^ m := by
    rw [h256]
    have e : 255 * (4 ^ m * 64 ^ m) = (255 * 4 ^ m) * 64 ^ m := by
      rw [← Nat.mul_assoc]
    rw [e]
    exact Nat.mul_le_mul_right _ h4
  have e256 : (256 : Nat) ^ (m + 1) = 256 * 256 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [e256]
  omega

/-- (St1) second half at w = 11: 4·(o+1600·64^m+1040·64^{m+1}+t) ≤ 256^{m+2},
    for 256 ≤ i_a ≤ m, 4o ≤ 256^{i_a}, t ≤ 2^{m+1}. The 1040 is 16(L+1)
    at L = 64 (the paper's 1520 at L = 94). -/
theorem stage_num2_11 {o ia m t : Nat} (hia : 256 ≤ ia) (him : ia ≤ m)
    (ho : 4 * o ≤ 256 ^ ia) (ht : t ≤ 2 ^ (m + 1)) :
    4 * (o + 1600 * 64 ^ m + 1040 * 64 ^ (m + 1) + t) ≤ 256 ^ (m + 2) := by
  have hm : 256 ≤ m := Nat.le_trans hia him
  have h1 : 4 * o ≤ 256 ^ m :=
    Nat.le_trans ho (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 256) him)
  have h256 : (256 : Nat) ^ m = 4 ^ m * 64 ^ m := by rw [← Nat.mul_pow]
  have h64 : (64 : Nat) ^ (m + 1) = 64 * 64 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hA : 272640 * 64 ^ m ≤ 65527 * 256 ^ m := by
    have h41 : (272640 : Nat) ≤ 65527 * 4 ^ 256 := by decide
    have h42 : 65527 * 4 ^ 256 ≤ 65527 * 4 ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 4) hm)
    have h43 : 272640 * 64 ^ m ≤ (65527 * 4 ^ m) * 64 ^ m :=
      Nat.mul_le_mul_right _ (Nat.le_trans h41 h42)
    have e : 65527 * 256 ^ m = (65527 * 4 ^ m) * 64 ^ m := by
      rw [h256]
      rw [← Nat.mul_assoc]
    rw [e]
    exact h43
  have ht4 : 4 * t ≤ 8 * 256 ^ m := by
    have h2m : 2 ^ m ≤ 256 ^ m := Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 256) m
    have e2 : (4 : Nat) * 2 ^ (m + 1) = 8 * 2 ^ m := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm,
        show (4 : Nat) * 2 = 8 from by decide]
    calc 4 * t ≤ 4 * 2 ^ (m + 1) := Nat.mul_le_mul_left _ ht
      _ = 8 * 2 ^ m := e2
      _ ≤ 8 * 256 ^ m := Nat.mul_le_mul_left _ h2m
  have e256 : (256 : Nat) ^ (m + 2) = 65536 * 256 ^ m := by
    have e : (256 : Nat) ^ (m + 2) = 256 ^ m * 256 ^ 2 := by rw [Nat.pow_add]
    rw [e]
    have h65536 : (256 : Nat) ^ 2 = 65536 := by decide
    rw [h65536, Nat.mul_comm]
  rw [e256, h64]
  omega

/-- (St2) at w = 11: 64·(o+o²) ≤ lo(i_a) = 2^{64·i_a}, from 4o ≤ 256^{i_a}
    and i_a ≥ 1. -/
theorem stage_num3_11 {o ia : Nat} (hia : 1 ≤ ia) (ho : 4 * o ≤ 256 ^ ia) :
    64 * (o + o ^ 2) ≤ 2 ^ (64 * ia) := by
  have hU1 : 1 ≤ 256 ^ ia := Nat.one_le_pow ia 256 (by omega)
  have hoU : o ≤ 256 ^ ia := by omega
  have ho2 : o ^ 2 ≤ (256 ^ ia) ^ 2 := Nat.pow_le_pow_left hoU 2
  have hU2 : 256 ^ ia ≤ (256 ^ ia) ^ 2 := by
    calc 256 ^ ia = (256 ^ ia) ^ 1 := by rw [Nat.pow_one]
      _ ≤ (256 ^ ia) ^ 2 := Nat.pow_le_pow_right hU1 (by omega)
  have hsum : o + o ^ 2 ≤ 2 * (256 ^ ia) ^ 2 := by omega
  have hW : (256 ^ ia) ^ 2 = 2 ^ (16 * ia) := by
    have e1 : (256 : Nat) ^ ia = 2 ^ (8 * ia) := by
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_mul]
    rw [e1, ← Nat.pow_mul, show 8 * ia * 2 = 16 * ia from by omega]
  have hmain : 64 * (o + o ^ 2) ≤ 128 * (256 ^ ia) ^ 2 := by
    have h1 := Nat.mul_le_mul_left 64 hsum
    have e : 64 * (2 * (256 ^ ia) ^ 2) = 128 * (256 ^ ia) ^ 2 := by
      rw [← Nat.mul_assoc, show (64 : Nat) * 2 = 128 from by decide]
    exact Nat.le_trans h1 (Nat.le_of_eq e)
  have hfinal : 128 * 2 ^ (16 * ia) ≤ 2 ^ (64 * ia) := by
    have e : 2 ^ (64 * ia) = (2 ^ (16 * ia)) ^ 4 := by
      rw [← Nat.pow_mul, show 16 * ia * 4 = 64 * ia from by omega]
    rw [e]
    have h3 : (2 ^ (16 * ia)) ^ 3 ≥ 128 := by
      calc (128 : Nat) = 2 ^ 7 := by decide
        _ ≤ (2 ^ (16 * ia)) ^ 3 := by
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (2 ^ (16 * ia)) ^ 4 = (2 ^ (16 * ia)) ^ 3 * 2 ^ (16 * ia) :=
      Nat.pow_succ _ _
    rw [e2]
    exact Nat.mul_le_mul_right _ h3
  have hmain2 : 64 * (o + o ^ 2) ≤ 128 * 2 ^ (16 * ia) := by
    rw [← hW]; exact hmain
  exact Nat.le_trans hmain2 hfinal

/-- (St3)/(S8) at w = 11: the new state's loose bound 4|O⁺| ≤ 256^j, from the
    tight top-level bound |O⁺| ≤ 3000·64^{i₂} and the level ratio
    16j ≥ 15·i₂ (so 8j ≥ 6·i₂ + 384). -/
theorem stage_num4_11 {O i2 j : Nat} (hi2 : 256 ≤ i2) (hj : 15 * i2 ≤ 16 * j)
    (hO : O ≤ 3000 * 64 ^ i2) : 4 * O ≤ 256 ^ j := by
  have hkj : 6 * i2 ≤ 8 * j := by omega
  have hk384 : 384 ≤ 8 * j - 6 * i2 := by omega
  have e256 : (256 : Nat) ^ j = 2 ^ (8 * j) := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_mul]
  have e8 : 8 * j = 6 * i2 + (8 * j - 6 * i2) := by omega
  rw [e256, e8, Nat.pow_add]
  have h64 : (64 : Nat) ^ i2 = 2 ^ (6 * i2) := by
    have h64' : (64 : Nat) = 2 ^ 6 := by decide
    rw [h64', ← Nat.pow_mul]
  have h12000 : 12000 ≤ 2 ^ (8 * j - 6 * i2) := by
    have h1 : (12000 : Nat) ≤ 2 ^ 384 := by decide
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hk384)
  calc 4 * O ≤ 4 * (3000 * 64 ^ i2) := Nat.mul_le_mul_left _ hO
    _ = 12000 * 2 ^ (6 * i2) := by
      rw [h64, ← Nat.mul_assoc, show (4 : Nat) * 3000 = 12000 from by decide]
    _ ≤ 2 ^ (8 * j - 6 * i2) * 2 ^ (6 * i2) := Nat.mul_le_mul_right _ h12000
    _ = 2 ^ (6 * i2) * 2 ^ (8 * j - 6 * i2) := Nat.mul_comm _ _

/-- Least-number principle for a decidable predicate (Init-only; core Lean
    has no `Nat.find`). -/
theorem exists_least {p : Nat → Prop} [DecidablePred p] {n : Nat}
    (h : ∃ k, k ≤ n ∧ p k) :
    ∃ m, m ≤ n ∧ p m ∧ ∀ k, k < m → ¬ p k := by
  induction n with
  | zero =>
    obtain ⟨k, hk, hpk⟩ := h
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, by omega, hpk, fun k hk => by omega⟩
  | succ n ih =>
    by_cases h0 : ∃ k, k ≤ n ∧ p k
    · obtain ⟨m, hm, hpm, hmin⟩ := ih h0
      exact ⟨m, by omega, hpm, hmin⟩
    · obtain ⟨k, hk, hpk⟩ := h
      have hkn : k = n + 1 := by
        by_cases hc : k = n + 1
        · exact hc
        · exact absurd ⟨k, by omega, hpk⟩ h0
      subst hkn
      exact ⟨n + 1, by omega, hpk, fun j hj hpj => h0 ⟨j, by omega, hpj⟩⟩

/-- (St3) level existence at w = 11: for Q ≤ q with 4q ≤ 3Q·hi(i₂), there is
    a level j ≤ i₂+1 whose lo(j) = 2^{64j} sandwiches the middle term:
    4q·lo(j) ≤ 3Q·hi(i₂) ≤ 6Λq·lo(j) with Λ = 2^64. The window has ratio
    3Λ/2 > Λ, so some level lands in it; the proof takes the least such j. -/
theorem stage_level_11 {Q q i2 : Nat} (hQq : Q ≤ q)
    (hleft : 4 * q ≤ 3 * Q * 2 ^ (64 * (i2 + 1))) :
    ∃ j : Nat, j ≤ i2 + 1 ∧
      4 * q * 2 ^ (64 * j) ≤ 3 * Q * 2 ^ (64 * (i2 + 1)) ∧
      3 * Q * 2 ^ (64 * (i2 + 1)) ≤ 6 * 2 ^ 64 * q * 2 ^ (64 * j) := by
  have hwit : 3 * Q * 2 ^ (64 * (i2 + 1)) ≤ 6 * 2 ^ 64 * q * 2 ^ (64 * (i2 + 1)) := by
    have h1 : 3 * Q ≤ 6 * 2 ^ 64 * q := by
      have h2 : Q ≤ 2 ^ 64 * q :=
        Nat.le_trans hQq (Nat.le_mul_of_pos_left q (by decide : (0 : Nat) < 2 ^ 64))
      omega
    calc 3 * Q * 2 ^ (64 * (i2 + 1)) = (3 * Q) * 2 ^ (64 * (i2 + 1)) := rfl
      _ ≤ (6 * 2 ^ 64 * q) * 2 ^ (64 * (i2 + 1)) := Nat.mul_le_mul_right _ h1
      _ = 6 * 2 ^ 64 * q * 2 ^ (64 * (i2 + 1)) := rfl
  obtain ⟨j, hjle, hjspec, hjmin⟩ :=
    exists_least (p := fun j => 3 * Q * 2 ^ (64 * (i2 + 1))
      ≤ 6 * 2 ^ 64 * q * 2 ^ (64 * j)) (n := i2 + 1) ⟨i2 + 1, by omega, hwit⟩
  refine ⟨j, hjle, ?_, hjspec⟩
  by_cases hj0 : j = 0
  · subst hj0
    have e : 2 ^ (64 * 0) = 1 := by rw [Nat.mul_zero, Nat.pow_zero]
    rw [e, Nat.mul_one]
    exact hleft
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have hprev : ¬ 3 * Q * 2 ^ (64 * (i2 + 1))
        ≤ 6 * 2 ^ 64 * q * 2 ^ (64 * (j - 1)) :=
      hjmin (j - 1) (by omega)
    have hlt : 6 * 2 ^ 64 * q * 2 ^ (64 * (j - 1))
        < 3 * Q * 2 ^ (64 * (i2 + 1)) := by omega
    have e1 : 2 ^ (64 * j) = 2 ^ 64 * 2 ^ (64 * (j - 1)) := by
      have e : 64 * j = 64 + 64 * (j - 1) := by omega
      rw [e, Nat.pow_add]
    have h4 : 4 * q * 2 ^ (64 * j)
        ≤ 6 * 2 ^ 64 * q * 2 ^ (64 * (j - 1)) := by
      rw [e1]
      have eL : 4 * q * (2 ^ 64 * 2 ^ (64 * (j - 1)))
          = (4 * q * 2 ^ 64) * 2 ^ (64 * (j - 1)) := by
        rw [← Nat.mul_assoc]
      have eR : 6 * 2 ^ 64 * q * 2 ^ (64 * (j - 1))
          = (6 * 2 ^ 64 * q) * 2 ^ (64 * (j - 1)) := rfl
      rw [eL, eR]
      apply Nat.mul_le_mul_right
      have e1' : 4 * q * 2 ^ 64 = q * (4 * 2 ^ 64) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (4 * 2 ^ 64) q]
      have e2' : 6 * 2 ^ 64 * q = q * (6 * 2 ^ 64) := by
        rw [Nat.mul_right_comm, Nat.mul_assoc, Nat.mul_comm q (2 ^ 64),
          ← Nat.mul_assoc, Nat.mul_comm (6 * 2 ^ 64) q]
      rw [e1', e2']
      exact Nat.mul_le_mul_left _ (by decide : 4 * 2 ^ 64 ≤ 6 * 2 ^ 64)
    omega

/-- Translators (Lemma 3.2, written out): a sequence with x_{n+1} ≥ 5·x_n + 1
    grows 5× per step, so from any term ≥ lo(j) = 2^{64j}, the 28th later
    term already reaches lo(j+1) = 2^{64(j+1)} (5^28 > 2^64). Hence at most
    29 translators land in any one level. -/
theorem translators_per_level {f : Nat → Nat} (hf : ∀ n, 5 * f n + 1 ≤ f (n + 1))
    {j a : Nat} (hlo : 2 ^ (64 * j) ≤ f a) :
    2 ^ (64 * (j + 1)) ≤ f (a + 28) := by
  have hgrow : ∀ k : Nat, 5 ^ k * f a ≤ f (a + k) := by
    intro k
    induction k with
    | zero =>
      exact Nat.le_of_eq (by rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero])
    | succ k ih =>
      have h1 : 5 ^ (k + 1) * f a = 5 * (5 ^ k * f a) := by
        rw [Nat.pow_succ]
        ac_rfl
      have h2 : 5 * (5 ^ k * f a) ≤ 5 * f (a + k) := Nat.mul_le_mul_left _ ih
      have h3 : 5 * f (a + k) ≤ f (a + k + 1) := by
        have h := hf (a + k)
        omega
      have e : a + (k + 1) = a + k + 1 := by rw [Nat.add_assoc]
      rw [e]
      exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq h1) h2) h3
  have h5 : (2 : Nat) ^ 64 ≤ 5 ^ 28 := by decide
  have e : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by
    rw [show 64 * (j + 1) = 64 * j + 64 from by omega, Nat.pow_add]
  rw [e]
  calc 2 ^ (64 * j) * 2 ^ 64 ≤ f a * 2 ^ 64 := Nat.mul_le_mul_right _ hlo
    _ ≤ f a * 5 ^ 28 := Nat.mul_le_mul_left _ h5
    _ = 5 ^ 28 * f a := Nat.mul_comm _ _
    _ ≤ f (a + 28) := hgrow 28

/-- Level-ratio lemma (W11-RERUN.md §6): the stage gap d ≥ 25600·2^{64·i_a}
    forces i₂ ≥ 16·i_a, so the bottom level j ≥ (15/16)·i₂ stays within
    94% of the top level and the (N1) check keeps its slack. -/
theorem level_ratio {ia i2 d : Nat} (hd : 25600 * 2 ^ (64 * ia) ≤ d) (hi2 : d ≤ i2) :
    16 * ia ≤ i2 := by
  have h1 : ia ≤ 2 ^ (64 * ia) := by
    have h2 : ia < 2 ^ ia := Nat.lt_two_pow_self
    have h3 : 2 ^ ia ≤ 2 ^ (64 * ia) :=
      Nat.pow_le_pow_right (by omega : (1 : Nat) ≤ 2) (by omega)
    omega
  calc 16 * ia ≤ 16 * 2 ^ (64 * ia) := Nat.mul_le_mul_left _ h1
    _ ≤ 25600 * 2 ^ (64 * ia) :=
      Nat.mul_le_mul_right _ (by omega : (16 : Nat) ≤ 25600)
    _ ≤ d := hd
    _ ≤ i2 := hi2

#print axioms plant_n7_11
#print axioms plant_n8_11
#print axioms stage_num1_11
#print axioms stage_num2_11
#print axioms stage_num3_11
#print axioms stage_num4_11
#print axioms stage_level_11
#print axioms translators_per_level
#print axioms level_ratio
