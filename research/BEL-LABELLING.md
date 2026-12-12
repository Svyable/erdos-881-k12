# Erdős 881 at k = 12 — H1 B1–B4 real labelling + phase assembly + LEV iteration (H2 core)

Status: **B1–B4 formalized over the real labelling space, assembled into
`bel_abstract_w11` (Prop 4.2 phase at w = 11, conditional on numeric
hypotheses (n1)–(n6) + hcand geometry), and `LEV_iterate_phase` iterates
a phase N times. k = 12 is NOT proved.** Lean:
`research/BelLabelling11.lean` (narrow Mathlib imports; see PR body for
build/axiom evidence). Conditional/reduction layer; not submission-ready
(publication gate: full unconditional proof).

Labelling space: `Ω = Fintype.piFinset J`, `J : Lab11 K → Finset ℕ`,
`Lab11 K = (Fin 10 × Fin K) ⊕ Fin K` — 10 rows of K small labels + K big
labels, `|Lab11 K| = 11K`, selections `N = K^10`, representation = 10
small + 1 big = 11 labels. `D ≤ #(J l)` for all labels (phase: `D = E`).

## Bridge intersections (arXiv × MSC, CO × LO × OC)

- arXiv:2612.07791 (Guillabert–Camelo, order 17) Prop 4.2 × MSC 05Cxx /
  11Bxx (additive bases, B5 sets): B1 B5 pair codes, B2 selection
  collisions, B3 congruences mod Q', B4 candidate avoidance (P_m) +
  spoiled representations (P_h/P_t, 2×2 minor).
- × MSC 68V15 (theorem proving): LabelCount primitives L1 linear form,
  L2 two independent forms, L3 congruence class, L4 avoidance/Bernoulli,
  L5 union bound — w-generic, instantiated at Fin 10 / 11 labels.
- CO × LO × OC: CO = first-moment/Markov counting over Ω (no probability
  space, exact cardinal inequalities); LO = exact piFinset statements,
  choice/filter assembly; OC = sharp constants (11K not 16K, cumulative
  729·64^t inside the 1700 invariant, exact H7 slack 30 from BelH7.lean).

## Theorems proved

- **B1** `bel_bad_B5_w11`: `#Bad * D ≤ (#Old + 11K + 1)^10 * #Ω`.
- **B2** `bel_sum_coll`: `(∑ z ∈ Ω, bcoll z) * D ≤ K^20 * #Ω`.
- **B3** `bel_sum_cong`: `(∑ z ∈ Ω, bcong q' z) * D ≤ (K^10 * D + K^20 * c) * #Ω`.
- **B4** `bel_cand_card`: `K^10 ≤ 2 * #Cand` off B2∪B3;
  `bel_miss_total`: `#Bad * (K * K^10) ≤ 2 * #Jb * #Ω` (P_m);
  `bel_rs_card`: `#Bad * D^2 ≤ K^11 * (11 * ((#G + 11K + 1)^10 * #X)) * #Ω`
  (P_h/P_t; minor forcing at 11/10 slots is inside the proof).
- `bel_exists_good_labelling_w11`: four bad sets each `≤ #Ω/8` ⇒ good labelling.
- **Phase** `bel_abstract_w11`: given (n1) `8*(#Old+11K+1)^10 ≤ D`,
  (n2) `32*K^10 ≤ D`, (n3) `128*(K^10*D + K^20*c) ≤ K^20*D`,
  (n4) `32*(A*#Jb) ≤ K^11`,
  (n5)/(n6) `32*(A*(K^11*(11*((#G+11K+1)^10*#H)))) ≤ D^2` (resp. Tt),
  hcand1/hcand2 geometry, B5 Old, ForbFree11 H Tt G: ∃ V Bad,
  `V ⊆ Js ∪ Jb`, `#V ≤ 11K`, `B5 (oldU Q Old V)`, `ForbFree11 H Tt (G ∪ V)`,
  `Bad ⊆ U`, `A * #Bad ≤ #U`, `∀ u ∈ U, u ∉ Bad → IsSum11 V u`.
- **H2** `LEV_iterate_phase`: N phases ⇒ X with `#X ≤ N*c`, B5/ForbFree
  preserved, `A^N * #W ≤ #U₀`, IsSum11 off W. Plus counting forms
  `lev_level_bound_w11` (65 phases × 11K ≤ 715K) and
  `lev_cumulative_bound_w11` (`Σ_{j≤t} 717*64^j ≤ 729*64^t`).

## Provenance

Counting architecture adapted from `max-otc/crx-erdos-881`
(`Erdos881/LabelCount.lean`, `Core_BEL.lean`, `B5.lean`, `Core_LEV.lean`),
Apache License 2.0, inspected via the GitHub API only (flagged repo not
cloned), re-parameterized w = 16 → 11 (Fin 15→10 rows, 16→11 labels,
K^15→K^10, K^30→K^20, K^16→K^11, ForbFree/IsSum at 11) and re-checked
by Lean in this repo. No fork code is imported.

## Residual / next flip

1. (n2)/(n3)/(n4) DISCHARGED at level parameters: `bel_n2_level`
   (j ≥ 3), `bel_n3_level` (j ≥ 1, given `c ≤ 2^(64j-16)+1`),
   `bel_n4_level` (j ≥ 4, given `#Jb ≤ 64E`); K = 64^j,
   E = 2^(64j)/128, A = 2^j. (n1) is H7's `h7_phase_n1`.
   (n5)/(n6) DISCHARGED at level parameters: `bel_n56_level`
   (one statement, `x = #H` / `#Tt`), given the stage geometry
   inputs `#G ≤ 3040·64^j` and `2^256·x ≤ 2^j` (`σ ≤ ν/C₁`,
   `C₁ = 2^256`, FEASIBILITY.md (N5)/(N6)).  Exponent-tight
   (`j + 66j + 60j + j = 128j`); constants absorbed by `C₁`
   (`32·11·3052^10 ≤ 2^125`, slack `2^117`).  hcand geometry
   DISCHARGED from explicit sufficient hypotheses:
   `ysum_bounds_of_geometry` (`Js ⊆ (2E,4E]` ⇒ `20E < ysum ≤ 40E`),
   `hcand1_of_geometry` (targets `u ≥ 40E`), and (hcand2) by either
   `hcand2_of_range_cover` (`Jb` covers `(64E,hi]`, targets in
   `128E ≤ u ≤ hi+20E`, candidate in `[88E,hi)`, vacuous) or
   `hcand2_of_residue` (all small labels in one class mod `Q'`).
   Which geometry the stage supplies — `#G`/`σ` bounds, range-cover
   vs proper "allowed" `Jb`, residue class — is H3/H5/H6/H8,
   still open.  With (n1) = H7, every numeric + hcand input of
   `bel_abstract_w11` is now discharged modulo those stage
   geometry inputs.
2. LEV level statement DONE: `lev_level_w11` — 65 phases, `#X ≤ 715K`,
   Bad empties when `#U₀ < (2^j)^65` (conditional on phase hypothesis).
3. Then LOW / PLANT (9κ) / stage assembly; H3 translators, H5 stage
   total, H6 jump, H8 numerics in-repo. k = 12 remains unproved; the
   flip lemma is now (1)+(2), not B1–B4 counting.
