# Erdős 881 at k = 12 — feasibility of the residue-trap method

Attack target #1 of the 3NV novelty hunt. This note records the full
parameter-feasibility analysis of the Guillabert–Camelo residue-trap method
(arXiv:2612.07791), generalized from their k = 17 to arbitrary order k, and
the exact computation showing **k = 12 is feasible at the counting level and
k = 11 is impossible for this method**.

Status: **feasibility computed (exact integer arithmetic). Proof not written.
The tight Old bound — the one new lemma the extension needs — is stated, not
proved.** Do not present k = 12 as proved.

## 1. The method, in one paragraph

Guillabert–Camelo build a set A by stages. Each stage traps one target
n_b: it arranges that n_b is NOT a (k+1)-fold sum in A ∖ {b} (where b is the
element being "served"), while keeping A a B₅ set and keeping every integer
in (v, v⁺] a (k+1)-fold sum in the enlarged set. The trap is a residue trap:
everything new is a multiple of a large Q, so a (k+1)-fold sum equal to n_b
forces 2 ≤ |Γ| ≤ k (Γ = the old terms), and the quotients are kept out of two
forbidden sets H, T by a probabilistic selection (Props 4.2–4.4) plus a
planting patch (Prop 5.1). The paper does this at k = 17 (w = k−1 = 16
labels, 18-fold sums). Remark 8.1: "expected to extend to every k ≥ 13."

## 2. Parameters

Write w = k − 1 (so sums have w+2 = k+1 terms, labels = w, B₅ throughout).
At level i, ν = 2^i, K = ν^a, lo(i) = Λ^i = ν^L with Λ = 2^L, hi(i) = Λ·lo(i),
E = lo(i)/128. Paper values at w = 16: a = 6, L = 94, C₁ = 2^256, i ≥ 256.

## 3. The constraint system (Appendix A, generalized)

(N1) 8·(o+16K+1)^10 ≤ E, where o = |Old|. The 10 = 2·5 (pairs of 5-fold
     sums in the B₅ counting).
(N2) K^(w−1) ≤ E/8 (Markov on the collision count; N = K^(w−1) selections).
(N3) 1/N + c/E ≤ 1/8 with c ≈ E/512 — automatic once N, E are large.
(N4) 32ν·|J_b| ≤ K^w, |J_b| ≤ hi(i) = 2^L·ν^L.
     ⟹ exponent level: aw ≥ L+2 (constants absorbed by i ≥ 256).
(N5)/(N6) 32ν·K^w·w·(g+wK+1)^(w−1)·σ ≤ E², g ≤ 3040K, σ ≤ ν/C₁.
     The C₁ = 2^256 absorbs all constants, so exponent level:
     2L ≥ a(2w−1)+2.
(N7) 32(o+x+14κ+1)^10 ≤ lo(i), x ≤ 3200·ν^a. Exponent level: L ≥ 10a+1
     (x dominates; same floor as (N1)-tight).
(N8) 32(o+1)^(w+2)(x+1)^(w−1)(14κ+1)^w ≤ lo(i). Using the planting
     hypothesis C₁(1+o)^(w+2)(1+κ)^w ≤ ν: exponent level L ≥ a(w−1)+2.
     Slack 2 at L = 6w−2, a = 6. Never binding.
(St1)/(St2)/(St3), steps (b)–(d): level-jump conditions. (b) Λ/64 ≥ 65 ⟹
     L ≥ 13; (c) L ≥ 17; (d) i_a ≥ 256. None binds for w ≥ 4. Equation (1)
     in §6.1 and (St3) choose the planting level m large enough — they make
     the stage jump further, they do not constrain w.

## 4. What (N4)+(N5) force

(N4): L ≤ aw−2. (N5): L ≥ aw − a/2 + 1. Feasible iff a/2 ≥ 3, i.e. **a ≥ 6**.
At a = 6: **L = 6w−2 exactly** — the paper's L = 94 at w = 16. Larger a
opens an interval L ∈ [aw−a/2+1, aw−2], but (N1) then needs L ≥ 10a+1,
which grows with a, so larger a never helps reach smaller w (see §6).

## 5. The Old bound — the crux

(N1) is the only binding constraint, and it is entirely about o = |Old|.

- **Loose (paper's Prop 4.2 hypothesis): o ≤ ν⁸.** (N1) needs 10·8 = 80 ≤ L
  (plus constants), i.e. L ≥ 81, i.e. w ≥ 14 (k ≥ 15).
- **Medium: o ≤ ν⁷.** Valid, since the true accumulation is ≲ 2¹¹ν⁶ ≤ ν⁷
  for i ≥ 11. (N1) needs L ≥ 70 — but the exact check shows L = 70 does
  NOT suffice: 8·(ν⁷+16ν⁶+1)^10 = 2¹³ν⁷⁰ > E = ν⁷⁰/2⁷, failing by 2¹⁰.
  The ν⁷ bound gives floor w ≥ 13 (k ≥ 14), not 13. So the authors' "k ≥ 13"
  does NOT come from the ν⁷ bound.
- **Tight: o ≲ 16(L+1)·K (sum over levels).** Per level j, the stage adds
  at most 16(L+1)K_j (Prop 4.3: L+1 phases, ≤ 16K per phase); summing the
  geometric series over j ≤ i gives o ≤ 16(L+1)·(64^{i+1}−1)/63 < 17(L+1)K.
  (N1) then needs L ≥ 10a+1 = 61 (constants absorbed by i ≥ 256; exact
  check in the computation). With L = 6w−2: **w ≥ 11 (k ≥ 12)**.

The tight bound is the one new lemma. It must be proved as a stage
invariant by induction over stages: the per-level addition bound (Prop 4.3)
plus the level jumps (St3) absorbing the planting term |P| ≤ 14(|O|+|O|²).
Everywhere the paper uses |Old| ≤ ν⁸ (Props 4.2, 4.3, 4.4 hypotheses, (S8),
eq. (1), (St3)), the tight bound must be substituted and re-checked. The
re-check is counting, not new mathematics — but it is real work, and it has
not been done. In particular the |P| ≤ 14(|O|+|O|²) term is quadratic in |O|;
it is absorbed only because the next state's bottom level j (from (St3)) is
chosen ~200× the current top level. That absorption must be verified
explicitly for w = 11.

## 6. The floor: k = 11 is impossible for this method

(N1)-tight needs L ≥ 10a+1. (N4) caps L ≤ aw−2. Hence a(w−10) ≥ 3.
At w = 10 this is 0 ≥ 3 — false for **every** a. So no choice of (a, L)
makes the counting work at k = 11. The method's floor is k = 12, and the
obstruction is (N1): the B₅-pair count (o+16K+1)^10 grows like K^10 while
E grows like K^w, and at w = 10 the two meet head-on (10 = w). Note the
"10" is fixed by the B₅ machinery (5-fold sums, pairs) — changing it would
mean changing the trap itself, i.e. a different method.

## 7. Exact computation

`research/parameter-feasibility.py` checks (N1), (N2), (N4), (N5), (N7),
(N8) as exact integer inequalities at ν = 2⁵¹² (above the paper's minimum
i ≥ 256; checks are monotone in the level when they pass). Output:
`research/parameter-feasibility.out`.

| w | k | L | N1 loose (ν⁸) | N1 med (ν⁷) | N1 tight | N2 N4 N5 N7 N8 | all (tight) |
|---|---|---|----|----|----|----|----|
| 10 | 11 | 58 | F | F | F | P P P F P | FAIL |
| 11 | 12 | 64 | F | F | P | P P P P P | **PASS** |
| 12 | 13 | 70 | F | F | P | P P P P P | PASS |
| 13 | 14 | 76 | F | P | P | P P P P P | PASS |
| 14 | 15 | 82 | P | P | P | P P P P P | PASS |
| 16 | 17 | 94 | P | P | P | P P P P P | PASS (paper) |

w = 10 fails (N1) for a = 6..12 and, by §6, for all a. w = 11 passes all
constraints at a = 6, 7, 8.

## 8. What remains (backwards skeleton)

1. **First lemma (unproved): `old_card_tight`.** At every stage, with i the
   current level, |Old| ≤ 16(L+1)·(64^{i+1}−1)/63. Prove by induction over
   stages from Prop 4.3's per-level bound + (St3) level jumps. This is the
   only genuinely new mathematical step.
2. **Re-run §§3–7 at w = 11.** 13-fold sums, 12 labels, Λ = 2⁶⁴, L = 64,
   a = 6. Every constant re-checked; the argument is w-generic except for
   the explicit numbers. Expect no new ideas, but every (N1)–(N8) line and
   every stage invariant must be re-verified at the new parameters.
3. **Lean.** Fork max-otc/crx-erdos-881 (sorry-free, Palomar
   PALOMAR-2026-12-03-000121) and re-parameterize w = 16 → 11. Scale
   unknown until the fork is inspected: if the development is parameterized
   by k, this is a small change + re-check; if 17/18 are hardcoded, it is a
   large refactor. The Lean first step is the exponent-level feasibility
   theorem (`Feasibility.lean` in this scaffold — pure Lean, no Mathlib,
   elaborates on this cell) plus `old_card_tight` as a sorry-marked target.
4. **Submission.** Palomar entry + formal-conjectures PR, both needing
   Sven's per-item tap. Do NOT submit the w = 16 proof as k = 12; the
   extension must be proved first.

## 9. Honest caveats

- The authors' Remark 8.1 says k ≥ 13, this note says k ≥ 12. The
  discrepancy is the Old bound: the exact computation shows ν⁷ does not
  suffice at w = 12, so the authors' 13 must rest on an accounting at least
  as tight as ~C·ν⁶ — i.e. essentially the tight bound, or a slightly
  different constant. They may have checked w = 12 works and stopped there
  without pushing to w = 11. Either way, **k = 12 is a claim about the
  counting, not a proved theorem**, until §8 step 1 is done.
- The (N7)/(N8) checks in the computation use crude valid upper bounds
  (o, κ ≤ ν; x ≤ 3200ν^a). They pass with slack; a tighter check would only
  help.
- The computation evaluates constraints at a single level ν = 2⁵¹². The
  exponent-level argument (§§3–6) is level-independent; the exact check
  confirms the constants are absorbed at i ≥ 256 as the paper requires.
- k = 3..11 remain open even if k = 12 lands. k = 11 is out of reach of
  this method (§6); k = 3..10 need a different idea (or a different trap).
