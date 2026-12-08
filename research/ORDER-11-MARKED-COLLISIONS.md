# Order 11 residue trap by marked-collision deletion

**Unconditional written proof draft for review.** This sharpens the [order-12 adaptation](ORDER-12-STRICT-SLACK.md) of [Guillabert–Camelo](https://arxiv.org/abs/2612.07791). Only the supporting finite algebra has been checked in Lean so far. The proof uses no conjectural hypothesis. It is not an independent referee verdict, a final Lean result, or a priority claim.

## Why the old floor was not intrinsic

The order-12 proof required that *no* collision between two padded five-slot codes occur anywhere in a phase. That tests O(M^10) pairs of codes against a one-equation probability O(E^−1), where M is the total alphabet size and E is the size scale for each label's random range. At w=10 (order 11), this conflicts with the representation bound. Instead we delete implicated labels and estimate the probability of **a marked collision in an actual representation of a fixed target**. This is a two-equation count and fixes one slot of the code pair.

Use w=10, β=40, θ=41, γ=390. Thus ν=2^i, K=ν^40, provisional old-set cap ν^41, L_i=ν^390, Λ=2^390, and E=L_i/128. A phase uses nine rows of K small labels in the allowed part of (2E,4E], and K big labels in the allowed part of (64E,L_{i+1}]. The active modulus, next guard, old B₅ set, and forbidden sets H,T,G are as in the order-12 proof, with exactly w terms forbidden for H and nonempty sums of length <w forbidden for T. The range of every random label has cardinal ≥E. All constants other than the level index are fixed as in that proof; the estimates below are uniform under |Old|≤ν^41, |G|≤C_GK, |H|,|T|≤ν and next modulus q≥1024.

## Replacement for the global B₅ event

Write labels as distinct formal symbols even when their chosen values happen to coincide. For each labeling compare every two padded five-slot codes over Old plus the formal labels. If their values agree, mark every random label whose multiplicity differs between the two codes. Discard all marked labels, and discard the labels participating in forbidden sums exactly as before.

The remaining values, together with Old, form a B₅ set. Indeed, write any two equal short sums using old symbols whenever the value lies in Old, and a surviving label for each other value. If their label counts differ, every differing label would have been marked. If they agree, subtract the matched label terms and use B₅ in Old. This argument also covers numerical coincidences between labels and old terms; no injectivity assumption about a random labeling is made.

Fix a target u. If a representation of u would use a label removed by the B₅ filter, we have data consisting of its ten labels R, a marked o∈R, and two five-slot codes with unequal multiplicity at o. The first equation, that the representation sums to u, has coefficient vector 1_R in the quotient variables. The collision equation has the signed vector δ of differences of label multiplicities (up to a common nonzero factor Q). If the two rows were proportional, δ would be a nonzero multiple of 1_R, since δ_o≠0. All ten labels would then have signed multiplicities with the same nonzero sign. One five-slot code would need at least ten slots. Therefore the rows have a nonzero two-variable minor. Fixing all other variables determines at most one pair of values in their ranges; independence gives probability at most E^−2.

Since o occurs in at least one of the two codes, choose its slot among ten slots and fill only the other nine. Thus there are at most 10M^9 code pairs per o, not M^10. Summing over K^10 representations and ten marks gives
\[
\Pr(\text{collision contamination of }u)
  \le 100K^{10} M^9/E^2
  = O(\nu^{400+369-780}) = O(\nu^{-11}).
\]
No global B₅ event or N1-type constraint is needed.

## Other phase events and strict slack

For completeness, put N=K^9, the count of small selections. As in the order-12 proof:

* Markov bounds the chance of ≥N/4 ordered off-diagonal equalities in the small sums by 4N/E=o(1). It bounds the chance of ≥N²/16 ordered residue equalities by 16/N+16(2/q+1/E)<1/8 eventually. Small selections missing the big-label window can only give the single disallowed residue: nine small terms sum to at most 36E, and u≥128E. With both small-selection events avoided, each u has more than N/2 distinct allowed completions.
* The no-completion probability conditional on these good small labels is at most 2L_{i+1}/K^10=O(ν^−10), since all K big labels are independent. Define this bad event only when the small-label tests pass.
* The old forbidden-sum two-equation test is unchanged: choose a representation, one of its labels, the remaining nine padded forbidden slots and a target in H or T. The only proportional case uses exactly the ten representation labels once, impossible for T and forcing u∈H in the H-test. Each of the two probabilities is O(K^10 K^9 ν/E²)=O(ν^−19).

The total expected bad-target fraction is o(1/ν). For nonempty U, Markov and the two small-selection estimates give a labeling leaving at most |U|/ν targets bad; for empty U take no additions. Each good target has a whole representation surviving both filters. The filters ensure the new B₅ and forbidden invariants even if a labeling has many other collisions. Repeat 392 phases: [L_i,L_{i+1}] has fewer than ν^392 targets for i sufficiently large. Additions cost at most C K per level, C=3920. The prefix budget of the order-12 proof holds with B=2^40 and G=2 exactly as before, since 2C·2^(40i)≤2^(41i)/4 for i large. This also bounds earlier quotient sets at the special phase by a fixed multiple of K.

## Planting with eight labels

For the same targets κ in [63.5L,64.5L] at the special level, choose seven free allowed quotients in (4L,4.5L] and the eighth as κ minus the sum. The eighth lies in [32L,36.5L), so all planted terms are between 4L and 37L and stay below the private target 64QL+b when multiplied by Q. As before, the probability some last value is disallowed is at most C_κ(2/q+4/L)≤1/16, using 64C_κ≤q and 128C_κ≤L.

In the B₅ test the label counts cannot have a constant nonzero signed difference across all eight labels of a group: one code only has five slots. Therefore a collision with any differing planted count has a nontrivial free equation, of probability O(1/L). **Fix a planted label appearing in a differing slot** before counting the code pairs. The union bound is O(C_κ (|O|+|X_s|+8C_κ+1)^9/L), not the tenth-power bound. Here X_s is the installed quotient set and |X_s|=O(ν^40), with O and C_κ fixed before choosing the special level. This bound tends to zero.

A proposed prohibited twelve-term sum using planted labels has at least two old terms, hence at most ten planted slots. If its planted multiplicities are constant on every group, exactly one full eight-label group occurs and four other terms remain. This is excluded by R4, the same B₅ obstruction as in order 12. Otherwise a nontrivial free equation remains. The code count bounds its probability by O((|O|+1)^12 (|X_s|+1)^9 (8C_κ+1)^10/L)=o(1). Thus there is a labeling that plants all required groups, retains B₅, and keeps the private target excluded.

## Stage handoff and conclusion

Use the stage and initialization of the order-12 proof with the following exact substitutions. Main interval coverage uses 11 terms, and the prohibited sums use 12. Each regular quotient target is covered by ten new-stage quotients, plus one old representative. Define H by two old terms as before; define T using all twelve-term old sums. The initial lower run has quotient values at most L, whereas each H- and T-target exceeds 10L when the private scale L has been chosen late. The protected residue forces at least two old terms, and 12v<n prevents all twelve being old. Thus a prohibited mixture would either have exactly ten quotient terms with target in H or fewer than ten with target in T. The special level and the eight-label patch preserve exclusion.

The heads and the κ₁,κ₂ formulas do not change, since the R4 remainder still has four slots. In the coverage patch an uncovered target outside the protected class uses an eight-label group plus the three old heads (8+3=11); in the protected class it uses eight labels plus two old heads and zero (8+2+1=11). The proof with two old representatives and B₅ is unchanged. Ordinary coverage uses 10+1. Both cases therefore hit the new order exactly. For initial coverage pad ten quotient terms with zero.

The state has 4|O|≤2^(41i_a); translations, scale conditions and c_*=128Λ are unchanged. In the upper run the quotient elements exceed ΛL/64, hence exceed the private target after multiplication by Q. Once q=vQ+1 is fixed, the next level is I−D for a fixed D depending only on q and Q. The new count is at most E₀+2C·2^(40I) with E₀ fixed, which fits the reset cap 2^(41(I−D))/4 for I large. At the entry of the upper run, first choose the special level late enough that its accumulated O(2^(40(m+1))) additions and fixed overhead fit the entry cap 2^(41(m+2))/4. The same frontier inequalities as in order 12 preserve each private target permanently. Fairly serve every nonzero element. This yields 0∈A and cofinite 11A, with a distinct private target for each nonzero b missing from 12(A\{b}); an infinite deletion fails at both orders.

This extension changes the B₅ argument itself, so the feasibility obstruction for the *old* global collision bound at w=10 is not contradicted. The new strict-exponent inequalities are
\[
\beta<\theta,\quad (w-1)\beta<\gamma,\quad
\gamma+1<w\beta,\quad (2w-1)\beta+2<2\gamma,\quad
w\beta+9\theta+1<2\gamma,\quad 9\beta+1<\gamma.
\]
All hold at (w,β,θ,γ)=(10,40,41,390). They do not fit w=9; that is a limit of this sufficient estimate, not a lower-order impossibility result.

## Lean scope

[MarkedCollision.lean](../MarkedCollision.lean) verifies the two-variable fiber uniqueness, the nonzero marked minor, the bound of ten times alphabet-size to the ninth on marked code pairs, the eight-label signed kernel, and the feasible/infeasible margin assertions. All six axiom reports are clean on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and warnings as errors. The full probability product-space argument, stage integration and order-11 theorem are written, not end-to-end Lean.
