# Lemma 0: the θ-chain — verdict

**Verdict: θ = a = 6 wins the counting. The method's floor is w = 11 (k = 12) conditional on `old_card_tight`; the paper's θ ≥ β+1 is slack in the authors' exponent choice, not a theorem about |Old|. `old_card_tight` as stated is NOT falsified.**

## Recomputation (exact integers, ν = 2^512, a = 6, L = 6w−2)

Script: `research/theta-chain.py`. o_tight = 16(L+1)(64^513−1)/63 (θ=6); o_med = ν^7 (θ=7); o_loose = ν^8 (θ=8). Margins are log₂(LHS/RHS); negative = passes.

| w | k | L | N1 θ=6 | N1 θ=7 | N1 θ=8 | N7 θ=6 | N7 θ=7 | rest (N2,N3,N4,N5,N8,St2) |
|---|---|---|--------|--------|--------|--------|--------|---------------------------|
| 11 | 12 | 64 | PASS −1937 | FAIL +3082 | FAIL +8202 | PASS −1922 | FAIL +3077 | all PASS, both θ |
| 12 | 13 | 70 | PASS −5008 | FAIL +10 | FAIL +5130 | PASS −4994 | FAIL +5 | all PASS, both θ |
| 13 | 14 | 76 | PASS −8079 | PASS −3062 | FAIL +2058 | PASS −8066 | PASS −3067 | all PASS, both θ |

(N8) is conditional on the planting hypothesis (stage cond. (1), discharged by level choice); the implication passes at all three w for both θ (margin ≤ −1597). (N3) passes at ~1/4 by design; the tightest w-dependent θ-free check is (N5) (−118 bits at w=11). Generalization reduces exactly to Appendix A at w=16 (sanity: §1.3's 6w≥96, 6(2w−1)+2≤188 reproduce).

## The chains

- Scaffold (θ=a): γ ≥ 10a+1, βw ≥ γ+2 ⇒ a(w−10) ≥ 3. At a=6: w=11 passes (+3), w=12 (+9), w=13 (+15).
- Paper §8 (θ≥β+1): β(w−10) ≥ 13. At β=6: w=11 fails (−7), w=12 fails (−1), w=13 passes (+5).
- Remark 8.1 claims three floors in one paragraph — "needs w ≥ 11", "all six hold for w ≥ 12", chained "β(w−10) ≥ 13" (⇒ w ≥ 13 at β=6). They are mutually inconsistent, and the exact check kills the middle one: (N1),(N7) FAIL at w=12 under θ=7 (by 2^10 and 2^5). The paragraph's arithmetic slips; the recomputation is the arbiter.

## Why θ=7 is not forced (the +1 has no source)

- Planting quadratic |P| ≤ 14(|O|+|O|²) (§6.3, cond. (1)): absorption needs j ≥ 2i_a+5 (θ=6 induction); (St3) with q=Q⁺ ≥ 1024 ((S6)) gives j ≥ i_a+26,214,400 — holds for every reachable i_a. **Cleared.**
- Weak (S8) invariant 4|O| ≤ 256^{i_a} (Def 6.1): an upper-bound hypothesis the construction maintains (Props 4.3/4.4 assume 2|Old| ≤ ν^8 / 4|Old| ≤ 256^{i_a}); it bounds the invariant, not the actual accumulation, which is governed by the per-level addition ≤16(L+1)K_j (Prop 4.3: L+1 phases × 16K; run total ≤1600·64^{i_b}, Prop 4.4) plus absorbed planting/translators. **Cleared — (S8) being weak never forces θ=7.**
- The +1 is the authors' slack: they needed only w ≥ 12 for the claimed extension and stopped there (their proof uses the loose o ≤ ν^8 hypothesis throughout).

## Sharp question (assembly)

Prove `old_card_tight` (stage induction: per-level bound + (St3) absorption of 14(|O|+|O|²), check j ≥ 2i_a+5 explicitly at w=11), then Lean re-parameterisation w=16→11 of the crx-erdos-881 fork. If `old_card_tight` fails, the failure itself names the true θ — the counting above cannot tell θ=6 from θ=7; only the stage induction can.

Sources: arXiv:2612.07791v1 §1.3, §5 (Prop 5.1), §6 (Def 6.1 (S8), cond. (1), (St3)), §8 Remark 8.1, App. A; scaffold `research/FEASIBILITY.md` §§5,9. Status: counting only — no Lean, no submission.
