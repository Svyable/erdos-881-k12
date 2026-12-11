# Erdős 881 at k = 12 — attack scaffold

**Status: feasibility computed, proof NOT written. Do not present k = 12 as proved.**

## The claim (N1)

Guillabert–Camelo (arXiv:2612.07791) prove Erdős 881 has a negative answer
at k = 17 via a residue trap, and state (Remark 8.1) the construction is
"expected to extend to every k ≥ 13". This scaffold attacks **k = 12** — one
order below their stated boundary — by tightening the one loose bound in
their counting: |Old| ≤ ν⁸ (Prop 4.2's hypothesis) is really ≲ 16(L+1)·K
(exponent 6 in ν, not 8). That single tightening moves the (N1) floor from
L ≥ 81 to L ≥ 61, and with L = 6w−2 (forced by (N4)+(N5) at a = 6) the
method reaches w = 11 (k = 12). And k = 11 is provably out of reach of this
method: (N1) needs a(w−10) ≥ 3.

## What is done

- **Feasibility computation** (`research/parameter-feasibility.py`, output
  `.out`): exact integer checks of (N1), (N2), (N4), (N5), (N7), (N8) at
  ν = 2⁵¹². w = 11 (k = 12): ALL PASS with the tight Old bound. w = 10
  (k = 11): (N1) FAILS for every a = 6..12, and by the exponent argument for
  all a. w = 12, 13 pass; w ≥ 14 passes even with the loose ν⁸ bound.
- **Full derivation** (`research/FEASIBILITY.md`): the (N1)–(N8) + (St1)–(St3)
  system generalized to arbitrary w, the (N4)+(N5) forcing a ≥ 6 / L = 6w−2,
  the three Old bounds (loose/medium/tight) and why the authors' "13" sits
  where it does, the w = 10 impossibility proof, and the backwards skeleton.
- **Lean, checked on this cell** (`Feasibility.lean`, `import Init` only):
  `total_bound` (geometric-sum half of the tight Old bound),
  `n4_n5_force_a_ge_six`, `w10_impossible`, `w11_feasible` — all proved,
  `lean` exits 0, axiom-clean ([propext, Quot.sound]; `w11_feasible`: none).
  The one sorry is `old_card_tight`, the honestly-marked unproved input.
- **Palomar-style skeletons** (`Challenge.lean`, `Solution.lean`,
  `lakefile.toml`, `lean-toolchain` v4.35.0-rc2, `formalization.yaml` draft):
  order-12 statements mirroring the paper's §8 text. NOT elaborated here —
  they need Mathlib (`lake build` on a machine that can build it); this cell
  was not asked to do that. Do not treat them as checked.

## What remains

1. **`old_card_tight` counting: done conditional on node outputs**
   (`research/OLD-CARD-TIGHT.md` + `research/OldCardTight.lean`, Lean exit 0,
   standard axioms, zero sorry; exact falsification in
   `research/planting-falsify.py`). Planting does NOT break the bound at
   w = 11 (coefficient 9 = w−2, ratio < 2^-3000); per-level allowance
   1042·64^j; invariant preserved under a top-level jump (load-bearing —
   no-jump form is false, exact counterexample). The opaque formulation in
   `Feasibility.lean` is unprovable as stated and superseded by the
   hypothesis-explicit form. Remaining: discharge H1–H8 (BEL/LEV/PLANT/
   stage node outputs at w = 11, level-ratio lemma) — see ledger.
2. **Re-run §§3–7 at w = 11** (13-fold sums, 12 labels, Λ = 2⁶⁴, L = 64).
   w-generic except for explicit numbers; every constant re-checked.
3. **Lean.** Fork max-otc/crx-erdos-881 (sorry-free w = 16) and
   re-parameterize w = 16 → 11. Scale unknown until the fork is inspected.
4. **Submit** (Palomar entry + fc PR) — needs Sven's per-item tap. Never
   submit the w = 16 proof as k = 12.

## Files

- `Feasibility.lean` — Lean-checked feasibility lemmas (exit 0 on this cell)
- `Challenge.lean`, `Solution.lean` — Palomar-style skeletons (sorry-marked, not elaborated)
- `research/FEASIBILITY.md` — full derivation + caveats
- `research/parameter-feasibility.py` + `.out` — exact computation
- `lakefile.toml`, `lean-toolchain`, `formalization.yaml` — project metadata (draft)
