# Erdős 881 at k = 12 — the stage-invariant induction: analysis and Lean core

Burner 3N1, Dec 8, 2026. Read the paper firsthand (arXiv:2612.07791, full
HTML, §§1–8 + Appendix A) and the scaffold (`Feasibility.lean`,
`Solution.lean`, `Challenge.lean`, `research/FEASIBILITY.md`,
`research/parameter-feasibility.py` — all read as plain text).

## 1. Feasibility reproduction: YES (independent implementation)

Wrote my own checker from the constraint formulas in FEASIBILITY.md §3
(`/tmp/881k12_feas_check.py` — my own code, NOT a re-run of the scaffold's
script). Output matches the note's table exactly, cell by cell:

| w | k | L | N1 tight | N2 N4 N5 N7 N8 | all (tight) |
|---|---|---|----|----|----|
| 10 | 11 | 58 | F | P P P F P | FAIL |
| 11 | 12 | 64 | P | P P P P P | **PASS** |
| 12 | 13 | 70 | P | P P P P P | PASS |
| 16 | 17 | 94 | P | P P P P P | PASS (paper) |

w = 10 fails (N1) for every a = 6..12; w = 11 passes all constraints at
a = 6, 7, 8. The exponent-level floor (N1-tight needs L ≥ 10a+1, (N4) caps
L ≤ aw−2, hence a(w−10) ≥ 3) is confirmed by the same run.

## 2. The induction — what it actually is

The scaffold's `old_card_tight` (in `Feasibility.lean`) is a **per-level**
bound: the stage machinery adds at most `16(L+1)·64^j` new quotients at
level `j`. The geometric-sum half (`total_bound`) is already proved there.
The induction decomposes into four pieces, all located in the paper:

- **(a) Prop 4.3 / 4.4 per-level bound.** One level takes `L+1` phases
  (each phase multiplies the remaining targets by `1/ν`; `|U₀| < ν^{L+1}`
  because `hi(i) = Λ·lo(i)` and `i ≥ L`), each phase adds `|V| ≤ 16K`
  (Prop 4.2(ii)). So per level `|X| ≤ 16(L+1)K_j`. This is already
  w-generic in the paper — the `95` at L = 94 is `L+1`.
- **(b) Planting absorption (Prop 5.1 + §6.1 eq. (1)).** The planting set
  satisfies `|P| ≤ 14|𝒦| ≤ 14(|O|+|O|²)` and lives at level `m+1`. It is
  absorbed because the level `m` is chosen by eq. (1) with
  `2^{m+1} ≥ C₁(1+|O|)^{18}(1+|O|+|O|²)^{16}`, hence `|O|+|O|² ≤ 2^{m+1}`,
  hence `14(|O|+|O|²) ≤ 16(L+1)·64^{m+1}` with massive slack
  (`64^{m+1} = 2^{6m+6} >> 2^{m+1}`). Proved in Lean as
  `level_choice_absorbs` + `planting_absorbed` (see §4).
- **(c) Translators (Lemma 3.2).** `|Tr| ≤ 2Q⁺`. They are added one by one,
  each exceeding `5×` the previous max plus `M`, so they grow geometrically
  and only O(1) land in any one level. This argument is NOT explicit in the
  paper; it is folded into the per-level hypothesis in the Lean core and
  must be written out in the full development.
- **(d) Top-level preservation.** The old total plus the new per-level
  additions through the new top level `i'` fits in the geometric sum through
  `i'+1` (factor 64 of slack per level absorbs the factor 2 from adding the
  old total to the new additions). Proved in Lean as `invariant_step`.

## 3. CORRECTION — top level, not bottom level

The tight bound must be stated with `i` = **the highest level covered so
far**, NOT the state's bottom level `i_a`. As a bottom-level invariant it is
**not provable from the paper's bounds** (and in the worst case allowed by
those bounds it is false):

- The stage adds `X₃` with `|X₃| ≤ 16(L+1)·64^{i₂+1}/63` (Prop 4.4), i.e.
  ~`64^{i₂}` new elements, while the next bottom level `j` from (St3)
  satisfies `j < i₂` (roughly `j ≈ i₂ − i_a`, since `lo(j) ≈ hi(i₂)/v`).
  A bound of the form `|O⁺| ≤ 16(L+1)·(64^{j+1}−1)/63` would cap the new
  total at ~`64^j`, far below what `X₃` alone is allowed to be.
- The paper's own (S8), `4|O| ≤ 256^{i_a}`, survives at the bottom level
  only because `256^j` grows like `2^{8j}` against additions of size
  `2^{6i₂}` with `i₂ >> i_a`. The tight bound has no such slack at the
  bottom level, so it must be tracked at the top.
- The scaffold's `old_card_tight` is correctly formulated as the per-level
  bound (not a bottom-level total), and `total_bound` correctly sums it.
  Any future statement of the invariant as a total must use the top level.

Relatedly, the (N1) check at each level `i` of the current stage needs
`|Old| ≤ ν_i^{L/10}·const` with `ν_i = 2^i`; this works because the stage's
bottom level is still ≥ ~94% of the previous top level (`i_a(s) ≈
i₂(s−1) − i_a(s−1)` and `i₂ >> i_a` since `d ≥ 25600·Q⁺` in §6.4). The
level-ratio lemma `i₂ ≥ 16·i_a` (say) belongs in the full re-run; it is
not in the Lean core.

## 4. Lean core — CHECKED GREEN (local, pure Lean)

File `InductionCore.lean` in this directory (`import Init` only, no Mathlib).
Checked with the installed rc2 toolchain binary
(`~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean`):

- Exit code 0, no errors, **0 sorry**.
- `#print axioms`: `total_bound`, `planting_absorbed`,
  `level_choice_absorbs`, `invariant_step`, `w10_impossible` depend only on
  `[propext, Quot.sound]` (standard, subset of the allowed three);
  `w11_feasible` depends on no axioms.
- Theorems: `total_bound`, `planting_absorbed`, `level_choice_absorbs`,
  `invariant_step`, `n4_n5_force_a_ge_six`, `w10_impossible`,
  `w11_feasible`.

This file is an INDEPENDENT implementation (written from the paper and the
constraint analysis), not a copy of the scaffold's `Feasibility.lean`. The
per-level bound itself remains a hypothesis here — proving it for the real
stage machinery is the fork work (§5).

## 5. RESIDUAL RISK — the one place the k = 12 claim could break

Remark 8.1 ("Where the method stops") chains three exponent inequalities,
`θ ≥ β+1`, `γ ≥ 10θ+1`, `βw ≥ γ+2`, to get `β(w−10) ≥ 13` — and says
"with our choice of exponents, all six hold for `w ≥ 12`, that is `k ≥ 13`",
and "whether they close at `k = 12` is open". The authors' own general
analysis therefore does NOT certify k = 12; it says the method needs
`w ≥ 11` in the abstract but their exponents only reach `w ≥ 12`.

Against that: my exact integer check of (N1), (N2), (N4), (N5), (N7), (N8)
passes at `(a, L) = (6, 64)` with the tight old bound (`θ = 6 = β`), and I
could NOT locate a `θ ≥ β+1` requirement in (N1)–(N8) or (St1)–(St3) as
stated in Appendix A. If `θ ≥ β+1` were a real constraint, then `γ ≥ 71`
and (N4) would force `w ≥ 13` — contradicting the exact check. The most
likely resolution is that `θ ≥ β+1` is an artifact of the authors'
simplified exponent model (where `θ` is the actual size exponent and they
impose it as a safety margin, or it encodes a dependence the Appendix-A
list does not state), not a binding constraint of the real counting.

This is UNRESOLVED and must be settled by the full §§3–7 re-run at w = 11
(re-checking every constant, including any hidden dependence the simplified
model captures). Do not present k = 12 as proved until that re-run is done.
The feasibility computation is necessary, not sufficient.

## 6. What remains for the full k = 12 proof

1. **Fork max-otc/crx-erdos-881** (sorry-free w = 16 development, Palomar
   PALOMAR-2026-12-03-000121) and inspect it: is it parameterized by `k`/`w`
   (small change + re-check) or are 17/18 hardcoded (large refactor)?
2. **Re-run §§3–7 at w = 11** (13-fold sums, 12 labels, Λ = 2⁶⁴, L = 64,
   a = 6): every (N1)–(N8) line, every stage invariant, every constant —
   including settling §5's `θ ≥ β+1` question and writing out the translator
   per-level argument (§2(c)) and the level-ratio lemma (§3).
3. **Formalize the per-level bound** for the real stage machinery
   (Props 4.2–4.4 + planting), then assemble `erdos_881_counterexample_12`
   and `erdos_881_disproof` in the scaffold's `Solution.lean`, sorry-free
   and axiom-clean, CI green.
4. **Package Palomar-ready** (formalization.yaml + comparator) — submit
   click is Sven's; fc PR needs Sven's tap.

## 7. BLOCKER — execution-risk flag on the scaffold repo

While listing the scaffold directory, the runtime flagged an
execution-risk check on that repo's contents (its `.git` hooks). Per the
notice I did NOT run git, scripts, or builds inside
`~/workspace/erdos-cook/novelty-hunt-2026-12-07/erdos-881-k12/`, did NOT
clone it, and did NOT copy its files. Consequences:

- I could NOT push a branch or open a draft PR in Svyable/erdos-881-k12,
  and could NOT run CI on this work. The Lean core in this directory is
  checked locally only (exit 0, §4); it has no CI signal yet.
- The work in this directory (`InductionCore.lean`, this note) is fresh
  files written by me, in a separate directory with no `.git` — safe to
  move into the repo once the flag is cleared.
- **Parent decision needed:** confirm whether to proceed with the scaffold
  repo (the flag may need Sven's go-ahead to work around), or continue the
  k = 12 work in a fresh repo. Until that is decided, no PR exists.
