# Optimal Four-Site and Conflict-Graph Spectral Gap Criteria for Frustration-Free Quantum Spin Hamiltonians

Lean 4 + Mathlib formalization packaged for future submission to the Palomar Registry (`32` compared theorems across `Challenge.lean` / `Solution.lean` / `comparator.json`, `132` type-checked public library declarations in `FrustrationFreeGaps/Verify.lean` with `124` `#print axioms` reports and `8` type abbreviations, `106` public theorems in `FrustrationFreeGaps/Sanity.lean`, `11` `.lean` files, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero external compute barriers; Palomar submission is pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Intended companion page (pre-submission):** https://mathdiscoveries.org/results/optimal-frustration-free-gap-thresholds
- **Intended repository (not yet published):** https://github.com/mathdiscoveries/optimal-frustration-free-gap-thresholds
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Module Structure

- `Challenge.lean` / `Solution.lean` / `comparator.json` — standalone Palomar Challenge specification (`35` specification definitions, `8` type abbreviations, `1` decidability instance, and `32` compared theorems `C01`–`C32` across Theorems 1–7).
- `FrustrationFreeGaps/Defs.lean` — operator, projection, Loewner order, spectral gap, periodic ring, rank-one ferromagnetic `q`-deformed XXZ kink (`pvbs*`), Heisenberg spin-wave, conflict-graph, and lattice definitions.
- `FrustrationFreeGaps/RingDecomposition.lean` — Theorem 1: translation-free four-site periodic ring decomposition (`m >= 5`), exact equality at `m = 5`, and `m = 4` wrap-around defect identity.
- `FrustrationFreeGaps/FourSiteOptimal.lean` — Theorem 2: optimal four-site threshold `1 - 1 / sqrt(2)` via four-term rational sum-of-squares congruence, sharp and rational periodic ring gap bounds.
- `FrustrationFreeGaps/HeisenbergTightness.lean` — Theorem 3 (and Theorem 1(e)): Temperley–Lieb exact open 4-site `q > 0` rank-one ferromagnetic `q`-XXZ kink and Heisenberg spectral gaps, `m = 4` Heisenberg counterexample, and periodic Heisenberg spin-wave tightness.
- `FrustrationFreeGaps/TwoProjectorAndGraph.lean` — Theorems 4, 5, and 6: weighted two-projector one-square identity and positivity, Collatz–Wielandt and spectral-radius conflict-graph gap bounds, Lieb / heavy-hex / periodic comb lattice thresholds, and Cholesky Gram rank-one tightness on finite conflict graphs.
- `FrustrationFreeGaps/PhysicalModels.lean` — Theorem 7: spin-`1/2` rank-one ferromagnetic `q`-XXZ kink ring at `q = 7/8` and `d`-level maximally entangled excited qudit models on heavy-hex (`d = 5`), periodic comb (`d = 5`), and 2D Lieb (`d = 6`) lattices.
- `FrustrationFreeGaps/Sanity.lean` — `106` public sanity theorems (`86` affirmative/negative definition tests covering all `43` surface definitions/abbreviations + `20` nontrivial non-vacuity witnesses covering all `25` binder-bearing compared theorems).
- `FrustrationFreeGaps/Verify.lean` — type-checks `132` public library declarations across six library modules (`#check @...`) and requests `#print axioms` reports for `124` of them (the other `8` are type abbreviations).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar submission is pending; independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
