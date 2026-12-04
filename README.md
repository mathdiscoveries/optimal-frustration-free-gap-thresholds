# Optimal Four-Site and Conflict-Graph Spectral Gap Criteria for Frustration-Free Quantum Spin Hamiltonians

Lean 4 + Mathlib formalization packaged for future submission to the Palomar Registry (`28` compared operator, spectral-gap, and witness theorems across `Challenge.lean` / `Solution.lean` / `comparator.json` covering all `7` analytical result groups; `4` closed scalar threshold-comparison checks remain proved as internal library helper lemmas outside `comparator.json`; `132` type-checked public library declarations in `FrustrationFreeGaps/Verify.lean` with `124` `#print axioms` reports and `8` type abbreviations, `106` public theorems in `FrustrationFreeGaps/Sanity.lean`, `11` `.lean` files, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero external compute barriers; Palomar submission is pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/optimal-frustration-free-gap-thresholds
- **Repository:** https://github.com/mathdiscoveries/optimal-frustration-free-gap-thresholds
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Module Structure

- `Challenge.lean` / `Solution.lean` / `comparator.json` — standalone Palomar Challenge specification (`35` specification definitions, `8` type abbreviations, `1` decidability instance, and `28` compared operator/spectral/witness theorems across Theorems 1–7).
- `FrustrationFreeGaps/Defs.lean` — operator, projection, Loewner order, spectral gap, periodic ring, rank-one ferromagnetic `q`-deformed XXZ kink (`pvbs*`), Heisenberg spin-wave, conflict-graph, and lattice definitions.
- `FrustrationFreeGaps/RingDecomposition.lean` — Theorem 1: translation-free four-site periodic ring decomposition (`m >= 5`), exact equality at `m = 5`, and `m = 4` wrap-around defect identity.
- `FrustrationFreeGaps/FourSiteOptimal.lean` — Theorem 2: optimal four-site threshold `1 - 1 / sqrt(2)` via four-term rational sum-of-squares congruence, sharp and rational periodic ring gap bounds.
- `FrustrationFreeGaps/HeisenbergTightness.lean` — Theorem 3 (and Theorem 1(e)): Temperley–Lieb exact open 4-site `q > 0` rank-one ferromagnetic `q`-XXZ kink and Heisenberg spectral gaps, `m = 4` Heisenberg counterexample, and periodic Heisenberg spin-wave tightness.
- `FrustrationFreeGaps/TwoProjectorAndGraph.lean` — Theorems 4, 5, and 6: weighted two-projector one-square identity and positivity, Collatz–Wielandt and spectral-radius conflict-graph gap bounds, Lieb / heavy-hex / periodic comb lattice thresholds, and Cholesky Gram rank-one tightness on finite conflict graphs (adapting Kassabov's (2011) Friedrichs-angle spectral-radius criterion and negative-inner-product Gram construction into frustration-free quantum spin conflict graphs).
- `FrustrationFreeGaps/PhysicalModels.lean` — Theorem 7: spin-`1/2` rank-one ferromagnetic `q`-XXZ kink ring at `q = 7/8` (Koma–Nachtergaele 1997; the certified four-site ring bound `≈ 0.008845` matches the exact infinite-chain gap `(1 - q)^2 / (1 + q^2)` = `1/113 ≈ 0.008850` to leading order `(1/2)(1 - q)^2` as `q -> 1`) and purpose-built `d`-level maximally entangled excited-qudit witness constructions on heavy-hex (`d = 5`), periodic comb (`d = 5`), and 2D Lieb (`d = 6`) lattices (module filename retained for build stability).
- `FrustrationFreeGaps/Sanity.lean` — `106` public sanity theorems (`86` affirmative/negative definition tests covering all `43` surface definitions/abbreviations + `20` nontrivial non-vacuity witnesses covering all `25` binder-bearing compared theorems).
- `FrustrationFreeGaps/Verify.lean` — type-checks `132` public library declarations across six library modules (`#check @...`) and requests `#print axioms` reports for `124` of them (the other `8` are type abbreviations).

## Prior Work and Antecedents

- **Martin Kassabov (2011)**, *"Subspace arrangements and property T"*, *Groups, Geometry, and Dynamics* 5 (2011), 445–477 (`doi:10.4171/ggd/134`, `arXiv:0911.1983v2`) — primary antecedent for Theorems 4–6: Theorems 1.2 and 5.1 establish the Hilbert-space Friedrichs-angle / spectral-radius intersection estimate when the off-diagonal cosine matrix satisfies $A \succ 0$, and Remark 5.2 constructs the negative-inner-product unit-normal Gram tight realizations adapted into conflict-graph frustration-free spin Hamiltonians here.
- **Stefan Knabe (1988)**, *"Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets"*, *Journal of Statistical Physics* 52 (1988), 627–638 (`doi:10.1007/BF01019721`) — unweighted periodic 1D finite-size spectral-gap threshold `1/(n - 1)` (`1/3` at `n = 4`).
- **Tohru Koma and Bruno Nachtergaele (1997)**, *"The spectral gap of the ferromagnetic XXZ chain"*, *Letters in Mathematical Physics* 40 (1997), 1–16 (`arXiv:cond-mat/9512120`) — rank-one ferromagnetic `q`-deformed XXZ kink bond projector and exact open-chain spectral gap.
- **David Gosset and Evgeny Mozgunov (2016)**, *"Local gap threshold for frustration-free spin systems"*, *Journal of Mathematical Physics* 57 (2016), 091901 (`doi:10.1063/1.4962337`, `arXiv:1512.00088`) — periodic translation-invariant 1D local gap threshold `6/(n(n+1))` (`3/10` at `n = 4` for `m > 8`).
- **Marius Lemm and Evgeny Mozgunov (2019)**, *"Spectral gaps of frustration-free spin systems with boundary"*, *Journal of Mathematical Physics* 60 (2019), 051901 (`doi:10.1063/1.5089773`, `arXiv:1801.08915`) — finite-size spectral-gap criteria with open boundary conditions.
- **Nicholas Hunter-Jones and Marius Lemm (2025)**, *"Two classes of quantum spin systems that are gapped on any bounded-degree graph"* (`arXiv:2509.22438`) — Proposition 3.1 maximum-degree pairwise gap threshold `1 - 1/(2 k_max - 2)` on bounded-degree graphs.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar submission is pending; independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
