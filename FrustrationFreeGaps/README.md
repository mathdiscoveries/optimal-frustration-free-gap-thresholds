# `FrustrationFreeGaps` Library Overview

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) library proving all 7 named analytical theorems (`28` compared operator/spectral/witness theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`, excluding `4` closed scalar threshold-comparison helper lemmas that remain proved in the library; `132` type-checked public library declarations in `Verify.lean` with `124` `#print axioms` reports and `8` type abbreviations, `106` public sanity and hypothesis-satisfiability theorems in `Sanity.lean`; `Solution.lean` and the proved `FrustrationFreeGaps` library use zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` contains `28` `sorry` specification placeholders; zero external compute barriers).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Files

- `Defs.lean` — public definitions and lattice encodings.
- `RingDecomposition.lean` — Theorem 1 (translation-free periodic ring decomposition for `m >= 5`, `m = 5` equality, `m = 4` wrap-around identity).
- `FourSiteOptimal.lean` — Theorem 2 (four-term rational SOS congruence on `(1 - 1 / sqrt(2), 1)`, separate three-term identity at `eps_4 = 1`, and explicit radical/rational periodic ring gap lower bounds above the optimal threshold `1 - 1 / sqrt(2)`).
- `HeisenbergTightness.lean` — Theorem 3 (exact open 4-qubit `q > 0` ferromagnetic `q`-XXZ kink with rank-one two-site interactions and Heisenberg gaps, plus periodic spin-wave tightness) and Theorem 1(e) (`m = 4` Heisenberg failure).
- `TwoProjectorAndGraph.lean` — Theorems 4–6 (polynomial two-idempotent algebra identity and weighted two-projector positivity, Collatz–Wielandt and spectral-radius conflict-graph operator-gap criteria, Lieb / heavy-hex / comb lattice bounds, and spectral-factorization Gram rank-one tightness for `0 < c < 1 / mu` on finite conflict graphs with an edge).
- `PhysicalModels.lean` — Theorem 7 (`q = 7/8` ferromagnetic `q`-XXZ kink ring with rank-one two-site interactions certificate and `d = 5, 6` maximally entangled excited-qudit witness constructions).
- `Sanity.lean` — affirmative/negative definition tests and hypothesis-satisfiability witnesses.
- `Verify.lean` — type-checks `132` public library declarations from six library modules and requests `#print axioms` reports for `124` of them (the other `8` are type abbreviations).
- `fidelity.json`, `receipt.json`, `axioms.out` — statement-fidelity and kernel verification records (companion archive at `https://mathdiscoveries.org/results/optimal-frustration-free-gap-thresholds`).
