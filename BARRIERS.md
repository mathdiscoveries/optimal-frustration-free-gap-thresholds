# External Compute Barriers and Max-Compared-Lean Audit (`optimal-frustration-free-gap-thresholds`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Summary

All **7 of 7 named analytical result groups** (Theorems 1–7) and all **32 of 32 compared declarations (`C01`–`C32`, `100%` — comprising `28` operator, spectral-gap, and witness theorems plus `4` closed scalar threshold-comparison lemmas `C06`, `C20`–`C22`)** of `optimal-frustration-free-gap-thresholds` are proved completely in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, `11` `.lean` source files in the package, zero `sorry` in the proved library while `Challenge.lean` carries `32` specification placeholders, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only), exposed across **32 compared declarations** in `Challenge.lean` / `Solution.lean` / `comparator.json` (Palomar submission is pending):

- **Complete in pure-kernel Lean 4 with zero external compute certificates (`7 of 7`, `100%`):** Theorems 1, 2, 3, 4, 5, 6, and 7.
- **Split (`0 of 7`):** None.
- **Written-only (`0 of 7`):** None.
- **Open external compute barriers (`0`):** None.
- **Registered open problems (`0`):** None. Requires zero conjectural open-problem assumptions and zero external compute certificates (ordinary mathematical premises of each theorem remain in force, with `7` zero-binder closed theorems and `25` binder-bearing theorems whose joint hypothesis satisfiability is proved in `FrustrationFreeGaps/Sanity.lean`).

| Report Theorem | Status | Compared Declarations (`FrustrationFreeGaps.*`) | External Compute Boundary |
|---|---|---|---|
| **Theorem 1** (Translation-free 4-site periodic ring decomposition for `m ≥ 5`, exact `m = 5` equality, and `m = 4` wrap-around counterexample) | Complete in Lean 4 | `periodic_ring_decomposition_eq`, `periodic_ring_decomposition_loewnerGe`, `periodic_ring_decomposition_five`, `periodic_ring_four_wrap_identity`, `periodic_ring_four_heisenberg_not_loewnerGe` | None |
| **Theorem 2** (Optimal 4-site threshold `1 - 1 / √2` via SOS congruence, sharp and rational periodic ring gap bounds) | Complete in Lean 4 | `optimal_four_site_threshold_lt_gosset_mozgunov`, `fourSiteRationalCoeff_le_sharp`, `optimal_four_site_local_sharp_bound`, `optimal_four_site_local_rational_bound`, `optimal_four_site_ring_sharp_bound`, `optimal_four_site_ring_rational_bound` | None |
| **Theorem 3** (Exact open 4-site `q > 0` rank-one ferromagnetic `q`-XXZ kink and Heisenberg gap and spin-wave tightness on `(ℂ²)^⊗m`) | Complete in Lean 4 | `pvbsOpenFour_hasExactSpectralGap`, `heisenbergOpenFour_hasExactSpectralGap`, `heisenbergRing_spinWave_eigenstate`, `heisenberg_four_site_threshold_tight` | None |
| **Theorem 4** (Weighted two-projector one-square identity and positivity inequality) | Complete in Lean 4 | `two_projector_one_square_identity`, `two_projector_weighted_posSemidef` | None |
| **Theorem 5** (Collatz–Wielandt conflict-graph spectral gap criteria and Lieb, heavy-hex, and periodic comb lattice bounds) | Complete in Lean 4 | `collatz_wielandt_conflict_gap`, `collatz_wielandt_spectral_gap`, `lieb_threshold_lt_maxDegree`, `heavyHex_threshold_lt_maxDegree`, `comb_threshold_lt_maxDegree`, `lieb_conflict_gap_bound`, `heavyHex_conflict_gap_bound`, `comb_conflict_gap_bound` | None |
| **Theorem 6** (Rank-one Gram tightness on every finite simple conflict graph with an edge for `0 < c < 1 / μ`) | Complete in Lean 4 | `gram_conflict_graph_tightness` | None |
| **Theorem 7** (Spin-`1/2` rank-one ferromagnetic `q`-XXZ kink ring at `q = 7/8` and `d`-level maximally entangled excited qudit witnesses on heavy-hex, comb, and Lieb lattices) | Complete in Lean 4 | `pvbs_seven_eighths_open_four_exact_gap`, `pvbs_seven_eighths_ring_gap_certificate`, `entangledExcited_incident_hasExactSpectralGap`, `heavyHex_entangled_d5_gap_certificate`, `comb_entangled_d5_gap_certificate`, `lieb_entangled_d6_gap_certificate` | None |

## Primary Antecedents Note

- **Theorems 4–6** adapt Martin Kassabov, *"Subspace arrangements and property T"*, *Groups, Geometry, and Dynamics* 5 (2011), 445–477 (`doi:10.4171/ggd/134`, `arXiv:0911.1983v2`), Theorems 1.2 and 5.1 (Friedrichs-angle spectral-radius criterion) and Remark 5.2 (negative-inner-product unit-normal Gram construction), into frustration-free quantum spin conflict graphs; all compared statements are proved directly in pure-kernel Lean 4 with zero external compute barriers.
