# Optimal Four-Site Frustration-Free Gap Threshold & Lattice Bounds

Lean 4 + Mathlib formalization packaged for the Palomar Registry (`28` compared operator, spectral-gap, and witness theorems across `Challenge.lean` / `Solution.lean` / `comparator.json`: `15` main results and `13` supporting results covering all `7` analytical result groups; `4` closed scalar threshold-comparison checks remain proved as internal library helper lemmas outside `comparator.json`; `132` type-checked public library declarations in `FrustrationFreeGaps/Verify.lean` with `124` `#print axioms` reports and `8` type abbreviations, `106` public theorems plus `1` private helper in `FrustrationFreeGaps/Sanity.lean`, `11` `.lean` files; `Solution.lean` and the proved `FrustrationFreeGaps` library use zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` intentionally holds `28` `sorry` specification stubs; zero external compute barriers).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/optimal-frustration-free-gap-thresholds
- **Repository:** https://github.com/mathdiscoveries/optimal-frustration-free-gap-thresholds
- **License:** Apache-2.0

## Build and Check

```bash
# Build default library and solution targets:
lake build

# Build the hypothesis-satisfiability witness module and declaration/axiom audit module:
lake build FrustrationFreeGaps.Sanity FrustrationFreeGaps.Verify

# Replay the full declaration-type and axiom transcript:
lake env lean FrustrationFreeGaps/Verify.lean

# Replay the Palomar comparator against Challenge.lean and Solution.lean
# (requires the standalone Palomar `comparator` executable on PATH inside the
# Lake environment; on platforms without Linux sandbox support pass
# `--inadvisably-no-sandbox` before `--config`, or run
# `.github/workflows/palomar-preflight.yml` on GitHub Actions):
lake env comparator --config comparator.json
```

## Module Structure

- `Challenge.lean` / `Solution.lean` / `comparator.json` — standalone Palomar Challenge specification (`35` specification definitions, `8` type abbreviations, `1` decidability instance, and `28` compared operator/spectral/witness theorems across Theorems 1–7).
- `FrustrationFreeGaps/Defs.lean` — operator, projection, Loewner order, spectral gap, periodic ring, ferromagnetic `q`-deformed XXZ kink (with rank-one two-site bond projectors, `pvbs*`), Heisenberg spin-wave, conflict-graph, and lattice definitions.
- `FrustrationFreeGaps/RingDecomposition.lean` — Theorem 1: translation-free four-site periodic ring decomposition (`m >= 5`), exact equality at `m = 5`, and `m = 4` wrap-around defect identity.
- `FrustrationFreeGaps/FourSiteOptimal.lean` — Theorem 2: optimal four-site threshold `1 - 1 / sqrt(2)` via four-term rational sum-of-squares congruence on `(1 - 1/sqrt(2), 1)` and a separate three-term identity at `eps_4 = 1`, with explicit radical and rational periodic ring gap lower bounds (declaration names retain `sharp` for API stability; the periodic-ring formula `(9 - 3*sqrt(16*(1 - eps_4)^2 + 1))/8` is an explicit lower bound rather than globally sharp, e.g. giving `3/4` at `eps_4 = 1`, while optimality of the threshold `1 - 1 / sqrt(2)` is proved by Theorem 3).
- `FrustrationFreeGaps/HeisenbergTightness.lean` — Theorem 3 (and Theorem 1(e)): Temperley–Lieb exact open 4-site `q > 0` ferromagnetic `q`-XXZ kink (rank-one two-site interactions) and Heisenberg spectral gaps, `m = 4` Heisenberg counterexample, and periodic Heisenberg spin-wave tightness.
- `FrustrationFreeGaps/TwoProjectorAndGraph.lean` — Theorems 4, 5, and 6: polynomial two-idempotent algebra identity and weighted two-projector positivity (`{P, Q} + c(t P + t^{-1} Q) >= 0` for orthogonal projections satisfying `HasOperatorGap (P + Q) (1 - c)` with `c in [0, 1]` and `t > 0`), Collatz–Wielandt and spectral-radius conflict-graph operator-gap bounds (for orthogonal projections commuting off conflict edges with symmetric edge weights `c(e, e') in [0, 1]` certifying `HasOperatorGap (h_e + h_{e'}) (1 - c(e, e'))` on every conflict edge: `H^2 >= (1 - rho) H` when `A_c w <= rho w` for positive weights `w > 0`, or when `rho >= 0` and `rho I - A_c` is positive semidefinite), Lieb / heavy-hex / periodic comb lattice thresholds, and spectral-factorization Gram rank-one tightness for `0 < c < 1 / mu` on finite conflict graphs with an edge (diagonalizing `I - c A` and taking eigenvalue square roots; adapting Kassabov (2011) and Feshchenko (2020) into frustration-free quantum spin conflict graphs).
- `FrustrationFreeGaps/PhysicalModels.lean` — Theorem 7: spin-`1/2` ferromagnetic `q`-XXZ kink ring (rank-one two-site interactions) at `q = 7/8` (Koma–Nachtergaele 1997; the certified four-site ring bound `≈ 0.008845` matches the exact infinite-chain gap `(1 - q)^2 / (1 + q^2)` = `1/113 ≈ 0.008850` to leading order `(1/2)(1 - q)^2` as `q -> 1`) and purpose-built `d`-level maximally entangled excited-qudit witness constructions on heavy-hex (`d = 5`), periodic comb (`d = 5`), and 2D Lieb (`d = 6`) lattices (module filename retained for build stability).
- `FrustrationFreeGaps/Sanity.lean` — `106` public sanity theorems (`86` affirmative/negative definition tests covering all `43` surface definitions/abbreviations + `20` nontrivial hypothesis-satisfiability witnesses covering all `25` binder-bearing compared theorems).
- `FrustrationFreeGaps/Verify.lean` — type-checks `132` public library declarations across six library modules (`#check @...`) and requests `#print axioms` reports for `124` of them (the other `8` are type abbreviations).

## Prior Work and Antecedents

- **Martin Kassabov (2011)**, *"Subspace arrangements and property T"*, *Groups, Geometry, and Dynamics* 5 (2011), 445–477 (`doi:10.4171/ggd/134`, `arXiv:0911.1983v2`) — primary antecedent for Theorems 4–6: Theorems 1.2 and 5.1 establish the Hilbert-space Friedrichs-angle / spectral-radius intersection estimate when the positive-definite matrix $I - A_c \succ 0$ (where $A_c$ is the zero-diagonal weighted cosine/adjacency matrix), and Remark 5.2 constructs the negative-inner-product unit-normal Gram tight realizations adapted into conflict-graph frustration-free spin Hamiltonians here.
- **Ivan Feshchenko (2020)**, *"When is the sum of closed subspaces of a Hilbert space closed?"* (`arXiv:2012.08688v1`) — direct finite-Gram antecedent for Theorem 6 (`gram_conflict_graph_tightness`): the proof of Theorem 2.3 (Section 3.2, eq. (3.2)) forms the positive-definite matrix $I - \alpha E = I - c A$, extracts unit normals and rank-one line projections, and evaluates the eigenvector combination of squared norm $1 - \alpha = 1 - c \mu$.
- **Stefan Knabe (1988)**, *"Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets"*, *Journal of Statistical Physics* 52 (1988), 627–638 (`doi:10.1007/BF01019721`) — unweighted periodic 1D finite-size spectral-gap threshold `1/(n - 1)` (`1/3` at `n = 4`; at `n = 3`, `Delta_m >= 2*eps_3 - 1` for `m > 3`, which combined with Koma and Nachtergaele's Proposition 2 `eps_3 = 1 - q/(1 + q^2) = 57/113` at `q = 7/8` already yields `Delta_m >= 1/113` on the periodic `q = 7/8` XXZ ring, stronger than either four-site certificate in Theorem 7(1b) / Theorem 24, whose contribution is demonstrating the translation-free four-site criterion on this known gapped family where four-site Knabe `1/3` and Gosset–Mozgunov `3/10` fail).
- **Mark Fannes, Bruno Nachtergaele, and Reinhard F. Werner (1992)**, *"Finitely correlated states on quantum spin chains"*, *Communications in Mathematical Physics* 144 (1992), 443–490 (`doi:10.1007/BF02099178`) — direct two-projection antecedent for Theorem 4 (`two_projector_weighted_posSemidef`): supplies an admissible unweighted input pair-gap bound $c = \|P Q - P \wedge Q\|$ from subspace geometry (cited as Lemma 6.3 in Hunter-Jones and Lemm 2025, `arXiv:2509.22438`, eq. (24)). At $t = 1$, Theorem 4(b)'s premise $(P+Q)^2 \succeq (1-c)(P+Q)$ and conclusion $\{P,Q\} + c(P+Q) \succeq 0$ coincide; Theorem 4(b)'s role is propagating any pair-gap bound to arbitrary positive weights $t > 0$.
- **Tohru Koma and Bruno Nachtergaele (1997)**, *"The spectral gap of the ferromagnetic XXZ chain"*, *Letters in Mathematical Physics* 40 (1997), 1–16 (`arXiv:cond-mat/9512120`) — rank-one ferromagnetic `q`-deformed XXZ kink bond projector and exact open-chain spectral gap.
- **David Gosset and Evgeny Mozgunov (2016)**, *"Local gap threshold for frustration-free spin systems"*, *Journal of Mathematical Physics* 57 (2016), 091901 (`doi:10.1063/1.4962337`, `arXiv:1512.00088`) — Theorem 3 proves the periodic translation-invariant 1D local gap threshold `6/(n(n+1))` (`3/10` at `n = 4` for `m > 8`), and the paragraph immediately following Theorem 3 (p. 6) introduces the gapless Heisenberg singlet-chain obstruction with open-chain gap `1 - cos(pi/n)` (`1 - 1/sqrt(2)` at `n = 4`), serving as primary antecedent for Theorem 3 / `heisenberg_four_site_threshold_tight` (reached by our translation-free sufficient bound for all `m >= 5`).
- **Marius Lemm and Evgeny Mozgunov (2019)**, *"Spectral gaps of frustration-free spin systems with boundary"*, *Journal of Mathematical Physics* 60 (2019), 051901 (`doi:10.1063/1.5089773`, `arXiv:1801.08915`) — finite-size spectral-gap criteria with open boundary conditions.
- **Nicholas Hunter-Jones and Marius Lemm (2025)**, *"Two classes of quantum spin systems that are gapped on any bounded-degree graph"* (`arXiv:2509.22438`) — Proposition 3.1 eq. (14) proves the maximum-degree pairwise gap threshold `1 - 1/(2 k_max - 2)` on graphs of maximum degree `k_max >= 2`. Averaging the two endpoint coefficients in (15) restores the factor 1/2 from (2) for the directed sum. The resulting coefficient per undirected bond is `1 - (1 - gamma_2)(d_u + d_v - 2)` (`3*gamma_2 - 2` on simple biregular heavy-hex and `4*gamma_2 - 3` on simple biregular Lieb in the physical vertex-incidence setting, distinct from our weighted comb threshold `(5 - sqrt(5))/4` and abstract conflict-graph theorem).
- Sven Bachmann, Bruno Nachtergaele (2012), "Product vacua with boundary states" ([arXiv:1112.4097](https://doi.org/10.1103/PhysRevB.86.035149)).
- Sven Bachmann, Eman Hamza, Bruno Nachtergaele, Amanda Young (2015), "Product Vacua and Boundary State Models in d Dimensions" ([arXiv:1410.0398](https://doi.org/10.1007/s10955-015-1260-7)).
- Anurag Anshu (2020), "Improved local spectral gap thresholds for lattices of finite dimension" ([arXiv:1909.01516](https://doi.org/10.1103/PhysRevB.101.165104)).
- Ari Mizel, Van Molino, "Renormalization method for proving frustration-free local spin chains are gapped" ([arXiv:2111.09358](https://arxiv.org/abs/2111.09358)).
- Marius Lemm, David Xiang (2022), "Quantitatively improved finite-size criteria for spectral gaps" ([arXiv:2112.07756](https://doi.org/10.1088/1751-8121/ac7989)).
- Shivan Mittal, Nicholas Hunter-Jones (2023), "Local random quantum circuits form approximate designs on arbitrary architectures" ([arXiv:2310.19355](https://arxiv.org/abs/2310.19355)).
- Marius Lemm, Angelo Lucia (2025), "On the critical finite-size gap scaling for frustration-free Hamiltonians" ([arXiv:2409.09685](https://arxiv.org/abs/2409.09685)).
- Kshiti Sneh Rai, Ilya Kull, Patrick Emonts, Jordi Tura, Norbert Schuch, Flavio Baccari (2026), "A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems" ([arXiv:2411.03680](https://doi.org/10.22331/q-2026-04-13-2065)).
- Jonathan Leake, Anqi Li, "Beyond the Bochner Method: Optimal Spectral Gaps for Block Dynamics of Spin Systems like the $O(N)$ Model" ([arXiv:2611.05228](https://arxiv.org/abs/2611.05228)).
- Hao Tan, Qimin Zhang, Yinsheng Liao, "Sharp high-dimensional threshold in the product-weighted Knabe spectral-gap criterion" ([arXiv:2612.35848](https://arxiv.org/abs/2612.35848)).
- Ian Affleck, Tom Kennedy, Elliott H. Lieb, Hal Tasaki (1988), "Valence bond ground states in isotropic quantum antiferromagnets" ([doi:10.1007/bf01218021](https://doi.org/10.1007/BF01218021)).
- Bruno Nachtergaele (1996), "The spectral gap for some spin chains with discrete symmetry breaking" ([doi:10.1007/bf02099509](https://doi.org/10.1007/BF02099509)).
- Matthew B. Hastings, Tohru Koma (2006), "Spectral Gap and Exponential Decay of Correlations" ([doi:10.1007/s00220-006-0030-4](https://doi.org/10.1007/s00220-006-0030-4)).
- Bruno Nachtergaele, Robert Sims (2006), "Lieb-Robinson Bounds and the Exponential Clustering Theorem" ([doi:10.1007/s00220-006-1556-1](https://doi.org/10.1007/s00220-006-1556-1)).
- Toby S. Cubitt, David Perez-Garcia, Michael M. Wolf (2015), "Undecidability of the spectral gap" ([doi:10.1038/nature16059](https://doi.org/10.1038/nature16059)).
- Matthew B. Hastings (2007), "An area law for one-dimensional quantum systems" ([doi:10.1088/1742-5468/2007/08/p08024](https://doi.org/10.1088/1742-5468/2007/08/P08024)).
- Christopher Chamberland, Guanyu Zhu, Theodore J. Yoder, Jared B. Hertzberg, Andrew W. Cross (2020), "Topological and Subsystem Codes on Low-Degree Graphs with Flag Qubits" ([doi:10.1103/physrevx.10.011022](https://doi.org/10.1103/PhysRevX.10.011022)).
- Ian Affleck, Tom Kennedy, Elliott H. Lieb, Hal Tasaki (1987), "Rigorous results on valence-bond ground states in antiferromagnets" ([doi:10.1103/physrevlett.59.799](https://doi.org/10.1103/PhysRevLett.59.799)).
- Elliott H. Lieb (1989), "Two theorems on the Hubbard model" ([doi:10.1103/physrevlett.62.1201](https://doi.org/10.1103/PhysRevLett.62.1201)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline (v1 registered as `PALOMAR-2026-12-04-000078`).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
