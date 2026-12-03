/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Palomar Challenge: Optimal Four-Site and Conflict-Graph Spectral Gap Criteria for Frustration-Free Quantum Spin Hamiltonians

The Challenge exposes 35 specification definitions, eight type abbreviations, one decidability
instance, and 32 compared theorems across seven named results, with zero tactic blocks inside
definitions.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Operators, Orthogonal Projections, Loewner Order, and Spectral Gaps -/

/-- An operator `P ∈ M_idx(ℂ)` is an orthogonal projection if it is Hermitian and idempotent. -/
def IsOrthoProj {idx : Type} [Fintype idx] [DecidableEq idx] (P : Matrix idx idx ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- Symmetric anticommutator `{A, B} = A * B + B * A`. -/
def symmAnticomm {idx : Type} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) : Matrix idx idx ℂ :=
  A * B + B * A

/-- Loewner positive semidefinite order `A ⪰ B` on `M_idx(ℂ)`, defined by `(A - B).PosSemidef`. -/
def loewnerGe {idx : Type} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) : Prop :=
  (A - B).PosSemidef

/-- Quadratic operator spectral gap inequality `H^2 ⪰ γ H`, i.e., `(H * H - γ • H).PosSemidef`. -/
def HasOperatorGap {idx : Type} [Fintype idx] [DecidableEq idx]
    (H : Matrix idx idx ℂ) (γ : ℝ) : Prop :=
  loewnerGe (H * H) ((γ : ℂ) • H)

/-- A finite family of operators `{h_e}_{e ∈ E}` is frustration-free if every `h_e` is an
orthogonal projection and there exists a nonzero common ground state `ψ` in `⋂_{e ∈ E} ker(h_e)`. -/
def IsFrustrationFree {idx E : Type} [Fintype idx] [DecidableEq idx]
    (h : E → Matrix idx idx ℂ) : Prop :=
  (∀ e : E, IsOrthoProj (h e)) ∧ ∃ ψ : idx → ℂ, ψ ≠ 0 ∧ ∀ e : E, (h e).mulVec ψ = 0

/-- `H ∈ M_idx(ℂ)` has exact spectral gap `γ` above a nontrivial zero ground space if `H ⪰ 0`,
`H^2 ⪰ γ H`, `ker(H) ≠ {0}`, and there exists a nonzero vector `ψ₁ ∈ ker(H)^⊥` satisfying
`H ψ₁ = γ ψ₁`. -/
def HasExactSpectralGap {idx : Type} [Fintype idx] [DecidableEq idx]
    (H : Matrix idx idx ℂ) (γ : ℝ) : Prop :=
  H.PosSemidef ∧ HasOperatorGap H γ ∧
    (∃ ψ₀ : idx → ℂ, ψ₀ ≠ 0 ∧ H.mulVec ψ₀ = 0) ∧
    (∃ ψ₁ : idx → ℂ, ψ₁ ≠ 0 ∧
      (∀ φ : idx → ℂ, H.mulVec φ = 0 → star φ ⬝ᵥ ψ₁ = 0) ∧
      H.mulVec ψ₁ = (γ : ℂ) • ψ₁)

/-! ## 2. Periodic Ring Indexing and Four-Site Tapered Operator (Theorems 1–2) -/

/-- Cyclic forward shift `i ↦ (i + k) mod m` on `Fin m`. -/
def cycStep {m : ℕ} [NeZero m] (k : ℕ) (i : Fin m) : Fin m :=
  ⟨(i.val + k) % m, Nat.mod_lt (i.val + k) (NeZero.pos m)⟩

/-- Cyclic distance `d_m(i, j) = min((i - j) mod m, (j - i) mod m)` on `Fin m`. -/
def cyclicDist {m : ℕ} (i j : Fin m) : ℕ :=
  min ((i.val + m - j.val) % m) ((j.val + m - i.val) % m)

/-- Tapered 3-bond (4-site) local quadratic operator
`M(h₁, h₂, h₃) = (1/4)(h₁ + 2 h₂ + h₃) + (1/2)({h₁, h₂} + {h₂, h₃}) + {h₁, h₃}`. -/
noncomputable def taperedTripleOp {idx : Type} [Fintype idx] [DecidableEq idx]
    (h₁ h₂ h₃ : Matrix idx idx ℂ) : Matrix idx idx ℂ :=
  ((1 / 4 : ℂ) • (h₁ + (2 : ℂ) • h₂ + h₃)) +
    ((1 / 2 : ℂ) • (symmAnticomm h₁ h₂ + symmAnticomm h₂ h₃)) +
    symmAnticomm h₁ h₃

/-- Periodic 1D ring Hamiltonian `H_m^∘ = ∑_{i ∈ Fin m} h_i`. -/
def periodicRingHam {m : ℕ} {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ) : Matrix idx idx ℂ :=
  ∑ i : Fin m, h i

/-- Optimal four-site local gap threshold `t_4^* = 1 - 1 / √2`. -/
noncomputable def optimalFourSiteThreshold : ℝ :=
  1 - 1 / Real.sqrt 2

/-- Sharp four-site local multiplier `c*(ε₄) = (3 - √(16(1 - ε₄)^2 + 1)) / 8`. -/
noncomputable def fourSiteSharpCoeff (ε₄ : ℝ) : ℝ :=
  (3 - Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8

/-- Rational four-site local multiplier `c_rat(ε₄) = (1 - 2(1 - ε₄)^2) / 6`. -/
noncomputable def fourSiteRationalCoeff (ε₄ : ℝ) : ℝ :=
  (1 - 2 * (1 - ε₄) ^ 2) / 6

/-! ## 3. Spin-1/2 Rank-One Ferromagnetic q-XXZ Kink and Heisenberg Singlet Chains (Theorems 3 & 7) -/

/-- Computational basis configurations `(Fin m → Bool)` of an `m`-qubit spin-1/2 system `(ℂ^2)^⊗m`. -/
abbrev SpinChainState (m : ℕ) : Type := Fin m → Bool

/-- Unnormalized `q`-deformed kink amplitude on ordered bond `(i, j)`: `+1` on `|0_i 1_j⟩`, `-q` on
`|1_i 0_j⟩`, and `0` on `|0_i 0_j⟩` and `|1_i 1_j⟩`. -/
def pvbsBondAmp {m : ℕ} (q : ℝ) (i j : Fin m) (σ : SpinChainState m) : ℝ :=
  if !σ i && σ j then 1 else if σ i && !σ j then -q else 0

/-- Rank-one ferromagnetic `q`-deformed XXZ kink bond projector (Koma–Nachtergaele 1997)
`h_{i,j}(q) = (1 + q^2)⁻¹ (|01⟩ - q|10⟩)(⟨01| - q⟨10|)_{i,j}` embedded in `(ℂ^2)^⊗m` for `i ≠ j`
(retaining the stable `pvbs*` identifier; distinct from the rank-two one-species PVBS projector,
which adds `|11⟩⟨11|`). -/
noncomputable def pvbsBondProj (m : ℕ) (q : ℝ) (i j : Fin m) :
    Matrix (SpinChainState m) (SpinChainState m) ℂ :=
  Matrix.of fun σ τ =>
    if ∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k then
      (((pvbsBondAmp q i j σ * pvbsBondAmp q i j τ) / (1 + q ^ 2) : ℝ) : ℂ)
    else 0

/-- Open 4-site rank-one ferromagnetic `q`-XXZ kink Hamiltonian
`H_4(q) = h_{0,1}(q) + h_{1,2}(q) + h_{2,3}(q)` on `(ℂ^2)^⊗4`. -/
noncomputable def pvbsOpenFourHam (q : ℝ) :
    Matrix (SpinChainState 4) (SpinChainState 4) ℂ :=
  pvbsBondProj 4 q 0 1 + pvbsBondProj 4 q 1 2 + pvbsBondProj 4 q 2 3

/-- Periodic `m`-site rank-one ferromagnetic `q`-XXZ kink ring Hamiltonian
`H_m^∘(q) = ∑_{i ∈ Fin m} h_{i, i+1}(q)`. -/
noncomputable def pvbsRingHam (m : ℕ) [NeZero m] (q : ℝ) :
    Matrix (SpinChainState m) (SpinChainState m) ℂ :=
  ∑ i : Fin m, pvbsBondProj m q i (cycStep 1 i)

/-- SU(2)-invariant Heisenberg singlet bond projector `h_{i,j} = |Ψ⁻⟩⟨Ψ⁻|_{i,j}` (`q = 1`). -/
noncomputable def heisenbergBondProj (m : ℕ) (i j : Fin m) :
    Matrix (SpinChainState m) (SpinChainState m) ℂ :=
  pvbsBondProj m 1 i j

/-- Open 4-site Heisenberg singlet Hamiltonian `H_4 = h_{0,1} + h_{1,2} + h_{2,3}` on `(ℂ^2)^⊗4`. -/
noncomputable def heisenbergOpenFourHam :
    Matrix (SpinChainState 4) (SpinChainState 4) ℂ :=
  pvbsOpenFourHam 1

/-- Periodic `m`-site Heisenberg singlet ring Hamiltonian `H_m^∘ = ∑_{i ∈ Fin m} h_{i, i+1}`. -/
noncomputable def heisenbergRingHam (m : ℕ) [NeZero m] :
    Matrix (SpinChainState m) (SpinChainState m) ℂ :=
  pvbsRingHam m 1

/-- Single-magnon computational basis state `|e_x⟩` on `m` qubits (`true` at site `x`, `false` elsewhere). -/
def singleMagnonState (m : ℕ) (x : Fin m) : SpinChainState m :=
  fun y => decide (y = x)

/-- Fourier 1-magnon spin-wave vector `|ψ_1⟩ = ∑_{x ∈ Fin m} exp(2π i x / m) |e_x⟩` on `(ℂ^2)^⊗m`. -/
noncomputable def heisenbergSpinWaveVec (m : ℕ) : SpinChainState m → ℂ :=
  fun σ => ∑ x : Fin m,
    if σ = singleMagnonState m x then
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ))
    else 0

/-! ## 4. Conflict Graphs, Spectral Radius, Lattices, and Qudit Models (Theorems 5–7) -/

/-- Weighted adjacency matrix `A_c(Γ)_{e,e'} = c_{e,e'} 1_{e ~ e'}` on a conflict graph `(E, adj)`. -/
def weightedConflictMatrix {E : Type} [DecidableEq E]
    (adj : E → E → Prop) [DecidableRel adj] (c : E → E → ℝ) : Matrix E E ℝ :=
  Matrix.of fun e e' => if adj e e' then c e e' else 0

/-- Unweighted 0–1 adjacency matrix `A(Γ)` of a conflict graph `(E, adj)`. -/
def graphAdjMatrix {E : Type} [DecidableEq E]
    (adj : E → E → Prop) [DecidableRel adj] : Matrix E E ℝ :=
  Matrix.of fun e e' => if adj e e' then 1 else 0

/-- `μ ∈ ℝ` is the largest eigenvalue `λ_max(A)` of a real symmetric matrix `A ∈ M_E(ℝ)` if `A` is
symmetric, `μ` is an eigenvalue of `A`, and `μ I - A` is positive semidefinite. -/
def IsLargestEigenvalue {E : Type} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℝ) (μ : ℝ) : Prop :=
  A.IsHermitian ∧ (∃ v : E → ℝ, v ≠ 0 ∧ A.mulVec v = μ • v) ∧
    (μ • (1 : Matrix E E ℝ) - A).PosSemidef

/-- Maximum-degree pairwise local gap threshold `1 - 1 / (2 k_max - 2)` on graphs of maximum vertex
degree `k_max` (Hunter-Jones and Lemm 2025, Proposition 3.1). -/
noncomputable def maxDegreePairThreshold (kMax : ℕ) : ℝ :=
  1 - 1 / (2 * (kMax : ℝ) - 2)

/-- Line-graph adjacency relation on bonds `E` with endpoints `(src, dst) : E → V`: two distinct
bonds conflict iff they share at least one endpoint vertex. -/
def sharesVertex {V E : Type} (src dst : E → V) (e e' : E) : Prop :=
  e ≠ e' ∧ (src e = src e' ∨ src e = dst e' ∨ dst e = src e' ∨ dst e = dst e')

instance instDecidableRelSharesVertex {V E : Type} [DecidableEq V] [DecidableEq E]
    (src dst : E → V) : DecidableRel (sharesVertex src dst) :=
  fun e e' => inferInstanceAs (Decidable (e ≠ e' ∧ _))

/-- Vertices of the `N`-cell 1D periodic comb / Kondo-necklace lattice (`false` = spine, `true` = leaf). -/
abbrev CombVertex (N : ℕ) : Type := Fin N × Bool

/-- Bonds of the `N`-cell 1D periodic comb lattice (`Sum.inl` = spine bond, `Sum.inr` = leaf bond). -/
abbrev CombBond (N : ℕ) : Type := Fin N ⊕ Fin N

/-- Source vertex of each bond in the `N`-cell periodic comb lattice. -/
def combSrc {N : ℕ} (b : CombBond N) : CombVertex N :=
  match b with
  | Sum.inl i => (i, false)
  | Sum.inr i => (i, false)

/-- Destination vertex of each bond in the `N`-cell periodic comb lattice. -/
def combDst {N : ℕ} [NeZero N] (b : CombBond N) : CombVertex N :=
  match b with
  | Sum.inl i => (cycStep 1 i, false)
  | Sum.inr i => (i, true)

/-- Vertices of the `Lx × Ly` 2D Lieb lattice torus (`0` = degree-4 site, `1, 2` = degree-2 sites). -/
abbrev LiebVertex (Lx Ly : ℕ) : Type := Fin Lx × Fin Ly × Fin 3

/-- Bonds of the `Lx × Ly` 2D Lieb lattice torus (`4` bonds per unit cell). -/
abbrev LiebBond (Lx Ly : ℕ) : Type := Fin Lx × Fin Ly × Fin 4

/-- Source vertex (always in the degree-4 sublattice `0`) of each bond on the 2D Lieb torus. -/
def liebSrc {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (b : LiebBond Lx Ly) : LiebVertex Lx Ly :=
  let x := b.1
  let y := b.2.1
  let k := b.2.2.val
  if k = 0 then (x, y, 0)
  else if k = 1 then (cycStep 1 x, y, 0)
  else if k = 2 then (x, y, 0)
  else (x, cycStep 1 y, 0)

/-- Destination vertex (always in the degree-2 sublattice `{1, 2}`) of each bond on the 2D Lieb torus. -/
def liebDst {Lx Ly : ℕ} (b : LiebBond Lx Ly) : LiebVertex Lx Ly :=
  let x := b.1
  let y := b.2.1
  let k := b.2.2.val
  if k = 0 then (x, y, 1)
  else if k = 1 then (x, y, 1)
  else (x, y, 2)

/-- Vertices of the `Lx × Ly` 2D heavy-hex lattice torus (`0, 1` = degree-3 sites, `2, 3, 4` = degree-2 bridge sites). -/
abbrev HeavyHexVertex (Lx Ly : ℕ) : Type := Fin Lx × Fin Ly × Fin 5

/-- Bonds of the `Lx × Ly` 2D heavy-hex lattice torus (`6` bonds per unit cell). -/
abbrev HeavyHexBond (Lx Ly : ℕ) : Type := Fin Lx × Fin Ly × Fin 6

/-- Source vertex (always in the degree-3 honeycomb sublattice `{0, 1}`) of each heavy-hex bond. -/
def heavyHexSrc {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (b : HeavyHexBond Lx Ly) : HeavyHexVertex Lx Ly :=
  let x := b.1
  let y := b.2.1
  let k := b.2.2.val
  if k = 0 then (x, y, 0)
  else if k = 1 then (x, y, 1)
  else if k = 2 then (x, y, 1)
  else if k = 3 then (cycStep 1 x, y, 0)
  else if k = 4 then (x, y, 1)
  else (x, cycStep 1 y, 0)

/-- Destination vertex (always in the degree-2 bridge sublattice `{2, 3, 4}`) of each heavy-hex bond. -/
def heavyHexDst {Lx Ly : ℕ} (b : HeavyHexBond Lx Ly) : HeavyHexVertex Lx Ly :=
  let x := b.1
  let y := b.2.1
  let k := b.2.2.val
  if k = 0 || k = 1 then (x, y, 2)
  else if k = 2 || k = 3 then (x, y, 3)
  else (x, y, 4)

/-- Computational basis configurations `(V → Fin d)` of a `d`-level spin system `(ℂ^d)^⊗V`. -/
abbrev QuditLatticeState (V : Type) (d : ℕ) : Type := V → Fin d

/-- For distinct sites and `d ≥ 3`, this matrix is the projector onto the maximally entangled
vector on the positive-label subspace, tensored with the identity off the bond. -/
noncomputable def entangledExcitedBondProj {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (u v : V) :
    Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
  Matrix.of fun σ τ =>
    if (∀ w : V, w ≠ u → w ≠ v → σ w = τ w) ∧
        σ u = σ v ∧ 1 ≤ (σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val then
      (1 / ((d : ℂ) - 1))
    else 0

/-- Sum of the endpoint bond matrices. For `d ≥ 3` and loop-free bonds, the all-zero
configuration supplies a common ground state. -/
noncomputable def entangledExcitedGraphHam {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (d : ℕ) (src dst : E → V) :
    Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
  ∑ e : E, entangledExcitedBondProj d (src e) (dst e)

/-! ## 5. Compared Theorems (`C01`–`C32`, Theorems 1–7) -/

-- C01: Theorem 1(a) — Exact Translation-Free Periodic Ring Decomposition (m ≥ 5)
theorem periodic_ring_decomposition_eq {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ) (hproj : ∀ i : Fin m, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h -
        (∑ i : Fin m, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => 3 ≤ cyclicDist p.1 p.2),
        h p.1 * h p.2 := by sorry

-- C02: Theorem 1(b) — Translation-Free Periodic Ring Loewner Inequality (m ≥ 5)
theorem periodic_ring_decomposition_loewnerGe {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i) :
    loewnerGe (periodicRingHam h * periodicRingHam h)
      (∑ i : Fin m, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) := by sorry

-- C03: Theorem 1(c) — Exact Operator Equality at Ring Length m = 5
theorem periodic_ring_decomposition_five
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin 5 → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin 5, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h =
      ∑ i : Fin 5, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i)) := by sorry

-- C04: Theorem 1(d) — Exact Wrap-Around Defect Identity at Ring Length m = 4
theorem periodic_ring_four_wrap_identity
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin 4 → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin 4, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h -
        (∑ i : Fin 4, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) =
      -(symmAnticomm (h 0) (h 2) + symmAnticomm (h 1) (h 3)) := by sorry

-- C05: Theorem 1(e) — Failure of Positive Semidefiniteness at m = 4 on the 4-Qubit Heisenberg Ring
theorem periodic_ring_four_heisenberg_not_loewnerGe :
    let h : Fin 4 → Matrix (SpinChainState 4) (SpinChainState 4) ℂ :=
      fun i => heisenbergBondProj 4 i (cycStep 1 i)
    (∀ i : Fin 4, IsOrthoProj (h i)) ∧
      (∀ i j : Fin 4, 2 ≤ cyclicDist i j → h i * h j = h j * h i) ∧
      ¬ loewnerGe (periodicRingHam h * periodicRingHam h)
          (∑ i : Fin 4, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) := by sorry

-- C06: Theorem 2(a) — Optimal Four-Site Threshold Strictly Below Gosset–Mozgunov and Knabe
theorem optimal_four_site_threshold_lt_gosset_mozgunov :
    optimalFourSiteThreshold < (3 : ℝ) / 10 ∧ (3 : ℝ) / 10 < 1 / 3 := by sorry

-- C07: Theorem 2(b) — Positivity and Ordering of Rational and Sharp Four-Site Multipliers
theorem fourSiteRationalCoeff_le_sharp {ε₄ : ℝ}
    (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1) :
    0 < fourSiteRationalCoeff ε₄ ∧
      fourSiteRationalCoeff ε₄ ≤ fourSiteSharpCoeff ε₄ ∧
      fourSiteSharpCoeff ε₄ ≤ 1 / 4 := by sorry

-- C08: Theorem 2(c) — Sharp Local Three-Bond Operator Inequality via SOS Congruence
theorem optimal_four_site_local_sharp_bound
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h₁ h₂ h₃ : Matrix idx idx ℂ)
    (hp1 : IsOrthoProj h₁) (hp2 : IsOrthoProj h₂) (hp3 : IsOrthoProj h₃)
    (hcomm : h₁ * h₃ = h₃ * h₁)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hgap : HasOperatorGap (h₁ + h₂ + h₃) ε₄) :
    loewnerGe (taperedTripleOp h₁ h₂ h₃) ((fourSiteSharpCoeff ε₄ : ℂ) • (h₁ + h₂ + h₃)) := by sorry

-- C09: Theorem 2(d) — Rational Local Three-Bond Operator Inequality
theorem optimal_four_site_local_rational_bound
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h₁ h₂ h₃ : Matrix idx idx ℂ)
    (hp1 : IsOrthoProj h₁) (hp2 : IsOrthoProj h₂) (hp3 : IsOrthoProj h₃)
    (hcomm : h₁ * h₃ = h₃ * h₁)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hgap : HasOperatorGap (h₁ + h₂ + h₃) ε₄) :
    loewnerGe (taperedTripleOp h₁ h₂ h₃) ((fourSiteRationalCoeff ε₄ : ℂ) • (h₁ + h₂ + h₃)) := by sorry

-- C10: Theorem 2(e) — Sharp Periodic Ring Spectral Gap Bound for All m ≥ 5
theorem optimal_four_site_ring_sharp_bound {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hlocal : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄) :
    0 < (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 ∧
      HasOperatorGap (periodicRingHam h) ((9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8) := by sorry

-- C11: Theorem 2(f) — Simplified Rational Periodic Ring Spectral Gap Bound for All m ≥ 5
theorem optimal_four_site_ring_rational_bound {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hlocal : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄) :
    0 < 1 / 2 - (1 - ε₄) ^ 2 ∧
      1 / 2 - (1 - ε₄) ^ 2 ≤ (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 ∧
      HasOperatorGap (periodicRingHam h) (1 / 2 - (1 - ε₄) ^ 2) := by sorry

-- C12: Exact Open Four-Site Rank-One Ferromagnetic q-XXZ Kink Spectral Gap for All q > 0
theorem pvbsOpenFour_hasExactSpectralGap {q : ℝ} (hq : 0 < q) :
    HasExactSpectralGap (pvbsOpenFourHam q) (1 - Real.sqrt 2 * q / (1 + q ^ 2)) := by sorry

-- C13: Theorem 3(1) — Exact Open Four-Site Heisenberg Singlet Spectral Gap 1 - 1/√2
theorem heisenbergOpenFour_hasExactSpectralGap :
    HasExactSpectralGap heisenbergOpenFourHam optimalFourSiteThreshold := by sorry

-- C14: Theorem 3(2a) — Exact Periodic Heisenberg Spin-Wave Eigenstate and Upper Gap Bound
theorem heisenbergRing_spinWave_eigenstate {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) :
    let H := heisenbergRingHam m
    let lam1 : ℝ := 1 - Real.cos (2 * Real.pi / (m : ℝ))
    IsFrustrationFree (fun i : Fin m => heisenbergBondProj m i (cycStep 1 i)) ∧
      0 < lam1 ∧
      heisenbergSpinWaveVec m ≠ 0 ∧
      (∀ φ : SpinChainState m → ℂ, H.mulVec φ = 0 → star φ ⬝ᵥ heisenbergSpinWaveVec m = 0) ∧
      H.mulVec (heisenbergSpinWaveVec m) = (lam1 : ℂ) • heisenbergSpinWaveVec m ∧
      (∀ γ : ℝ, lam1 < γ → ¬ HasOperatorGap H γ) := by sorry

-- C15: Theorem 3(2b) — Tightness of Optimal Four-Site Threshold t_4^* = 1 - 1/√2 as m → ∞
theorem heisenberg_four_site_threshold_tight {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m : ℕ) (_ : NeZero m), 5 ≤ m ∧
      (∀ i : Fin m, HasOperatorGap
        (heisenbergBondProj m i (cycStep 1 i) +
          heisenbergBondProj m (cycStep 1 i) (cycStep 2 i) +
          heisenbergBondProj m (cycStep 2 i) (cycStep 3 i))
        optimalFourSiteThreshold) ∧
      ¬ HasOperatorGap (heisenbergRingHam m) γ := by sorry

-- C16: Theorem 4(a) — Exact Weighted Two-Projector One-Square Algebra Identity
theorem two_projector_one_square_identity {A : Type} [Ring A] [Algebra ℝ A]
    (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) (c t : ℝ) :
    let gap := P * Q + Q * P + c • (P + Q)
    let rHat := (c + 1) • (1 : A) + (t - 1) • P
    let lStar := c • (1 : A) + t • P
    let lHat := Q * lStar
    (t * (c + t) ^ 2) • (P * Q + Q * P) + (c * t ^ 2 * (c + t) ^ 2) • P + (c * (c + t) ^ 2) • Q =
      (t ^ 2) • (rHat * gap * rHat) +
        ((1 - t) * (c * t + c + 2 * t)) • (lStar * Q * lHat) := by sorry

-- C17: Theorem 4(b) — Weighted Two-Projector Operator Positivity Inequality
theorem two_projector_weighted_posSemidef {idx : Type} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q)
    {c t : ℝ} (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (ht0 : 0 < t)
    (hgap : HasOperatorGap (P + Q) (1 - c)) :
    (symmAnticomm P Q + (c : ℂ) • ((t : ℂ) • P + ((1 / t : ℝ) : ℂ) • Q)).PosSemidef := by sorry

-- C18: Theorem 5(1) — Weighted Collatz–Wielandt Conflict-Graph Spectral Gap Criterion
theorem collatz_wielandt_conflict_gap {E idx : Type}
    [Fintype E] [DecidableEq E] [Fintype idx] [DecidableEq idx]
    (adj : E → E → Prop) [DecidableRel adj]
    (hirrefl : ∀ e : E, ¬ adj e e)
    (hsymm : ∀ e e' : E, adj e e' → adj e' e)
    (h : E → Matrix idx idx ℂ) (hproj : ∀ e : E, IsOrthoProj (h e))
    (hcomm : ∀ e e' : E, e ≠ e' → ¬ adj e e' → h e * h e' = h e' * h e)
    (c : E → E → ℝ)
    (hc_edge : ∀ e e' : E, adj e e' →
      0 ≤ c e e' ∧ c e e' ≤ 1 ∧ c e e' = c e' e ∧ HasOperatorGap (h e + h e') (1 - c e e'))
    (w : E → ℝ) (hw : ∀ e : E, 0 < w e)
    {ρ : ℝ} (hrow : ∀ e : E, ((weightedConflictMatrix adj c).mulVec w) e ≤ ρ * w e) :
    HasOperatorGap (∑ e : E, h e) (1 - ρ) := by sorry

-- C19: Theorem 5(2) — Spectral-Radius Conflict-Graph Spectral Gap Criterion
theorem collatz_wielandt_spectral_gap {E idx : Type}
    [Fintype E] [DecidableEq E] [Fintype idx] [DecidableEq idx]
    (adj : E → E → Prop) [DecidableRel adj]
    (hirrefl : ∀ e : E, ¬ adj e e)
    (hsymm : ∀ e e' : E, adj e e' → adj e' e)
    (h : E → Matrix idx idx ℂ) (hproj : ∀ e : E, IsOrthoProj (h e))
    (hcomm : ∀ e e' : E, e ≠ e' → ¬ adj e e' → h e * h e' = h e' * h e)
    (c : E → E → ℝ)
    (hc_edge : ∀ e e' : E, adj e e' →
      0 ≤ c e e' ∧ c e e' ≤ 1 ∧ c e e' = c e' e ∧ HasOperatorGap (h e + h e') (1 - c e e'))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdom : (ρ • (1 : Matrix E E ℝ) - weightedConflictMatrix adj c).PosSemidef) :
    HasOperatorGap (∑ e : E, h e) (1 - ρ) := by sorry

-- C20: Theorem 5(3a-i) — 2D Lieb Lattice Threshold Strictly Below Max-Degree Threshold (3/4 < 5/6)
theorem lieb_threshold_lt_maxDegree :
    (3 : ℝ) / 4 < maxDegreePairThreshold 4 ∧ maxDegreePairThreshold 4 = 5 / 6 := by sorry

-- C21: Theorem 5(3b-i) — 2D Heavy-Hex Threshold Strictly Below Max-Degree Threshold (2/3 < 3/4)
theorem heavyHex_threshold_lt_maxDegree :
    (2 : ℝ) / 3 < maxDegreePairThreshold 3 ∧ maxDegreePairThreshold 3 = 3 / 4 := by sorry

-- C22: Theorem 5(3c-i) — 1D Periodic Comb Threshold Strictly Below Max-Degree Threshold ((5 - √5)/4 < 3/4)
theorem comb_threshold_lt_maxDegree :
    (5 - Real.sqrt 5) / 4 < maxDegreePairThreshold 3 ∧ maxDegreePairThreshold 3 = 3 / 4 := by sorry

-- C23: Theorem 5(3a-ii) — 2D Lieb Lattice Conflict-Graph Spectral Gap Bound
theorem lieb_conflict_gap_bound {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : LiebBond Lx Ly → Matrix idx idx ℂ)
    (hproj : ∀ b : LiebBond Lx Ly, IsOrthoProj (h b))
    (hcomm : ∀ b b' : LiebBond Lx Ly, b ≠ b' →
      ¬ sharesVertex liebSrc liebDst b b' → h b * h b' = h b' * h b)
    {γ₂ : ℝ} (hγ0 : 0 ≤ γ₂) (hγ1 : γ₂ ≤ 1)
    (hpair : ∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
      HasOperatorGap (h b + h b') γ₂) :
    HasOperatorGap (∑ b : LiebBond Lx Ly, h b) (4 * γ₂ - 3) := by sorry

-- C24: Theorem 5(3b-ii) — 2D Heavy-Hex Lattice Conflict-Graph Spectral Gap Bound
theorem heavyHex_conflict_gap_bound {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : HeavyHexBond Lx Ly → Matrix idx idx ℂ)
    (hproj : ∀ b : HeavyHexBond Lx Ly, IsOrthoProj (h b))
    (hcomm : ∀ b b' : HeavyHexBond Lx Ly, b ≠ b' →
      ¬ sharesVertex heavyHexSrc heavyHexDst b b' → h b * h b' = h b' * h b)
    {γ₂ : ℝ} (hγ0 : 0 ≤ γ₂) (hγ1 : γ₂ ≤ 1)
    (hpair : ∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
      HasOperatorGap (h b + h b') γ₂) :
    HasOperatorGap (∑ b : HeavyHexBond Lx Ly, h b) (3 * γ₂ - 2) := by sorry

-- C25: Theorem 5(3c-ii) — 1D Periodic Comb Conflict-Graph Spectral Gap Bound
theorem comb_conflict_gap_bound {N : ℕ} [NeZero N] (hN3 : 3 ≤ N)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : CombBond N → Matrix idx idx ℂ)
    (hproj : ∀ b : CombBond N, IsOrthoProj (h b))
    (hcomm : ∀ b b' : CombBond N, b ≠ b' →
      ¬ sharesVertex combSrc (combDst (N := N)) b b' → h b * h b' = h b' * h b)
    {γ₂ : ℝ} (hγ0 : 0 ≤ γ₂) (hγ1 : γ₂ ≤ 1)
    (hpair : ∀ b b' : CombBond N, sharesVertex combSrc (combDst (N := N)) b b' →
      HasOperatorGap (h b + h b') γ₂) :
    HasOperatorGap (∑ b : CombBond N, h b) (1 - (1 + Real.sqrt 5) * (1 - γ₂)) ∧
      ((5 - Real.sqrt 5) / 4 < γ₂ → 0 < 1 - (1 + Real.sqrt 5) * (1 - γ₂)) := by sorry

-- C26: Theorem 6 — Universal Rank-One Gram Tightness on Every Finite Conflict Graph
theorem gram_conflict_graph_tightness {E : Type} [Fintype E] [DecidableEq E]
    (adj : E → E → Prop) [DecidableRel adj]
    (hirrefl : ∀ e : E, ¬ adj e e)
    (hsymm : ∀ e e' : E, adj e e' → adj e' e)
    (hedge : ∃ e₁ e₂ : E, adj e₁ e₂)
    {μ : ℝ} (hμ : IsLargestEigenvalue (graphAdjMatrix adj) μ)
    {c : ℝ} (hc0 : 0 < c) (hc_lt : c < 1 / μ) :
    1 ≤ μ ∧
      ∃ P : E → Matrix (Option E) (Option E) ℂ,
        IsFrustrationFree P ∧
        (∀ e : E, (P e).trace = 1) ∧
        (∀ e e' : E, e ≠ e' → ¬ adj e e' → P e * P e' = 0) ∧
        (∀ e e' : E, adj e e' → HasExactSpectralGap (P e + P e') (1 - c)) ∧
        HasExactSpectralGap (∑ e : E, P e) (1 - c * μ) := by sorry

-- C27: Theorem 7(1a) — Exact Open Four-Site Gap at q = 7/8 Strictly Below 3/10 and 1/3
theorem pvbs_seven_eighths_open_four_exact_gap :
    HasExactSpectralGap (pvbsOpenFourHam (7 / 8)) (1 - 56 * Real.sqrt 2 / 113) ∧
      optimalFourSiteThreshold < 1 - 56 * Real.sqrt 2 / 113 ∧
      1 - 56 * Real.sqrt 2 / 113 < 3 / 10 ∧
      (3 : ℝ) / 10 < 1 / 3 := by sorry

-- C28: Theorem 7(1b) — Uniform Periodic Ring Spectral Gap Certificate at q = 7/8 for All m ≥ 5
theorem pvbs_seven_eighths_ring_gap_certificate {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) :
    IsFrustrationFree (fun i : Fin m => pvbsBondProj m (7 / 8) i (cycStep 1 i)) ∧
      0 < (225 : ℝ) / 25538 ∧
      (225 : ℝ) / 25538 ≤ 9 * (113 - Real.sqrt 12569) / 904 ∧
      HasOperatorGap (pvbsRingHam m (7 / 8)) (9 * (113 - Real.sqrt 12569) / 904) ∧
      HasOperatorGap (pvbsRingHam m (7 / 8)) (225 / 25538) := by sorry

-- C29: Theorem 7(2-core) — Exact Incident-Edge Pairwise Gap 1 - 1/(d - 1) on Simple Loop-Free Graphs
theorem entangledExcited_incident_hasExactSpectralGap {V E : Type}
    [Fintype V] [DecidableEq V] {d : ℕ} (hd3 : 3 ≤ d)
    (src dst : E → V)
    (hloop : ∀ e : E, src e ≠ dst e)
    (hsimple : ∀ e e' : E,
      (src e = src e' ∧ dst e = dst e') ∨ (src e = dst e' ∧ dst e = src e') → e = e')
    {e e' : E} (hadj : sharesVertex src dst e e') :
    HasExactSpectralGap
      (entangledExcitedBondProj d (src e) (dst e) + entangledExcitedBondProj d (src e') (dst e'))
      (1 - 1 / ((d : ℝ) - 1)) := by sorry

-- C30: Theorem 7(2a) — 2D Heavy-Hex Lattice Gap Certificate at d = 5 (Where Max-Degree Bound Equals 0)
theorem heavyHex_entangled_d5_gap_certificate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let h := fun b : HeavyHexBond Lx Ly =>
      entangledExcitedBondProj 5 (heavyHexSrc b) (heavyHexDst b)
    IsFrustrationFree h ∧
      (∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
        HasExactSpectralGap (h b + h b') (3 / 4)) ∧
      (3 : ℝ) / 4 = maxDegreePairThreshold 3 ∧
      HasOperatorGap (entangledExcitedGraphHam 5 heavyHexSrc (heavyHexDst (Lx := Lx) (Ly := Ly)))
        (1 / 4) := by sorry

-- C31: Theorem 7(2b) — 1D Periodic Comb Lattice Gap Certificate at d = 5 (Where Max-Degree Bound Equals 0)
theorem comb_entangled_d5_gap_certificate {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) :
    let h := fun b : CombBond N =>
      entangledExcitedBondProj 5 (combSrc b) (combDst b)
    IsFrustrationFree h ∧
      (∀ b b' : CombBond N, sharesVertex combSrc (combDst (N := N)) b b' →
        HasExactSpectralGap (h b + h b') (3 / 4)) ∧
      (3 : ℝ) / 4 = maxDegreePairThreshold 3 ∧
      0 < (3 - Real.sqrt 5) / 4 ∧
      HasOperatorGap (entangledExcitedGraphHam 5 combSrc (combDst (N := N)))
        ((3 - Real.sqrt 5) / 4) := by sorry

-- C32: Theorem 7(2c) — 2D Lieb Lattice Gap Certificate at d = 6 (Where Max-Degree Bound Is Negative)
theorem lieb_entangled_d6_gap_certificate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let h := fun b : LiebBond Lx Ly =>
      entangledExcitedBondProj 6 (liebSrc b) (liebDst b)
    IsFrustrationFree h ∧
      (∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
        HasExactSpectralGap (h b + h b') (4 / 5)) ∧
      (4 : ℝ) / 5 < maxDegreePairThreshold 4 ∧
      HasOperatorGap (entangledExcitedGraphHam 6 liebSrc (liebDst (Lx := Lx) (Ly := Ly)))
        (1 / 5) := by sorry

end FrustrationFreeGaps
