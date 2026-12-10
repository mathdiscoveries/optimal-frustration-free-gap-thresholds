/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Module

import Mathlib.Tactic

/-!
# Core Definitions and Operator-Inequality Foundations (`FrustrationFreeGaps.Defs`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Trusted definition surface and foundational Loewner / projection / spectral lemmas for
finite-size and conflict-graph spectral gap criteria in frustration-free quantum spin
Hamiltonians on finite-dimensional complex Hilbert spaces `ℂ^idx`.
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

/-- Explicit radical four-site local multiplier `c*(ε₄) = (3 - √(16(1 - ε₄)^2 + 1)) / 8`
from the four-term SOS congruence (identifier retained for API stability). -/
noncomputable def fourSiteSharpCoeff (ε₄ : ℝ) : ℝ :=
  (3 - Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8

/-- Rational four-site local multiplier `c_rat(ε₄) = (1 - 2(1 - ε₄)^2) / 6`. -/
noncomputable def fourSiteRationalCoeff (ε₄ : ℝ) : ℝ :=
  (1 - 2 * (1 - ε₄) ^ 2) / 6

/-! ## 3. Spin-1/2 Ferromagnetic q-XXZ Kink (Rank-One Bonds) and Heisenberg Singlet Chains (Theorems 3 & 7) -/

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

/-- Open 4-site ferromagnetic `q`-XXZ kink Hamiltonian (rank-one two-site interactions)
`H_4(q) = h_{0,1}(q) + h_{1,2}(q) + h_{2,3}(q)` on `(ℂ^2)^⊗4`. -/
noncomputable def pvbsOpenFourHam (q : ℝ) :
    Matrix (SpinChainState 4) (SpinChainState 4) ℂ :=
  pvbsBondProj 4 q 0 1 + pvbsBondProj 4 q 1 2 + pvbsBondProj 4 q 2 3

/-- Periodic `m`-site ferromagnetic `q`-XXZ kink ring Hamiltonian (rank-one two-site interactions)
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

/-- Optimal Perron weight vector on the periodic comb lattice: `(1 + √5)/2` on spine bonds and
`1` on leaf bonds. -/
noncomputable def combPerronWeight {N : ℕ} (b : CombBond N) : ℝ :=
  match b with
  | Sum.inl _ => (1 + Real.sqrt 5) / 2
  | Sum.inr _ => 1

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

end FrustrationFreeGaps
