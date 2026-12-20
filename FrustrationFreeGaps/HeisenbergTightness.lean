/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FrustrationFreeGaps.Defs
public import FrustrationFreeGaps.RingDecomposition
public import FrustrationFreeGaps.FourSiteOptimal

import Mathlib.Tactic

/-!
# Theorem 3: Heisenberg Spin-Wave Tightness & Temperley–Lieb 4-Site Core (`FrustrationFreeGaps.HeisenbergTightness`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
1. Unified rank-one ferromagnetic `q`-deformed XXZ kink projector properties on `(ℂ^2)^⊗m` (`IsOrthoProj`, disjoint-bond
   commutativity, frustration-freeness, Temperley–Lieb identities, and the 4-square exact open
   4-site spectral gap `1 - √2 q / (1 + q^2)` for all `q > 0`).
2. **Theorem 1(e) sharpness counterexample (`periodic_ring_four_heisenberg_not_loewnerGe`):**
   Explicit failure of `(H_4^∘)^2 ⪰ ∑_{i=0}^3 M(h_i, h_{i+1}, h_{i+2})` on the 4-qubit Heisenberg ring.
3. **Theorem 3 (`heisenbergOpenFour_hasExactSpectralGap`, `heisenbergRing_spinWave_eigenstate`,
   `heisenberg_four_site_threshold_tight`):**
   Exact 4-site open gap `t_4^* = 1 - 1/√2` above an existentially witnessed nontrivial zero ground
   space, periodic 1-magnon Fourier spin-wave eigenvalue `1 - cos(2π/m) → 0`, and impossibility of
   any universal positive ring gap bound at `ε₄ = 1 - 1/√2` (specific bond annihilation of the
   all-zero and all-one ferromagnetic product states `|0⟩^⊗m` and `|1⟩^⊗m` is proved separately by
   the non-compared library helper `pvbsBondProj_mulVec_ferro`, outside `comparator.json`).
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Rank-One Ket Factoring of Two-Qubit Ferromagnetic `q`-XXZ Kink Bond Projectors -/

/-- Normalized ket vector `|χ_{i,j}(q, bg)⟩` on `m` qubits fixing background configuration `bg`
outside `{i, j}` and placing `(1 + q^2)^{-1/2} (|0_i 1_j⟩ - q |1_i 0_j⟩)` on `(i, j)`. -/
noncomputable def pvbsKet {m : ℕ} (q : ℝ) (i j : Fin m) (bg : SpinChainState m) :
    SpinChainState m → ℂ :=
  fun σ =>
    if ∀ k : Fin m, k ≠ i → k ≠ j → σ k = bg k then
      ((pvbsBondAmp q i j σ / Real.sqrt (1 + q ^ 2) : ℝ) : ℂ)
    else 0

/-- Auxiliary update setting bits `bi` at `i` and `bj` at `j` on `SpinChainState m`. -/
def setTwoBits {m : ℕ} (i j : Fin m) (bi bj : Bool) (σ : SpinChainState m) :
    SpinChainState m :=
  Function.update (Function.update σ i bi) j bj

private theorem setTwoBits_apply_first {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (bi bj : Bool) (σ : SpinChainState m) :
    setTwoBits i j bi bj σ i = bi := by
  simp [setTwoBits, hij]

private theorem setTwoBits_apply_second {m : ℕ} (i j : Fin m)
    (bi bj : Bool) (σ : SpinChainState m) :
    setTwoBits i j bi bj σ j = bj := by
  simp [setTwoBits]

private theorem setTwoBits_apply_other {m : ℕ} {i j k : Fin m}
    (hki : k ≠ i) (hkj : k ≠ j) (bi bj : Bool) (σ : SpinChainState m) :
    setTwoBits i j bi bj σ k = σ k := by
  simp [setTwoBits, hki, hkj]

private theorem sum_spinChain_two_sites {m : ℕ} {M : Type*} [AddCommMonoid M]
    {i j : Fin m} (hij : i ≠ j) (bg : SpinChainState m)
    (f : SpinChainState m → M)
    (hzero : ∀ σ : SpinChainState m, ¬ (∀ k : Fin m, k ≠ i → k ≠ j → σ k = bg k) → f σ = 0) :
    (∑ σ : SpinChainState m, f σ) =
      f (setTwoBits i j false false bg) + f (setTwoBits i j false true bg) +
        f (setTwoBits i j true false bg) + f (setTwoBits i j true true bg) := by
  let S : Finset (SpinChainState m) :=
    Finset.univ.filter (fun σ => ∀ k : Fin m, k ≠ i → k ≠ j → σ k = bg k)
  have hsum_S : (∑ σ : SpinChainState m, f σ) = ∑ σ ∈ S, f σ := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro σ _ hnot
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact hzero σ hnot
  rw [hsum_S]
  let g : Bool × Bool → SpinChainState m := fun p => setTwoBits i j p.1 p.2 bg
  have hg_inj : Function.Injective g := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hge
    have ha : a1 = a2 := by
      simpa [g, setTwoBits_apply_first hij] using congrFun hge i
    have hb : b1 = b2 := by
      simpa [g, setTwoBits_apply_second] using congrFun hge j
    subst ha; subst hb; rfl
  have hS_eq : S = Finset.univ.image g := by
    ext σ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hσ
      refine ⟨(σ i, σ j), ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [g, setTwoBits_apply_second]
      · by_cases hki : k = i
        · subst hki; simp [g, setTwoBits_apply_first hij]
        · simp [g, setTwoBits_apply_other hki hkj, hσ k hki hkj]
    · rintro ⟨⟨a, b⟩, rfl⟩ k hki hkj
      exact setTwoBits_apply_other hki hkj a b bg
  rw [hS_eq, Finset.sum_image (fun x _ y _ hxy => hg_inj hxy)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, g]
  abel

private theorem pvbsBondAmp_setTwoBits {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j)
    (bg : SpinChainState m) :
    pvbsBondAmp q i j (setTwoBits i j false false bg) = 0 ∧
      pvbsBondAmp q i j (setTwoBits i j false true bg) = 1 ∧
      pvbsBondAmp q i j (setTwoBits i j true false bg) = -q ∧
      pvbsBondAmp q i j (setTwoBits i j true true bg) = 0 := by
  simp [pvbsBondAmp, setTwoBits_apply_first hij, setTwoBits_apply_second]

/-- Two-term row action of `pvbsBondProj m q i j` on any matrix `A`. -/
theorem pvbsBondProj_mul_apply {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j)
    (A : Matrix (SpinChainState m) (SpinChainState m) ℂ)
    (σ τ : SpinChainState m) :
    (pvbsBondProj m q i j * A) σ τ =
      (((pvbsBondAmp q i j σ / (1 + q ^ 2) : ℝ) : ℂ) *
        (A (setTwoBits i j false true σ) τ - (q : ℂ) * A (setTwoBits i j true false σ) τ)) := by
  rw [Matrix.mul_apply]
  rw [sum_spinChain_two_sites hij σ]
  · obtain ⟨ha00, ha01, ha10, ha11⟩ := pvbsBondAmp_setTwoBits q hij σ
    have hok : ∀ a b : Bool,
        (∀ k : Fin m, k ≠ i → k ≠ j → σ k = setTwoBits i j a b σ k) ↔ True :=
      fun a b => iff_true_intro (fun k hki hkj => (setTwoBits_apply_other hki hkj a b σ).symm)
    simp only [pvbsBondProj, Matrix.of_apply, hok, ↓reduceIte, ha00, ha01, ha10, ha11]
    push_cast
    ring
  · intro ρ hnot
    have hnot' : ¬ (∀ k : Fin m, k ≠ i → k ≠ j → σ k = ρ k) := by
      intro h; exact hnot (fun k hki hkj => (h k hki hkj).symm)
    simp [pvbsBondProj, hnot']

/-- Two-term column action of `pvbsBondProj m q i j` on any matrix `A`. -/
theorem mul_pvbsBondProj_apply {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j)
    (A : Matrix (SpinChainState m) (SpinChainState m) ℂ)
    (σ τ : SpinChainState m) :
    (A * pvbsBondProj m q i j) σ τ =
      (((pvbsBondAmp q i j τ / (1 + q ^ 2) : ℝ) : ℂ) *
        (A σ (setTwoBits i j false true τ) - (q : ℂ) * A σ (setTwoBits i j true false τ))) := by
  rw [Matrix.mul_apply]
  rw [sum_spinChain_two_sites hij τ]
  · obtain ⟨ha00, ha01, ha10, ha11⟩ := pvbsBondAmp_setTwoBits q hij τ
    have hok : ∀ a b : Bool,
        (∀ k : Fin m, k ≠ i → k ≠ j → setTwoBits i j a b τ k = τ k) ↔ True :=
      fun a b => iff_true_intro (fun k hki hkj => setTwoBits_apply_other hki hkj a b τ)
    simp only [pvbsBondProj, Matrix.of_apply, hok, ↓reduceIte, ha00, ha01, ha10, ha11]
    push_cast
    ring
  · intro ρ hnot
    simp [pvbsBondProj, hnot]

/-- Two-term vector action of `pvbsBondProj m q i j`. -/
theorem pvbsBondProj_mulVec_apply {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j)
    (ψ : SpinChainState m → ℂ) (σ : SpinChainState m) :
    (pvbsBondProj m q i j).mulVec ψ σ =
      (((pvbsBondAmp q i j σ / (1 + q ^ 2) : ℝ) : ℂ) *
        (ψ (setTwoBits i j false true σ) - (q : ℂ) * ψ (setTwoBits i j true false σ))) := by
  rw [Matrix.mulVec, dotProduct]
  rw [sum_spinChain_two_sites hij σ]
  · obtain ⟨ha00, ha01, ha10, ha11⟩ := pvbsBondAmp_setTwoBits q hij σ
    have hok : ∀ a b : Bool,
        (∀ k : Fin m, k ≠ i → k ≠ j → σ k = setTwoBits i j a b σ k) ↔ True :=
      fun a b => iff_true_intro (fun k hki hkj => (setTwoBits_apply_other hki hkj a b σ).symm)
    simp only [pvbsBondProj, Matrix.of_apply, hok, ↓reduceIte, ha00, ha01, ha10, ha11]
    push_cast
    ring
  · intro ρ hnot
    have hnot' : ¬ (∀ k : Fin m, k ≠ i → k ≠ j → σ k = ρ k) := by
      intro h; exact hnot (fun k hki hkj => (h k hki hkj).symm)
    simp [pvbsBondProj, hnot']

/-- Every two-site rank-one `q`-XXZ kink bond operator (`i ≠ j`) is an orthogonal projection. -/
theorem pvbsBondProj_isOrthoProj {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j) :
    IsOrthoProj (pvbsBondProj m q i j) := by
  constructor
  · ext σ τ
    simp only [conjTranspose_apply, pvbsBondProj, Matrix.of_apply]
    by_cases h : ∀ k : Fin m, k ≠ i → k ≠ j → τ k = σ k
    · have ht1 : (∀ k : Fin m, k ≠ i → k ≠ j → τ k = σ k) ↔ True := iff_true_intro h
      have ht2 : (∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k) ↔ True :=
        iff_true_intro (fun k hki hkj => (h k hki hkj).symm)
      simp [ht1, ht2, mul_comm]
    · have hf1 : (∀ k : Fin m, k ≠ i → k ≠ j → τ k = σ k) ↔ False := iff_false_intro h
      have hf2 : (∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k) ↔ False :=
        iff_false_intro (fun hs => h (fun k hki hkj => (hs k hki hkj).symm))
      simp [hf1, hf2]
  · ext σ τ
    rw [pvbsBondProj_mul_apply q hij]
    obtain ⟨_, ha01, ha10, _⟩ := pvbsBondAmp_setTwoBits q hij σ
    by_cases h : ∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k
    · have ht : (∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k) ↔ True := iff_true_intro h
      have ht01 : (∀ k : Fin m, k ≠ i → k ≠ j → setTwoBits i j false true σ k = τ k) ↔ True :=
        iff_true_intro (fun k hki hkj => (setTwoBits_apply_other hki hkj false true σ).trans (h k hki hkj))
      have ht10 : (∀ k : Fin m, k ≠ i → k ≠ j → setTwoBits i j true false σ k = τ k) ↔ True :=
        iff_true_intro (fun k hki hkj => (setTwoBits_apply_other hki hkj true false σ).trans (h k hki hkj))
      simp only [pvbsBondProj, Matrix.of_apply, ht, ht01, ht10, ↓reduceIte, ha01, ha10]
      norm_cast
      field_simp
      ring
    · have hf : (∀ k : Fin m, k ≠ i → k ≠ j → σ k = τ k) ↔ False := iff_false_intro h
      have hf01 : (∀ k : Fin m, k ≠ i → k ≠ j → setTwoBits i j false true σ k = τ k) ↔ False :=
        iff_false_intro (fun hc => h (fun k hki hkj =>
          (setTwoBits_apply_other hki hkj false true σ).symm.trans (hc k hki hkj)))
      have hf10 : (∀ k : Fin m, k ≠ i → k ≠ j → setTwoBits i j true false σ k = τ k) ↔ False :=
        iff_false_intro (fun hc => h (fun k hki hkj =>
          (setTwoBits_apply_other hki hkj true false σ).symm.trans (hc k hki hkj)))
      simp [pvbsBondProj, hf, hf01, hf10]

/-- Two rank-one `q`-XXZ kink bond projections on disjoint site pairs `{i₁, j₁} ∩ {i₂, j₂} = ∅` commute. -/
theorem pvbsBondProj_comm_of_disjoint {m : ℕ} (q₁ q₂ : ℝ) {i₁ j₁ i₂ j₂ : Fin m}
    (hij1 : i₁ ≠ j₁) (_hij2 : i₂ ≠ j₂)
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂) :
    pvbsBondProj m q₁ i₁ j₁ * pvbsBondProj m q₂ i₂ j₂ =
      pvbsBondProj m q₂ i₂ j₂ * pvbsBondProj m q₁ i₁ j₁ := by
  rcases hdisj with ⟨h12, h12', h21, h22'⟩
  ext σ τ
  rw [pvbsBondProj_mul_apply q₁ hij1, mul_pvbsBondProj_apply q₁ hij1]
  have lamp : ∀ a b : Bool, pvbsBondAmp q₂ i₂ j₂ (setTwoBits i₁ j₁ a b σ) = pvbsBondAmp q₂ i₂ j₂ σ := by
    intro a b
    simp [pvbsBondAmp, setTwoBits_apply_other h12.symm h21.symm,
      setTwoBits_apply_other h12'.symm h22'.symm]
  have ramp : ∀ a b : Bool, pvbsBondAmp q₂ i₂ j₂ (setTwoBits i₁ j₁ a b τ) = pvbsBondAmp q₂ i₂ j₂ τ := by
    intro a b
    simp [pvbsBondAmp, setTwoBits_apply_other h12.symm h21.symm,
      setTwoBits_apply_other h12'.symm h22'.symm]
  by_cases hbg : ∀ k : Fin m, k ≠ i₁ → k ≠ j₁ → k ≠ i₂ → k ≠ j₂ → σ k = τ k
  · have hcondL : ∀ a b : Bool,
        (∀ k : Fin m, k ≠ i₂ → k ≠ j₂ → setTwoBits i₁ j₁ a b σ k = τ k) ↔
          (τ i₁ = a ∧ τ j₁ = b) := by
      intro a b
      constructor
      · intro hc
        exact ⟨(hc i₁ h12 h12').symm.trans (setTwoBits_apply_first hij1 a b σ),
          (hc j₁ h21 h22').symm.trans (setTwoBits_apply_second i₁ j₁ a b σ)⟩
      · rintro ⟨hti, htj⟩ k hki2 hkj2
        by_cases hkj1 : k = j₁
        · subst hkj1; simp [setTwoBits_apply_second, htj]
        · by_cases hki1 : k = i₁
          · subst hki1; simp [setTwoBits_apply_first hij1, hti]
          · rw [setTwoBits_apply_other hki1 hkj1]
            exact hbg k hki1 hkj1 hki2 hkj2
    have hcondR : ∀ a b : Bool,
        (∀ k : Fin m, k ≠ i₂ → k ≠ j₂ → σ k = setTwoBits i₁ j₁ a b τ k) ↔
          (σ i₁ = a ∧ σ j₁ = b) := by
      intro a b
      constructor
      · intro hc
        exact ⟨(hc i₁ h12 h12').trans (setTwoBits_apply_first hij1 a b τ),
          (hc j₁ h21 h22').trans (setTwoBits_apply_second i₁ j₁ a b τ)⟩
      · rintro ⟨hsi, hsj⟩ k hki2 hkj2
        by_cases hkj1 : k = j₁
        · subst hkj1; simp [setTwoBits_apply_second, hsj]
        · by_cases hki1 : k = i₁
          · subst hki1; simp [setTwoBits_apply_first hij1, hsi]
          · rw [setTwoBits_apply_other hki1 hkj1]
            exact hbg k hki1 hkj1 hki2 hkj2
    simp only [pvbsBondProj, Matrix.of_apply, hcondL, hcondR, lamp, ramp]
    generalize (((pvbsBondAmp q₂ i₂ j₂ σ * pvbsBondAmp q₂ i₂ j₂ τ) / (1 + q₂ ^ 2) : ℝ) : ℂ) = c₂
    unfold pvbsBondAmp
    cases σ i₁ <;> cases σ j₁ <;> cases τ i₁ <;> cases τ j₁ <;>
      simp <;> ring
  · have hL0 : ∀ a b : Bool,
        ((∀ k : Fin m, k ≠ i₂ → k ≠ j₂ → setTwoBits i₁ j₁ a b σ k = τ k) ↔ False) := by
      intro a b; apply iff_false_intro; intro hc; apply hbg
      intro k hki1 hkj1 hki2 hkj2
      rw [← setTwoBits_apply_other hki1 hkj1 a b σ]
      exact hc k hki2 hkj2
    have hR0 : ∀ a b : Bool,
        ((∀ k : Fin m, k ≠ i₂ → k ≠ j₂ → σ k = setTwoBits i₁ j₁ a b τ k) ↔ False) := by
      intro a b; apply iff_false_intro; intro hc; apply hbg
      intro k hki1 hkj1 hki2 hkj2
      rw [hc k hki2 hkj2, setTwoBits_apply_other hki1 hkj1 a b τ]
    simp [pvbsBondProj, hL0, hR0]

/-- Both ferromagnetic product states `|0⟩^⊗m` and `|1⟩^⊗m` are exact zero-energy ground states
of every rank-one `q`-XXZ kink bond projector (`i ≠ j`). -/
theorem pvbsBondProj_mulVec_ferro {m : ℕ} (q : ℝ) {i j : Fin m} (hij : i ≠ j) (b : Bool) :
    (pvbsBondProj m q i j).mulVec (Pi.single (fun _ => b) 1) = 0 := by
  ext σ
  rw [pvbsBondProj_mulVec_apply q hij]
  have h01 : setTwoBits i j false true σ ≠ (fun _ => b) := by
    intro heq
    have h1 : setTwoBits i j false true σ i = b := congrFun heq i
    have h2 : setTwoBits i j false true σ j = b := congrFun heq j
    rw [setTwoBits_apply_first hij] at h1
    rw [setTwoBits_apply_second] at h2
    subst h1; cases h2
  have h10 : setTwoBits i j true false σ ≠ (fun _ => b) := by
    intro heq
    have h1 : setTwoBits i j true false σ i = b := congrFun heq i
    have h2 : setTwoBits i j true false σ j = b := congrFun heq j
    rw [setTwoBits_apply_first hij] at h1
    rw [setTwoBits_apply_second] at h2
    subst h1; cases h2
  simp [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h10]

/-- Every ferromagnetic `q`-XXZ kink periodic ring with rank-one two-site interactions (`m ≥ 2`) is frustration-free, with `|0⟩^⊗m` and `|1⟩^⊗m` in its
common ground space. -/
theorem pvbsRing_isFrustrationFree {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) (q : ℝ) :
    IsFrustrationFree (fun i : Fin m => pvbsBondProj m q i (cycStep 1 i)) := by
  have hne : ∀ i : Fin m, i ≠ cycStep 1 i := by
    intro i hi
    have hv : i.val = (i.val + 1) % m := congrArg Fin.val hi
    have hlt := i.isLt
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · have hxm : i.val + 1 = m := by omega
      rw [hxm, Nat.mod_self] at hv; omega
  refine ⟨fun i => pvbsBondProj_isOrthoProj q (hne i), Pi.single (fun _ => false) 1, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (fun _ => false)
    simp at h1
  · intro i
    exact pvbsBondProj_mulVec_ferro q (hne i) false

/-- Rank-one `q`-XXZ kink ring bonds at cyclic distance `≥ 2` (`m ≥ 4`) act on disjoint site pairs and commute. -/
theorem pvbsRing_comm_of_cyclicDist_ge_two {m : ℕ} [NeZero m] (hm4 : 4 ≤ m) (q : ℝ)
    {i j : Fin m} (hd : 2 ≤ cyclicDist i j) :
    pvbsBondProj m q i (cycStep 1 i) * pvbsBondProj m q j (cycStep 1 j) =
      pvbsBondProj m q j (cycStep 1 j) * pvbsBondProj m q i (cycStep 1 i) := by
  have hm3 : 3 ≤ m := by omega
  have hne_i : i ≠ cycStep 1 i := fun h => not_both_cycStep_one hm3 i i ⟨h, h⟩
  have hne_j : j ≠ cycStep 1 j := fun h => not_both_cycStep_one hm3 j j ⟨h, h⟩
  have hij : i ≠ j := by
    intro h; subst h; rw [(cyclicDist_eq_zero_iff i i).mpr rfl] at hd; omega
  have hij1 : i ≠ cycStep 1 j := by
    intro h
    have hd1 : cyclicDist i j = 1 := (cyclicDist_eq_one_iff hm3 i j).mpr (Or.inr h)
    omega
  have hi1j : cycStep 1 i ≠ j := by
    intro h
    have hd1 : cyclicDist i j = 1 := (cyclicDist_eq_one_iff hm3 i j).mpr (Or.inl h.symm)
    omega
  have hi1j1 : cycStep 1 i ≠ cycStep 1 j :=
    fun h => hij ((cycStep_bijective 1).1 h)
  exact pvbsBondProj_comm_of_disjoint q q hne_i hne_j ⟨hij, hij1, hi1j, hi1j1⟩

/-! ## 2. Temperley–Lieb 4-Square Exact Open Four-Site Gap for All `q > 0` -/

private theorem pvbs4_temperley_lieb (q : ℝ) :
    let h₁ := pvbsBondProj 4 q 0 1
    let h₂ := pvbsBondProj 4 q 1 2
    let h₃ := pvbsBondProj 4 q 2 3
    let E₁ := h₁ + h₃ - (2 : ℂ) • (h₁ * h₃)
    let E₂ := h₁ * h₃
    let τ : ℝ := q / (1 + q ^ 2)
    h₁ * h₃ = h₃ * h₁ ∧
      h₂ * h₁ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ ∧
      h₂ * h₃ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ ∧
      E₂ * h₂ * E₂ = ((τ ^ 2 : ℝ) : ℂ) • E₂ ∧
      E₁ * h₂ * E₂ = 0 := by
  intro h₁ h₂ h₃ E₁ E₂ τ
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have hcomm13 : h₁ * h₃ = h₃ * h₁ :=
    pvbsBondProj_comm_of_disjoint q q h01 h23 ⟨by decide, by decide, by decide, by decide⟩
  -- Helper reducing any 4-qubit configuration comparison outside a pair to explicit coordinates:
  have cond01 : ∀ α β : SpinChainState 4,
      (∀ k : Fin 4, k ≠ 0 → k ≠ 1 → α k = β k) ↔ (α 2 = β 2 ∧ α 3 = β 3) := by
    intro α β; constructor
    · intro h; exact ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩
    · rintro ⟨h2, h3⟩ k hk0 hk1; fin_cases k <;> simp_all
  have cond12 : ∀ α β : SpinChainState 4,
      (∀ k : Fin 4, k ≠ 1 → k ≠ 2 → α k = β k) ↔ (α 0 = β 0 ∧ α 3 = β 3) := by
    intro α β; constructor
    · intro h; exact ⟨h 0 (by decide) (by decide), h 3 (by decide) (by decide)⟩
    · rintro ⟨h0, h3⟩ k hk1 hk2; fin_cases k <;> simp_all
  have cond23 : ∀ α β : SpinChainState 4,
      (∀ k : Fin 4, k ≠ 2 → k ≠ 3 → α k = β k) ↔ (α 0 = β 0 ∧ α 1 = β 1) := by
    intro α β; constructor
    · intro h; exact ⟨h 0 (by decide) (by decide), h 1 (by decide) (by decide)⟩
    · rintro ⟨h0, h1⟩ k hk2 hk3; fin_cases k <;> simp_all
  have h212 : h₂ * h₁ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ := by
    ext σ τ_st
    rw [Matrix.mul_assoc, pvbsBondProj_mul_apply q h12, mul_pvbsBondProj_apply q h12,
      mul_pvbsBondProj_apply q h12, Matrix.smul_apply]
    dsimp [h₁, h₂, τ]
    simp only [pvbsBondProj, Matrix.of_apply, cond01, cond12]
    have s_eval : ∀ a b : Bool, ∀ ρ : SpinChainState 4,
        setTwoBits (1 : Fin 4) 2 a b ρ 2 = b ∧
        setTwoBits (1 : Fin 4) 2 a b ρ 3 = ρ 3 ∧
        pvbsBondAmp q 0 1 (setTwoBits (1 : Fin 4) 2 a b ρ) =
          (if !(ρ 0) && a then 1 else if ρ 0 && !a then -q else 0) := by
      intro a b ρ; simp [setTwoBits, pvbsBondAmp]
    simp only [s_eval]
    cases σ 0 <;> cases σ 3 <;> cases τ_st 0 <;> cases τ_st 3 <;>
      simp <;> norm_cast <;> field_simp
  have h232 : h₂ * h₃ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ := by
    ext σ τ_st
    rw [Matrix.mul_assoc, pvbsBondProj_mul_apply q h12, mul_pvbsBondProj_apply q h12,
      mul_pvbsBondProj_apply q h12, Matrix.smul_apply]
    dsimp [h₃, h₂, τ]
    simp only [pvbsBondProj, Matrix.of_apply, cond23, cond12]
    have s_eval : ∀ a b : Bool, ∀ ρ : SpinChainState 4,
        setTwoBits (1 : Fin 4) 2 a b ρ 0 = ρ 0 ∧
        setTwoBits (1 : Fin 4) 2 a b ρ 1 = a ∧
        pvbsBondAmp q 2 3 (setTwoBits (1 : Fin 4) 2 a b ρ) =
          (if !b && ρ 3 then 1 else if b && !(ρ 3) then -q else 0) := by
      intro a b ρ; simp [setTwoBits, pvbsBondAmp]
    simp only [s_eval]
    cases σ 0 <;> cases σ 3 <;> cases τ_st 0 <;> cases τ_st 3 <;>
      simp <;> norm_cast <;> field_simp
  -- Explicit formula for E₂ = h₁ * h₃:
  have hE2_apply : ∀ α β : SpinChainState 4,
      E₂ α β = (((pvbsBondAmp q 0 1 α * pvbsBondAmp q 0 1 β *
        pvbsBondAmp q 2 3 α * pvbsBondAmp q 2 3 β) / (1 + q ^ 2) ^ 2 : ℝ) : ℂ) := by
    intro α β
    dsimp [E₂, h₁, h₃]
    rw [pvbsBondProj_mul_apply q h01]
    simp only [pvbsBondProj, Matrix.of_apply, cond23]
    have s01 : ∀ a b : Bool,
        setTwoBits (0 : Fin 4) 1 a b α 0 = a ∧
        setTwoBits (0 : Fin 4) 1 a b α 1 = b ∧
        pvbsBondAmp q 2 3 (setTwoBits (0 : Fin 4) 1 a b α) = pvbsBondAmp q 2 3 α := by
      intro a b; simp [setTwoBits, pvbsBondAmp]
    have hb_amp : pvbsBondAmp q 0 1 β =
        (if !(β 0) && β 1 then 1 else if β 0 && !(β 1) then -q else 0) := rfl
    rw [hb_amp]
    simp only [s01]
    cases β 0 <;> cases β 1 <;>
      simp <;> norm_cast <;> field_simp
  have hE2_h2_apply : ∀ α β : SpinChainState 4,
      (E₂ * h₂) α β =
        ((((pvbsBondAmp q 0 1 α * pvbsBondAmp q 2 3 α * pvbsBondAmp q 1 2 β) /
          (1 + q ^ 2) ^ 3) *
          (if !β 0 && β 3 then -q else if β 0 && !β 3 then q ^ 2 else 0) : ℝ) : ℂ) := by
    intro α β
    dsimp [h₂]
    rw [mul_pvbsBondProj_apply q h12]
    simp only [hE2_apply]
    have s12 : ∀ a b : Bool,
        pvbsBondAmp q 0 1 (setTwoBits (1 : Fin 4) 2 a b β) =
          (if !(β 0) && a then 1 else if β 0 && !a then -q else 0) ∧
        pvbsBondAmp q 2 3 (setTwoBits (1 : Fin 4) 2 a b β) =
          (if !b && β 3 then 1 else if b && !(β 3) then -q else 0) := by
      intro a b; simp [setTwoBits, pvbsBondAmp]
    simp only [s12]
    cases β 0 <;> cases β 3 <;>
      simp <;> norm_cast <;> field_simp
  have hh1_def : h₁ = pvbsBondProj 4 q 0 1 := rfl
  have hh3_def : h₃ = pvbsBondProj 4 q 2 3 := rfl
  have hE2_prod : E₂ = h₁ * h₃ := rfl
  have hE2h2E2 : E₂ * h₂ * E₂ = ((τ ^ 2 : ℝ) : ℂ) • E₂ := by
    ext α β
    have hE2_def : (E₂ * h₂ * E₂) α β =
        (((E₂ * h₂) * pvbsBondProj 4 q 0 1) * pvbsBondProj 4 q 2 3) α β := by
      rw [hE2_prod, ← Matrix.mul_assoc, ← hE2_prod, hh1_def, hh3_def]
    rw [hE2_def, mul_pvbsBondProj_apply q h23,
      mul_pvbsBondProj_apply q h01, mul_pvbsBondProj_apply q h01,
      hE2_h2_apply, hE2_h2_apply, hE2_h2_apply, hE2_h2_apply,
      Matrix.smul_apply, hE2_apply, smul_eq_mul]
    have s23 : ∀ a b : Bool,
        setTwoBits (2 : Fin 4) 3 a b β 0 = β 0 ∧
        setTwoBits (2 : Fin 4) 3 a b β 1 = β 1 ∧
        setTwoBits (2 : Fin 4) 3 a b β 2 = a ∧
        setTwoBits (2 : Fin 4) 3 a b β 3 = b := by
      intro a b; simp [setTwoBits]
    have s01 : ∀ a b c d : Bool,
        setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β) 0 = a ∧
        setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β) 1 = b ∧
        setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β) 2 = c ∧
        setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β) 3 = d := by
      intro a b c d; simp [setTwoBits]
    have h_amp23 : ∀ a b : Bool,
        pvbsBondAmp q 0 1 (setTwoBits (2 : Fin 4) 3 a b β) = pvbsBondAmp q 0 1 β ∧
        pvbsBondAmp q 2 3 (setTwoBits (2 : Fin 4) 3 a b β) =
          (if !a && b then 1 else if a && !b then -q else 0) := by
      intro a b; simp [pvbsBondAmp, s23]
    have h_mixed : ∀ a b c d : Bool,
        pvbsBondAmp q 0 1 (setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β)) =
          (if !a && b then 1 else if a && !b then -q else 0) ∧
        pvbsBondAmp q 2 3 (setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β)) =
          (if !c && d then 1 else if c && !d then -q else 0) ∧
        pvbsBondAmp q 1 2 (setTwoBits (0 : Fin 4) 1 a b (setTwoBits (2 : Fin 4) 3 c d β)) =
          (if !b && c then 1 else if b && !c then -q else 0) := by
      intro a b c d; simp [pvbsBondAmp, s01]
    have hτ_def : τ = q / (1 + q ^ 2) := rfl
    rw [hτ_def]
    simp only [s01, h_amp23, h_mixed, eq_self, reduceCtorEq, Bool.not_true, Bool.not_false,
      Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte]
    norm_cast
    field_simp
    ring
  have hE1h2E2 : E₁ * h₂ * E₂ = 0 := by
    have hp1 : IsOrthoProj h₁ := pvbsBondProj_isOrthoProj (m := 4) q h01
    have hp2 : IsOrthoProj h₂ := pvbsBondProj_isOrthoProj (m := 4) q h12
    have hp3 : IsOrthoProj h₃ := pvbsBondProj_isOrthoProj (m := 4) q h23
    obtain ⟨_, hE1_h, hE2_h, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      comm_proj_idempotents hp1 hp3 hcomm13
    change E₁.IsHermitian at hE1_h
    change E₂.IsHermitian at hE2_h
    suffices htr : E₂ * h₂ * E₁ = 0 by
      have hc := congrArg Matrix.conjTranspose htr
      simpa only [Matrix.mul_assoc, conjTranspose_mul, conjTranspose_zero,
        hE1_h.eq, hE2_h.eq, hp2.conjTranspose_eq] using hc
    have hτ_def : τ = q / (1 + q ^ 2) := rfl
    have hE2h2h1 : (E₂ * h₂) * h₁ = E₂ * h₂ * E₂ := by
      ext α β
      have hlhs : ((E₂ * h₂) * h₁) α β = ((E₂ * h₂) * pvbsBondProj 4 q 0 1) α β := by
        rw [hh1_def]
      rw [hlhs, hE2h2E2, mul_pvbsBondProj_apply q h01,
        hE2_h2_apply, hE2_h2_apply, Matrix.smul_apply, hE2_apply, smul_eq_mul, hτ_def]
      have s01_eval : ∀ a b : Bool,
          setTwoBits (0 : Fin 4) 1 a b β 0 = a ∧
          setTwoBits (0 : Fin 4) 1 a b β 3 = β 3 ∧
          pvbsBondAmp q 1 2 (setTwoBits (0 : Fin 4) 1 a b β) =
            (if !b && β 2 then 1 else if b && !(β 2) then -q else 0) := by
        intro a b; simp [setTwoBits, pvbsBondAmp]
      have hb23 : pvbsBondAmp q 2 3 β =
          (if !(β 2) && β 3 then 1 else if β 2 && !(β 3) then -q else 0) := rfl
      rw [hb23]
      simp only [s01_eval]
      cases β 2 <;> cases β 3 <;>
        simp <;> norm_cast <;> field_simp
    have hE2h2h3 : (E₂ * h₂) * h₃ = E₂ * h₂ * E₂ := by
      ext α β
      have hlhs : ((E₂ * h₂) * h₃) α β = ((E₂ * h₂) * pvbsBondProj 4 q 2 3) α β := by
        rw [hh3_def]
      rw [hlhs, hE2h2E2, mul_pvbsBondProj_apply q h23,
        hE2_h2_apply, hE2_h2_apply, Matrix.smul_apply, hE2_apply, smul_eq_mul, hτ_def]
      have s23_eval : ∀ a b : Bool,
          setTwoBits (2 : Fin 4) 3 a b β 0 = β 0 ∧
          setTwoBits (2 : Fin 4) 3 a b β 3 = b ∧
          pvbsBondAmp q 1 2 (setTwoBits (2 : Fin 4) 3 a b β) =
            (if !(β 1) && a then 1 else if β 1 && !a then -q else 0) := by
        intro a b; simp [setTwoBits, pvbsBondAmp]
      have hb01 : pvbsBondAmp q 0 1 β =
          (if !(β 0) && β 1 then 1 else if β 0 && !(β 1) then -q else 0) := rfl
      rw [hb01]
      simp only [s23_eval]
      cases β 0 <;> cases β 1 <;>
        simp <;> norm_cast <;> field_simp
    dsimp [E₁]
    have hE22 : (E₂ * h₂) * (h₁ * h₃) = E₂ * h₂ * E₂ := rfl
    simp only [mul_sub, mul_add, mul_smul_comm, hE2h2h1, hE2h2h3, hE22]
    module
  exact ⟨hcomm13, h212, h232, hE2h2E2, hE1h2E2⟩

/-- **Exact 4-Site Open Spectral Gap for All `q > 0`:**
For every `q > 0`, `pvbsOpenFourHam q = h_{0,1}(q) + h_{1,2}(q) + h_{2,3}(q)` on `(ℂ^2)^⊗4` has
exact spectral gap `1 - √2 q / (1 + q^2)`. -/
theorem pvbsOpenFour_hasExactSpectralGap {q : ℝ} (hq : 0 < q) :
    HasExactSpectralGap (pvbsOpenFourHam q) (1 - Real.sqrt 2 * q / (1 + q ^ 2)) := by
  let h₁ := pvbsBondProj 4 q 0 1
  let h₂ := pvbsBondProj 4 q 1 2
  let h₃ := pvbsBondProj 4 q 2 3
  have hp1 : IsOrthoProj h₁ := pvbsBondProj_isOrthoProj (m := 4) q (by decide : (0 : Fin 4) ≠ 1)
  have hp2 : IsOrthoProj h₂ := pvbsBondProj_isOrthoProj (m := 4) q (by decide : (1 : Fin 4) ≠ 2)
  have hp3 : IsOrthoProj h₃ := pvbsBondProj_isOrthoProj (m := 4) q (by decide : (2 : Fin 4) ≠ 3)
  obtain ⟨hcomm13, h212, h232, hE2h2E2, hE1h2E2⟩ := pvbs4_temperley_lieb q
  let E₁ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := h₁ + h₃ - (2 : ℂ) • (h₁ * h₃)
  let E₂ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := h₁ * h₃
  let τ : ℝ := q / (1 + q ^ 2)
  have hτ_pos : 0 < τ := div_pos hq (by positivity)
  have hτ_le_half : τ ≤ 1 / 2 := by
    dsimp [τ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (q - 1)]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ_pos : 0 < 1 - Real.sqrt 2 * q / (1 + q ^ 2) := by
    have hlt : Real.sqrt 2 * τ < 1 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have heq : Real.sqrt 2 * q / (1 + q ^ 2) = Real.sqrt 2 * τ := by dsimp [τ]; ring
    linarith
  obtain ⟨_, hE1_h, hE2_h, _, hP, _, _, _, h11, h22, _, _, _, _, h12_z, h21_z⟩ :=
    comm_proj_idempotents hp1 hp3 hcomm13
  change E₁.IsHermitian at hE1_h
  change E₂.IsHermitian at hE2_h
  change h₁ + h₃ = E₁ + (2 : ℂ) • E₂ at hP
  change E₁ * E₁ = E₁ at h11
  change E₂ * E₂ = E₂ at h22
  change E₁ * E₂ = 0 at h12_z
  change E₂ * E₁ = 0 at h21_z
  change h₂ * h₁ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ at h212
  change h₂ * h₃ * h₂ = ((τ ^ 2 : ℝ) : ℂ) • h₂ at h232
  change E₂ * h₂ * E₂ = ((τ ^ 2 : ℝ) : ℂ) • E₂ at hE2h2E2
  change E₁ * h₂ * E₂ = 0 at hE1h2E2
  have hE2h2E1 : E₂ * h₂ * E₁ = 0 := by
    have hc := congrArg Matrix.conjTranspose hE1h2E2
    simpa only [Matrix.mul_assoc, conjTranspose_mul, conjTranspose_zero,
      hE1_h.eq, hE2_h.eq, hp2.conjTranspose_eq] using hc
  -- Define Q₂ = τ⁻² h₂ E₂ h₂ and Q₁ = h₂ - Q₂ using ℝ-smul to align with dsimp:
  let Q₂ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := (1 / τ ^ 2 : ℝ) • (h₂ * E₂ * h₂)
  let Q₁ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := h₂ - Q₂
  have hQ2_h : Q₂ᴴ = Q₂ := by
    dsimp [Q₂]
    simp [Matrix.mul_assoc, conjTranspose_smul, conjTranspose_mul, hE2_h.eq, hp2.conjTranspose_eq]
  have hQ1_h : Q₁ᴴ = Q₁ := by
    dsimp [Q₁]; rw [conjTranspose_sub, hp2.conjTranspose_eq, hQ2_h]
  have hQ2_sq : Q₂ * Q₂ = Q₂ := by
    dsimp [Q₂]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (h₂ * E₂ * h₂) * (h₂ * E₂ * h₂) = (τ ^ 2 : ℝ) • (h₂ * E₂ * h₂) := by
      calc
        (h₂ * E₂ * h₂) * (h₂ * E₂ * h₂) = h₂ * E₂ * (h₂ * h₂) * E₂ * h₂ := by
          simp only [Matrix.mul_assoc]
        _ = h₂ * (E₂ * h₂ * E₂) * h₂ := by
          rw [hp2.mul_self]; simp only [Matrix.mul_assoc]
        _ = (τ ^ 2 : ℝ) • (h₂ * E₂ * h₂) := by
          rw [hE2h2E2]; simp only [Complex.coe_smul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    rw [hmid, smul_smul]
    congr 1
    field_simp
  have hh2Q2 : h₂ * Q₂ = Q₂ := by
    dsimp [Q₂]
    rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp2.mul_self]
  have hQ2h2 : Q₂ * h₂ = Q₂ := by
    dsimp [Q₂]
    rw [smul_mul_assoc, Matrix.mul_assoc, hp2.mul_self]
  have hQ1Q2 : Q₁ * Q₂ = 0 := by
    dsimp [Q₁]; rw [sub_mul, hh2Q2, hQ2_sq, sub_self]
  have hQ2Q1 : Q₂ * Q₁ = 0 := by
    dsimp [Q₁]; rw [mul_sub, hQ2h2, hQ2_sq, sub_self]
  have hQ1_sq : Q₁ * Q₁ = Q₁ := by
    dsimp [Q₁]
    rw [sub_mul, mul_sub, mul_sub, hp2.mul_self, hh2Q2, hQ2h2, hQ2_sq]
    abel
  have hQ2E1 : Q₂ * E₁ = 0 := by
    dsimp [Q₂]
    have hassoc : (h₂ * E₂ * h₂) * E₁ = h₂ * (E₂ * h₂ * E₁) := by simp only [Matrix.mul_assoc]
    rw [smul_mul_assoc, hassoc, hE2h2E1, mul_zero, smul_zero]
  have hE1Q2 : E₁ * Q₂ = 0 := by
    dsimp [Q₂]
    have hassoc : E₁ * (h₂ * E₂ * h₂) = (E₁ * h₂ * E₂) * h₂ := by simp only [Matrix.mul_assoc]
    rw [mul_smul_comm, hassoc, hE1h2E2, zero_mul, smul_zero]
  have hQ1E2 : Q₁ * E₂ = 0 := by
    dsimp [Q₁, Q₂]
    have hassoc : (h₂ * E₂ * h₂) * E₂ = h₂ * (E₂ * h₂ * E₂) := by simp only [Matrix.mul_assoc]
    rw [sub_mul, smul_mul_assoc, hassoc, hE2h2E2]
    simp only [Complex.coe_smul, mul_smul_comm, smul_smul]
    have hsc : (1 / τ ^ 2 : ℝ) * τ ^ 2 = 1 := by field_simp
    rw [hsc, one_smul, sub_self]
  have hE2Q1 : E₂ * Q₁ = 0 := by
    have hc := congrArg Matrix.conjTranspose hQ1E2
    simpa only [conjTranspose_mul, conjTranspose_zero, hQ1_h, hE2_h.eq] using hc
  have hh2E1h2 : h₂ * E₁ * h₂ = (2 * τ ^ 2 : ℝ) • Q₁ := by
    dsimp [E₁, Q₁, Q₂]
    have hexp : h₂ * (h₁ + h₃ - (2 : ℂ) • (h₁ * h₃)) * h₂ =
        (h₂ * h₁ * h₂) + (h₂ * h₃ * h₂) - (2 : ℝ) • (h₂ * E₂ * h₂) := by
      dsimp [E₂]
      simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
      ext i j; simp [Complex.real_smul]
    rw [hexp, h212, h232]
    simp only [Complex.coe_smul, smul_sub, smul_smul]
    have hsc : (2 * τ ^ 2 : ℝ) * (1 / τ ^ 2) = 2 := by field_simp
    rw [hsc]
    have hadd : (τ ^ 2 : ℝ) • h₂ + (τ ^ 2 : ℝ) • h₂ = (2 * τ ^ 2 : ℝ) • h₂ := by
      rw [← add_smul]; congr 1; ring
    rw [hadd]
  have hQ1E1Q1_clean : Q₁ * E₁ * Q₁ = (2 * τ ^ 2 : ℝ) • Q₁ := by
    have step1 : Q₁ * E₁ = h₂ * E₁ := by
      dsimp [Q₁]; rw [sub_mul, hQ2E1, sub_zero]
    have step2 : (h₂ * E₁) * Q₁ = h₂ * E₁ * h₂ := by
      dsimp [Q₁]; rw [mul_sub, Matrix.mul_assoc h₂ E₁ Q₂, hE1Q2, mul_zero, sub_zero]
    rw [step1, step2, hh2E1h2]
  have hQ2E2 : Q₂ * E₂ = h₂ * E₂ := by
    have h1 : (h₂ - Q₂) * E₂ = 0 := hQ1E2
    rw [sub_mul] at h1
    exact (sub_eq_zero.mp h1).symm
  have hE2Q2 : E₂ * Q₂ = E₂ * h₂ := by
    have h1 : E₂ * (h₂ - Q₂) = 0 := hE2Q1
    rw [mul_sub] at h1
    exact (sub_eq_zero.mp h1).symm
  have hE2Q2E2 : E₂ * Q₂ * E₂ = (τ ^ 2 : ℝ) • E₂ := by
    rw [hE2Q2, hE2h2E2, Complex.coe_smul]
  -- Construct the 4 explicit squares for H₄^2 - (1 - √2 τ) H₄ using ℝ-smul:
  let s2τ : ℝ := Real.sqrt 2 * τ
  have hs2τ_pos : 0 < s2τ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hτ_pos
  let C₁ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := (1 / s2τ : ℝ) • (Q₁ * E₁)
  let P₁ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := (1 / (2 * τ ^ 2) : ℝ) • (E₁ * Q₁ * E₁)
  let C₂ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := (1 / τ : ℝ) • (Q₂ * E₂)
  let β : ℝ := Real.sqrt (2 * s2τ)
  let γ_w : ℝ := Real.sqrt s2τ
  let S₁ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := C₁ + Q₁
  let S₂ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := E₁ - P₁
  let S₃ : Matrix (SpinChainState 4) (SpinChainState 4) ℂ := β • C₂ + γ_w • Q₂
  have hC1_sq : C₁ᴴ * C₁ = P₁ := by
    dsimp [C₁, P₁]
    rw [conjTranspose_smul, conjTranspose_mul, hE1_h.eq, hQ1_h]
    simp only [star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (E₁ * Q₁) * (Q₁ * E₁) = E₁ * Q₁ * E₁ := by
      calc (E₁ * Q₁) * (Q₁ * E₁) = E₁ * (Q₁ * Q₁) * E₁ := by simp only [Matrix.mul_assoc]
      _ = E₁ * Q₁ * E₁ := by rw [hQ1_sq]
    rw [hmid]
    congr 1
    dsimp [s2τ]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [hsq2]
  have hP1_h : P₁ᴴ = P₁ := by
    rw [← hC1_sq, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP1_sq : P₁ * P₁ = P₁ := by
    dsimp [P₁]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (E₁ * Q₁ * E₁) * (E₁ * Q₁ * E₁) = (2 * τ ^ 2 : ℝ) • (E₁ * Q₁ * E₁) := by
      calc
        (E₁ * Q₁ * E₁) * (E₁ * Q₁ * E₁) = E₁ * Q₁ * (E₁ * E₁) * Q₁ * E₁ := by
          simp only [Matrix.mul_assoc]
        _ = E₁ * (Q₁ * E₁ * Q₁) * E₁ := by
          rw [h11]; simp only [Matrix.mul_assoc]
        _ = (2 * τ ^ 2 : ℝ) • (E₁ * Q₁ * E₁) := by
          rw [hQ1E1Q1_clean]; simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    rw [hmid, smul_smul]
    congr 1
    field_simp
  have hE1P1 : E₁ * P₁ = P₁ := by
    dsimp [P₁]; rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h11]
  have hP1E1 : P₁ * E₁ = P₁ := by
    dsimp [P₁]; rw [smul_mul_assoc, Matrix.mul_assoc, h11]
  have hS1_sq : s2τ • (S₁ᴴ * S₁) = s2τ • P₁ + E₁ * Q₁ + Q₁ * E₁ + s2τ • Q₁ := by
    dsimp [S₁]
    rw [conjTranspose_add, hQ1_h]
    simp only [add_mul, mul_add, hC1_sq, hQ1_sq]
    have hc1q : C₁ᴴ * Q₁ = (1 / s2τ : ℝ) • (E₁ * Q₁) := by
      dsimp [C₁]
      rw [conjTranspose_smul, conjTranspose_mul, star_trivial, hE1_h.eq, hQ1_h,
        smul_mul_assoc, Matrix.mul_assoc, hQ1_sq]
    have hqc1 : Q₁ * C₁ = (1 / s2τ : ℝ) • (Q₁ * E₁) := by
      dsimp [C₁]
      rw [mul_smul_comm, ← Matrix.mul_assoc, hQ1_sq]
    simp only [hc1q, hqc1, smul_add, smul_smul]
    have hsc : s2τ * (1 / s2τ) = 1 := by field_simp
    rw [hsc, one_smul, one_smul]
    abel
  have hS2_sq : s2τ • (S₂ᴴ * S₂) = s2τ • E₁ - s2τ • P₁ := by
    dsimp [S₂]
    rw [conjTranspose_sub, hE1_h.eq, hP1_h]
    simp only [sub_mul, mul_sub, h11, hE1P1, hP1E1, hP1_sq, smul_sub]
    abel
  have hS3_sq : S₃ᴴ * S₃ =
      (2 * s2τ : ℝ) • E₂ + s2τ • Q₂ + (2 : ℝ) • (E₂ * Q₂ + Q₂ * E₂) := by
    have hC2_sq : C₂ᴴ * C₂ = E₂ := by
      dsimp [C₂]
      rw [conjTranspose_smul, conjTranspose_mul, star_trivial, hE2_h.eq, hQ2_h,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      have hmid : (E₂ * Q₂) * (Q₂ * E₂) = (τ ^ 2 : ℝ) • E₂ := by
        calc (E₂ * Q₂) * (Q₂ * E₂) = E₂ * (Q₂ * Q₂) * E₂ := by simp only [Matrix.mul_assoc]
        _ = E₂ * Q₂ * E₂ := by rw [hQ2_sq]
        _ = (τ ^ 2 : ℝ) • E₂ := hE2Q2E2
      rw [hmid, smul_smul]
      have hsc : (1 / τ) * (1 / τ) * τ ^ 2 = 1 := by field_simp
      rw [hsc, one_smul]
    have hc2q : C₂ᴴ * Q₂ = (1 / τ : ℝ) • (E₂ * Q₂) := by
      dsimp [C₂]
      rw [conjTranspose_smul, conjTranspose_mul, star_trivial, hE2_h.eq, hQ2_h,
        smul_mul_assoc, Matrix.mul_assoc, hQ2_sq]
    have hqc2 : Q₂ * C₂ = (1 / τ : ℝ) • (Q₂ * E₂) := by
      dsimp [C₂]
      rw [mul_smul_comm, ← Matrix.mul_assoc, hQ2_sq]
    have hS3_h : S₃ᴴ = β • C₂ᴴ + γ_w • Q₂ := by
      change (β • C₂ + γ_w • Q₂)ᴴ = _
      rw [conjTranspose_add, conjTranspose_smul (c := β) (M := C₂),
        conjTranspose_smul (c := γ_w) (M := Q₂), star_trivial, star_trivial, hQ2_h]
    calc
      S₃ᴴ * S₃ = (β • C₂ᴴ + γ_w • Q₂) * (β • C₂ + γ_w • Q₂) := by rw [hS3_h]
      _ = (2 * s2τ : ℝ) • E₂ + s2τ • Q₂ + (2 : ℝ) • (E₂ * Q₂ + Q₂ * E₂) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
          ← mul_assoc, hC2_sq, hc2q, hqc2, hQ2_sq]
        have hβ2 : β * β = 2 * s2τ := Real.mul_self_sqrt (by positivity)
        have hγ2 : γ_w * γ_w = s2τ := Real.mul_self_sqrt (le_of_lt hs2τ_pos)
        have hβγ : β * γ_w * (1 / τ) = 2 := by
          dsimp [β, γ_w, s2τ]
          have hprod : Real.sqrt (2 * (Real.sqrt 2 * τ)) * Real.sqrt (Real.sqrt 2 * τ) = 2 * τ := by
            rw [← Real.sqrt_mul (by positivity)]
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have h4 : 2 * (Real.sqrt 2 * τ) * (Real.sqrt 2 * τ) = (2 * τ) ^ 2 := by
              nlinarith [hsq2]
            rw [h4, Real.sqrt_sq (by positivity)]
          rw [hprod]
          field_simp
        have hγβ : γ_w * β * (1 / τ) = 2 := by rw [mul_comm γ_w β]; exact hβγ
        rw [hβ2, hγ2, hβγ, hγβ]
        abel
  -- Combine into the 4-square decomposition of H₄^2 - (1 - √2 τ) H₄:
  have hH4_psd : (pvbsOpenFourHam q).PosSemidef := by
    unfold pvbsOpenFourHam
    exact (hp1.posSemidef.add hp2.posSemidef).add hp3.posSemidef
  have hH4_gap : HasOperatorGap (pvbsOpenFourHam q) (1 - Real.sqrt 2 * q / (1 + q ^ 2)) := by
    unfold HasOperatorGap loewnerGe
    have hH4_split : pvbsOpenFourHam q = (E₁ + Q₁) + ((2 : ℝ) • E₂ + Q₂) := by
      unfold pvbsOpenFourHam
      change h₁ + h₂ + h₃ = _
      have hh13 : h₁ + h₂ + h₃ = (h₁ + h₃) + h₂ := by abel
      have hh2 : h₂ = Q₁ + Q₂ := by dsimp [Q₁]; abel
      have hP_r : h₁ + h₃ = E₁ + (2 : ℝ) • E₂ := by
        rw [hP]; ext i j; simp [Complex.real_smul]
      rw [hh13, hP_r, hh2]
      abel
    have hγ_eq : (1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) = 1 - s2τ := by
      dsimp [s2τ, τ]; ring
    have hid4 :
        pvbsOpenFourHam q * pvbsOpenFourHam q -
            ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • pvbsOpenFourHam q =
          (s2τ : ℂ) • (S₁ᴴ * S₁) + (s2τ : ℂ) • (S₂ᴴ * S₂) +
            (S₃ᴴ * S₃) + ((2 : ℝ) : ℂ) • (E₂ᴴ * E₂) := by
      simp only [Complex.coe_smul]
      rw [hγ_eq, hS1_sq, hS2_sq, hS3_sq, hE2_h.eq, h22, hH4_split]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        h11, h22, hQ1_sq, hQ2_sq, h12_z, h21_z, hQ1Q2, hQ2Q1, hQ1E2, hE2Q1, hQ2E1, hE1Q2]
      module
    rw [hid4]
    have p1 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self S₁) (le_of_lt hs2τ_pos)
    have p2 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self S₂) (le_of_lt hs2τ_pos)
    have p3 := Matrix.posSemidef_conjTranspose_mul_self S₃
    have p4 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self E₂) (r := 2) (by norm_num)
    exact ((p1.add p2).add p3).add p4
  -- Ground state ψ₀ = |0000⟩:
  have hψ0 : ∃ ψ₀ : SpinChainState 4 → ℂ, ψ₀ ≠ 0 ∧ (pvbsOpenFourHam q).mulVec ψ₀ = 0 := by
    refine ⟨Pi.single (fun _ => false) 1, ?_, ?_⟩
    · intro h0
      have hc := congrFun h0 (fun _ => false)
      simp at hc
    · unfold pvbsOpenFourHam
      simp only [add_mulVec,
        pvbsBondProj_mulVec_ferro q (by decide : (0 : Fin 4) ≠ 1) false,
        pvbsBondProj_mulVec_ferro q (by decide : (1 : Fin 4) ≠ 2) false,
        pvbsBondProj_mulVec_ferro q (by decide : (2 : Fin 4) ≠ 3) false, add_zero]
  -- Excited 1-magnon eigenvector ψ₁ = |χ₀⟩ + √2 |χ₁⟩ + |χ₂⟩ with eigenvalue 1 - √2 q / (1 + q^2):
  let χ₀ : SpinChainState 4 → ℂ := fun σ =>
    if σ 2 = false ∧ σ 3 = false then (pvbsBondAmp q 0 1 σ : ℂ) else 0
  let χ₁ : SpinChainState 4 → ℂ := fun σ =>
    if σ 0 = false ∧ σ 3 = false then (pvbsBondAmp q 1 2 σ : ℂ) else 0
  let χ₂ : SpinChainState 4 → ℂ := fun σ =>
    if σ 0 = false ∧ σ 1 = false then (pvbsBondAmp q 2 3 σ : ℂ) else 0
  let ψ₁ : SpinChainState 4 → ℂ := χ₀ + (Real.sqrt 2 : ℂ) • χ₁ + χ₂
  have hψ1_ne : ψ₁ ≠ 0 := by
    intro h0
    let e0 : SpinChainState 4 := fun k => decide (k = 0)
    have hc := congrFun h0 e0
    have heval : ψ₁ e0 = -(q : ℂ) := by
      dsimp [ψ₁, χ₀, χ₁, χ₂, e0, pvbsBondAmp]
      simp
    rw [heval] at hc
    exact ne_of_gt hq (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hc))
  have hact0 : h₁.mulVec ψ₁ = ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • χ₀ := by
    ext σ
    change (pvbsBondProj 4 q 0 1).mulVec ψ₁ σ = _
    rw [pvbsBondProj_mulVec_apply q (by decide : (0 : Fin 4) ≠ 1)]
    change _ = ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) * χ₀ σ
    have s01 : ∀ a b : Bool,
        setTwoBits (0 : Fin 4) 1 a b σ 0 = a ∧
        setTwoBits (0 : Fin 4) 1 a b σ 1 = b ∧
        setTwoBits (0 : Fin 4) 1 a b σ 2 = σ 2 ∧
        setTwoBits (0 : Fin 4) 1 a b σ 3 = σ 3 := by
      intro a b; simp [setTwoBits]
    dsimp only [ψ₁, χ₀, χ₁, χ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold pvbsBondAmp
    simp only [s01]
    cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;> cases hs3 : σ 3 <;>
      simp <;> norm_cast <;> field_simp <;> ring
  have hact1 : h₂.mulVec ψ₁ =
      ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • ((Real.sqrt 2 : ℂ) • χ₁) := by
    ext σ
    change (pvbsBondProj 4 q 1 2).mulVec ψ₁ σ = _
    rw [pvbsBondProj_mulVec_apply q (by decide : (1 : Fin 4) ≠ 2)]
    change _ = ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * χ₁ σ)
    have s12 : ∀ a b : Bool,
        setTwoBits (1 : Fin 4) 2 a b σ 0 = σ 0 ∧
        setTwoBits (1 : Fin 4) 2 a b σ 1 = a ∧
        setTwoBits (1 : Fin 4) 2 a b σ 2 = b ∧
        setTwoBits (1 : Fin 4) 2 a b σ 3 = σ 3 := by
      intro a b; simp [setTwoBits]
    dsimp only [ψ₁, χ₀, χ₁, χ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold pvbsBondAmp
    simp only [s12]
    cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;> cases hs3 : σ 3 <;>
      simp <;>
      norm_cast <;> field_simp <;>
      (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring)
  have hact2 : h₃.mulVec ψ₁ = ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • χ₂ := by
    ext σ
    change (pvbsBondProj 4 q 2 3).mulVec ψ₁ σ = _
    rw [pvbsBondProj_mulVec_apply q (by decide : (2 : Fin 4) ≠ 3)]
    change _ = ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) * χ₂ σ
    have s23 : ∀ a b : Bool,
        setTwoBits (2 : Fin 4) 3 a b σ 0 = σ 0 ∧
        setTwoBits (2 : Fin 4) 3 a b σ 1 = σ 1 ∧
        setTwoBits (2 : Fin 4) 3 a b σ 2 = a ∧
        setTwoBits (2 : Fin 4) 3 a b σ 3 = b := by
      intro a b; simp [setTwoBits]
    dsimp only [ψ₁, χ₀, χ₁, χ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold pvbsBondAmp
    simp only [s23]
    cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;> cases hs3 : σ 3 <;>
      simp <;> norm_cast <;> field_simp <;> ring
  have heig1 : (pvbsOpenFourHam q).mulVec ψ₁ =
      ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • ψ₁ := by
    change (h₁ + h₂ + h₃).mulVec ψ₁ =
      ((1 - Real.sqrt 2 * q / (1 + q ^ 2) : ℝ) : ℂ) • (χ₀ + (Real.sqrt 2 : ℂ) • χ₁ + χ₂)
    rw [add_mulVec, add_mulVec, hact0, hact1, hact2, smul_add, smul_add]
  have horth1 := orthog_ker_of_eigenvalue_ne_zero hH4_psd.isHermitian (ne_of_gt hγ_pos) heig1
  exact ⟨hH4_psd, hH4_gap, hψ0, ⟨ψ₁, hψ1_ne, horth1, heig1⟩⟩

/-! ## 3. Theorem 1(e) Counterexample at `m = 4` & Theorem 3 Heisenberg Tightness -/

/-- **Theorem 1e (Sharpness of `m ≥ 5` on the 4-Qubit Heisenberg Ring):**
For the 4-qubit Heisenberg singlet ring `h_i = heisenbergBondProj 4 i (cycStep 1 i)`,
every `h_i` is an orthogonal projection and `h_i h_j = h_j h_i` whenever `d_4(i, j) ≥ 2`, yet
`(H_4^∘)^2 - ∑_{i=0}^3 M(h_i, h_{i+1}, h_{i+2})` fails to be positive semidefinite. -/
theorem periodic_ring_four_heisenberg_not_loewnerGe :
    let h : Fin 4 → Matrix (SpinChainState 4) (SpinChainState 4) ℂ :=
      fun i => heisenbergBondProj 4 i (cycStep 1 i)
    (∀ i : Fin 4, IsOrthoProj (h i)) ∧
      (∀ i j : Fin 4, 2 ≤ cyclicDist i j → h i * h j = h j * h i) ∧
      ¬ loewnerGe (periodicRingHam h * periodicRingHam h)
          (∑ i : Fin 4, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) := by
  intro h
  have hproj : ∀ i : Fin 4, IsOrthoProj (h i) := by
    intro i
    fin_cases i <;> exact pvbsBondProj_isOrthoProj 1 (by decide)
  have hcomm : ∀ i j : Fin 4, 2 ≤ cyclicDist i j → h i * h j = h j * h i := by
    intro i j hd
    have h02 : h 0 * h 2 = h 2 * h 0 :=
      pvbsBondProj_comm_of_disjoint 1 1 (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide⟩
    have h13 : h 1 * h 3 = h 3 * h 1 :=
      pvbsBondProj_comm_of_disjoint 1 1 (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hd (by decide)
      | exact h02
      | exact h02.symm
      | exact h13
      | exact h13.symm
  refine ⟨hproj, hcomm, ?_⟩
  intro hloew
  unfold loewnerGe at hloew
  rw [periodic_ring_four_wrap_identity h hproj] at hloew
  -- Evaluate on the dimerized singlet vector ψ_dimer(σ) = amp_{01}(σ) * amp_{23}(σ):
  let ψd : SpinChainState 4 → ℂ :=
    fun σ => ((pvbsBondAmp 1 0 1 σ * pvbsBondAmp 1 2 3 σ : ℝ) : ℂ)
  have hh0_ψ : (h 0).mulVec ψd = ψd := by
    ext σ
    dsimp [h, heisenbergBondProj]
    have hc0 : cycStep 1 (0 : Fin 4) = 1 := by decide
    rw [hc0, pvbsBondProj_mulVec_apply 1 (by decide : (0 : Fin 4) ≠ 1)]
    dsimp [ψd]
    have s01 : ∀ a b : Bool,
        setTwoBits (0 : Fin 4) 1 a b σ 0 = a ∧
        setTwoBits (0 : Fin 4) 1 a b σ 1 = b ∧
        setTwoBits (0 : Fin 4) 1 a b σ 2 = σ 2 ∧
        setTwoBits (0 : Fin 4) 1 a b σ 3 = σ 3 := by
      intro a b; simp [setTwoBits]
    unfold pvbsBondAmp
    simp only [s01]
    cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;> cases hs3 : σ 3 <;>
      simp <;> norm_num
  have hh2_ψ : (h 2).mulVec ψd = ψd := by
    ext σ
    dsimp [h, heisenbergBondProj]
    have hc2 : cycStep 1 (2 : Fin 4) = 3 := by decide
    rw [hc2, pvbsBondProj_mulVec_apply 1 (by decide : (2 : Fin 4) ≠ 3)]
    dsimp [ψd]
    have s23 : ∀ a b : Bool,
        setTwoBits (2 : Fin 4) 3 a b σ 0 = σ 0 ∧
        setTwoBits (2 : Fin 4) 3 a b σ 1 = σ 1 ∧
        setTwoBits (2 : Fin 4) 3 a b σ 2 = a ∧
        setTwoBits (2 : Fin 4) 3 a b σ 3 = b := by
      intro a b; simp [setTwoBits]
    unfold pvbsBondAmp
    simp only [s23]
    cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;> cases hs3 : σ 3 <;>
      simp <;> norm_num
  have hanti02 : (symmAnticomm (h 0) (h 2)).mulVec ψd = (2 : ℂ) • ψd := by
    unfold symmAnticomm
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hh2_ψ, hh0_ψ, hh2_ψ]
    module
  -- Furthermore ⟨ψd, {h₁, h₃} ψd⟩ = 2 ⟨ψd, h₁ h₃ ψd⟩ ≥ 0 since h₁ h₃ is PosSemidef!
  have hh13_psd : (h 1 * h 3).PosSemidef :=
    (hproj 1).posSemidef_mul_of_comm (hproj 3) (hcomm 1 3 (by decide))
  have hanti13_eq : symmAnticomm (h 1) (h 3) = (2 : ℂ) • (h 1 * h 3) := by
    unfold symmAnticomm
    rw [← hcomm 1 3 (by decide)]
    module
  have hre_nonneg : 0 ≤ Complex.re (star ψd ⬝ᵥ ((-(symmAnticomm (h 0) (h 2) + symmAnticomm (h 1) (h 3))).mulVec ψd)) :=
    hloew.re_dotProduct_nonneg ψd
  have hψd_ne : ψd ≠ 0 := by
    intro h0
    let s0101 : SpinChainState 4 := fun k => decide (k = 1 ∨ k = 3)
    have hc := congrFun h0 s0101
    dsimp [ψd, s0101, pvbsBondAmp] at hc
    norm_num at hc
  have hnorm_pos : 0 < Complex.re (star ψd ⬝ᵥ ψd) := re_star_dotProduct_self_pos hψd_ne
  have h13_nonneg : 0 ≤ Complex.re (star ψd ⬝ᵥ ((h 1 * h 3).mulVec ψd)) :=
    hh13_psd.re_dotProduct_nonneg ψd
  rw [neg_mulVec, dotProduct_neg, Complex.neg_re, add_mulVec, dotProduct_add, Complex.add_re,
    hanti02, dotProduct_smul, smul_eq_mul, hanti13_eq, smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hre_nonneg
  have hre2 : ∀ z : ℂ, Complex.re ((2 : ℂ) * z) = 2 * Complex.re z := fun z => by
    simp [Complex.mul_re]
  rw [hre2, hre2] at hre_nonneg
  linarith

/-- **Theorem 3(1) (Exact Four-Site Open Heisenberg Singlet Spectral Gap):**
The 4-qubit open Heisenberg singlet Hamiltonian `heisenbergOpenFourHam` has exact spectral gap
`optimalFourSiteThreshold = 1 - 1 / √2` above a nontrivial zero ground space. -/
theorem heisenbergOpenFour_hasExactSpectralGap :
    HasExactSpectralGap heisenbergOpenFourHam optimalFourSiteThreshold := by
  unfold heisenbergOpenFourHam optimalFourSiteThreshold
  have h := pvbsOpenFour_hasExactSpectralGap (q := 1) (by norm_num)
  have hval : 1 - Real.sqrt 2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2) = 1 - 1 / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [hsq2]
  rwa [hval] at h

private theorem singleMagnonState_injective {m : ℕ} :
    Function.Injective (singleMagnonState m) := by
  intro x y hxy
  have hx := congrFun hxy x
  simp [singleMagnonState] at hx
  exact hx

private theorem heisenbergSpinWaveVec_apply_magnon {m : ℕ} (x : Fin m) :
    heisenbergSpinWaveVec m (singleMagnonState m x) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ)) := by
  unfold heisenbergSpinWaveVec
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : singleMagnonState m x ≠ singleMagnonState m y :=
      fun heq => hyx (singleMagnonState_injective heq).symm
    simp [hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private theorem heisenbergSpinWaveVec_apply_nonmagnon {m : ℕ} {σ : SpinChainState m}
    (hnot : ∀ x : Fin m, σ ≠ singleMagnonState m x) :
    heisenbergSpinWaveVec m σ = 0 := by
  unfold heisenbergSpinWaveVec
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [hnot x]

/-- **Theorem 3(2a) (Exact Periodic Heisenberg Spin-Wave Eigenstate and Upper Gap Bound):**
For every ring length `m ≥ 3`, the Fourier 1-magnon vector `heisenbergSpinWaveVec m` is a nonzero
vector orthogonal to `ker(heisenbergRingHam m)` satisfying
`heisenbergRingHam m *ᵥ ψ = (1 - cos(2π / m)) • ψ`, and no `γ > 1 - cos(2π / m)` satisfies
`HasOperatorGap (heisenbergRingHam m) γ`. -/
theorem heisenbergRing_spinWave_eigenstate {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) :
    let H := heisenbergRingHam m
    let lam1 : ℝ := 1 - Real.cos (2 * Real.pi / (m : ℝ))
    IsFrustrationFree (fun i : Fin m => heisenbergBondProj m i (cycStep 1 i)) ∧
      0 < lam1 ∧
      heisenbergSpinWaveVec m ≠ 0 ∧
      (∀ φ : SpinChainState m → ℂ, H.mulVec φ = 0 → star φ ⬝ᵥ heisenbergSpinWaveVec m = 0) ∧
      H.mulVec (heisenbergSpinWaveVec m) = (lam1 : ℂ) • heisenbergSpinWaveVec m ∧
      (∀ γ : ℝ, lam1 < γ → ¬ HasOperatorGap H γ) := by
  intro H lam1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hff : IsFrustrationFree (fun i : Fin m => heisenbergBondProj m i (cycStep 1 i)) :=
    pvbsRing_isFrustrationFree (by omega) 1
  -- Strict positivity 0 < 1 - cos(2π/m) for m ≥ 3:
  have hangle_pos : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) hm_pos
  have hangle_lt : 2 * Real.pi / (m : ℝ) < 2 * Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self (by positivity) hm1
  have hcos_lt1 : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    by_cases hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi
    · calc
        Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨le_of_lt hangle_pos, hle⟩ hangle_pos
        _ = 1 := Real.cos_zero
    · push Not at hle
      have hsub_pos : 0 < 2 * Real.pi - 2 * Real.pi / (m : ℝ) := by linarith
      have hsub_lt : 2 * Real.pi - 2 * Real.pi / (m : ℝ) < Real.pi := by linarith
      have hsymm : Real.cos (2 * Real.pi / (m : ℝ)) =
          Real.cos (2 * Real.pi - 2 * Real.pi / (m : ℝ)) := by
        rw [Real.cos_two_pi_sub]
      rw [hsymm]
      calc
        Real.cos (2 * Real.pi - 2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
            ⟨le_of_lt hsub_pos, le_of_lt hsub_lt⟩ hsub_pos
        _ = 1 := Real.cos_zero
  have hlam_pos : 0 < lam1 := sub_pos.mpr hcos_lt1
  have hψ_ne : heisenbergSpinWaveVec m ≠ 0 := by
    intro h0
    have hc := congrFun h0 (singleMagnonState m ⟨0, by omega⟩)
    rw [heisenbergSpinWaveVec_apply_magnon] at hc
    exact Complex.exp_ne_zero _ hc
  -- Action of each bond h_{i, i+1} on heisenbergSpinWaveVec m:
  have hbond_act : ∀ (i : Fin m) (σ : SpinChainState m),
      (heisenbergBondProj m i (cycStep 1 i)).mulVec (heisenbergSpinWaveVec m) σ =
        if σ = singleMagnonState m (cycStep 1 i) then
          (1 / 2 : ℂ) * (heisenbergSpinWaveVec m (singleMagnonState m (cycStep 1 i)) -
            heisenbergSpinWaveVec m (singleMagnonState m i))
        else if σ = singleMagnonState m i then
          (1 / 2 : ℂ) * (heisenbergSpinWaveVec m (singleMagnonState m i) -
            heisenbergSpinWaveVec m (singleMagnonState m (cycStep 1 i)))
        else 0 := by
    intro i σ
    have hij : i ≠ cycStep 1 i := by
      intro h; exact not_both_cycStep_one hm3 i i ⟨h, h⟩
    unfold heisenbergBondProj
    rw [pvbsBondProj_mulVec_apply 1 hij]
    by_cases hσ1 : σ = singleMagnonState m (cycStep 1 i)
    · subst hσ1
      have ha : pvbsBondAmp 1 i (cycStep 1 i) (singleMagnonState m (cycStep 1 i)) = 1 := by
        simp [pvbsBondAmp, singleMagnonState, hij]
      have hs01 : setTwoBits i (cycStep 1 i) false true (singleMagnonState m (cycStep 1 i)) =
          singleMagnonState m (cycStep 1 i) := by
        ext k
        by_cases hkj : k = cycStep 1 i
        · subst hkj; simp [setTwoBits, singleMagnonState]
        · by_cases hki : k = i
          · subst hki; simp [setTwoBits, singleMagnonState, hij]
          · simp [setTwoBits, hki, hkj]
      have hs10 : setTwoBits i (cycStep 1 i) true false (singleMagnonState m (cycStep 1 i)) =
          singleMagnonState m i := by
        ext k
        by_cases hkj : k = cycStep 1 i
        · subst hkj; simp [setTwoBits, singleMagnonState, hij.symm]
        · by_cases hki : k = i
          · subst hki; simp [setTwoBits, hij, singleMagnonState]
          · simp [setTwoBits, hki, hkj, singleMagnonState]
      simp only [↓reduceIte, ha, hs01, hs10]
      push_cast; ring
    · by_cases hσ0 : σ = singleMagnonState m i
      · subst hσ0
        have ha : pvbsBondAmp 1 i (cycStep 1 i) (singleMagnonState m i) = -1 := by
          simp [pvbsBondAmp, singleMagnonState, hij.symm]
        have hs01 : setTwoBits i (cycStep 1 i) false true (singleMagnonState m i) =
            singleMagnonState m (cycStep 1 i) := by
          ext k
          by_cases hkj : k = cycStep 1 i
          · subst hkj; simp [setTwoBits, singleMagnonState]
          · by_cases hki : k = i
            · subst hki; simp [setTwoBits, hij, singleMagnonState]
            · simp [setTwoBits, hki, hkj, singleMagnonState]
        have hs10 : setTwoBits i (cycStep 1 i) true false (singleMagnonState m i) =
            singleMagnonState m i := by
          ext k
          by_cases hkj : k = cycStep 1 i
          · subst hkj; simp [setTwoBits, singleMagnonState, hij.symm]
          · by_cases hki : k = i
            · subst hki; simp [setTwoBits, hij, singleMagnonState]
            · simp [setTwoBits, hki, hkj]
        simp only [hσ1, ↓reduceIte, ha, hs01, hs10]
        push_cast; ring
      · simp only [hσ1, hσ0, ↓reduceIte]
        by_cases hamp : pvbsBondAmp 1 i (cycStep 1 i) σ = 0
        · simp [hamp]
        · have hex : ∃ k : Fin m, k ≠ i ∧ k ≠ cycStep 1 i ∧ σ k = true := by
            by_contra hall
            push Not at hall
            unfold pvbsBondAmp at hamp
            by_cases hcA : !σ i && σ (cycStep 1 i)
            · apply hσ1
              ext k
              by_cases hkj : k = cycStep 1 i
              · subst hkj; simp [singleMagnonState] at hcA ⊢; exact hcA.2
              · by_cases hki : k = i
                · subst hki; simp [singleMagnonState, hij] at hcA ⊢; exact hcA.1
                · have hkfalse : σ k = false := by
                    cases hsk : σ k
                    · rfl
                    · exact absurd hsk (hall k hki hkj)
                  simp [singleMagnonState, hkj, hkfalse]
            · by_cases hcB : σ i && !σ (cycStep 1 i)
              · apply hσ0
                ext k
                by_cases hki : k = i
                · subst hki; simp [singleMagnonState] at hcB ⊢; exact hcB.1
                · by_cases hkj : k = cycStep 1 i
                  · subst hkj; simp [singleMagnonState, hij.symm] at hcB ⊢; exact hcB.2
                  · have hkfalse : σ k = false := by
                      cases hsk : σ k
                      · rfl
                      · exact absurd hsk (hall k hki hkj)
                    simp [singleMagnonState, hki, hkfalse]
              · simp [hcA, hcB] at hamp
          rcases hex with ⟨k₀, hk0i, hk0j, hσk0⟩
          have h01_z : heisenbergSpinWaveVec m (setTwoBits i (cycStep 1 i) false true σ) = 0 := by
            apply heisenbergSpinWaveVec_apply_nonmagnon
            intro x heq
            have hk0_t : setTwoBits i (cycStep 1 i) false true σ k₀ = true := by
              rw [setTwoBits_apply_other hk0i hk0j, hσk0]
            have hj_t : setTwoBits i (cycStep 1 i) false true σ (cycStep 1 i) = true :=
              setTwoBits_apply_second _ _ _ _ _
            rw [heq] at hk0_t hj_t
            simp [singleMagnonState] at hk0_t hj_t
            exact hk0j (hk0_t.trans hj_t.symm)
          have h10_z : heisenbergSpinWaveVec m (setTwoBits i (cycStep 1 i) true false σ) = 0 := by
            apply heisenbergSpinWaveVec_apply_nonmagnon
            intro x heq
            have hk0_t : setTwoBits i (cycStep 1 i) true false σ k₀ = true := by
              rw [setTwoBits_apply_other hk0i hk0j, hσk0]
            have hi_t : setTwoBits i (cycStep 1 i) true false σ i = true :=
              setTwoBits_apply_first hij _ _ _
            rw [heq] at hk0_t hi_t
            simp [singleMagnonState] at hk0_t hi_t
            exact hk0i (hk0_t.trans hi_t.symm)
          simp [h01_z, h10_z]
  -- Sum over all bonds i : Fin m to obtain the cycle Laplacian eigenvalue 1 - cos(2π/m):
  have heig : H.mulVec (heisenbergSpinWaveVec m) = (lam1 : ℂ) • heisenbergSpinWaveVec m := by
    ext σ
    have hH_sum : H.mulVec (heisenbergSpinWaveVec m) σ =
        ∑ i : Fin m, (heisenbergBondProj m i (cycStep 1 i)).mulVec (heisenbergSpinWaveVec m) σ := by
      dsimp [H, heisenbergRingHam, pvbsRingHam]
      have hmv : ∀ (s : Finset (Fin m)) (f : Fin m → Matrix (SpinChainState m) (SpinChainState m) ℂ),
          (∑ i ∈ s, f i).mulVec (heisenbergSpinWaveVec m) =
            ∑ i ∈ s, (f i).mulVec (heisenbergSpinWaveVec m) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, add_mulVec, ih, Finset.sum_insert ha]
      rw [hmv, Finset.sum_apply]; rfl
    rw [hH_sum]
    by_cases hmag : ∃ x : Fin m, σ = singleMagnonState m x
    · rcases hmag with ⟨x, rfl⟩
      let prev : Fin m := cycStep (m - 1) x
      have hprev_step : cycStep 1 prev = x := by
        dsimp [prev]
        rw [cycStep_add, show m - 1 + 1 = m by omega]
        ext
        simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hprev_ne : prev ≠ x := by
        intro heq
        rw [heq] at hprev_step
        exact not_both_cycStep_one hm3 x x ⟨hprev_step.symm, hprev_step.symm⟩
      have hsum_two :
          (∑ i : Fin m, (heisenbergBondProj m i (cycStep 1 i)).mulVec (heisenbergSpinWaveVec m)
              (singleMagnonState m x)) =
            (heisenbergBondProj m prev (cycStep 1 prev)).mulVec (heisenbergSpinWaveVec m)
              (singleMagnonState m x) +
            (heisenbergBondProj m x (cycStep 1 x)).mulVec (heisenbergSpinWaveVec m)
              (singleMagnonState m x) := by
        trans (∑ i ∈ ({prev, x} : Finset (Fin m)),
          (heisenbergBondProj m i (cycStep 1 i)).mulVec (heisenbergSpinWaveVec m)
            (singleMagnonState m x))
        · refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro i _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hbond_act]
          have hne1 : singleMagnonState m x ≠ singleMagnonState m (cycStep 1 i) := by
            intro heq
            have hxc := singleMagnonState_injective heq
            have hip : i = prev := by
              have := congrArg (cycStep (m - 1)) hxc
              dsimp [prev] at hnot ⊢
              rw [this, cycStep_add, show 1 + (m - 1) = m by omega]
              ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            exact hnot.1 hip
          have hne0 : singleMagnonState m x ≠ singleMagnonState m i :=
            fun heq => hnot.2 (singleMagnonState_injective heq).symm
          simp [hne1, hne0]
        · exact Finset.sum_pair hprev_ne
      rw [hsum_two, hbond_act prev, hbond_act x, hprev_step]
      have hne_next_m : singleMagnonState m x ≠ singleMagnonState m (cycStep 1 x) :=
        fun heq => not_both_cycStep_one hm3 x x
          ⟨singleMagnonState_injective heq, singleMagnonState_injective heq⟩
      simp only [↓reduceIte, hne_next_m]
      rw [heisenbergSpinWaveVec_apply_magnon x,
        heisenbergSpinWaveVec_apply_magnon prev,
        heisenbergSpinWaveVec_apply_magnon (cycStep 1 x), Pi.smul_apply,
        heisenbergSpinWaveVec_apply_magnon x]
      let θ : ℝ := 2 * Real.pi / (m : ℝ)
      let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      let ω_inv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
      have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm_pos)
      have hexp_step : ∀ y : Fin m,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((cycStep 1 y).val : ℂ) / (m : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (m : ℂ)) * ω := by
        intro y
        dsimp [ω, θ, cycStep]
        by_cases hy1 : y.val + 1 < m
        · rw [Nat.mod_eq_of_lt hy1, Nat.cast_add, Nat.cast_one, ← Complex.exp_add]
          congr 1; push_cast; ring
        · have hym : y.val + 1 = m := by have := y.isLt; omega
          rw [hym, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
            ← Complex.exp_add]
          have hymc : (y.val : ℂ) = (m : ℂ) - 1 := by
            have h1 : (y.val : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hym
            linear_combination h1
          have h2pi : 2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (m : ℂ) +
              ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I =
              2 * (Real.pi : ℂ) * Complex.I := by
            push_cast
            rw [hymc]
            calc
              2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - 1) / (m : ℂ) +
                  2 * (Real.pi : ℂ) / (m : ℂ) * Complex.I
                = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) / (m : ℂ) := by ring
              _ = 2 * (Real.pi : ℂ) * Complex.I := mul_div_cancel_right₀ _ hmc
          rw [h2pi, Complex.exp_two_pi_mul_I]
      have hexp_next := hexp_step x
      have hexp_prev :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (prev.val : ℂ) / (m : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ)) * ω_inv := by
        have hnp := hexp_step prev
        rw [hprev_step] at hnp
        have hω_mul : ω * ω_inv = 1 := by
          dsimp [ω, ω_inv]
          rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero]
        calc
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (prev.val : ℂ) / (m : ℂ))
            = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (prev.val : ℂ) / (m : ℂ)) *
                (ω * ω_inv) := by rw [hω_mul, mul_one]
          _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (prev.val : ℂ) / (m : ℂ)) * ω) *
                ω_inv := by rw [← mul_assoc]
          _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ)) * ω_inv := by
                rw [hnp]
      rw [hexp_next, hexp_prev]
      change (1 / 2 : ℂ) * (_ - _ * ω_inv) + (1 / 2 : ℂ) * (_ - _ * ω) =
        ((lam1 : ℝ) : ℂ) * _
      have hcos_eq : (1 / 2 : ℂ) * (ω + ω_inv) = (Real.cos θ : ℂ) := by
        dsimp [ω, ω_inv]
        simp [Complex.cos]
        ring
      dsimp [lam1, θ] at hcos_eq ⊢
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ)) * hcos_eq
    · push Not at hmag
      rw [Finset.sum_eq_zero]
      · simp [Pi.smul_apply, heisenbergSpinWaveVec_apply_nonmagnon hmag]
      · intro i _
        simp [hbond_act, hmag]
  have hH_psd : H.PosSemidef := by
    dsimp [H, heisenbergRingHam, pvbsRingHam]
    exact Matrix.posSemidef_sum Finset.univ (fun i _ => (hff.1 i).posSemidef)
  have horth := orthog_ker_of_eigenvalue_ne_zero hH_psd.isHermitian (ne_of_gt hlam_pos) heig
  refine ⟨hff, hlam_pos, hψ_ne, horth, heig, ?_⟩
  intro γ hlt
  exact not_hasOperatorGap_of_eigenvalue_lt hψ_ne heig hlam_pos hlt

/-- Every contiguous 3-bond window on a ferromagnetic `q`-XXZ kink periodic ring (rank-one two-site interactions, `m ≥ 5`, `q > 0`) inherits the
4-site open operator gap `1 - √2 q / (1 + q^2)`. -/
theorem pvbsRing_three_bond_window_gap {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) {q : ℝ} (hq : 0 < q)
    (i : Fin m) :
    HasOperatorGap
      (pvbsBondProj m q i (cycStep 1 i) +
        pvbsBondProj m q (cycStep 1 i) (cycStep 2 i) +
        pvbsBondProj m q (cycStep 2 i) (cycStep 3 i))
      (1 - Real.sqrt 2 * q / (1 + q ^ 2)) := by
  let emb : Fin 4 → Fin m := fun k => cycStep k.val i
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hv : (i.val + a.val) % m = (i.val + b.val) % m := congrArg Fin.val hab
    have ha4 := a.isLt
    have hb4 := b.isLt
    have hi := i.isLt
    ext
    by_cases hia : i.val + a.val < m <;> by_cases hib : i.val + b.val < m
    · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hib] at hv; omega
    · have hsub : i.val + b.val = (i.val + b.val - m) + m := by omega
      have hlt2 : i.val + b.val - m < m := by omega
      rw [Nat.mod_eq_of_lt hia, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
    · have hsub : i.val + a.val = (i.val + a.val - m) + m := by omega
      have hlt2 : i.val + a.val - m < m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hib] at hv; omega
    · have hsuba : i.val + a.val = (i.val + a.val - m) + m := by omega
      have hlta : i.val + a.val - m < m := by omega
      have hsubb : i.val + b.val = (i.val + b.val - m) + m := by omega
      have hltb : i.val + b.val - m < m := by omega
      rw [hsuba, Nat.add_mod_right, Nat.mod_eq_of_lt hlta,
        hsubb, Nat.add_mod_right, Nat.mod_eq_of_lt hltb] at hv; omega
  have h4_gap := (pvbsOpenFour_hasExactSpectralGap hq).2.1
  let γ₄ : ℝ := 1 - Real.sqrt 2 * q / (1 + q ^ 2)
  let W : Matrix (SpinChainState m) (SpinChainState m) ℂ :=
    pvbsBondProj m q i (cycStep 1 i) +
      pvbsBondProj m q (cycStep 1 i) (cycStep 2 i) +
      pvbsBondProj m q (cycStep 2 i) (cycStep 3 i)
  have hW_herm : W.IsHermitian := by
    have h01 : i ≠ cycStep 1 i := fun h => not_both_cycStep_one (by omega) i i ⟨h, h⟩
    have h12 : cycStep 1 i ≠ cycStep 2 i := by
      rw [show cycStep 2 i = cycStep 1 (cycStep 1 i) from (cycStep_add 1 1 i).symm]
      exact fun h => not_both_cycStep_one (by omega) _ _ ⟨h, h⟩
    have h23 : cycStep 2 i ≠ cycStep 3 i := by
      rw [show cycStep 3 i = cycStep 1 (cycStep 2 i) from (cycStep_add 1 2 i).symm]
      exact fun h => not_both_cycStep_one (by omega) _ _ ⟨h, h⟩
    exact (((pvbsBondProj_isOrthoProj q h01).1.add (pvbsBondProj_isOrthoProj q h12).1).add
      (pvbsBondProj_isOrthoProj q h23).1)
  unfold HasOperatorGap loewnerGe
  change (W * W - (γ₄ : ℂ) • W).PosSemidef
  have hWW_herm : (W * W - (γ₄ : ℂ) • W).IsHermitian := by
    have hW2 : (W * W).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, hW_herm.eq]
    have hWs : ((γ₄ : ℂ) • W).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hW_herm.eq]; simp
    exact hW2.sub hWs
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hWW_herm, fun ψ => ?_⟩
  let S_in : Finset (Fin m) := Finset.univ.image emb
  let Rest : Type := {k : Fin m // k ∉ S_in}
  let splitEquiv : (SpinChainState 4 × (Rest → Bool)) ≃ SpinChainState m :=
    { toFun := fun ⟨u, r⟩ k =>
        if hk : k ∈ S_in then u (Finset.mem_image.mp hk).choose else r ⟨k, hk⟩
      invFun := fun σ => (fun a => σ (emb a), fun ⟨k, _⟩ => σ k)
      left_inv := fun ⟨u, r⟩ => by
        ext a
        · dsimp
          have hmem : emb a ∈ S_in := Finset.mem_image_of_mem emb (Finset.mem_univ a)
          simp only [hmem, ↓reduceDIte]
          have hch := (Finset.mem_image.mp hmem).choose_spec.2
          rw [hemb_inj hch]
        · rcases a with ⟨k, hk⟩
          dsimp
          simp only [hk, ↓reduceDIte]
      right_inv := fun σ => by
        ext k
        dsimp
        split_ifs with hk
        · rw [(Finset.mem_image.mp hk).choose_spec.2]
        · rfl }
  have hbond_emb : ∀ (ϕ : SpinChainState m → ℂ) (a b : Fin 4) (hab : a ≠ b)
      (u : SpinChainState 4) (r : Rest → Bool),
      (pvbsBondProj m q (emb a) (emb b)).mulVec ϕ (splitEquiv (u, r)) =
        (pvbsBondProj 4 q a b).mulVec (fun v => ϕ (splitEquiv (v, r))) u := by
    intro ϕ a b hab u r
    have hemb_ab : emb a ≠ emb b := fun h => hab (hemb_inj h)
    rw [pvbsBondProj_mulVec_apply q hemb_ab, pvbsBondProj_mulVec_apply q hab]
    have h_at : ∀ (v : SpinChainState 4) (c : Fin 4), splitEquiv (v, r) (emb c) = v c := fun v c =>
      congrFun (congrArg Prod.fst (splitEquiv.left_inv (v, r))) c
    have h_out : ∀ (v : SpinChainState 4) (k : Fin m) (hk : k ∉ S_in),
        splitEquiv (v, r) k = r ⟨k, hk⟩ := fun v k hk =>
      congrFun (congrArg Prod.snd (splitEquiv.left_inv (v, r))) ⟨k, hk⟩
    have hamp_eq : pvbsBondAmp q (emb a) (emb b) (splitEquiv (u, r)) = pvbsBondAmp q a b u := by
      simp [pvbsBondAmp, h_at u a, h_at u b]
    have hset_eq : ∀ ba bb : Bool,
        setTwoBits (emb a) (emb b) ba bb (splitEquiv (u, r)) =
          splitEquiv (setTwoBits a b ba bb u, r) := by
      intro ba bb
      ext k
      by_cases hk : k ∈ S_in
      · rcases Finset.mem_image.mp hk with ⟨c, _, rfl⟩
        rw [h_at]
        by_cases hcb : c = b
        · subst hcb; simp [setTwoBits]
        · by_cases hca : c = a
          · subst hca; simp [setTwoBits, hab, hemb_ab]
          · have hne1 : emb c ≠ emb a := fun h => hca (hemb_inj h)
            have hne2 : emb c ≠ emb b := fun h => hcb (hemb_inj h)
            rw [setTwoBits_apply_other hne1 hne2, setTwoBits_apply_other hca hcb, h_at]
      · have hne1 : k ≠ emb a := fun h => hk (h ▸ Finset.mem_image_of_mem emb (Finset.mem_univ a))
        have hne2 : k ≠ emb b := fun h => hk (h ▸ Finset.mem_image_of_mem emb (Finset.mem_univ b))
        rw [setTwoBits_apply_other hne1 hne2, h_out _ k hk, h_out _ k hk]
    rw [hamp_eq, hset_eq false true, hset_eq true false]
  have hemb0 : emb 0 = i := cycStep_zero i
  have hemb1 : emb 1 = cycStep 1 i := rfl
  have hemb2 : emb 2 = cycStep 2 i := rfl
  have hemb3 : emb 3 = cycStep 3 i := rfl
  have hW_split : ∀ (ϕ : SpinChainState m → ℂ) (u : SpinChainState 4) (r : Rest → Bool),
      W.mulVec ϕ (splitEquiv (u, r)) =
        (pvbsOpenFourHam q).mulVec (fun v => ϕ (splitEquiv (v, r))) u := by
    intro ϕ u r
    dsimp [W, pvbsOpenFourHam]
    rw [← hemb3, ← hemb2, ← hemb1, ← hemb0]
    simp only [add_mulVec, Pi.add_apply,
      hbond_emb ϕ 0 1 (by decide), hbond_emb ϕ 1 2 (by decide), hbond_emb ϕ 2 3 (by decide)]
  have hWW_split : ∀ (u : SpinChainState 4) (r : Rest → Bool),
      (W * W - (γ₄ : ℂ) • W).mulVec ψ (splitEquiv (u, r)) =
        (pvbsOpenFourHam q * pvbsOpenFourHam q -
          (γ₄ : ℂ) • pvbsOpenFourHam q).mulVec
          (fun v => ψ (splitEquiv (v, r))) u := by
    intro u r
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply]
    rw [hW_split ψ u r, hW_split (W.mulVec ψ) u r]
    have hfun : (fun v => (W.mulVec ψ) (splitEquiv (v, r))) =
        (pvbsOpenFourHam q).mulVec (fun v => ψ (splitEquiv (v, r))) := by
      ext v; exact hW_split ψ v r
    rw [hfun]
  unfold dotProduct
  rw [← Equiv.sum_comp splitEquiv]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ => ?_
  have h4_r := h4_gap.dotProduct_mulVec_nonneg (fun u => ψ (splitEquiv (u, r)))
  unfold dotProduct at h4_r
  have heq_sum :
      (∑ x : SpinChainState 4,
        star ψ (splitEquiv (x, r)) * ((W * W - (γ₄ : ℂ) • W).mulVec ψ) (splitEquiv (x, r))) =
      (∑ x : SpinChainState 4,
        star (fun u => ψ (splitEquiv (u, r))) x *
          ((pvbsOpenFourHam q * pvbsOpenFourHam q - (γ₄ : ℂ) • pvbsOpenFourHam q).mulVec
            (fun u => ψ (splitEquiv (u, r))) x)) :=
    Finset.sum_congr rfl fun u _ => by rw [Pi.star_apply, Pi.star_apply, hWW_split u r]
  rw [heq_sum]
  exact h4_r

/-- **Theorem 3(2b) (Sharpness of `t_4^* = 1 - 1/√2` as `m → ∞`):**
For every `γ > 0`, there exists a ring length `m ≥ 5` such that every 3-bond window of the
`m`-site Heisenberg singlet ring satisfies `HasOperatorGap _ optimalFourSiteThreshold`, while
`¬ HasOperatorGap (heisenbergRingHam m) γ`. -/
theorem heisenberg_four_site_threshold_tight {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m : ℕ) (_ : NeZero m), 5 ≤ m ∧
      (∀ i : Fin m, HasOperatorGap
        (heisenbergBondProj m i (cycStep 1 i) +
          heisenbergBondProj m (cycStep 1 i) (cycStep 2 i) +
          heisenbergBondProj m (cycStep 2 i) (cycStep 3 i))
        optimalFourSiteThreshold) ∧
      ¬ HasOperatorGap (heisenbergRingHam m) γ := by
  have htend_angle : Filter.Tendsto (fun n : ℕ => 2 * Real.pi / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_cos : Filter.Tendsto (fun n : ℕ => Real.cos (2 * Real.pi / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp htend_angle
  have htend_gap : Filter.Tendsto (fun n : ℕ => 1 - Real.cos (2 * Real.pi / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_cos
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend_gap).2 γ hγ) with ⟨M, hM⟩
  let m : ℕ := max M 5
  have hm5 : 5 ≤ m := le_max_right M 5
  let inst_m : NeZero m := ⟨by omega⟩
  refine ⟨m, inst_m, hm5, ?_, ?_⟩
  · intro i
    have hwin := pvbsRing_three_bond_window_gap hm5 (q := 1) (by norm_num) i
    have hval : 1 - Real.sqrt 2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2) = optimalFourSiteThreshold := by
      unfold optimalFourSiteThreshold
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      nlinarith [hsq2]
    simpa only [heisenbergBondProj, hval] using hwin
  · have hm3 : 3 ≤ m := by omega
    exact (heisenbergRing_spinWave_eigenstate hm3).2.2.2.2.2 γ (hM m (le_max_left M 5))

end FrustrationFreeGaps
