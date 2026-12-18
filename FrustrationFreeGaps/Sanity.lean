/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import FrustrationFreeGaps

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`FrustrationFreeGaps.Sanity`)

Exercises 100% of the Trusted Definition Surface of `Challenge.lean` (all 43 non-Sort definitions
and parameterized type abbreviations) with both affirmative and negative kernel-checked theorems,
and supplies nontrivial kernel-bound hypothesis-satisfiability witnesses (`∃ ..., True`) for all 25 binder-bearing
compared theorems (`C01`–`C04`, `C07`–`C12`, `C14`–`C19`, `C23`–`C26`, `C28`–`C32`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace FrustrationFreeGaps.Sanity

/-! ## 1. Affirmative and Negative Definition Tests (43 / 43 Surface Definitions) -/

-- 1. IsOrthoProj
theorem isOrthoProj_aff : IsOrthoProj (heisenbergBondProj 2 0 1) :=
  pvbsBondProj_isOrthoProj 1 (by decide)

theorem isOrthoProj_neg : ¬ IsOrthoProj ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro ⟨_, hidem⟩
  have h00 := congr_fun (congr_fun hidem 0) 0
  simp at h00

-- 2. symmAnticomm
theorem symmAnticomm_aff :
    symmAnticomm (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [symmAnticomm]
  norm_num

theorem symmAnticomm_neg :
    symmAnticomm (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [symmAnticomm] at h00

-- 3. loewnerGe
theorem loewnerGe_aff :
    loewnerGe (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [loewnerGe, sub_zero]
  exact Matrix.PosSemidef.one

theorem loewnerGe_neg :
    ¬ loewnerGe (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h
  have hv := h.re_dotProduct_nonneg (fun _ => (1 : ℂ))
  simp [Matrix.mulVec, dotProduct] at hv
  linarith

-- 4. HasOperatorGap
theorem hasOperatorGap_aff : HasOperatorGap (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  simp [HasOperatorGap, loewnerGe]
  exact Matrix.PosSemidef.zero

theorem hasOperatorGap_neg : ¬ HasOperatorGap (1 : Matrix (Fin 1) (Fin 1) ℂ) 2 := by
  intro h
  have hv := h.re_dotProduct_nonneg (fun _ => (1 : ℂ))
  simp [Matrix.mulVec, dotProduct] at hv

-- 5. IsFrustrationFree
theorem isFrustrationFree_aff :
    IsFrustrationFree (fun i : Fin 3 => heisenbergBondProj 3 i (cycStep 1 i)) :=
  (heisenbergRing_spinWave_eigenstate (m := 3) (by decide)).1

theorem isFrustrationFree_neg :
    ¬ IsFrustrationFree (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro ⟨_, ψ, hne, hker⟩
  have h0 := hker 0
  simp at h0
  exact hne h0

-- 6. HasExactSpectralGap
theorem hasExactSpectralGap_aff :
    HasExactSpectralGap heisenbergOpenFourHam optimalFourSiteThreshold :=
  heisenbergOpenFour_hasExactSpectralGap

theorem hasExactSpectralGap_neg :
    ¬ HasExactSpectralGap (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  rintro ⟨_, _, _, ψ₁, hne, _, heig⟩
  simp at heig
  exact hne heig.symm

-- 7. cycStep
theorem cycStep_aff : cycStep 1 (2 : Fin 5) = 3 := by
  decide

theorem cycStep_neg : cycStep 1 (4 : Fin 5) ≠ 4 := by
  decide

-- 8. cyclicDist
theorem cyclicDist_aff : cyclicDist (0 : Fin 5) 4 = 1 := by
  decide

theorem cyclicDist_neg : cyclicDist (0 : Fin 5) 2 ≠ 1 := by
  decide

-- 9. taperedTripleOp
theorem taperedTripleOp_aff :
    taperedTripleOp (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := by
  simp [taperedTripleOp, symmAnticomm]

theorem taperedTripleOp_neg :
    taperedTripleOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [taperedTripleOp, symmAnticomm] at h00
  norm_num at h00

-- 10. periodicRingHam
theorem periodicRingHam_aff :
    periodicRingHam (fun _ : Fin 5 => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
  simp [periodicRingHam]

theorem periodicRingHam_neg :
    periodicRingHam (fun _ : Fin 3 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [periodicRingHam] at h00

-- 11. optimalFourSiteThreshold
theorem optimalFourSiteThreshold_aff : optimalFourSiteThreshold < 3 / 10 :=
  optimal_four_site_threshold_lt_gosset_mozgunov.1

theorem optimalFourSiteThreshold_neg : optimalFourSiteThreshold ≠ 3 / 10 :=
  ne_of_lt optimal_four_site_threshold_lt_gosset_mozgunov.1

-- 12. fourSiteSharpCoeff
theorem fourSiteSharpCoeff_aff : fourSiteSharpCoeff 1 = 1 / 4 := by
  norm_num [fourSiteSharpCoeff]

theorem fourSiteSharpCoeff_neg : fourSiteSharpCoeff 1 ≠ 0 := by
  norm_num [fourSiteSharpCoeff]

-- 13. fourSiteRationalCoeff
theorem fourSiteRationalCoeff_aff : fourSiteRationalCoeff 1 = 1 / 6 := by
  norm_num [fourSiteRationalCoeff]

theorem fourSiteRationalCoeff_neg : fourSiteRationalCoeff 1 ≠ 0 := by
  norm_num [fourSiteRationalCoeff]

-- 14. SpinChainState
theorem spinChainState_aff : Fintype.card (SpinChainState 2) = 4 := by
  decide

theorem spinChainState_neg : Fintype.card (SpinChainState 2) ≠ 2 := by
  decide

-- 15. pvbsBondAmp
theorem pvbsBondAmp_aff :
    pvbsBondAmp 2 (0 : Fin 2) 1 (fun i => decide (i = 1)) = 1 := by
  norm_num [pvbsBondAmp]

theorem pvbsBondAmp_neg :
    pvbsBondAmp 2 (0 : Fin 2) 1 (fun _ => false) ≠ 1 := by
  norm_num [pvbsBondAmp]

-- 16. pvbsBondProj
theorem pvbsBondProj_aff : IsOrthoProj (pvbsBondProj 2 (7 / 8) 0 1) :=
  pvbsBondProj_isOrthoProj (7 / 8) (by decide)

theorem pvbsBondProj_neg :
    pvbsBondProj 2 1 0 1 (fun _ => false) (fun _ => false) ≠ 1 := by
  norm_num [pvbsBondProj, pvbsBondAmp]

-- 17. pvbsOpenFourHam
theorem pvbsOpenFourHam_aff :
    HasExactSpectralGap (pvbsOpenFourHam (7 / 8)) (1 - 56 * Real.sqrt 2 / 113) :=
  pvbs_seven_eighths_open_four_exact_gap.1

theorem pvbsOpenFourHam_neg :
    pvbsOpenFourHam 1 (fun _ => false) (fun _ => false) ≠ 1 := by
  norm_num [pvbsOpenFourHam, pvbsBondProj, pvbsBondAmp]

-- 18. pvbsRingHam
theorem pvbsRingHam_aff :
    HasOperatorGap (pvbsRingHam 5 (7 / 8)) (225 / 25538) :=
  (pvbs_seven_eighths_ring_gap_certificate (m := 5) (by decide)).2.2.2.2

theorem pvbsRingHam_neg :
    pvbsRingHam 3 1 (fun _ => false) (fun _ => false) ≠ 1 := by
  simp [pvbsRingHam, Fin.sum_univ_three, pvbsBondProj, pvbsBondAmp]

-- 19. heisenbergBondProj
theorem heisenbergBondProj_aff : IsOrthoProj (heisenbergBondProj 2 0 1) :=
  pvbsBondProj_isOrthoProj 1 (by decide)

theorem heisenbergBondProj_neg :
    heisenbergBondProj 2 0 1 (fun _ => false) (fun _ => false) ≠ 1 := by
  norm_num [heisenbergBondProj, pvbsBondProj, pvbsBondAmp]

-- 20. heisenbergOpenFourHam
theorem heisenbergOpenFourHam_aff :
    HasExactSpectralGap heisenbergOpenFourHam optimalFourSiteThreshold :=
  heisenbergOpenFour_hasExactSpectralGap

theorem heisenbergOpenFourHam_neg :
    heisenbergOpenFourHam (fun _ => false) (fun _ => false) ≠ 1 := by
  norm_num [heisenbergOpenFourHam, pvbsOpenFourHam, pvbsBondProj, pvbsBondAmp]

-- 21. heisenbergRingHam
theorem heisenbergRingHam_aff :
    (heisenbergRingHam 3).mulVec (heisenbergSpinWaveVec 3) =
      ((1 - Real.cos (2 * Real.pi / (3 : ℝ)) : ℝ) : ℂ) • heisenbergSpinWaveVec 3 :=
  (heisenbergRing_spinWave_eigenstate (m := 3) (by decide)).2.2.2.2.1

theorem heisenbergRingHam_neg : ¬ HasOperatorGap (heisenbergRingHam 3) 3 := by
  have h := (heisenbergRing_spinWave_eigenstate (m := 3) (by decide)).2.2.2.2.2 3
  apply h
  linarith [Real.neg_one_le_cos (2 * Real.pi / (3 : ℝ))]

-- 22. singleMagnonState
theorem singleMagnonState_aff : singleMagnonState 3 1 1 = true := by
  decide

theorem singleMagnonState_neg : singleMagnonState 3 1 0 ≠ true := by
  decide

-- 23. heisenbergSpinWaveVec
theorem heisenbergSpinWaveVec_aff :
    heisenbergSpinWaveVec 3 (fun _ => false) = 0 := by
  simp only [heisenbergSpinWaveVec]
  refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ?_
  have hx := congr_fun h x
  simp [singleMagnonState] at hx

theorem heisenbergSpinWaveVec_neg : heisenbergSpinWaveVec 3 ≠ 0 :=
  (heisenbergRing_spinWave_eigenstate (m := 3) (by decide)).2.2.1

-- 24. weightedConflictMatrix
theorem weightedConflictMatrix_aff :
    weightedConflictMatrix (fun a b : Fin 2 => a ≠ b) (fun _ _ => 3) 0 1 = 3 := by
  norm_num [weightedConflictMatrix]

theorem weightedConflictMatrix_neg :
    weightedConflictMatrix (fun a b : Fin 2 => a ≠ b) (fun _ _ => 3) 0 0 ≠ 3 := by
  norm_num [weightedConflictMatrix]

-- 25. graphAdjMatrix
theorem graphAdjMatrix_aff :
    graphAdjMatrix (fun a b : Fin 2 => a ≠ b) 0 1 = 1 := by
  norm_num [graphAdjMatrix]

theorem graphAdjMatrix_neg :
    graphAdjMatrix (fun a b : Fin 2 => a ≠ b) 0 0 ≠ 1 := by
  norm_num [graphAdjMatrix]

-- 26. IsLargestEigenvalue
private theorem k2_isLargestEigenvalue :
    IsLargestEigenvalue (graphAdjMatrix (fun a b : Fin 2 => a ≠ b)) 1 := by
  refine ⟨?_, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [graphAdjMatrix]
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, graphAdjMatrix]
  · let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else -1) else 0
    have hB : Bᴴ * B =
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - graphAdjMatrix (fun a b : Fin 2 => a ≠ b) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, graphAdjMatrix]
    rw [← hB]
    exact Matrix.posSemidef_conjTranspose_mul_self B

theorem isLargestEigenvalue_aff :
    IsLargestEigenvalue (graphAdjMatrix (fun a b : Fin 2 => a ≠ b)) 1 :=
  k2_isLargestEigenvalue

theorem isLargestEigenvalue_neg :
    ¬ IsLargestEigenvalue (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  rintro ⟨_, ⟨v, hne, heig⟩, _⟩
  simp at heig
  exact hne heig.symm

-- 27. maxDegreePairThreshold
theorem maxDegreePairThreshold_aff : maxDegreePairThreshold 3 = 3 / 4 :=
  heavyHex_threshold_lt_maxDegree.2

theorem maxDegreePairThreshold_neg : maxDegreePairThreshold 3 ≠ 2 / 3 := by
  rw [heavyHex_threshold_lt_maxDegree.2]
  norm_num

-- 28. sharesVertex
theorem sharesVertex_aff :
    sharesVertex (combSrc (N := 3)) (combDst (N := 3)) (Sum.inl 0) (Sum.inr 0) := by
  decide

theorem sharesVertex_neg :
    ¬ sharesVertex (combSrc (N := 3)) (combDst (N := 3)) (Sum.inr 0) (Sum.inr 1) := by
  decide

-- 29. CombVertex
theorem combVertex_aff : Fintype.card (CombVertex 3) = 6 := by
  decide

theorem combVertex_neg : Fintype.card (CombVertex 3) ≠ 3 := by
  decide

-- 30. CombBond
theorem combBond_aff : Fintype.card (CombBond 3) = 6 := by
  decide

theorem combBond_neg : Fintype.card (CombBond 3) ≠ 3 := by
  decide

-- 31. combSrc
theorem combSrc_aff : combSrc (Sum.inl (0 : Fin 3)) = (0, false) :=
  rfl

theorem combSrc_neg : combSrc (Sum.inr (0 : Fin 3)) ≠ (0, true) := by
  decide

-- 32. combDst
theorem combDst_aff : combDst (Sum.inr (0 : Fin 3)) = (0, true) :=
  rfl

theorem combDst_neg : combDst (Sum.inl (0 : Fin 3)) ≠ (0, true) := by
  decide

-- 33. LiebVertex
theorem liebVertex_aff : Fintype.card (LiebVertex 2 2) = 12 := by
  decide

theorem liebVertex_neg : Fintype.card (LiebVertex 2 2) ≠ 4 := by
  decide

-- 34. LiebBond
theorem liebBond_aff : Fintype.card (LiebBond 2 2) = 16 := by
  decide

theorem liebBond_neg : Fintype.card (LiebBond 2 2) ≠ 8 := by
  decide

-- 35. liebSrc
theorem liebSrc_aff : liebSrc ((0 : Fin 2), (0 : Fin 2), (0 : Fin 4)) = (0, 0, 0) := by
  decide

theorem liebSrc_neg : liebSrc ((0 : Fin 2), (0 : Fin 2), (1 : Fin 4)) ≠ (0, 0, 0) := by
  decide

-- 36. liebDst
theorem liebDst_aff : liebDst ((0 : Fin 2), (0 : Fin 2), (0 : Fin 4)) = (0, 0, 1) := by
  decide

theorem liebDst_neg : liebDst ((0 : Fin 2), (0 : Fin 2), (2 : Fin 4)) ≠ (0, 0, 1) := by
  decide

-- 37. HeavyHexVertex
theorem heavyHexVertex_aff : Fintype.card (HeavyHexVertex 2 2) = 20 := by
  decide

theorem heavyHexVertex_neg : Fintype.card (HeavyHexVertex 2 2) ≠ 10 := by
  decide

-- 38. HeavyHexBond
theorem heavyHexBond_aff : Fintype.card (HeavyHexBond 2 2) = 24 := by
  decide

theorem heavyHexBond_neg : Fintype.card (HeavyHexBond 2 2) ≠ 12 := by
  decide

-- 39. heavyHexSrc
theorem heavyHexSrc_aff :
    heavyHexSrc ((0 : Fin 2), (0 : Fin 2), (0 : Fin 6)) = (0, 0, 0) := by
  decide

theorem heavyHexSrc_neg :
    heavyHexSrc ((0 : Fin 2), (0 : Fin 2), (1 : Fin 6)) ≠ (0, 0, 0) := by
  decide

-- 40. heavyHexDst
theorem heavyHexDst_aff :
    heavyHexDst ((0 : Fin 2), (0 : Fin 2), (0 : Fin 6)) = (0, 0, 2) := by
  decide

theorem heavyHexDst_neg :
    heavyHexDst ((0 : Fin 2), (0 : Fin 2), (2 : Fin 6)) ≠ (0, 0, 2) := by
  decide

-- 41. QuditLatticeState
theorem quditLatticeState_aff : Fintype.card (QuditLatticeState (Fin 2) 3) = 9 := by
  decide

theorem quditLatticeState_neg : Fintype.card (QuditLatticeState (Fin 2) 3) ≠ 6 := by
  decide

-- 42. entangledExcitedBondProj
theorem entangledExcitedBondProj_aff :
    IsOrthoProj (entangledExcitedBondProj 3 (0 : Fin 2) 1) :=
  entangledExcitedBondProj_isOrthoProj (by decide) (by decide)

theorem entangledExcitedBondProj_neg :
    entangledExcitedBondProj 3 (0 : Fin 2) 1 (fun _ => 0) (fun _ => 0) ≠ 1 := by
  simp [entangledExcitedBondProj]

-- 43. entangledExcitedGraphHam
theorem entangledExcitedGraphHam_aff :
    HasOperatorGap
      (entangledExcitedGraphHam 5 heavyHexSrc (heavyHexDst (Lx := 2) (Ly := 2))) (1 / 4) :=
  (heavyHex_entangled_d5_gap_certificate (Lx := 2) (Ly := 2) (by decide) (by decide)).2.2.2

theorem entangledExcitedGraphHam_neg :
    entangledExcitedGraphHam 3 (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))
      (fun _ => 0) (fun _ => 0) ≠ 1 := by
  simp [entangledExcitedGraphHam, entangledExcitedBondProj]

/-! ## 2. Hypothesis-Satisfiability Witnesses for All 25 Binder-Bearing Compared Theorems -/

-- C01: periodic_ring_decomposition_eq
theorem periodic_ring_decomposition_eq_nonvacuous :
    ∃ (m : ℕ) (_ : NeZero m) (_ : 5 ≤ m)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : Fin m → Matrix idx idx ℂ) (_ : ∀ i : Fin m, IsOrthoProj (h i)), True := by
  refine ⟨5, inferInstance, le_rfl, SpinChainState 5, inferInstance, inferInstance,
    fun i => heisenbergBondProj 5 i (cycStep 1 i), ?_, trivial⟩
  exact (pvbsRing_isFrustrationFree (m := 5) (by decide) 1).1

-- C02: periodic_ring_decomposition_loewnerGe
theorem periodic_ring_decomposition_loewnerGe_nonvacuous :
    ∃ (m : ℕ) (_ : NeZero m) (_ : 5 ≤ m)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : Fin m → Matrix idx idx ℂ) (_ : ∀ i : Fin m, IsOrthoProj (h i))
      (_ : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i), True := by
  refine ⟨5, inferInstance, le_rfl, SpinChainState 5, inferInstance, inferInstance,
    fun i => heisenbergBondProj 5 i (cycStep 1 i),
    (pvbsRing_isFrustrationFree (m := 5) (by decide) 1).1,
    fun i j hij => pvbsRing_comm_of_cyclicDist_ge_two (m := 5) (by decide) 1 hij, trivial⟩

-- C03: periodic_ring_decomposition_five
theorem periodic_ring_decomposition_five_nonvacuous :
    ∃ (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : Fin 5 → Matrix idx idx ℂ) (_ : ∀ i : Fin 5, IsOrthoProj (h i)), True :=
  ⟨SpinChainState 5, inferInstance, inferInstance,
    fun i => heisenbergBondProj 5 i (cycStep 1 i),
    (pvbsRing_isFrustrationFree (m := 5) (by decide) 1).1, trivial⟩

-- C04: periodic_ring_four_wrap_identity
theorem periodic_ring_four_wrap_identity_nonvacuous :
    ∃ (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : Fin 4 → Matrix idx idx ℂ) (_ : ∀ i : Fin 4, IsOrthoProj (h i)), True :=
  ⟨SpinChainState 4, inferInstance, inferInstance,
    fun i => heisenbergBondProj 4 i (cycStep 1 i),
    periodic_ring_four_heisenberg_not_loewnerGe.1, trivial⟩

-- C07: fourSiteRationalCoeff_le_sharp
theorem fourSiteRationalCoeff_le_sharp_nonvacuous :
    ∃ (ε₄ : ℝ) (_ : optimalFourSiteThreshold < ε₄) (_ : ε₄ ≤ 1), True := by
  refine ⟨1 - 56 * Real.sqrt 2 / 113, pvbs_seven_eighths_open_four_exact_gap.2.1, ?_, trivial⟩
  linarith [pvbs_seven_eighths_open_four_exact_gap.2.2.1]

-- C08 & C09: optimal_four_site_local_sharp_bound & optimal_four_site_local_rational_bound
theorem optimal_four_site_local_bound_nonvacuous :
    ∃ (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h₁ h₂ h₃ : Matrix idx idx ℂ)
      (_ : IsOrthoProj h₁) (_ : IsOrthoProj h₂) (_ : IsOrthoProj h₃)
      (_ : h₁ * h₃ = h₃ * h₁)
      (ε₄ : ℝ) (_ : optimalFourSiteThreshold < ε₄) (_ : ε₄ ≤ 1)
      (_ : HasOperatorGap (h₁ + h₂ + h₃) ε₄), True := by
  refine ⟨SpinChainState 4, inferInstance, inferInstance,
    pvbsBondProj 4 (7 / 8) 0 1, pvbsBondProj 4 (7 / 8) 1 2, pvbsBondProj 4 (7 / 8) 2 3,
    pvbsBondProj_isOrthoProj (7 / 8) (by decide),
    pvbsBondProj_isOrthoProj (7 / 8) (by decide),
    pvbsBondProj_isOrthoProj (7 / 8) (by decide),
    pvbsBondProj_comm_of_disjoint (m := 4) (7 / 8) (7 / 8)
      (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 3) (by decide) (by decide) (by decide),
    1 - 56 * Real.sqrt 2 / 113,
    pvbs_seven_eighths_open_four_exact_gap.2.1,
    by linarith [pvbs_seven_eighths_open_four_exact_gap.2.2.1],
    pvbs_seven_eighths_open_four_exact_gap.1.2.1, trivial⟩

-- C10 & C11: optimal_four_site_ring_sharp_bound & optimal_four_site_ring_rational_bound
theorem optimal_four_site_ring_bound_nonvacuous :
    ∃ (m : ℕ) (_ : NeZero m) (_ : 5 ≤ m)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : Fin m → Matrix idx idx ℂ)
      (_ : ∀ i : Fin m, IsOrthoProj (h i))
      (_ : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i)
      (ε₄ : ℝ) (_ : optimalFourSiteThreshold < ε₄) (_ : ε₄ ≤ 1)
      (_ : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄), True := by
  have hex := pvbs_seven_eighths_open_four_exact_gap
  have hloc : ∀ i : Fin 5, HasOperatorGap
      (pvbsBondProj 5 (7 / 8) i (cycStep 1 i) +
        pvbsBondProj 5 (7 / 8) (cycStep 1 i) (cycStep 2 i) +
        pvbsBondProj 5 (7 / 8) (cycStep 2 i) (cycStep 3 i))
      (1 - 56 * Real.sqrt 2 / 113) := by
    intro i
    have hw := pvbsRing_three_bond_window_gap (m := 5) (by decide) (q := 7 / 8) (by norm_num) i
    have hnum : (1 - Real.sqrt 2 * (7 / 8) / (1 + (7 / 8 : ℝ) ^ 2)) =
        1 - 56 * Real.sqrt 2 / 113 := by ring
    rwa [hnum] at hw
  have hstep : ∀ i : Fin 5, cycStep 1 (cycStep 1 i) = cycStep 2 i ∧
      cycStep 1 (cycStep 2 i) = cycStep 3 i := by decide
  refine ⟨5, inferInstance, le_rfl, SpinChainState 5, inferInstance, inferInstance,
    fun i => pvbsBondProj 5 (7 / 8) i (cycStep 1 i),
    (pvbsRing_isFrustrationFree (m := 5) (by decide) (7 / 8)).1,
    fun i j hij => pvbsRing_comm_of_cyclicDist_ge_two (m := 5) (by decide) (7 / 8) hij,
    1 - 56 * Real.sqrt 2 / 113,
    hex.2.1,
    by linarith [hex.2.2.1],
    fun i => ?_, trivial⟩
  change HasOperatorGap
    (pvbsBondProj 5 (7 / 8) i (cycStep 1 i) +
      pvbsBondProj 5 (7 / 8) (cycStep 1 i) (cycStep 1 (cycStep 1 i)) +
      pvbsBondProj 5 (7 / 8) (cycStep 2 i) (cycStep 1 (cycStep 2 i)))
    (1 - 56 * Real.sqrt 2 / 113)
  rw [(hstep i).1, (hstep i).2]
  exact hloc i

-- C12 & C15: pvbsOpenFour_hasExactSpectralGap & heisenberg_four_site_threshold_tight
theorem pos_real_nonvacuous : ∃ (x : ℝ) (_ : 0 < x), True :=
  ⟨1, zero_lt_one, trivial⟩

-- C14 & C31: heisenbergRing_spinWave_eigenstate & comb_entangled_d5_gap_certificate
theorem ring_ge_three_nonvacuous : ∃ (m : ℕ) (_ : NeZero m) (_ : 3 ≤ m), True :=
  ⟨3, inferInstance, le_rfl, trivial⟩

-- C16: two_projector_one_square_identity
theorem two_projector_one_square_identity_nonvacuous :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℝ A)
      (P Q : A) (_ : P * P = P) (_ : Q * Q = Q) (_ _ : ℝ), True :=
  ⟨ℝ, inferInstance, inferInstance, 1, 0, mul_one 1, mul_zero 0, 1 / 2, 1, trivial⟩

-- C17: two_projector_weighted_posSemidef
theorem two_projector_weighted_posSemidef_nonvacuous :
    ∃ (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (P Q : Matrix idx idx ℂ) (_ : IsOrthoProj P) (_ : IsOrthoProj Q)
      (c t : ℝ) (_ : 0 ≤ c) (_ : c ≤ 1) (_ : 0 < t)
      (_ : HasOperatorGap (P + Q) (1 - c)), True := by
  have hex := entangledExcited_incident_hasExactSpectralGap
    (V := CombVertex 3) (E := CombBond 3) (d := 5) (by decide)
    combSrc (combDst (N := 3)) (by decide) (by decide)
    (e := Sum.inl 0) (e' := Sum.inr 0) (by decide)
  have hc : (1 - 1 / (((5 : ℕ) : ℝ) - 1)) = 1 - (1 / 4 : ℝ) := by norm_num
  rw [hc] at hex
  exact ⟨QuditLatticeState (CombVertex 3) 5, inferInstance, inferInstance,
    entangledExcitedBondProj 5 (combSrc (Sum.inl (0 : Fin 3))) (combDst (Sum.inl (0 : Fin 3))),
    entangledExcitedBondProj 5 (combSrc (Sum.inr (0 : Fin 3))) (combDst (Sum.inr (0 : Fin 3))),
    entangledExcitedBondProj_isOrthoProj (by decide) (by decide),
    entangledExcitedBondProj_isOrthoProj (by decide) (by decide),
    1 / 4, 2, by norm_num, by norm_num, by norm_num, hex.2.1, trivial⟩

-- C18: collatz_wielandt_conflict_gap
theorem collatz_wielandt_conflict_gap_nonvacuous :
    ∃ (E idx : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Fintype idx) (_ : DecidableEq idx)
      (adj : E → E → Prop) (_ : DecidableRel adj)
      (_ : ∀ e : E, ¬ adj e e) (_ : ∀ e e' : E, adj e e' → adj e' e)
      (h : E → Matrix idx idx ℂ) (_ : ∀ e : E, IsOrthoProj (h e))
      (_ : ∀ e e' : E, e ≠ e' → ¬ adj e e' → h e * h e' = h e' * h e)
      (c : E → E → ℝ)
      (_ : ∀ e e' : E, adj e e' →
        0 ≤ c e e' ∧ c e e' ≤ 1 ∧ c e e' = c e' e ∧ HasOperatorGap (h e + h e') (1 - c e e'))
      (w : E → ℝ) (_ : ∀ e : E, 0 < w e)
      (ρ : ℝ) (_ : ∀ e : E, ((weightedConflictMatrix adj c).mulVec w) e ≤ ρ * w e), True := by
  have hgram := gram_conflict_graph_tightness
    (E := Fin 2) (fun a b : Fin 2 => a ≠ b) (by decide) (by decide) ⟨0, 1, by decide⟩
    k2_isLargestEigenvalue (c := 1 / 2) (by norm_num) (by norm_num)
  rcases hgram.2 with ⟨P, hff, _, hzero, hpair, _⟩
  refine ⟨Fin 2, Option (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    fun a b => a ≠ b, inferInstance, by decide, by decide,
    P, hff.1, fun e e' hne hna => absurd hne hna,
    fun _ _ => 1 / 2,
    fun e e' hadj => ⟨by norm_num, by norm_num, rfl, (hpair e e' hadj).2.1⟩,
    fun _ => 1, fun _ => zero_lt_one, 1 / 2, fun e => ?_, trivial⟩
  fin_cases e <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, weightedConflictMatrix]

-- C19: collatz_wielandt_spectral_gap
theorem collatz_wielandt_spectral_gap_nonvacuous :
    ∃ (E idx : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Fintype idx) (_ : DecidableEq idx)
      (adj : E → E → Prop) (_ : DecidableRel adj)
      (_ : ∀ e : E, ¬ adj e e) (_ : ∀ e e' : E, adj e e' → adj e' e)
      (h : E → Matrix idx idx ℂ) (_ : ∀ e : E, IsOrthoProj (h e))
      (_ : ∀ e e' : E, e ≠ e' → ¬ adj e e' → h e * h e' = h e' * h e)
      (c : E → E → ℝ)
      (_ : ∀ e e' : E, adj e e' →
        0 ≤ c e e' ∧ c e e' ≤ 1 ∧ c e e' = c e' e ∧ HasOperatorGap (h e + h e') (1 - c e e'))
      (ρ : ℝ) (_ : 0 ≤ ρ)
      (_ : (ρ • (1 : Matrix E E ℝ) - weightedConflictMatrix adj c).PosSemidef), True := by
  have hgram := gram_conflict_graph_tightness
    (E := Fin 2) (fun a b : Fin 2 => a ≠ b) (by decide) (by decide) ⟨0, 1, by decide⟩
    k2_isLargestEigenvalue (c := 1 / 2) (by norm_num) (by norm_num)
  rcases hgram.2 with ⟨P, hff, _, _, hpair, _⟩
  refine ⟨Fin 2, Option (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    fun a b => a ≠ b, inferInstance, by decide, by decide,
    P, hff.1, fun e e' hne hna => absurd hne hna,
    fun _ _ => 1 / 2,
    fun e e' hadj => ⟨by norm_num, by norm_num, rfl, (hpair e e' hadj).2.1⟩,
    1 / 2, by norm_num, ?_, trivial⟩
  have hmat : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      weightedConflictMatrix (fun a b : Fin 2 => a ≠ b) (fun _ _ => 1 / 2)) =
      (1 / 2 : ℝ) • ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        graphAdjMatrix (fun a b : Fin 2 => a ≠ b)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weightedConflictMatrix, graphAdjMatrix]
  rw [hmat]
  exact k2_isLargestEigenvalue.2.2.smul (by norm_num)

-- C23: lieb_conflict_gap_bound
theorem lieb_conflict_gap_bound_nonvacuous :
    ∃ (Lx Ly : ℕ) (_ : NeZero Lx) (_ : NeZero Ly) (_ : 2 ≤ Lx) (_ : 2 ≤ Ly)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : LiebBond Lx Ly → Matrix idx idx ℂ)
      (_ : ∀ b : LiebBond Lx Ly, IsOrthoProj (h b))
      (_ : ∀ b b' : LiebBond Lx Ly, b ≠ b' →
        ¬ sharesVertex liebSrc liebDst b b' → h b * h b' = h b' * h b)
      (γ₂ : ℝ) (_ : 0 ≤ γ₂) (_ : γ₂ ≤ 1)
      (_ : ∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
        HasOperatorGap (h b + h b') γ₂), True := by
  have hcert := lieb_entangled_d6_gap_certificate (Lx := 2) (Ly := 2) (by decide) (by decide)
  refine ⟨2, 2, inferInstance, inferInstance, le_rfl, le_rfl,
    QuditLatticeState (LiebVertex 2 2) 6, inferInstance, inferInstance,
    fun b => entangledExcitedBondProj 6 (liebSrc b) (liebDst b),
    hcert.1.1,
    fun b b' hne hns => entangledExcited_comm_of_not_sharesVertex (d := 6)
      liebSrc (liebDst (Lx := 2) (Ly := 2)) (by decide) hne hns,
    4 / 5, by norm_num, by norm_num,
    fun b b' hadj => (hcert.2.1 b b' hadj).2.1, trivial⟩

-- C24: heavyHex_conflict_gap_bound
theorem heavyHex_conflict_gap_bound_nonvacuous :
    ∃ (Lx Ly : ℕ) (_ : NeZero Lx) (_ : NeZero Ly) (_ : 2 ≤ Lx) (_ : 2 ≤ Ly)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : HeavyHexBond Lx Ly → Matrix idx idx ℂ)
      (_ : ∀ b : HeavyHexBond Lx Ly, IsOrthoProj (h b))
      (_ : ∀ b b' : HeavyHexBond Lx Ly, b ≠ b' →
        ¬ sharesVertex heavyHexSrc heavyHexDst b b' → h b * h b' = h b' * h b)
      (γ₂ : ℝ) (_ : 0 ≤ γ₂) (_ : γ₂ ≤ 1)
      (_ : ∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
        HasOperatorGap (h b + h b') γ₂), True := by
  have hcert := heavyHex_entangled_d5_gap_certificate (Lx := 2) (Ly := 2) (by decide) (by decide)
  refine ⟨2, 2, inferInstance, inferInstance, le_rfl, le_rfl,
    QuditLatticeState (HeavyHexVertex 2 2) 5, inferInstance, inferInstance,
    fun b => entangledExcitedBondProj 5 (heavyHexSrc b) (heavyHexDst b),
    hcert.1.1,
    fun b b' hne hns => entangledExcited_comm_of_not_sharesVertex (d := 5)
      heavyHexSrc (heavyHexDst (Lx := 2) (Ly := 2)) (by decide) hne hns,
    3 / 4, by norm_num, by norm_num,
    fun b b' hadj => (hcert.2.1 b b' hadj).2.1, trivial⟩

-- C25: comb_conflict_gap_bound
theorem comb_conflict_gap_bound_nonvacuous :
    ∃ (N : ℕ) (_ : NeZero N) (_ : 3 ≤ N)
      (idx : Type) (_ : Fintype idx) (_ : DecidableEq idx)
      (h : CombBond N → Matrix idx idx ℂ)
      (_ : ∀ b : CombBond N, IsOrthoProj (h b))
      (_ : ∀ b b' : CombBond N, b ≠ b' →
        ¬ sharesVertex combSrc (combDst (N := N)) b b' → h b * h b' = h b' * h b)
      (γ₂ : ℝ) (_ : 0 ≤ γ₂) (_ : γ₂ ≤ 1)
      (_ : ∀ b b' : CombBond N, sharesVertex combSrc (combDst (N := N)) b b' →
        HasOperatorGap (h b + h b') γ₂), True := by
  have hcert := comb_entangled_d5_gap_certificate (N := 3) (by decide)
  refine ⟨3, inferInstance, le_rfl,
    QuditLatticeState (CombVertex 3) 5, inferInstance, inferInstance,
    fun b => entangledExcitedBondProj 5 (combSrc b) (combDst b),
    hcert.1.1,
    fun b b' hne hns => entangledExcited_comm_of_not_sharesVertex (d := 5)
      combSrc (combDst (N := 3)) (by decide) hne hns,
    3 / 4, by norm_num, by norm_num,
    fun b b' hadj => (hcert.2.1 b b' hadj).2.1, trivial⟩

-- C26: gram_conflict_graph_tightness
theorem gram_conflict_graph_tightness_nonvacuous :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E)
      (adj : E → E → Prop) (_ : DecidableRel adj)
      (_ : ∀ e : E, ¬ adj e e) (_ : ∀ e e' : E, adj e e' → adj e' e)
      (_ : ∃ e₁ e₂ : E, adj e₁ e₂)
      (μ : ℝ) (_ : IsLargestEigenvalue (graphAdjMatrix adj) μ)
      (c : ℝ) (_ : 0 < c) (_ : c < 1 / μ), True :=
  ⟨Fin 2, inferInstance, inferInstance, fun a b => a ≠ b, inferInstance,
    by decide, by decide, ⟨0, 1, by decide⟩, 1, k2_isLargestEigenvalue,
    1 / 2, by norm_num, by norm_num, trivial⟩

-- C28: pvbs_seven_eighths_ring_gap_certificate
theorem pvbs_seven_eighths_ring_gap_certificate_nonvacuous :
    ∃ (m : ℕ) (_ : NeZero m) (_ : 5 ≤ m), True :=
  ⟨5, inferInstance, le_rfl, trivial⟩

-- C29: entangledExcited_incident_hasExactSpectralGap
theorem entangledExcited_incident_hasExactSpectralGap_nonvacuous :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
      (d : ℕ) (_ : 3 ≤ d)
      (src dst : E → V)
      (_ : ∀ e : E, src e ≠ dst e)
      (_ : ∀ e e' : E,
        (src e = src e' ∧ dst e = dst e') ∨ (src e = dst e' ∧ dst e = src e') → e = e')
      (e e' : E) (_ : sharesVertex src dst e e'), True :=
  ⟨CombVertex 3, CombBond 3, inferInstance, inferInstance, 3, le_rfl,
    combSrc, combDst (N := 3), by decide, by decide,
    Sum.inl 0, Sum.inr 0, by decide, trivial⟩

-- C30 & C32: heavyHex_entangled_d5_gap_certificate & lieb_entangled_d6_gap_certificate
theorem torus_two_by_two_nonvacuous :
    ∃ (Lx Ly : ℕ) (_ : NeZero Lx) (_ : NeZero Ly) (_ : 2 ≤ Lx) (_ : 2 ≤ Ly), True :=
  ⟨2, 2, inferInstance, inferInstance, le_rfl, le_rfl, trivial⟩

end FrustrationFreeGaps.Sanity
