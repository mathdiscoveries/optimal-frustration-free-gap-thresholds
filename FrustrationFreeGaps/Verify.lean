/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FrustrationFreeGaps

/-!
# Pure-Kernel Axiom & Type Verification for `FrustrationFreeGaps`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Type-checks 132 public library declarations from six library modules via `#check @...` and
requests `#print axioms ...` reports for 124 of them (the other eight are type abbreviations).
-/

-- === FrustrationFreeGaps.Defs (45 declarations) ===
#check @FrustrationFreeGaps.IsOrthoProj
#print axioms FrustrationFreeGaps.IsOrthoProj
#check @FrustrationFreeGaps.symmAnticomm
#print axioms FrustrationFreeGaps.symmAnticomm
#check @FrustrationFreeGaps.loewnerGe
#print axioms FrustrationFreeGaps.loewnerGe
#check @FrustrationFreeGaps.HasOperatorGap
#print axioms FrustrationFreeGaps.HasOperatorGap
#check @FrustrationFreeGaps.IsFrustrationFree
#print axioms FrustrationFreeGaps.IsFrustrationFree
#check @FrustrationFreeGaps.HasExactSpectralGap
#print axioms FrustrationFreeGaps.HasExactSpectralGap
#check @FrustrationFreeGaps.cycStep
#print axioms FrustrationFreeGaps.cycStep
#check @FrustrationFreeGaps.cyclicDist
#print axioms FrustrationFreeGaps.cyclicDist
#check @FrustrationFreeGaps.taperedTripleOp
#print axioms FrustrationFreeGaps.taperedTripleOp
#check @FrustrationFreeGaps.periodicRingHam
#print axioms FrustrationFreeGaps.periodicRingHam
#check @FrustrationFreeGaps.optimalFourSiteThreshold
#print axioms FrustrationFreeGaps.optimalFourSiteThreshold
#check @FrustrationFreeGaps.fourSiteSharpCoeff
#print axioms FrustrationFreeGaps.fourSiteSharpCoeff
#check @FrustrationFreeGaps.fourSiteRationalCoeff
#print axioms FrustrationFreeGaps.fourSiteRationalCoeff
#check @FrustrationFreeGaps.SpinChainState
#check @FrustrationFreeGaps.pvbsBondAmp
#print axioms FrustrationFreeGaps.pvbsBondAmp
#check @FrustrationFreeGaps.pvbsBondProj
#print axioms FrustrationFreeGaps.pvbsBondProj
#check @FrustrationFreeGaps.pvbsOpenFourHam
#print axioms FrustrationFreeGaps.pvbsOpenFourHam
#check @FrustrationFreeGaps.pvbsRingHam
#print axioms FrustrationFreeGaps.pvbsRingHam
#check @FrustrationFreeGaps.heisenbergBondProj
#print axioms FrustrationFreeGaps.heisenbergBondProj
#check @FrustrationFreeGaps.heisenbergOpenFourHam
#print axioms FrustrationFreeGaps.heisenbergOpenFourHam
#check @FrustrationFreeGaps.heisenbergRingHam
#print axioms FrustrationFreeGaps.heisenbergRingHam
#check @FrustrationFreeGaps.singleMagnonState
#print axioms FrustrationFreeGaps.singleMagnonState
#check @FrustrationFreeGaps.heisenbergSpinWaveVec
#print axioms FrustrationFreeGaps.heisenbergSpinWaveVec
#check @FrustrationFreeGaps.weightedConflictMatrix
#print axioms FrustrationFreeGaps.weightedConflictMatrix
#check @FrustrationFreeGaps.graphAdjMatrix
#print axioms FrustrationFreeGaps.graphAdjMatrix
#check @FrustrationFreeGaps.IsLargestEigenvalue
#print axioms FrustrationFreeGaps.IsLargestEigenvalue
#check @FrustrationFreeGaps.maxDegreePairThreshold
#print axioms FrustrationFreeGaps.maxDegreePairThreshold
#check @FrustrationFreeGaps.sharesVertex
#print axioms FrustrationFreeGaps.sharesVertex
#check @FrustrationFreeGaps.instDecidableRelSharesVertex
#print axioms FrustrationFreeGaps.instDecidableRelSharesVertex
#check @FrustrationFreeGaps.CombVertex
#check @FrustrationFreeGaps.CombBond
#check @FrustrationFreeGaps.combSrc
#print axioms FrustrationFreeGaps.combSrc
#check @FrustrationFreeGaps.combDst
#print axioms FrustrationFreeGaps.combDst
#check @FrustrationFreeGaps.combPerronWeight
#print axioms FrustrationFreeGaps.combPerronWeight
#check @FrustrationFreeGaps.LiebVertex
#check @FrustrationFreeGaps.LiebBond
#check @FrustrationFreeGaps.liebSrc
#print axioms FrustrationFreeGaps.liebSrc
#check @FrustrationFreeGaps.liebDst
#print axioms FrustrationFreeGaps.liebDst
#check @FrustrationFreeGaps.HeavyHexVertex
#check @FrustrationFreeGaps.HeavyHexBond
#check @FrustrationFreeGaps.heavyHexSrc
#print axioms FrustrationFreeGaps.heavyHexSrc
#check @FrustrationFreeGaps.heavyHexDst
#print axioms FrustrationFreeGaps.heavyHexDst
#check @FrustrationFreeGaps.QuditLatticeState
#check @FrustrationFreeGaps.entangledExcitedBondProj
#print axioms FrustrationFreeGaps.entangledExcitedBondProj
#check @FrustrationFreeGaps.entangledExcitedGraphHam
#print axioms FrustrationFreeGaps.entangledExcitedGraphHam

-- === FrustrationFreeGaps.RingDecomposition (34 declarations) ===
#check @FrustrationFreeGaps.IsOrthoProj.isHermitian
#print axioms FrustrationFreeGaps.IsOrthoProj.isHermitian
#check @FrustrationFreeGaps.IsOrthoProj.mul_self
#print axioms FrustrationFreeGaps.IsOrthoProj.mul_self
#check @FrustrationFreeGaps.IsOrthoProj.conjTranspose_eq
#print axioms FrustrationFreeGaps.IsOrthoProj.conjTranspose_eq
#check @FrustrationFreeGaps.IsOrthoProj.posSemidef
#print axioms FrustrationFreeGaps.IsOrthoProj.posSemidef
#check @FrustrationFreeGaps.IsOrthoProj.posSemidef_mul_of_comm
#print axioms FrustrationFreeGaps.IsOrthoProj.posSemidef_mul_of_comm
#check @FrustrationFreeGaps.posSemidef_complex_smul
#print axioms FrustrationFreeGaps.posSemidef_complex_smul
#check @FrustrationFreeGaps.posSemidef_congruence
#print axioms FrustrationFreeGaps.posSemidef_congruence
#check @FrustrationFreeGaps.loewnerGe_refl
#print axioms FrustrationFreeGaps.loewnerGe_refl
#check @FrustrationFreeGaps.loewnerGe_trans
#print axioms FrustrationFreeGaps.loewnerGe_trans
#check @FrustrationFreeGaps.loewnerGe_of_eq
#print axioms FrustrationFreeGaps.loewnerGe_of_eq
#check @FrustrationFreeGaps.loewnerGe_add
#print axioms FrustrationFreeGaps.loewnerGe_add
#check @FrustrationFreeGaps.loewnerGe_sum
#print axioms FrustrationFreeGaps.loewnerGe_sum
#check @FrustrationFreeGaps.loewnerGe_smul_of_le
#print axioms FrustrationFreeGaps.loewnerGe_smul_of_le
#check @FrustrationFreeGaps.hasOperatorGap_mono
#print axioms FrustrationFreeGaps.hasOperatorGap_mono
#check @FrustrationFreeGaps.symmAnticomm_comm
#print axioms FrustrationFreeGaps.symmAnticomm_comm
#check @FrustrationFreeGaps.re_star_dotProduct_self_pos
#print axioms FrustrationFreeGaps.re_star_dotProduct_self_pos
#check @FrustrationFreeGaps.eigenvalue_ge_of_hasOperatorGap
#print axioms FrustrationFreeGaps.eigenvalue_ge_of_hasOperatorGap
#check @FrustrationFreeGaps.not_hasOperatorGap_of_eigenvalue_lt
#print axioms FrustrationFreeGaps.not_hasOperatorGap_of_eigenvalue_lt
#check @FrustrationFreeGaps.orthog_ker_of_eigenvalue_ne_zero
#print axioms FrustrationFreeGaps.orthog_ker_of_eigenvalue_ne_zero
#check @FrustrationFreeGaps.cycStep_zero
#print axioms FrustrationFreeGaps.cycStep_zero
#check @FrustrationFreeGaps.cycStep_add
#print axioms FrustrationFreeGaps.cycStep_add
#check @FrustrationFreeGaps.cycStep_bijective
#print axioms FrustrationFreeGaps.cycStep_bijective
#check @FrustrationFreeGaps.sum_cycStep
#print axioms FrustrationFreeGaps.sum_cycStep
#check @FrustrationFreeGaps.cyclicDist_symm
#print axioms FrustrationFreeGaps.cyclicDist_symm
#check @FrustrationFreeGaps.cyclicDist_eq_zero_iff
#print axioms FrustrationFreeGaps.cyclicDist_eq_zero_iff
#check @FrustrationFreeGaps.cyclicDist_eq_one_iff
#print axioms FrustrationFreeGaps.cyclicDist_eq_one_iff
#check @FrustrationFreeGaps.not_both_cycStep_one
#print axioms FrustrationFreeGaps.not_both_cycStep_one
#check @FrustrationFreeGaps.cyclicDist_eq_two_iff
#print axioms FrustrationFreeGaps.cyclicDist_eq_two_iff
#check @FrustrationFreeGaps.not_both_cycStep_two
#print axioms FrustrationFreeGaps.not_both_cycStep_two
#check @FrustrationFreeGaps.sum_taperedTripleOp_eq
#print axioms FrustrationFreeGaps.sum_taperedTripleOp_eq
#check @FrustrationFreeGaps.periodic_ring_decomposition_eq
#print axioms FrustrationFreeGaps.periodic_ring_decomposition_eq
#check @FrustrationFreeGaps.periodic_ring_decomposition_loewnerGe
#print axioms FrustrationFreeGaps.periodic_ring_decomposition_loewnerGe
#check @FrustrationFreeGaps.periodic_ring_decomposition_five
#print axioms FrustrationFreeGaps.periodic_ring_decomposition_five
#check @FrustrationFreeGaps.periodic_ring_four_wrap_identity
#print axioms FrustrationFreeGaps.periodic_ring_four_wrap_identity

-- === FrustrationFreeGaps.FourSiteOptimal (7 declarations) ===
#check @FrustrationFreeGaps.optimal_four_site_threshold_lt_gosset_mozgunov
#print axioms FrustrationFreeGaps.optimal_four_site_threshold_lt_gosset_mozgunov
#check @FrustrationFreeGaps.fourSiteRationalCoeff_le_sharp
#print axioms FrustrationFreeGaps.fourSiteRationalCoeff_le_sharp
#check @FrustrationFreeGaps.comm_proj_idempotents
#print axioms FrustrationFreeGaps.comm_proj_idempotents
#check @FrustrationFreeGaps.optimal_four_site_local_sharp_bound
#print axioms FrustrationFreeGaps.optimal_four_site_local_sharp_bound
#check @FrustrationFreeGaps.optimal_four_site_local_rational_bound
#print axioms FrustrationFreeGaps.optimal_four_site_local_rational_bound
#check @FrustrationFreeGaps.optimal_four_site_ring_sharp_bound
#print axioms FrustrationFreeGaps.optimal_four_site_ring_sharp_bound
#check @FrustrationFreeGaps.optimal_four_site_ring_rational_bound
#print axioms FrustrationFreeGaps.optimal_four_site_ring_rational_bound

-- === FrustrationFreeGaps.HeisenbergTightness (16 declarations) ===
#check @FrustrationFreeGaps.pvbsKet
#print axioms FrustrationFreeGaps.pvbsKet
#check @FrustrationFreeGaps.setTwoBits
#print axioms FrustrationFreeGaps.setTwoBits
#check @FrustrationFreeGaps.pvbsBondProj_mul_apply
#print axioms FrustrationFreeGaps.pvbsBondProj_mul_apply
#check @FrustrationFreeGaps.mul_pvbsBondProj_apply
#print axioms FrustrationFreeGaps.mul_pvbsBondProj_apply
#check @FrustrationFreeGaps.pvbsBondProj_mulVec_apply
#print axioms FrustrationFreeGaps.pvbsBondProj_mulVec_apply
#check @FrustrationFreeGaps.pvbsBondProj_isOrthoProj
#print axioms FrustrationFreeGaps.pvbsBondProj_isOrthoProj
#check @FrustrationFreeGaps.pvbsBondProj_comm_of_disjoint
#print axioms FrustrationFreeGaps.pvbsBondProj_comm_of_disjoint
#check @FrustrationFreeGaps.pvbsBondProj_mulVec_ferro
#print axioms FrustrationFreeGaps.pvbsBondProj_mulVec_ferro
#check @FrustrationFreeGaps.pvbsRing_isFrustrationFree
#print axioms FrustrationFreeGaps.pvbsRing_isFrustrationFree
#check @FrustrationFreeGaps.pvbsRing_comm_of_cyclicDist_ge_two
#print axioms FrustrationFreeGaps.pvbsRing_comm_of_cyclicDist_ge_two
#check @FrustrationFreeGaps.pvbsOpenFour_hasExactSpectralGap
#print axioms FrustrationFreeGaps.pvbsOpenFour_hasExactSpectralGap
#check @FrustrationFreeGaps.periodic_ring_four_heisenberg_not_loewnerGe
#print axioms FrustrationFreeGaps.periodic_ring_four_heisenberg_not_loewnerGe
#check @FrustrationFreeGaps.heisenbergOpenFour_hasExactSpectralGap
#print axioms FrustrationFreeGaps.heisenbergOpenFour_hasExactSpectralGap
#check @FrustrationFreeGaps.heisenbergRing_spinWave_eigenstate
#print axioms FrustrationFreeGaps.heisenbergRing_spinWave_eigenstate
#check @FrustrationFreeGaps.pvbsRing_three_bond_window_gap
#print axioms FrustrationFreeGaps.pvbsRing_three_bond_window_gap
#check @FrustrationFreeGaps.heisenberg_four_site_threshold_tight
#print axioms FrustrationFreeGaps.heisenberg_four_site_threshold_tight

-- === FrustrationFreeGaps.TwoProjectorAndGraph (17 declarations) ===
#check @FrustrationFreeGaps.two_projector_one_square_identity
#print axioms FrustrationFreeGaps.two_projector_one_square_identity
#check @FrustrationFreeGaps.two_projector_weighted_posSemidef
#print axioms FrustrationFreeGaps.two_projector_weighted_posSemidef
#check @FrustrationFreeGaps.collatz_wielandt_conflict_gap
#print axioms FrustrationFreeGaps.collatz_wielandt_conflict_gap
#check @FrustrationFreeGaps.exists_largestEigenvalue_of_isHermitian
#print axioms FrustrationFreeGaps.exists_largestEigenvalue_of_isHermitian
#check @FrustrationFreeGaps.collatz_wielandt_spectral_gap
#print axioms FrustrationFreeGaps.collatz_wielandt_spectral_gap
#check @FrustrationFreeGaps.lieb_threshold_lt_maxDegree
#print axioms FrustrationFreeGaps.lieb_threshold_lt_maxDegree
#check @FrustrationFreeGaps.heavyHex_threshold_lt_maxDegree
#print axioms FrustrationFreeGaps.heavyHex_threshold_lt_maxDegree
#check @FrustrationFreeGaps.comb_threshold_lt_maxDegree
#print axioms FrustrationFreeGaps.comb_threshold_lt_maxDegree
#check @FrustrationFreeGaps.sharesVertex_irrefl
#print axioms FrustrationFreeGaps.sharesVertex_irrefl
#check @FrustrationFreeGaps.sharesVertex_symm
#print axioms FrustrationFreeGaps.sharesVertex_symm
#check @FrustrationFreeGaps.lieb_conflict_degree
#print axioms FrustrationFreeGaps.lieb_conflict_degree
#check @FrustrationFreeGaps.heavyHex_conflict_degree
#print axioms FrustrationFreeGaps.heavyHex_conflict_degree
#check @FrustrationFreeGaps.comb_perron_row_sum
#print axioms FrustrationFreeGaps.comb_perron_row_sum
#check @FrustrationFreeGaps.lieb_conflict_gap_bound
#print axioms FrustrationFreeGaps.lieb_conflict_gap_bound
#check @FrustrationFreeGaps.heavyHex_conflict_gap_bound
#print axioms FrustrationFreeGaps.heavyHex_conflict_gap_bound
#check @FrustrationFreeGaps.comb_conflict_gap_bound
#print axioms FrustrationFreeGaps.comb_conflict_gap_bound
#check @FrustrationFreeGaps.gram_conflict_graph_tightness
#print axioms FrustrationFreeGaps.gram_conflict_graph_tightness

-- === FrustrationFreeGaps.PhysicalModels (13 declarations) ===
#check @FrustrationFreeGaps.pvbs_seven_eighths_open_four_exact_gap
#print axioms FrustrationFreeGaps.pvbs_seven_eighths_open_four_exact_gap
#check @FrustrationFreeGaps.pvbs_seven_eighths_ring_gap_certificate
#print axioms FrustrationFreeGaps.pvbs_seven_eighths_ring_gap_certificate
#check @FrustrationFreeGaps.setTwoQudits
#print axioms FrustrationFreeGaps.setTwoQudits
#check @FrustrationFreeGaps.entangledExcitedBondProj_symm
#print axioms FrustrationFreeGaps.entangledExcitedBondProj_symm
#check @FrustrationFreeGaps.entangledExcitedBondProj_isOrthoProj
#print axioms FrustrationFreeGaps.entangledExcitedBondProj_isOrthoProj
#check @FrustrationFreeGaps.entangledExcitedBondProj_comm_of_disjoint
#print axioms FrustrationFreeGaps.entangledExcitedBondProj_comm_of_disjoint
#check @FrustrationFreeGaps.entangledExcitedGraph_isFrustrationFree
#print axioms FrustrationFreeGaps.entangledExcitedGraph_isFrustrationFree
#check @FrustrationFreeGaps.entangledExcited_vee_hasExactSpectralGap
#print axioms FrustrationFreeGaps.entangledExcited_vee_hasExactSpectralGap
#check @FrustrationFreeGaps.entangledExcited_incident_hasExactSpectralGap
#print axioms FrustrationFreeGaps.entangledExcited_incident_hasExactSpectralGap
#check @FrustrationFreeGaps.entangledExcited_comm_of_not_sharesVertex
#print axioms FrustrationFreeGaps.entangledExcited_comm_of_not_sharesVertex
#check @FrustrationFreeGaps.heavyHex_entangled_d5_gap_certificate
#print axioms FrustrationFreeGaps.heavyHex_entangled_d5_gap_certificate
#check @FrustrationFreeGaps.comb_entangled_d5_gap_certificate
#print axioms FrustrationFreeGaps.comb_entangled_d5_gap_certificate
#check @FrustrationFreeGaps.lieb_entangled_d6_gap_certificate
#print axioms FrustrationFreeGaps.lieb_entangled_d6_gap_certificate
