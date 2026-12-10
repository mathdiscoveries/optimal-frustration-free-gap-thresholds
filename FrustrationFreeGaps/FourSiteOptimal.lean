/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FrustrationFreeGaps.Defs
public import FrustrationFreeGaps.RingDecomposition

import Mathlib.Tactic

/-!
# Theorem 2: Optimal Four-Site Threshold `1 - 1/√2` via Rational SOS Congruence (`FrustrationFreeGaps.FourSiteOptimal`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
1. Strict comparison `1 - 1/√2 < 3/10 < 1/3` against Gosset–Mozgunov (2016) and Knabe (1988).
2. Exact 4-term rational noncommutative congruence + sum-of-squares certificate in the spectral
   idempotent basis `{E₀, E₁, E₂}` of `P = h₁ + h₃` for `ε₄ ∈ (1 - 1/√2, 1)` (where `1 - ε₄ > 0`),
   combined with a separate three-term identity `M(h₁, h₂, h₃) - (1/4) H₄ = (1/2)(H₄^2 - H₄) + E₂ᴴ E₂ + (1/4) h₂ᴴ h₂`
   at the endpoint `ε₄ = 1`, proving `M(h₁, h₂, h₃) ⪰ c*(ε₄) H₄ ⪰ c_rat(ε₄) H₄` for all
   `ε₄ ∈ (1 - 1/√2, 1]`.
3. Translation-free global periodic ring gap bounds (`m ≥ 5`):
   `(H_m^∘)^2 ⪰ ((9 - 3√(16(1 - ε₄)^2 + 1))/8) H_m^∘ ⪰ (1/2 - (1 - ε₄)^2) H_m^∘`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Scalar Threshold and Multiplier Inequalities -/

/-- **Threshold Comparison:** `t_4^* = 1 - 1/√2 < 3/10 < 1/3`, strictly lowering both
Gosset–Mozgunov's `n = 4` threshold `3/10` and Knabe's `n = 4` threshold `1/3`. -/
theorem optimal_four_site_threshold_lt_gosset_mozgunov :
    optimalFourSiteThreshold < (3 : ℝ) / 10 ∧ (3 : ℝ) / 10 < 1 / 3 := by
  constructor
  · unfold optimalFourSiteThreshold
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : Real.sqrt 2 < (10 : ℝ) / 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv : (7 : ℝ) / 10 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hsqrt2_pos]
      linarith
    linarith
  · norm_num

private theorem s_bounds_of_eps4 {ε₄ : ℝ}
    (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1) :
    0 ≤ 1 - ε₄ ∧ (1 - ε₄) ^ 2 < 1 / 2 ∧ 1 - ε₄ < 1 := by
  unfold optimalFourSiteThreshold at hlo
  have hs_nonneg : 0 ≤ 1 - ε₄ := by linarith
  have hs_lt : 1 - ε₄ < 1 / Real.sqrt 2 := by linarith
  have hsq : (1 - ε₄) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ hs_lt hs_nonneg (by decide)
  have hsq_val : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq_val] at hsq
  have hs_lt_one : 1 - ε₄ < 1 := by nlinarith
  exact ⟨hs_nonneg, hsq, hs_lt_one⟩

/-- Positivity and comparison `0 < c_rat(ε₄) ≤ c*(ε₄) ≤ 1/4` across `ε₄ ∈ (1 - 1/√2, 1]`. -/
theorem fourSiteRationalCoeff_le_sharp {ε₄ : ℝ}
    (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1) :
    0 < fourSiteRationalCoeff ε₄ ∧
      fourSiteRationalCoeff ε₄ ≤ fourSiteSharpCoeff ε₄ ∧
      fourSiteSharpCoeff ε₄ ≤ 1 / 4 := by
  obtain ⟨hs0, hsq, _⟩ := s_bounds_of_eps4 hlo hhi
  unfold fourSiteRationalCoeff fourSiteSharpCoeff
  let s := 1 - ε₄
  have hcrat_pos : 0 < (1 - 2 * s ^ 2) / 6 := by dsimp [s]; linarith
  have hrad_ge1 : 1 ≤ Real.sqrt (16 * s ^ 2 + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by dsimp [s]; nlinarith)
  have hsharp_le : (3 - Real.sqrt (16 * s ^ 2 + 1)) / 8 ≤ 1 / 4 := by linarith
  have hcomp : (1 - 2 * s ^ 2) / 6 ≤ (3 - Real.sqrt (16 * s ^ 2 + 1)) / 8 := by
    suffices hrad : Real.sqrt (16 * s ^ 2 + 1) ≤ 3 - 8 * ((1 - 2 * s ^ 2) / 6) by linarith
    have hrhs_nonneg : 0 ≤ 3 - 8 * ((1 - 2 * s ^ 2) / 6) := by dsimp [s]; nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nonneg, ?_⟩
    dsimp [s]
    nlinarith [sq_nonneg (1 - 2 * (1 - ε₄) ^ 2)]
  exact ⟨hcrat_pos, hcomp, hsharp_le⟩

private theorem sharp_coeff_quadratic_rel {s : ℝ} (hs0 : 0 < s) (hsq : s ^ 2 < 1 / 2) :
    let c := (3 - Real.sqrt (16 * s ^ 2 + 1)) / 8
    0 < c ∧ c < 1 / 4 ∧ 2 * s ^ 2 = (1 - 2 * c) * (1 - 4 * c) := by
  intro c
  have hrad_gt1 : 1 < Real.sqrt (16 * s ^ 2 + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hrad_lt3 : Real.sqrt (16 * s ^ 2 + 1) < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt : c < 1 / 4 := by dsimp [c]; linarith
  have h38 : 3 - 8 * c = Real.sqrt (16 * s ^ 2 + 1) := by dsimp [c]; ring
  have hsq_rad : (3 - 8 * c) ^ 2 = 16 * s ^ 2 + 1 := by
    rw [h38, Real.sq_sqrt (by positivity)]
  have hrel : 2 * s ^ 2 = (1 - 2 * c) * (1 - 4 * c) := by linarith
  exact ⟨hc_pos, hc_lt, hrel⟩

private theorem exists_sos_scalars {c s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc4 : c < 1 / 4)
    (hrel : 2 * s ^ 2 = (1 - 2 * c) * (1 - 4 * c)) :
    ∃ (μ ρ α₂ w₁ η₁ η₂ w₂ : ℝ),
      0 < μ ∧ 0 < α₂ ∧ 0 < w₁ ∧ 0 < w₂ ∧
      μ * s = 1 / 4 - c ∧
      μ * (2 * (1 + s)) + α₂ = 5 / 2 - 2 * c ∧
      μ * ρ * ρ * s + w₁ = 1 / 2 - c ∧
      μ * ρ * (s + 1) + w₁ * η₁ = 1 - c ∧
      μ * ρ * (s + 2) + w₁ * η₂ = 3 / 2 - c ∧
      μ * (s + 2) + w₁ * η₁ * η₁ = 3 / 2 - c ∧
      μ * (s + 3) + w₁ * η₁ * η₂ = 2 - c ∧
      μ * (s + 4) - α₂ + w₁ * η₂ * η₂ + w₂ = 5 / 2 - c := by
  set d₁ : ℝ := 1 - c with hd1_def
  set d₂ : ℝ := 1 - 2 * c with hd2_def
  set d₁₇ : ℝ := 17 - 18 * c with hd17_def
  have hc1_pos : 0 < d₁ := by rw [hd1_def]; linarith
  have hc2_pos : 0 < d₂ := by rw [hd2_def]; linarith
  have hc17_pos : 0 < d₁₇ := by rw [hd17_def]; linarith
  let μ : ℝ := (1 - 4 * c) / (4 * s)
  let ρ : ℝ := d₂ * (1 + s) / (2 * d₁ * s)
  let α₂ : ℝ := (2 - 4 * c - s) / d₂
  let w₁ : ℝ := d₂ * (5 - 10 * c - 4 * s) / (16 * d₁ ^ 2)
  let η₁ : ℝ := 2 * d₁ / d₂
  let η₂ : ℝ := 2 * d₁ * (23 - 22 * c - 2 * s) / (d₂ * d₁₇)
  let w₂ : ℝ := (61 - 186 * c + 128 * c ^ 2 - 26 * s + 28 * c * s) / (2 * d₂ * d₁₇)
  have hrel0 : 2 * s ^ 2 - (1 - 2 * c) * (1 - 4 * c) = 0 := sub_eq_zero.mpr hrel
  have hmu : 0 < μ := div_pos (by linarith) (by positivity)
  have halp : 0 < α₂ := div_pos (by linarith) hc2_pos
  have hw1_num : 0 < 5 - 10 * c - 4 * s := by
    have hdiff : (5 - 10 * c) ^ 2 - (4 * s) ^ 2 =
        d₁₇ * d₂ - 8 * (2 * s ^ 2 - (1 - 2 * c) * (1 - 4 * c)) := by
      rw [hd17_def, hd2_def]; ring
    rw [hrel0, mul_zero, sub_zero] at hdiff
    have hp : 0 < d₁₇ * d₂ := mul_pos hc17_pos hc2_pos
    nlinarith
  have hw1 : 0 < w₁ := div_pos (mul_pos hc2_pos hw1_num) (by positivity)
  have hw2_num : 0 < 61 - 186 * c + 128 * c ^ 2 - 26 * s + 28 * c * s := by
    have hA_pos : 0 < 61 - 186 * c + 128 * c ^ 2 := by nlinarith
    have hB_pos : 0 < (26 - 28 * c) * s := mul_pos (by linarith) hs0
    have hdiff : (61 - 186 * c + 128 * c ^ 2) ^ 2 - ((26 - 28 * c) * s) ^ 2 =
        d₂ * d₁₇ * (199 - 564 * c + 368 * c ^ 2) -
          2 * (13 - 14 * c) ^ 2 * (2 * s ^ 2 - (1 - 2 * c) * (1 - 4 * c)) := by
      rw [hd2_def, hd17_def]; ring
    rw [hrel0, mul_zero, sub_zero] at hdiff
    have hc_quad_pos : 0 < 199 - 564 * c + 368 * c ^ 2 := by nlinarith
    have hp : 0 < d₂ * d₁₇ * (199 - 564 * c + 368 * c ^ 2) :=
      mul_pos (mul_pos hc2_pos hc17_pos) hc_quad_pos
    nlinarith
  have hw2 : 0 < w₂ := div_pos hw2_num (by positivity)
  have hs2 : s ^ 2 = (1 - 2 * c) * (1 - 4 * c) / 2 := by linarith [hrel]
  have hs3 : s ^ 3 = s * ((1 - 2 * c) * (1 - 4 * c) / 2) := by
    linear_combination s * hs2
  have hs4 : s ^ 4 = ((1 - 2 * c) * (1 - 4 * c) / 2) ^ 2 := by
    linear_combination (s ^ 2 + (1 - 2 * c) * (1 - 4 * c) / 2) * hs2
  refine ⟨μ, ρ, α₂, w₁, η₁, η₂, w₂, hmu, halp, hw1, hw2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [μ]; field_simp
  · dsimp [μ, α₂]; field_simp; rw [hd2_def]; ring_nf; rw [hs2]; ring
  · dsimp [μ, ρ, w₁]; field_simp; rw [hd1_def, hd2_def]; ring_nf; rw [hs3, hs2]; ring
  · dsimp [μ, ρ, w₁, η₁]; field_simp; rw [hd1_def, hd2_def]; ring_nf; rw [hs3, hs2]; ring
  · dsimp [μ, ρ, w₁, η₂]; field_simp; rw [hd1_def, hd2_def, hd17_def]; ring_nf; rw [hs4, hs3, hs2]; ring
  · dsimp [μ, w₁, η₁]; field_simp; rw [hd2_def]; ring_nf; rw [hs2]; ring
  · dsimp [μ, w₁, η₁, η₂]; field_simp; rw [hd2_def, hd17_def]; ring_nf; rw [hs3, hs2]; ring
  · dsimp [μ, α₂, w₁, η₂, w₂]; field_simp; rw [hd2_def, hd17_def]; ring_nf; rw [hs4, hs3, hs2]; ring

/-! ## 2. Spectral Idempotents of Two Commuting Projections and 4-Term SOS Identity -/

/-- Spectral idempotents `E₀ = (1 - h₁)(1 - h₃)`, `E₁ = h₁ + h₃ - 2 h₁ h₃`, `E₂ = h₁ h₃` of
the sum `P = h₁ + h₃` of two commuting orthogonal projections. -/
theorem comm_proj_idempotents {idx : Type} [Fintype idx] [DecidableEq idx]
    {h₁ h₃ : Matrix idx idx ℂ} (hp1 : IsOrthoProj h₁) (hp3 : IsOrthoProj h₃)
    (hcomm : h₁ * h₃ = h₃ * h₁) :
    let E₀ := (1 : Matrix idx idx ℂ) - h₁ - h₃ + h₁ * h₃
    let E₁ := h₁ + h₃ - (2 : ℂ) • (h₁ * h₃)
    let E₂ := h₁ * h₃
    E₀.IsHermitian ∧ E₁.IsHermitian ∧ E₂.IsHermitian ∧
      E₀ + E₁ + E₂ = 1 ∧
      h₁ + h₃ = E₁ + (2 : ℂ) • E₂ ∧
      (h₁ + h₃) * (h₁ + h₃) = E₁ + (4 : ℂ) • E₂ ∧
      symmAnticomm h₁ h₃ = (2 : ℂ) • E₂ ∧
      E₀ * E₀ = E₀ ∧ E₁ * E₁ = E₁ ∧ E₂ * E₂ = E₂ ∧
      E₀ * E₁ = 0 ∧ E₁ * E₀ = 0 ∧ E₀ * E₂ = 0 ∧ E₂ * E₀ = 0 ∧
      E₁ * E₂ = 0 ∧ E₂ * E₁ = 0 := by
  intro E₀ E₁ E₂
  have hh13 : (h₁ * h₃).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, hp1.conjTranspose_eq, hp3.conjTranspose_eq, hcomm]
  have hE0_herm : E₀.IsHermitian := by
    dsimp [E₀]
    exact ((isHermitian_one.sub hp1.1).sub hp3.1).add hh13
  have hE1_herm : E₁.IsHermitian := by
    dsimp [E₁]
    have h2 : ((2 : ℂ) • (h₁ * h₃)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hh13.eq]
      simp
    exact (hp1.1.add hp3.1).sub h2
  have hc_sym : h₃ * h₁ = h₁ * h₃ := hcomm.symm
  have hc_left : ∀ X : Matrix idx idx ℂ, h₃ * (h₁ * X) = h₁ * (h₃ * X) :=
    fun X => by rw [← Matrix.mul_assoc, hc_sym, Matrix.mul_assoc]
  have h1_left : ∀ X : Matrix idx idx ℂ, h₁ * (h₁ * X) = h₁ * X :=
    fun X => by rw [← Matrix.mul_assoc, hp1.mul_self]
  have hsum : E₀ + E₁ + E₂ = 1 := by dsimp [E₀, E₁, E₂]; module
  have hP : h₁ + h₃ = E₁ + (2 : ℂ) • E₂ := by dsimp [E₁, E₂]; module
  have hP2 : (h₁ + h₃) * (h₁ + h₃) = E₁ + (4 : ℂ) • E₂ := by
    dsimp [E₁, E₂]
    simp only [add_mul, mul_add, hp1.mul_self, hp3.mul_self, hc_sym]
    module
  have hanti : symmAnticomm h₁ h₃ = (2 : ℂ) • E₂ := by
    dsimp [symmAnticomm, E₂]
    rw [hc_sym]; module
  refine ⟨hE0_herm, hE1_herm, hh13, hsum, hP, hP2, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals {
    dsimp [E₀, E₁, E₂]
    simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc,
      hp1.mul_self, hp3.mul_self, hc_sym, hc_left, h1_left]
    try module
  }

/-- **Theorem 2(1a) (Explicit Radical Local Four-Site Operator Inequality):**
For any orthogonal projections `h₁, h₂, h₃ ∈ M_idx(ℂ)` with `h₁ h₃ = h₃ h₁`, if `H₄ = h₁ + h₂ + h₃`
satisfies `H₄^2 ⪰ ε₄ H₄` with `ε₄ ∈ (1 - 1/√2, 1]`, then `M(h₁, h₂, h₃) ⪰ c*(ε₄) H₄`
(proved via the four-term SOS congruence for `ε₄ ∈ (1 - 1/√2, 1)` and a separate three-term
identity at the endpoint `ε₄ = 1`, where `c*(1) = 1/4`). -/
theorem optimal_four_site_local_sharp_bound
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h₁ h₂ h₃ : Matrix idx idx ℂ)
    (hp1 : IsOrthoProj h₁) (hp2 : IsOrthoProj h₂) (hp3 : IsOrthoProj h₃)
    (hcomm : h₁ * h₃ = h₃ * h₁)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hgap : HasOperatorGap (h₁ + h₂ + h₃) ε₄) :
    loewnerGe (taperedTripleOp h₁ h₂ h₃) ((fourSiteSharpCoeff ε₄ : ℂ) • (h₁ + h₂ + h₃)) := by
  obtain ⟨hE0_h, hE1_h, hE2_h, hId, hP, hP2, hanti,
    h00, h11, h22, h01, h10, h02, h20, h12, h21⟩ := comm_proj_idempotents hp1 hp3 hcomm
  let E₀ : Matrix idx idx ℂ := 1 - h₁ - h₃ + h₁ * h₃
  let E₁ : Matrix idx idx ℂ := h₁ + h₃ - (2 : ℂ) • (h₁ * h₃)
  let E₂ : Matrix idx idx ℂ := h₁ * h₃
  change E₀.IsHermitian at hE0_h
  change E₁.IsHermitian at hE1_h
  change E₂.IsHermitian at hE2_h
  change E₀ + E₁ + E₂ = 1 at hId
  change h₁ + h₃ = E₁ + (2 : ℂ) • E₂ at hP
  change (h₁ + h₃) * (h₁ + h₃) = E₁ + (4 : ℂ) • E₂ at hP2
  change symmAnticomm h₁ h₃ = (2 : ℂ) • E₂ at hanti
  change E₀ * E₀ = E₀ at h00
  change E₁ * E₁ = E₁ at h11
  change E₂ * E₂ = E₂ at h22
  change E₀ * E₁ = 0 at h01
  change E₁ * E₀ = 0 at h10
  change E₀ * E₂ = 0 at h02
  change E₂ * E₀ = 0 at h20
  change E₁ * E₂ = 0 at h12
  change E₂ * E₁ = 0 at h21
  have hQ_decomp : h₂ =
      (E₀ * h₂ * E₀) + (E₀ * h₂ * E₁) + (E₀ * h₂ * E₂) +
      (E₁ * h₂ * E₀) + (E₁ * h₂ * E₁) + (E₁ * h₂ * E₂) +
      (E₂ * h₂ * E₀) + (E₂ * h₂ * E₁) + (E₂ * h₂ * E₂) := by
    calc
      h₂ = 1 * h₂ * 1 := by simp
      _ = (E₀ + E₁ + E₂) * h₂ * (E₀ + E₁ + E₂) := by rw [hId]
      _ = _ := by
        simp only [add_mul, mul_add, Matrix.mul_assoc]
        abel
  have hPQ_decomp : (E₁ + (2 : ℂ) • E₂) * h₂ =
      (E₁ * h₂ * E₀) + (E₁ * h₂ * E₁) + (E₁ * h₂ * E₂) +
      (2 : ℂ) • (E₂ * h₂ * E₀) + (2 : ℂ) • (E₂ * h₂ * E₁) + (2 : ℂ) • (E₂ * h₂ * E₂) := by
    calc
      (E₁ + (2 : ℂ) • E₂) * h₂ = (E₁ + (2 : ℂ) • E₂) * h₂ * (E₀ + E₁ + E₂) := by
        rw [hId, mul_one]
      _ = _ := by
        simp only [add_mul, mul_add, smul_mul_assoc, Matrix.mul_assoc]
        module
  have hQP_decomp : h₂ * (E₁ + (2 : ℂ) • E₂) =
      (E₀ * h₂ * E₁) + (E₁ * h₂ * E₁) + (E₂ * h₂ * E₁) +
      (2 : ℂ) • (E₀ * h₂ * E₂) + (2 : ℂ) • (E₁ * h₂ * E₂) + (2 : ℂ) • (E₂ * h₂ * E₂) := by
    calc
      h₂ * (E₁ + (2 : ℂ) • E₂) = (E₀ + E₁ + E₂) * h₂ * (E₁ + (2 : ℂ) • E₂) := by
        rw [hId, one_mul]
      _ = _ := by
        simp only [add_mul, mul_add, mul_smul_comm, Matrix.mul_assoc]
        module
  have hH4_eq : h₁ + h₂ + h₃ = E₁ + (2 : ℂ) • E₂ + h₂ := by
    calc h₁ + h₂ + h₃ = (h₁ + h₃) + h₂ := by abel
    _ = E₁ + (2 : ℂ) • E₂ + h₂ := by rw [hP]
  have hH4_sq : (h₁ + h₂ + h₃) * (h₁ + h₂ + h₃) =
      E₁ + (4 : ℂ) • E₂ + h₂ + ((E₁ + (2 : ℂ) • E₂) * h₂ + h₂ * (E₁ + (2 : ℂ) • E₂)) := by
    calc
      (h₁ + h₂ + h₃) * (h₁ + h₂ + h₃) = ((h₁ + h₃) + h₂) * ((h₁ + h₃) + h₂) := by
        have ha : h₁ + h₂ + h₃ = (h₁ + h₃) + h₂ := by abel
        rw [ha]
      _ = (h₁ + h₃) * (h₁ + h₃) + h₂ * h₂ + ((h₁ + h₃) * h₂ + h₂ * (h₁ + h₃)) := by
        simp only [add_mul, mul_add]; abel
      _ = _ := by rw [hP2, hp2.mul_self, hP]
  have hM_eq : taperedTripleOp h₁ h₂ h₃ =
      (1 / 4 : ℂ) • E₁ + (5 / 2 : ℂ) • E₂ + (1 / 2 : ℂ) • h₂ +
        (1 / 2 : ℂ) • ((E₁ + (2 : ℂ) • E₂) * h₂ + h₂ * (E₁ + (2 : ℂ) • E₂)) := by
    unfold taperedTripleOp
    rw [hanti]
    unfold symmAnticomm
    have ha1 : h₁ + (2 : ℂ) • h₂ + h₃ = (h₁ + h₃) + (2 : ℂ) • h₂ := by module
    have ha2 : (h₁ * h₂ + h₂ * h₁) + (h₂ * h₃ + h₃ * h₂) =
        (h₁ + h₃) * h₂ + h₂ * (h₁ + h₃) := by
      simp only [add_mul, mul_add]; abel
    rw [ha1, ha2, hP]
    module
  by_cases heq1 : ε₄ = 1
  · subst heq1
    unfold loewnerGe fourSiteSharpCoeff
    have hc1 : ((3 - Real.sqrt (16 * (1 - (1 : ℝ)) ^ 2 + 1)) / 8 : ℝ) = 1 / 4 := by norm_num
    rw [hc1]
    have hid_1 :
        taperedTripleOp h₁ h₂ h₃ - ((1 / 4 : ℝ) : ℂ) • (h₁ + h₂ + h₃) =
          (((1 / 2 : ℝ) : ℂ) • ((h₁ + h₂ + h₃) * (h₁ + h₂ + h₃) - ((1 : ℝ) : ℂ) • (h₁ + h₂ + h₃))) +
            (E₂ᴴ * E₂) + (((1 / 4 : ℝ) : ℂ) • (h₂ᴴ * h₂)) := by
      rw [hE2_h.eq, h22, hp2.conjTranspose_eq, hp2.mul_self, hM_eq, hH4_sq, hH4_eq]
      push_cast
      module
    rw [hid_1]
    have hterm1 := posSemidef_complex_smul hgap (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hterm2 := Matrix.posSemidef_conjTranspose_mul_self E₂
    have hterm3 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self h₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    exact (hterm1.add hterm2).add hterm3
  · -- Interior case ε₄ < 1: use opaque existential scalars so no fraction ever unfolds in Matrix rw!
    have hlt1 : ε₄ < 1 := lt_of_le_of_ne hhi heq1
    obtain ⟨_, hsq, hs1⟩ := s_bounds_of_eps4 hlo hhi
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 - ε₄ := ⟨1 - ε₄, rfl⟩
    have hs0 : 0 < s := by rw [hs_def]; linarith
    have hs1' : s < 1 := by rwa [hs_def]
    have hsq' : s ^ 2 < 1 / 2 := by rwa [hs_def]
    obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = fourSiteSharpCoeff ε₄ := ⟨fourSiteSharpCoeff ε₄, rfl⟩
    have hc_quad : 0 < c ∧ c < 1 / 4 ∧ 2 * s ^ 2 = (1 - 2 * c) * (1 - 4 * c) := by
      have hc_eq : c = (3 - Real.sqrt (16 * s ^ 2 + 1)) / 8 := by
        rw [hc_def, fourSiteSharpCoeff, hs_def]
      rw [hc_eq]
      exact sharp_coeff_quadratic_rel hs0 hsq'
    obtain ⟨μ, ρ, α₂, w₁, η₁, η₂, w₂, hmu_pos, halp_pos, hw1_pos, hw2_pos,
      he1, he2, hq00, hq01, hq02, hq11, hq12, hq22⟩ :=
      exists_sos_scalars hs0 hs1' hc_quad.1 hc_quad.2.1 hc_quad.2.2
    let G : Matrix idx idx ℂ := (h₁ + h₂ + h₃) * (h₁ + h₂ + h₃) - (ε₄ : ℂ) • (h₁ + h₂ + h₃)
    let Rhat : Matrix idx idx ℂ := (ρ : ℂ) • E₀ + E₁ + E₂
    let L₀ : Matrix idx idx ℂ := (1 - h₂) * E₂
    let L₁ : Matrix idx idx ℂ := h₂ * (E₀ + (η₁ : ℂ) • E₁ + (η₂ : ℂ) • E₂)
    let L₂ : Matrix idx idx ℂ := h₂ * E₂
    have hR_herm : Rhatᴴ = Rhat := by
      dsimp [Rhat]
      rw [conjTranspose_add, conjTranspose_add, conjTranspose_smul,
        hE0_h.eq, hE1_h.eq, hE2_h.eq]
      simp
    have hG_basis : G =
        (s : ℂ) • E₁ + ((2 * (1 + s) : ℝ) : ℂ) • E₂ +
        (s : ℂ) • (E₀ * h₂ * E₀) + ((s + 1 : ℝ) : ℂ) • (E₀ * h₂ * E₁) +
        ((s + 2 : ℝ) : ℂ) • (E₀ * h₂ * E₂) + ((s + 1 : ℝ) : ℂ) • (E₁ * h₂ * E₀) +
        ((s + 2 : ℝ) : ℂ) • (E₁ * h₂ * E₁) + ((s + 3 : ℝ) : ℂ) • (E₁ * h₂ * E₂) +
        ((s + 2 : ℝ) : ℂ) • (E₂ * h₂ * E₀) + ((s + 3 : ℝ) : ℂ) • (E₂ * h₂ * E₁) +
        ((s + 4 : ℝ) : ℂ) • (E₂ * h₂ * E₂) := by
      have heps_r : ε₄ = 1 - s := by linarith [hs_def]
      dsimp [G]
      rw [hH4_sq, hH4_eq, heps_r, hPQ_decomp, hQP_decomp]
      conv_lhs => enter [1, 1, 2]; rw [hQ_decomp]
      conv_lhs => enter [2, 2, 2]; rw [hQ_decomp]
      module
    have hR_left : ∀ X : Matrix idx idx ℂ,
        Rhat * (E₀ * X) = (ρ : ℂ) • (E₀ * X) ∧
        Rhat * (E₁ * X) = E₁ * X ∧
        Rhat * (E₂ * X) = E₂ * X := by
      intro X
      have r0 : Rhat * (E₀ * X) = (ρ : ℂ) • (E₀ * X) := by
        dsimp [Rhat]
        rw [add_mul, add_mul, smul_mul_assoc, ← Matrix.mul_assoc E₀ E₀ X,
          ← Matrix.mul_assoc E₁ E₀ X, ← Matrix.mul_assoc E₂ E₀ X,
          h00, h10, h20, zero_mul, add_zero, add_zero]
      have r1 : Rhat * (E₁ * X) = E₁ * X := by
        dsimp [Rhat]
        rw [add_mul, add_mul, smul_mul_assoc, ← Matrix.mul_assoc E₀ E₁ X,
          ← Matrix.mul_assoc E₁ E₁ X, ← Matrix.mul_assoc E₂ E₁ X,
          h01, h11, h21, zero_mul, smul_zero, zero_add, add_zero]
      have r2 : Rhat * (E₂ * X) = E₂ * X := by
        dsimp [Rhat]
        rw [add_mul, add_mul, smul_mul_assoc, ← Matrix.mul_assoc E₀ E₂ X,
          ← Matrix.mul_assoc E₁ E₂ X, ← Matrix.mul_assoc E₂ E₂ X,
          h02, h12, h22, zero_mul, smul_zero, zero_add, zero_add]
      exact ⟨r0, r1, r2⟩
    have hR_right : ∀ X : Matrix idx idx ℂ,
        (X * E₀) * Rhat = (ρ : ℂ) • (X * E₀) ∧
        (X * E₁) * Rhat = X * E₁ ∧
        (X * E₂) * Rhat = X * E₂ := by
      intro X
      have r0 : (X * E₀) * Rhat = (ρ : ℂ) • (X * E₀) := by
        dsimp [Rhat]
        rw [mul_add, mul_add, mul_smul_comm, Matrix.mul_assoc X E₀ E₀,
          Matrix.mul_assoc X E₀ E₁, Matrix.mul_assoc X E₀ E₂,
          h00, h01, h02, mul_zero, add_zero, add_zero]
      have r1 : (X * E₁) * Rhat = X * E₁ := by
        dsimp [Rhat]
        rw [mul_add, mul_add, mul_smul_comm, Matrix.mul_assoc X E₁ E₀,
          Matrix.mul_assoc X E₁ E₁, Matrix.mul_assoc X E₁ E₂,
          h10, h11, h12, mul_zero, smul_zero, zero_add, add_zero]
      have r2 : (X * E₂) * Rhat = X * E₂ := by
        dsimp [Rhat]
        rw [mul_add, mul_add, mul_smul_comm, Matrix.mul_assoc X E₂ E₀,
          Matrix.mul_assoc X E₂ E₁, Matrix.mul_assoc X E₂ E₂,
          h20, h21, h22, mul_zero, smul_zero, zero_add, zero_add]
      exact ⟨r0, r1, r2⟩
    have hRE1R : Rhat * E₁ * Rhat = E₁ := by
      have h1 : Rhat * E₁ = E₁ := by simpa using (hR_left 1).2.1
      have h2 : E₁ * Rhat = E₁ := by simpa using (hR_right 1).2.1
      rw [h1, h2]
    have hRE2R : Rhat * E₂ * Rhat = E₂ := by
      have h1 : Rhat * E₂ = E₂ := by simpa using (hR_left 1).2.2
      have h2 : E₂ * Rhat = E₂ := by simpa using (hR_right 1).2.2
      rw [h1, h2]
    have hR_pair : ∀ (A B : Matrix idx idx ℂ) (ra rb : ℂ),
        Rhat * (A * h₂) = ra • (A * h₂) →
        (A * h₂ * B) * Rhat = rb • (A * h₂ * B) →
        Rhat * (A * h₂ * B) * Rhat = (ra * rb) • (A * h₂ * B) := by
      intro A B ra rb ha hb
      calc
        Rhat * (A * h₂ * B) * Rhat = (Rhat * (A * h₂)) * B * Rhat := by
          simp only [Matrix.mul_assoc]
        _ = ra • ((A * h₂ * B) * Rhat) := by
          rw [ha]; simp only [smul_mul_assoc, Matrix.mul_assoc]
        _ = (ra * rb) • (A * h₂ * B) := by rw [hb, smul_smul]
    have hCong : Rhatᴴ * G * Rhat =
        (s : ℂ) • E₁ + ((2 * (1 + s) : ℝ) : ℂ) • E₂ +
        ((ρ * ρ * s : ℝ) : ℂ) • (E₀ * h₂ * E₀) +
        ((ρ * (s + 1) : ℝ) : ℂ) • (E₀ * h₂ * E₁) +
        ((ρ * (s + 2) : ℝ) : ℂ) • (E₀ * h₂ * E₂) +
        ((ρ * (s + 1) : ℝ) : ℂ) • (E₁ * h₂ * E₀) +
        ((s + 2 : ℝ) : ℂ) • (E₁ * h₂ * E₁) +
        ((s + 3 : ℝ) : ℂ) • (E₁ * h₂ * E₂) +
        ((ρ * (s + 2) : ℝ) : ℂ) • (E₂ * h₂ * E₀) +
        ((s + 3 : ℝ) : ℂ) • (E₂ * h₂ * E₁) +
        ((s + 4 : ℝ) : ℂ) • (E₂ * h₂ * E₂) := by
      rw [hR_herm, hG_basis]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hRE1R, hRE2R]
      rw [hR_pair E₀ E₀ (ρ : ℂ) (ρ : ℂ) (hR_left h₂).1 (hR_right (E₀ * h₂)).1,
        hR_pair E₀ E₁ (ρ : ℂ) 1 (hR_left h₂).1 (by simpa using (hR_right (E₀ * h₂)).2.1),
        hR_pair E₀ E₂ (ρ : ℂ) 1 (hR_left h₂).1 (by simpa using (hR_right (E₀ * h₂)).2.2),
        hR_pair E₁ E₀ 1 (ρ : ℂ) (by simpa using (hR_left h₂).2.1) (hR_right (E₁ * h₂)).1,
        hR_pair E₁ E₁ 1 1 (by simpa using (hR_left h₂).2.1) (by simpa using (hR_right (E₁ * h₂)).2.1),
        hR_pair E₁ E₂ 1 1 (by simpa using (hR_left h₂).2.1) (by simpa using (hR_right (E₁ * h₂)).2.2),
        hR_pair E₂ E₀ 1 (ρ : ℂ) (by simpa using (hR_left h₂).2.2) (hR_right (E₂ * h₂)).1,
        hR_pair E₂ E₁ 1 1 (by simpa using (hR_left h₂).2.2) (by simpa using (hR_right (E₂ * h₂)).2.1),
        hR_pair E₂ E₂ 1 1 (by simpa using (hR_left h₂).2.2) (by simpa using (hR_right (E₂ * h₂)).2.2)]
      simp only [smul_smul]
      push_cast
      module
    have hL0_sq : L₀ᴴ * L₀ = E₂ - E₂ * h₂ * E₂ := by
      dsimp [L₀]
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hE2_h.eq, hp2.conjTranspose_eq]
      calc
        (E₂ * (1 - h₂)) * ((1 - h₂) * E₂) = E₂ * ((1 - h₂) * (1 - h₂)) * E₂ := by
          simp only [Matrix.mul_assoc]
        _ = E₂ * (1 - h₂) * E₂ := by
          have hiq : (1 - h₂) * (1 - h₂) = 1 - h₂ := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, hp2.mul_self]
            abel
          rw [hiq]
        _ = E₂ - E₂ * h₂ * E₂ := by
          simp only [mul_sub, sub_mul, mul_one, h22]
    have hL1_sq : L₁ᴴ * L₁ =
        (E₀ * h₂ * E₀) + (η₁ : ℂ) • (E₀ * h₂ * E₁) + (η₂ : ℂ) • (E₀ * h₂ * E₂) +
        (η₁ : ℂ) • (E₁ * h₂ * E₀) + ((η₁ * η₁ : ℝ) : ℂ) • (E₁ * h₂ * E₁) +
        ((η₁ * η₂ : ℝ) : ℂ) • (E₁ * h₂ * E₂) +
        (η₂ : ℂ) • (E₂ * h₂ * E₀) + ((η₁ * η₂ : ℝ) : ℂ) • (E₂ * h₂ * E₁) +
        ((η₂ * η₂ : ℝ) : ℂ) • (E₂ * h₂ * E₂) := by
      let W : Matrix idx idx ℂ := E₀ + (η₁ : ℂ) • E₁ + (η₂ : ℂ) • E₂
      have hWh : Wᴴ = W := by
        dsimp [W]
        simp [conjTranspose_add, conjTranspose_smul, hE0_h.eq, hE1_h.eq, hE2_h.eq]
      change (h₂ * W)ᴴ * (h₂ * W) = _
      rw [conjTranspose_mul, hp2.conjTranspose_eq, hWh]
      have hmid : (W * h₂) * (h₂ * W) = W * h₂ * W := by
        calc (W * h₂) * (h₂ * W) = W * (h₂ * h₂) * W := by simp only [Matrix.mul_assoc]
        _ = W * h₂ * W := by rw [hp2.mul_self]
      rw [hmid]
      dsimp [W]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
      module
    have hL2_sq : L₂ᴴ * L₂ = E₂ * h₂ * E₂ := by
      dsimp [L₂]
      rw [conjTranspose_mul, hp2.conjTranspose_eq, hE2_h.eq]
      calc (E₂ * h₂) * (h₂ * E₂) = E₂ * (h₂ * h₂) * E₂ := by simp only [Matrix.mul_assoc]
      _ = E₂ * h₂ * E₂ := by rw [hp2.mul_self]
    have hLHS_basis : taperedTripleOp h₁ h₂ h₃ - (c : ℂ) • (h₁ + h₂ + h₃) =
        (((1 / 4 - c : ℝ)) : ℂ) • E₁ + (((5 / 2 - 2 * c : ℝ)) : ℂ) • E₂ +
        (((1 / 2 - c : ℝ)) : ℂ) • (E₀ * h₂ * E₀) +
        (((1 - c : ℝ)) : ℂ) • (E₀ * h₂ * E₁) +
        (((3 / 2 - c : ℝ)) : ℂ) • (E₀ * h₂ * E₂) +
        (((1 - c : ℝ)) : ℂ) • (E₁ * h₂ * E₀) +
        (((3 / 2 - c : ℝ)) : ℂ) • (E₁ * h₂ * E₁) +
        (((2 - c : ℝ)) : ℂ) • (E₁ * h₂ * E₂) +
        (((3 / 2 - c : ℝ)) : ℂ) • (E₂ * h₂ * E₀) +
        (((2 - c : ℝ)) : ℂ) • (E₂ * h₂ * E₁) +
        (((5 / 2 - c : ℝ)) : ℂ) • (E₂ * h₂ * E₂) := by
      rw [hM_eq, hH4_eq, hPQ_decomp, hQP_decomp]
      conv_lhs => enter [1, 1, 2, 2]; rw [hQ_decomp]
      conv_lhs => enter [2, 2, 2]; rw [hQ_decomp]
      push_cast
      module
    have hRHS_basis :
        (μ : ℂ) • (Rhatᴴ * G * Rhat) + (α₂ : ℂ) • (L₀ᴴ * L₀) +
            (w₁ : ℂ) • (L₁ᴴ * L₁) + (w₂ : ℂ) • (L₂ᴴ * L₂) =
          (((μ * s : ℝ)) : ℂ) • E₁ + (((μ * (2 * (1 + s)) + α₂ : ℝ)) : ℂ) • E₂ +
          (((μ * ρ * ρ * s + w₁ : ℝ)) : ℂ) • (E₀ * h₂ * E₀) +
          (((μ * ρ * (s + 1) + w₁ * η₁ : ℝ)) : ℂ) • (E₀ * h₂ * E₁) +
          (((μ * ρ * (s + 2) + w₁ * η₂ : ℝ)) : ℂ) • (E₀ * h₂ * E₂) +
          (((μ * ρ * (s + 1) + w₁ * η₁ : ℝ)) : ℂ) • (E₁ * h₂ * E₀) +
          (((μ * (s + 2) + w₁ * η₁ * η₁ : ℝ)) : ℂ) • (E₁ * h₂ * E₁) +
          (((μ * (s + 3) + w₁ * η₁ * η₂ : ℝ)) : ℂ) • (E₁ * h₂ * E₂) +
          (((μ * ρ * (s + 2) + w₁ * η₂ : ℝ)) : ℂ) • (E₂ * h₂ * E₀) +
          (((μ * (s + 3) + w₁ * η₁ * η₂ : ℝ)) : ℂ) • (E₂ * h₂ * E₁) +
          (((μ * (s + 4) - α₂ + w₁ * η₂ * η₂ + w₂ : ℝ)) : ℂ) • (E₂ * h₂ * E₂) := by
      rw [hCong, hL0_sq, hL1_sq, hL2_sq]
      push_cast
      module
    have hsos_id :
        taperedTripleOp h₁ h₂ h₃ - (c : ℂ) • (h₁ + h₂ + h₃) =
          (μ : ℂ) • (Rhatᴴ * G * Rhat) + (α₂ : ℂ) • (L₀ᴴ * L₀) +
            (w₁ : ℂ) • (L₁ᴴ * L₁) + (w₂ : ℂ) • (L₂ᴴ * L₂) := by
      rw [hLHS_basis, hRHS_basis, he1, he2, hq00, hq01, hq02, hq11, hq12, hq22]
    unfold loewnerGe
    rw [← hc_def, hsos_id]
    have hp_cong := posSemidef_complex_smul (posSemidef_congruence hgap Rhat) (le_of_lt hmu_pos)
    have hp_0 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self L₀) (le_of_lt halp_pos)
    have hp_1 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self L₁) (le_of_lt hw1_pos)
    have hp_2 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self L₂) (le_of_lt hw2_pos)
    exact ((hp_cong.add hp_0).add hp_1).add hp_2

/-- **Theorem 2(1b) (Rational Local Four-Site Operator Inequality):**
Under the hypotheses of Theorem 2(1a), `M(h₁, h₂, h₃) ⪰ c_rat(ε₄) H₄` with
`c_rat(ε₄) = (1 - 2(1 - ε₄)^2) / 6 > 0`. -/
theorem optimal_four_site_local_rational_bound
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h₁ h₂ h₃ : Matrix idx idx ℂ)
    (hp1 : IsOrthoProj h₁) (hp2 : IsOrthoProj h₂) (hp3 : IsOrthoProj h₃)
    (hcomm : h₁ * h₃ = h₃ * h₁)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hgap : HasOperatorGap (h₁ + h₂ + h₃) ε₄) :
    loewnerGe (taperedTripleOp h₁ h₂ h₃) ((fourSiteRationalCoeff ε₄ : ℂ) • (h₁ + h₂ + h₃)) := by
  have hsharp := optimal_four_site_local_sharp_bound h₁ h₂ h₃ hp1 hp2 hp3 hcomm hlo hhi hgap
  have hle := (fourSiteRationalCoeff_le_sharp hlo hhi).2.1
  have hH4_psd : (h₁ + h₂ + h₃).PosSemidef :=
    (hp1.posSemidef.add hp2.posSemidef).add hp3.posSemidef
  exact loewnerGe_trans hsharp (loewnerGe_smul_of_le hH4_psd hle)

/-! ## 3. Global Translation-Free Periodic Ring Bounds (`m ≥ 5`) -/

/-- **Theorem 2(2a) (Explicit Radical Periodic Ring Spectral Gap Lower Bound):**
For any `m ≥ 5` and any orthogonal projections `h : Fin m → M_idx(ℂ)` commuting at cyclic distance
`d_m(i, j) ≥ 2` (without translation invariance), if every 3-bond window `h_i + h_{i+1} + h_{i+2}`
satisfies `HasOperatorGap _ ε₄` with `ε₄ ∈ (1 - 1/√2, 1]`, then
`HasOperatorGap (periodicRingHam h) ((9 - 3√(16(1 - ε₄)^2 + 1)) / 8)` and this explicit lower bound
is strictly positive. Note: this formula is an explicit lower bound rather than globally sharp across
`(1 - 1/√2, 1]` (e.g. at `ε₄ = 1` it evaluates to `3/4` while direct summation gives `1`); optimality
of the threshold `1 - 1/√2` itself is proved in `HeisenbergTightness.lean` (Theorem 3). -/
theorem optimal_four_site_ring_sharp_bound {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hlocal : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄) :
    0 < (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 ∧
      HasOperatorGap (periodicRingHam h) ((9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8) := by
  obtain ⟨hcrat_pos, hcomp, _⟩ := fourSiteRationalCoeff_le_sharp hlo hhi
  have hc_pos : 0 < fourSiteSharpCoeff ε₄ := lt_of_lt_of_le hcrat_pos hcomp
  have h3c_eq : (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 = 3 * fourSiteSharpCoeff ε₄ := by
    unfold fourSiteSharpCoeff; ring
  refine ⟨by linarith, ?_⟩
  have hring := periodic_ring_decomposition_loewnerGe hm5 h hproj hcomm
  have hwin : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      loewnerGe (taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i)))
        ((fourSiteSharpCoeff ε₄ : ℂ) • (h i + h (cycStep 1 i) + h (cycStep 2 i))) := by
    intro i _
    have hd2 : 2 ≤ cyclicDist i (cycStep 2 i) := by
      have h2 := (cyclicDist_eq_two_iff hm5 i (cycStep 2 i)).mpr (Or.inl rfl)
      omega
    exact optimal_four_site_local_sharp_bound (h i) (h (cycStep 1 i)) (h (cycStep 2 i))
      (hproj i) (hproj (cycStep 1 i)) (hproj (cycStep 2 i)) (hcomm i (cycStep 2 i) hd2)
      hlo hhi (hlocal i)
  have hsum_win := loewnerGe_sum Finset.univ hwin
  have hsum_rhs :
      (∑ i : Fin m, (fourSiteSharpCoeff ε₄ : ℂ) • (h i + h (cycStep 1 i) + h (cycStep 2 i))) =
        (((9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 : ℝ) : ℂ) • periodicRingHam h := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_cycStep 1 h, sum_cycStep 2 h, h3c_eq]
    unfold periodicRingHam
    push_cast
    module
  rw [hsum_rhs] at hsum_win
  exact loewnerGe_trans hring hsum_win

/-- **Theorem 2(2b) (Rational Global Periodic Ring Spectral Gap Criterion):**
Under the hypotheses of Theorem 2(2a), `HasOperatorGap (periodicRingHam h) (1 / 2 - (1 - ε₄) ^ 2)`
with `0 < 1 / 2 - (1 - ε₄) ^ 2 ≤ (9 - 3√(16(1 - ε₄)^2 + 1)) / 8`. -/
theorem optimal_four_site_ring_rational_bound {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i)
    {ε₄ : ℝ} (hlo : optimalFourSiteThreshold < ε₄) (hhi : ε₄ ≤ 1)
    (hlocal : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄) :
    0 < 1 / 2 - (1 - ε₄) ^ 2 ∧
      1 / 2 - (1 - ε₄) ^ 2 ≤ (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 ∧
      HasOperatorGap (periodicRingHam h) (1 / 2 - (1 - ε₄) ^ 2) := by
  obtain ⟨hcrat_pos, hcomp, _⟩ := fourSiteRationalCoeff_le_sharp hlo hhi
  have hrat_eq : 1 / 2 - (1 - ε₄) ^ 2 = 3 * fourSiteRationalCoeff ε₄ := by
    unfold fourSiteRationalCoeff; ring
  have hsharp_eq : (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 = 3 * fourSiteSharpCoeff ε₄ := by
    unfold fourSiteSharpCoeff; ring
  have hpos : 0 < 1 / 2 - (1 - ε₄) ^ 2 := by linarith
  have hle : 1 / 2 - (1 - ε₄) ^ 2 ≤ (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 := by linarith
  have hring_psd : (periodicRingHam h).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun i _ => (hproj i).posSemidef)
  have hsharp_gap := (optimal_four_site_ring_sharp_bound hm5 h hproj hcomm hlo hhi hlocal).2
  exact ⟨hpos, hle, hasOperatorGap_mono hring_psd hsharp_gap hle⟩

end FrustrationFreeGaps
