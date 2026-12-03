/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FrustrationFreeGaps.Defs

import Mathlib.Tactic

/-!
# Foundational Operator Lemmas & Theorem 1: Periodic Ring Decomposition (`FrustrationFreeGaps.RingDecomposition`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
1. Foundational Loewner order, orthogonal projection, commuting-square, and eigenvalue-gap bridges.
2. **Theorem 1 (`periodic_ring_decomposition_eq`, `periodic_ring_decomposition_loewnerGe`,
   `periodic_ring_decomposition_five`, `periodic_ring_four_wrap_identity`):**
   Translation-free 4-site (3-bond) periodic ring decomposition for `m ≥ 5`, exact operator
   equality at `m = 5`, and explicit wrap-around remainder `-( {h₀, h₂} + {h₁, h₃} )` at `m = 4`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Foundational Loewner Order, Projection, and Eigenvalue Bridges -/

theorem IsOrthoProj.isHermitian {idx : Type} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hP : IsOrthoProj P) : P.IsHermitian :=
  hP.1

theorem IsOrthoProj.mul_self {idx : Type} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hP : IsOrthoProj P) : P * P = P :=
  hP.2

theorem IsOrthoProj.conjTranspose_eq {idx : Type} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hP : IsOrthoProj P) : Pᴴ = P :=
  hP.1.eq

theorem IsOrthoProj.posSemidef {idx : Type} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hP : IsOrthoProj P) : P.PosSemidef := by
  have hsq : Pᴴ * P = P := by rw [hP.conjTranspose_eq, hP.mul_self]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

theorem IsOrthoProj.posSemidef_mul_of_comm {idx : Type} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q)
    (hcomm : P * Q = Q * P) : (P * Q).PosSemidef := by
  have hsq : (Q * P)ᴴ * (Q * P) = P * Q := by
    calc
      (Q * P)ᴴ * (Q * P) = (Pᴴ * Qᴴ) * (Q * P) := by rw [conjTranspose_mul]
      _ = P * (Q * Q) * P := by
        rw [hP.conjTranspose_eq, hQ.conjTranspose_eq]
        simp only [Matrix.mul_assoc]
      _ = (P * Q) * P := by rw [hQ.mul_self]
      _ = Q * (P * P) := by rw [hcomm, Matrix.mul_assoc]
      _ = P * Q := by rw [hP.mul_self, hcomm]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (Q * P)

theorem posSemidef_complex_smul {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • A).PosSemidef := by
  have hrc : (0 : ℂ) ≤ (r : ℂ) := by simpa using hr
  exact hA.smul hrc

theorem posSemidef_congruence {idx : Type} [Fintype idx] [DecidableEq idx]
    {G : Matrix idx idx ℂ} (hG : G.PosSemidef) (R : Matrix idx idx ℂ) :
    (Rᴴ * G * R).PosSemidef := by
  simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same R

theorem loewnerGe_refl {idx : Type} [Fintype idx] [DecidableEq idx]
    (A : Matrix idx idx ℂ) : loewnerGe A A := by
  simpa [loewnerGe] using (Matrix.PosSemidef.zero : (0 : Matrix idx idx ℂ).PosSemidef)

theorem loewnerGe_trans {idx : Type} [Fintype idx] [DecidableEq idx]
    {A B C : Matrix idx idx ℂ} (hAB : loewnerGe A B) (hBC : loewnerGe B C) :
    loewnerGe A C := by
  unfold loewnerGe at *
  have hsplit : A - C = (A - B) + (B - C) := by abel
  rw [hsplit]
  exact hAB.add hBC

theorem loewnerGe_of_eq {idx : Type} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (h : A = B) : loewnerGe A B := by
  subst h
  exact loewnerGe_refl A

theorem loewnerGe_add {idx : Type} [Fintype idx] [DecidableEq idx]
    {A₁ B₁ A₂ B₂ : Matrix idx idx ℂ}
    (h1 : loewnerGe A₁ B₁) (h2 : loewnerGe A₂ B₂) :
    loewnerGe (A₁ + A₂) (B₁ + B₂) := by
  unfold loewnerGe at *
  have hsplit : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := by abel
  rw [hsplit]
  exact h1.add h2

theorem loewnerGe_sum {ι idx : Type} [Fintype idx] [DecidableEq idx]
    (s : Finset ι) {f g : ι → Matrix idx idx ℂ}
    (h : ∀ i ∈ s, loewnerGe (f i) (g i)) :
    loewnerGe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold loewnerGe at *
  rw [← Finset.sum_sub_distrib]
  exact Matrix.posSemidef_sum s h

theorem loewnerGe_smul_of_le {idx : Type} [Fintype idx] [DecidableEq idx]
    {A : Matrix idx idx ℂ} (hA : A.PosSemidef) {a b : ℝ} (hba : b ≤ a) :
    loewnerGe ((a : ℂ) • A) ((b : ℂ) • A) := by
  unfold loewnerGe
  have hsub : (a : ℂ) • A - (b : ℂ) • A = ((a - b : ℝ) : ℂ) • A := by
    rw [← sub_smul]
    push_cast
    rfl
  rw [hsub]
  exact posSemidef_complex_smul hA (sub_nonneg.mpr hba)

theorem hasOperatorGap_mono {idx : Type} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.PosSemidef) {γ₁ γ₂ : ℝ}
    (hgap : HasOperatorGap H γ₂) (hle : γ₁ ≤ γ₂) :
    HasOperatorGap H γ₁ :=
  loewnerGe_trans hgap (loewnerGe_smul_of_le hH hle)

theorem symmAnticomm_comm {idx : Type} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) : symmAnticomm A B = symmAnticomm B A := by
  simp [symmAnticomm, add_comm]

theorem re_star_dotProduct_self_pos {idx : Type} [Fintype idx]
    {ψ : idx → ℂ} (hψ : ψ ≠ 0) : 0 < Complex.re (star ψ ⬝ᵥ ψ) := by
  have hne : ∃ i : idx, ψ i ≠ 0 := Function.ne_iff.mp hψ
  rcases hne with ⟨i₀, hi₀⟩
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [Complex.mul_re] using add_nonneg (mul_self_nonneg (ψ i).re) (mul_self_nonneg (ψ i).im)
  · have hns : 0 < Complex.normSq (ψ i₀) := Complex.normSq_pos.mpr hi₀
    simpa [Complex.normSq_apply, Complex.mul_re] using hns

/-- Every nonzero eigenvalue `μ ≠ 0` of a positive semidefinite operator `H` satisfying
`HasOperatorGap H γ` obeys `0 < μ` and `γ ≤ μ`. -/
theorem eigenvalue_ge_of_hasOperatorGap {idx : Type} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.PosSemidef) {γ μ : ℝ}
    (hgap : HasOperatorGap H γ) {ψ : idx → ℂ} (hψ : ψ ≠ 0)
    (heig : H.mulVec ψ = (μ : ℂ) • ψ) (hμ0 : μ ≠ 0) :
    0 < μ ∧ γ ≤ μ := by
  have hnorm : 0 < Complex.re (star ψ ⬝ᵥ ψ) := re_star_dotProduct_self_pos hψ
  have h1 : 0 ≤ Complex.re (star ψ ⬝ᵥ (H.mulVec ψ)) := hH.re_dotProduct_nonneg ψ
  rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h1
  have hμ_nonneg : 0 ≤ μ := nonneg_of_mul_nonneg_left h1 hnorm
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg hμ0.symm
  have hH2 : (H * H).mulVec ψ = ((μ ^ 2 : ℝ) : ℂ) • ψ := by
    rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul]
    push_cast
    ring_nf
  have h2 : 0 ≤ Complex.re (star ψ ⬝ᵥ ((H * H - (γ : ℂ) • H).mulVec ψ)) :=
    hgap.re_dotProduct_nonneg ψ
  have hvec : (H * H - (γ : ℂ) • H).mulVec ψ = ((μ * (μ - γ) : ℝ) : ℂ) • ψ := by
    rw [sub_mulVec, hH2, smul_mulVec, heig]
    ext i; simp; ring
  rw [hvec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  have hprod : 0 ≤ μ * (μ - γ) := nonneg_of_mul_nonneg_left h2 hnorm
  have hsub : 0 ≤ μ - γ := nonneg_of_mul_nonneg_right hprod hμ_pos
  exact ⟨hμ_pos, sub_nonneg.mp hsub⟩

/-- A nonzero eigenvector `H ψ = μ ψ` with `0 < μ < γ` refutes `HasOperatorGap H γ`. -/
theorem not_hasOperatorGap_of_eigenvalue_lt {idx : Type} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} {γ μ : ℝ} {ψ : idx → ℂ}
    (hψ : ψ ≠ 0) (heig : H.mulVec ψ = (μ : ℂ) • ψ) (hμ : 0 < μ) (hlt : μ < γ) :
    ¬ HasOperatorGap H γ := by
  intro hgap
  have hnorm : 0 < Complex.re (star ψ ⬝ᵥ ψ) := re_star_dotProduct_self_pos hψ
  have hH2 : (H * H).mulVec ψ = ((μ ^ 2 : ℝ) : ℂ) • ψ := by
    rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul]
    push_cast
    ring_nf
  have h2 : 0 ≤ Complex.re (star ψ ⬝ᵥ ((H * H - (γ : ℂ) • H).mulVec ψ)) :=
    hgap.re_dotProduct_nonneg ψ
  have hvec : (H * H - (γ : ℂ) • H).mulVec ψ = ((μ * (μ - γ) : ℝ) : ℂ) • ψ := by
    rw [sub_mulVec, hH2, smul_mulVec, heig]
    ext i; simp; ring
  rw [hvec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  have hneg : μ * (μ - γ) * Complex.re (star ψ ⬝ᵥ ψ) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ (sub_neg.mpr hlt)) hnorm
  linarith

/-- Every eigenvector `H ψ = μ ψ` of a Hermitian matrix `H` with `μ ≠ 0` is orthogonal to `ker H`. -/
theorem orthog_ker_of_eigenvalue_ne_zero {idx : Type} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian) {μ : ℝ} (hμ : μ ≠ 0)
    {ψ : idx → ℂ} (heig : H.mulVec ψ = (μ : ℂ) • ψ) :
    ∀ φ : idx → ℂ, H.mulVec φ = 0 → star φ ⬝ᵥ ψ = 0 := by
  intro φ hφ
  have h1 : star φ ⬝ᵥ (H.mulVec ψ) = (μ : ℂ) * (star φ ⬝ᵥ ψ) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : star φ ⬝ᵥ (H.mulVec ψ) = 0 := by
    calc
      star φ ⬝ᵥ (H.mulVec ψ) = (star φ ᵥ* H) ⬝ᵥ ψ := dotProduct_mulVec (star φ) H ψ
      _ = (star φ ᵥ* Hᴴ) ⬝ᵥ ψ := by rw [hH.eq]
      _ = star (H.mulVec φ) ⬝ᵥ ψ := by rw [star_mulVec]
      _ = 0 := by rw [hφ, star_zero, zero_dotProduct]
  rw [h1] at h2
  exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hμ)

/-! ## 2. Cyclic Shift and Cyclic Distance on `Fin m` -/

theorem cycStep_zero {m : ℕ} [NeZero m] (i : Fin m) : cycStep 0 i = i := by
  ext
  simp [cycStep, Nat.mod_eq_of_lt i.isLt]

theorem cycStep_add {m : ℕ} [NeZero m] (a b : ℕ) (i : Fin m) :
    cycStep a (cycStep b i) = cycStep (b + a) i := by
  ext
  simp [cycStep, Nat.add_assoc]

theorem cycStep_bijective {m : ℕ} [NeZero m] (k : ℕ) :
    Function.Bijective (cycStep (m := m) k) := by
  have hm : 0 < m := NeZero.pos m
  let invK : ℕ := m - k % m
  refine Function.bijective_iff_has_inverse.mpr ⟨cycStep invK, ?_, ?_⟩
  · intro i
    ext
    simp only [cycStep]
    have hklt : k % m < m := Nat.mod_lt k hm
    have hsum : k % m + invK = m := Nat.add_sub_of_le (le_of_lt hklt)
    calc
      ((i.val + k) % m + invK) % m
          = ((i.val % m + k % m) % m + invK % m) % m := by
            rw [← Nat.add_mod (i.val) k, Nat.add_mod_mod]
      _ = (i.val % m + (k % m + invK)) % m := by
            rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      _ = i.val := by
            rw [Nat.mod_eq_of_lt i.isLt, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · intro i
    ext
    simp only [cycStep]
    have hklt : k % m < m := Nat.mod_lt k hm
    have hsum : invK + k % m = m := Nat.sub_add_cancel (le_of_lt hklt)
    calc
      ((i.val + invK) % m + k) % m
          = ((i.val + invK) % m + k % m) % m := by rw [Nat.add_mod_mod]
      _ = (i.val + (invK + k % m)) % m := by rw [Nat.mod_add_mod, Nat.add_assoc]
      _ = i.val := by rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem sum_cycStep {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M]
    (k : ℕ) (f : Fin m → M) :
    (∑ i : Fin m, f (cycStep k i)) = ∑ i : Fin m, f i :=
  Fintype.sum_bijective (cycStep k) (cycStep_bijective k) (fun i => f (cycStep k i)) f
    (fun _ => rfl)

theorem cyclicDist_symm {m : ℕ} (i j : Fin m) :
    cyclicDist i j = cyclicDist j i := by
  simp [cyclicDist, min_comm]

private theorem mod_diff_cases {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ((a + m - b) % m = if b ≤ a then a - b else a + m - b) := by
  split_ifs with h
  · have h1 : a + m - b = (a - b) + m := by omega
    have hlt : a - b < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hlt : a + m - b < m := by omega
    exact Nat.mod_eq_of_lt hlt

theorem cyclicDist_eq_zero_iff {m : ℕ} (i j : Fin m) :
    cyclicDist i j = 0 ↔ j = i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  unfold cyclicDist
  rw [mod_diff_cases i.isLt j.isLt, mod_diff_cases j.isLt i.isLt]
  constructor
  · intro h
    ext
    split_ifs at h <;> omega
  · rintro rfl
    simp

theorem cyclicDist_eq_one_iff {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (i j : Fin m) :
    cyclicDist i j = 1 ↔ (j = cycStep 1 i ∨ i = cycStep 1 j) := by
  unfold cyclicDist cycStep
  rw [mod_diff_cases i.isLt j.isLt, mod_diff_cases j.isLt i.isLt]
  have hi := i.isLt
  have hj := j.isLt
  have step_val : ∀ x : Fin m, (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
    intro x
    have hx := x.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hxm : x.val + 1 = m := by omega
      rw [hxm, Nat.mod_self]
  constructor
  · intro h
    split_ifs at h with hji hij
    · have heq : i.val = j.val := by omega
      omega
    · have h1 : i.val - j.val = 1 ∨ j.val + m - i.val = 1 := by omega
      rcases h1 with h1 | h1
      · right
        ext
        simp only [step_val]
        split_ifs <;> omega
      · left
        ext
        simp only [step_val]
        split_ifs <;> omega
    · have h1 : i.val + m - j.val = 1 ∨ j.val - i.val = 1 := by omega
      rcases h1 with h1 | h1
      · right
        ext
        simp only [step_val]
        split_ifs <;> omega
      · left
        ext
        simp only [step_val]
        split_ifs <;> omega
    · omega
  · intro h
    rcases h with h | h
    · have hjv : j.val = (i.val + 1) % m := congrArg Fin.val h
      rw [step_val] at hjv
      split_ifs at hjv ⊢ <;> omega
    · have hiv : i.val = (j.val + 1) % m := congrArg Fin.val h
      rw [step_val] at hiv
      split_ifs at hiv ⊢ <;> omega

theorem not_both_cycStep_one {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (i j : Fin m) :
    ¬ (j = cycStep 1 i ∧ i = cycStep 1 j) := by
  rintro ⟨hj, hi⟩
  have h2 : cycStep 2 i = i := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← cycStep_add, ← hj, ← hi]
  have hv : (i.val + 2) % m = i.val := congrArg Fin.val h2
  have hlt := i.isLt
  by_cases h : i.val + 2 < m
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have hsub : i.val + 2 = (i.val + 2 - m) + m := by omega
    have hlt2 : i.val + 2 - m < m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv
    omega

theorem cyclicDist_eq_two_iff {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) (i j : Fin m) :
    cyclicDist i j = 2 ↔ (j = cycStep 2 i ∨ i = cycStep 2 j) := by
  unfold cyclicDist cycStep
  rw [mod_diff_cases i.isLt j.isLt, mod_diff_cases j.isLt i.isLt]
  have hi := i.isLt
  have hj := j.isLt
  have step2_val : ∀ x : Fin m, (x.val + 2) % m =
      if x.val + 2 < m then x.val + 2 else x.val + 2 - m := by
    intro x
    have hx := x.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hlt2 : x.val + 2 - m < m := by omega
      have hmod : (x.val + 2) % m = (x.val + 2 - m + m) % m := by
        congr 1; omega
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  constructor
  · intro h
    split_ifs at h with hji hij
    · omega
    · have h2 : i.val - j.val = 2 ∨ j.val + m - i.val = 2 := by omega
      rcases h2 with h2 | h2
      · right
        ext
        simp only [step2_val]
        split_ifs <;> omega
      · left
        ext
        simp only [step2_val]
        split_ifs <;> omega
    · have h2 : i.val + m - j.val = 2 ∨ j.val - i.val = 2 := by omega
      rcases h2 with h2 | h2
      · right
        ext
        simp only [step2_val]
        split_ifs <;> omega
      · left
        ext
        simp only [step2_val]
        split_ifs <;> omega
    · omega
  · intro h
    rcases h with h | h
    · have hjv : j.val = (i.val + 2) % m := congrArg Fin.val h
      rw [step2_val] at hjv
      split_ifs at hjv ⊢ <;> omega
    · have hiv : i.val = (j.val + 2) % m := congrArg Fin.val h
      rw [step2_val] at hiv
      split_ifs at hiv ⊢ <;> omega

theorem not_both_cycStep_two {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) (i j : Fin m) :
    ¬ (j = cycStep 2 i ∧ i = cycStep 2 j) := by
  rintro ⟨hj, hi⟩
  have h4 : cycStep 4 i = i := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, ← cycStep_add, ← hj, ← hi]
  have hv : (i.val + 4) % m = i.val := congrArg Fin.val h4
  have hlt := i.isLt
  by_cases h : i.val + 4 < m
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have hsub : i.val + 4 = (i.val + 4 - m) + m := by omega
    have hlt2 : i.val + 4 - m < m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv
    omega

/-! ## 3. Theorem 1: Translation-Free Periodic Ring Decomposition -/

private theorem sum_filter_cycStep_pair {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M]
    (k : ℕ) (_hne : ∀ i : Fin m, cycStep k i ≠ i)
    (hdisj : ∀ i j : Fin m, ¬ (j = cycStep k i ∧ i = cycStep k j))
    (F : Fin m → Fin m → M) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 = cycStep k p.1 ∨ p.1 = cycStep k p.2),
        F p.1 p.2) =
      ∑ i : Fin m, (F i (cycStep k i) + F (cycStep k i) i) := by
  let sA : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => p.2 = cycStep k p.1)
  let sB : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => p.1 = cycStep k p.2)
  have hunion :
      Finset.univ.filter (fun p : Fin m × Fin m => p.2 = cycStep k p.1 ∨ p.1 = cycStep k p.2) =
        sA ∪ sB := by
    ext p
    simp [sA, sB]
  have hdisj_set : Disjoint sA sB := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact hdisj p.1 p.2 ⟨hpA, hpB⟩
  rw [hunion, Finset.sum_union hdisj_set]
  have hsumA : (∑ p ∈ sA, F p.1 p.2) = ∑ i : Fin m, F i (cycStep k i) := by
    rw [show sA = Finset.univ.image (fun i : Fin m => (i, cycStep k i)) by
      ext ⟨a, b⟩
      simp [sA, eq_comm]]
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).1
  have hsumB : (∑ p ∈ sB, F p.1 p.2) = ∑ i : Fin m, F (cycStep k i) i := by
    rw [show sB = Finset.univ.image (fun j : Fin m => (cycStep k j, j)) by
      ext ⟨a, b⟩
      simp [sB, eq_comm]]
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).2
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]

/-- Cyclic re-indexing identity for the sum of tapered 3-bond operators around a ring of any
positive length `m`:
`∑_{i} M(h_i, h_{i+1}, h_{i+2}) = ∑_i h_i + ∑_i {h_i, h_{i+1}} + ∑_i {h_i, h_{i+2}}`. -/
theorem sum_taperedTripleOp_eq {m : ℕ} [NeZero m]
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ) :
    (∑ i : Fin m, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) =
      (∑ i : Fin m, h i) +
        (∑ i : Fin m, symmAnticomm (h i) (h (cycStep 1 i))) +
        (∑ i : Fin m, symmAnticomm (h i) (h (cycStep 2 i))) := by
  have hs1 : (∑ i : Fin m, h (cycStep 1 i)) = ∑ i : Fin m, h i :=
    sum_cycStep 1 h
  have hs2 : (∑ i : Fin m, h (cycStep 2 i)) = ∑ i : Fin m, h i :=
    sum_cycStep 2 h
  have ha1 :
      (∑ i : Fin m, symmAnticomm (h (cycStep 1 i)) (h (cycStep 2 i))) =
        ∑ i : Fin m, symmAnticomm (h i) (h (cycStep 1 i)) := by
    have hstep : ∀ i : Fin m, cycStep 2 i = cycStep 1 (cycStep 1 i) := fun i =>
      (cycStep_add 1 1 i).symm
    simp_rw [hstep]
    exact sum_cycStep 1 (fun j => symmAnticomm (h j) (h (cycStep 1 j)))
  unfold taperedTripleOp
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hs1, hs2, ha1]
  module

/-- **Theorem 1a (Translation-Free Periodic Ring Decomposition Identity):**
For any integer `m ≥ 5` and any family of orthogonal projections `h : Fin m → M_idx(ℂ)` (without
assuming translation invariance),
`(H_m^∘)^2 - ∑_{i=0}^{m-1} M(h_i, h_{i+1}, h_{i+2}) = ∑_{d_m(i,j) ≥ 3} h_i h_j`. -/
theorem periodic_ring_decomposition_eq {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ) (hproj : ∀ i : Fin m, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h -
        (∑ i : Fin m, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => 3 ≤ cyclicDist p.1 p.2),
        h p.1 * h p.2 := by
  have hm3 : 3 ≤ m := by omega
  have hprod :
      periodicRingHam h * periodicRingHam h =
        ∑ p : Fin m × Fin m, h p.1 * h p.2 := by
    unfold periodicRingHam
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  let s0 := Finset.univ.filter (fun p : Fin m × Fin m => cyclicDist p.1 p.2 = 0)
  let s1 := Finset.univ.filter (fun p : Fin m × Fin m => cyclicDist p.1 p.2 = 1)
  let s2 := Finset.univ.filter (fun p : Fin m × Fin m => cyclicDist p.1 p.2 = 2)
  let s3 := Finset.univ.filter (fun p : Fin m × Fin m => 3 ≤ cyclicDist p.1 p.2)
  have hpart01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro p h0 h1; simp [s0, s1] at h0 h1; omega
  have hpart012 : Disjoint (s0 ∪ s1) s2 := by
    rw [Finset.disjoint_left]; intro p h01 h2; simp [s0, s1, s2] at h01 h2; omega
  have hpart0123 : Disjoint ((s0 ∪ s1) ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro p h012 h3; simp [s0, s1, s2, s3] at h012 h3; omega
  have hcover : (Finset.univ : Finset (Fin m × Fin m)) = ((s0 ∪ s1) ∪ s2) ∪ s3 := by
    ext p
    simp only [s0, s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      true_iff]
    omega
  have hsum_all :
      (∑ p : Fin m × Fin m, h p.1 * h p.2) =
        (∑ p ∈ s0, h p.1 * h p.2) + (∑ p ∈ s1, h p.1 * h p.2) +
          (∑ p ∈ s2, h p.1 * h p.2) + (∑ p ∈ s3, h p.1 * h p.2) := by
    conv_lhs => rw [hcover]
    rw [Finset.sum_union hpart0123, Finset.sum_union hpart012, Finset.sum_union hpart01]
  have hs0_eq : (∑ p ∈ s0, h p.1 * h p.2) = ∑ i : Fin m, h i := by
    have hs0_im : s0 = Finset.univ.image (fun i : Fin m => (i, i)) := by
      ext ⟨a, b⟩
      simp [s0, cyclicDist_eq_zero_iff, eq_comm]
    rw [hs0_im, Finset.sum_image (fun x _ y _ hxy => (Prod.mk.inj hxy).1)]
    refine Finset.sum_congr rfl fun i _ => (hproj i).mul_self
  have hs1_eq : (∑ p ∈ s1, h p.1 * h p.2) = ∑ i : Fin m, symmAnticomm (h i) (h (cycStep 1 i)) := by
    have hs1_filt : s1 = Finset.univ.filter
        (fun p : Fin m × Fin m => p.2 = cycStep 1 p.1 ∨ p.1 = cycStep 1 p.2) := by
      ext p
      simp [s1, cyclicDist_eq_one_iff hm3]
    rw [hs1_filt]
    refine (sum_filter_cycStep_pair 1 ?_ (not_both_cycStep_one hm3) (fun a b => h a * h b)).trans ?_
    · intro i hi
      exact not_both_cycStep_one hm3 i i ⟨hi.symm, hi.symm⟩
    · rfl
  have hs2_eq : (∑ p ∈ s2, h p.1 * h p.2) = ∑ i : Fin m, symmAnticomm (h i) (h (cycStep 2 i)) := by
    have hs2_filt : s2 = Finset.univ.filter
        (fun p : Fin m × Fin m => p.2 = cycStep 2 p.1 ∨ p.1 = cycStep 2 p.2) := by
      ext p
      simp [s2, cyclicDist_eq_two_iff hm5]
    rw [hs2_filt]
    refine (sum_filter_cycStep_pair 2 ?_ (not_both_cycStep_two hm5) (fun a b => h a * h b)).trans ?_
    · intro i hi
      exact not_both_cycStep_two hm5 i i ⟨hi.symm, hi.symm⟩
    · rfl
  rw [hprod, hsum_all, hs0_eq, hs1_eq, hs2_eq, sum_taperedTripleOp_eq]
  abel

/-- **Theorem 1b (Translation-Free Periodic Ring Operator Inequality):**
For any `m ≥ 5` and any orthogonal projections `h : Fin m → M_idx(ℂ)` commuting at cyclic distance
`d_m(i, j) ≥ 2` (with zero translation-invariance assumption),
`(H_m^∘)^2 ⪰ ∑_{i=0}^{m-1} M(h_i, h_{i+1}, h_{i+2})`. -/
theorem periodic_ring_decomposition_loewnerGe {m : ℕ} [NeZero m] (hm5 : 5 ≤ m)
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin m → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin m, IsOrthoProj (h i))
    (hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i) :
    loewnerGe (periodicRingHam h * periodicRingHam h)
      (∑ i : Fin m, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) := by
  unfold loewnerGe
  rw [periodic_ring_decomposition_eq hm5 h hproj]
  refine Matrix.posSemidef_sum _ fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact (hproj p.1).posSemidef_mul_of_comm (hproj p.2) (hcomm p.1 p.2 (by omega))

/-- **Theorem 1c (Exact Five-Site Ring Operator Equality):**
At `m = 5`, the cyclic distance satisfies `d_5(i, j) ≤ 2` for every pair `(i, j)`, so
`(H_5^∘)^2 = ∑_{i=0}^4 M(h_i, h_{i+1}, h_{i+2})` holds with exact operator equality. -/
theorem periodic_ring_decomposition_five
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin 5 → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin 5, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h =
      ∑ i : Fin 5, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i)) := by
  have hsub := periodic_ring_decomposition_eq (le_refl 5) h hproj
  have hempty :
      Finset.univ.filter (fun p : Fin 5 × Fin 5 => 3 ≤ cyclicDist p.1 p.2) = ∅ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    fin_cases i <;> fin_cases j <;> decide
  rw [hempty, Finset.sum_empty] at hsub
  exact sub_eq_zero.mp hsub

/-- **Theorem 1d (Four-Site Ring Wrap-Around Identity):**
At `m = 4`, the distance-2 pairs `{0, 2}` and `{1, 3}` are double-counted around the 4-cycle:
`(H_4^∘)^2 - ∑_{i=0}^3 M(h_i, h_{i+1}, h_{i+2}) = -({h_0, h_2} + {h_1, h_3})`. -/
theorem periodic_ring_four_wrap_identity
    {idx : Type} [Fintype idx] [DecidableEq idx]
    (h : Fin 4 → Matrix idx idx ℂ)
    (hproj : ∀ i : Fin 4, IsOrthoProj (h i)) :
    periodicRingHam h * periodicRingHam h -
        (∑ i : Fin 4, taperedTripleOp (h i) (h (cycStep 1 i)) (h (cycStep 2 i))) =
      -(symmAnticomm (h 0) (h 2) + symmAnticomm (h 1) (h 3)) := by
  rw [sum_taperedTripleOp_eq]
  unfold periodicRingHam symmAnticomm
  simp only [Fin.sum_univ_four]
  have hc10 : cycStep 1 (0 : Fin 4) = 1 := by decide
  have hc11 : cycStep 1 (1 : Fin 4) = 2 := by decide
  have hc12 : cycStep 1 (2 : Fin 4) = 3 := by decide
  have hc13 : cycStep 1 (3 : Fin 4) = 0 := by decide
  have hc20 : cycStep 2 (0 : Fin 4) = 2 := by decide
  have hc21 : cycStep 2 (1 : Fin 4) = 3 := by decide
  have hc22 : cycStep 2 (2 : Fin 4) = 0 := by decide
  have hc23 : cycStep 2 (3 : Fin 4) = 1 := by decide
  rw [hc10, hc11, hc12, hc13, hc20, hc21, hc22, hc23]
  simp only [add_mul, mul_add, (hproj 0).mul_self, (hproj 1).mul_self,
    (hproj 2).mul_self, (hproj 3).mul_self]
  abel

end FrustrationFreeGaps
