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
# Theorems 4, 5, and 6: Weighted Two-Projector Identity, Collatz–Wielandt Conflict-Graph Criterion, and Universal Gram Tightness (`FrustrationFreeGaps.TwoProjectorAndGraph`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
1. **Theorem 4 (`two_projector_one_square_identity`, `two_projector_weighted_posSemidef`):**
   Exact polynomial idempotent identity over any `ℝ`-algebra (factor `lStar * Q * lHat`; specializing to
   `lHatᴴ * lHat` for orthogonal projections) and Loewner positivity `{P, Q} + c(t P + t⁻¹ Q) ⪰ 0`
   for orthogonal projections satisfying the pairwise gap hypothesis `HasOperatorGap (P + Q) (1 - c)`
   (`c ∈ [0, 1]`, `t > 0`).
2. **Theorem 5 (`collatz_wielandt_conflict_gap`, `collatz_wielandt_spectral_gap`,
   `lieb_conflict_gap_bound`, `heavyHex_conflict_gap_bound`, `comb_conflict_gap_bound`):**
   For orthogonal projections commuting off conflict edges and symmetric edge weights `c(e, e') ∈ [0, 1]`
   certifying pairwise gaps `HasOperatorGap (h_e + h_{e'}) (1 - c(e, e'))` on every conflict edge:
   weighted Collatz–Wielandt operator lower bound `H^2 ⪰ (1 - ρ) H` for positive row weights `w > 0`
   with `A_c(Γ) w ≤ ρ w`, spectral-radius operator lower bound `H^2 ⪰ (1 - ρ) H` for any `ρ ≥ 0` with
   `ρ I - A_c(Γ) ⪰ 0` (in particular `ρ = λ_max(A_c(Γ))`, positive when `< 1`), and strict threshold
   improvements over max-degree criteria on 2D Lieb (`3/4 < 5/6`), heavy-hex (`2/3 < 3/4`), and comb (`(5 - √5)/4 < 3/4`).
3. **Theorem 6 (`gram_conflict_graph_tightness`):**
   On every finite simple graph with at least one edge (`μ = λ_max(Γ) ≥ 1`) and every `c` in the strict
   interval `0 < c < 1 / μ`, universal spectral-factorization Gram rank-1 projector construction on
   `ℂ ⊕ ℂ^{|E|}` (`Option E`, diagonalizing `G = I - c A` and taking square roots of its positive
   eigenvalues to form `B = U D^{1/2}` with `B Bᴴ = G`) achieving frustration-freeness, exact
   conflict-graph commutativity, exact pairwise gap `1 - c` on every edge, and exact positive global
   spectral gap `1 - c μ > 0`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Theorem 4: Weighted Two-Projector Algebra Identity and Operator Positivity -/

/-- **Theorem 4a (Exact Two-Projector Algebra Identity):** Over any `ℝ`-algebra `A`, for idempotents `P^2 = P`, `Q^2 = Q`,
scalars `c, t ∈ ℝ`, `rHat = (c+1)1 + (t-1)P`, `lStar = c·1 + t P`, `lHat = Q * lStar`: `t(c+t)^2 (PQ+QP) + c t^2(c+t)^2 P + c(c+t)^2 Q =`
`t^2 (rHat * gap * rHat) + (1-t)(ct+c+2t) (lStar * Q * lHat)`; for orthogonal projections (`two_projector_weighted_posSemidef`), `lStar * Q * lHat = lHatᴴ * lHat`. -/
theorem two_projector_one_square_identity {A : Type} [Ring A] [Algebra ℝ A]
    (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) (c t : ℝ) :
    let gap := P * Q + Q * P + c • (P + Q)
    let rHat := (c + 1) • (1 : A) + (t - 1) • P
    let lStar := c • (1 : A) + t • P
    let lHat := Q * lStar
    (t * (c + t) ^ 2) • (P * Q + Q * P) + (c * t ^ 2 * (c + t) ^ 2) • P + (c * (c + t) ^ 2) • Q =
      (t ^ 2) • (rHat * gap * rHat) +
        ((1 - t) * (c * t + c + 2 * t)) • (lStar * Q * lHat) := by
  have hP_left : ∀ X : A, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hP]
  have hQ_left : ∀ X : A, Q * (Q * X) = Q * X := fun X => by rw [← mul_assoc, hQ]
  dsimp only
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, add_smul, smul_smul, mul_assoc, hP, hQ, hP_left, hQ_left]
  module

private theorem two_projector_weighted_le_one {idx : Type} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q)
    {c t : ℝ} (hc0 : 0 ≤ c) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hgap : HasOperatorGap (P + Q) (1 - c)) :
    (symmAnticomm P Q + (c : ℂ) • ((t : ℂ) • P + ((1 / t : ℝ) : ℂ) • Q)).PosSemidef := by
  let G : Matrix idx idx ℂ := (P + Q) * (P + Q) - ((1 - c : ℝ) : ℂ) • (P + Q)
  have hG_eq : G = P * Q + Q * P + (c : ℂ) • (P + Q) := by
    dsimp [G]
    simp only [add_mul, mul_add, hP.mul_self, hQ.mul_self]
    module
  let Rhat : Matrix idx idx ℂ := ((c + 1 : ℝ) : ℂ) • (1 : Matrix idx idx ℂ) + ((t - 1 : ℝ) : ℂ) • P
  let Lstar : Matrix idx idx ℂ := (c : ℂ) • (1 : Matrix idx idx ℂ) + (t : ℂ) • P
  let Lhat : Matrix idx idx ℂ := Q * Lstar
  have hR_h : Rhatᴴ = Rhat := by
    dsimp [Rhat]
    simp [conjTranspose_add, conjTranspose_smul, hP.conjTranspose_eq]
  have hL_h : Lhatᴴ = Lstar * Q := by
    dsimp [Lhat, Lstar]
    simp [conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
      hP.conjTranspose_eq, hQ.conjTranspose_eq]
  have hL_sq : Lhatᴴ * Lhat = Lstar * Q * Lhat := by rw [hL_h]
  have hd_pos : 0 < t * (c + t) ^ 2 := mul_pos ht0 (sq_pos_of_pos (by linarith))
  have hd_ne : (t * (c + t) ^ 2 : ℝ) ≠ 0 := ne_of_gt hd_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  -- Specialize the ℝ-algebra identity to Matrix idx idx ℂ:
  have hid_real := two_projector_one_square_identity (A := Matrix idx idx ℂ) P Q hP.mul_self hQ.mul_self c t
  have hcoe : ∀ (r : ℝ) (M : Matrix idx idx ℂ), r • M = (r : ℂ) • M :=
    fun r M => by ext i j; simp [Complex.real_smul]
  simp only [hcoe] at hid_real
  have hlhs :
      ((t * (c + t) ^ 2 : ℝ) : ℂ) •
          (symmAnticomm P Q + (c : ℂ) • ((t : ℂ) • P + ((1 / t : ℝ) : ℂ) • Q)) =
        ((t * (c + t) ^ 2 : ℝ) : ℂ) • (P * Q + Q * P) +
          ((c * t ^ 2 * (c + t) ^ 2 : ℝ) : ℂ) • P +
          ((c * (c + t) ^ 2 : ℝ) : ℂ) • Q := by
    unfold symmAnticomm
    simp only [smul_add, smul_smul]
    have hsc1 : ((t * (c + t) ^ 2 : ℝ) : ℂ) * ((c : ℂ) * (t : ℂ)) =
        ((c * t ^ 2 * (c + t) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hsc2 : ((t * (c + t) ^ 2 : ℝ) : ℂ) * ((c : ℂ) * ((1 / t : ℝ) : ℂ)) =
        ((c * (c + t) ^ 2 : ℝ) : ℂ) := by
      have hr : (t * (c + t) ^ 2) * (c * (1 / t)) = c * (c + t) ^ 2 := by field_simp
      exact_mod_cast hr
    rw [hsc1, hsc2]
    abel
  have hrhs :
      ((t ^ 2 : ℝ) : ℂ) • (Rhatᴴ * G * Rhat) +
          (((1 - t) * (c * t + c + 2 * t) : ℝ) : ℂ) • (Lhatᴴ * Lhat) =
        ((t ^ 2 : ℝ) : ℂ) • (Rhat * (P * Q + Q * P + (c : ℂ) • (P + Q)) * Rhat) +
          (((1 - t) * (c * t + c + 2 * t) : ℝ) : ℂ) • (Lstar * Q * Lhat) := by
    rw [hR_h, hG_eq, hL_sq]
  have hG_psd : G.PosSemidef := hgap
  have hscaled_psd :
      (((t * (c + t) ^ 2 : ℝ) : ℂ) •
        (symmAnticomm P Q + (c : ℂ) • ((t : ℂ) • P + ((1 / t : ℝ) : ℂ) • Q))).PosSemidef := by
    rw [hlhs, hid_real, ← hrhs]
    have p1 := posSemidef_complex_smul (posSemidef_congruence hG_psd Rhat) (r := t ^ 2) (by positivity)
    have p2 := posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self Lhat)
      (r := (1 - t) * (c * t + c + 2 * t)) (mul_nonneg (by linarith) (by nlinarith))
    exact p1.add p2
  have hunscale := posSemidef_complex_smul hscaled_psd
    (r := 1 / (t * (c + t) ^ 2)) (le_of_lt (one_div_pos.mpr hd_pos))
  rw [smul_smul] at hunscale
  have hcancel : ((1 / (t * (c + t) ^ 2) : ℝ) : ℂ) * ((t * (c + t) ^ 2 : ℝ) : ℂ) = 1 := by
    have hr : (1 / (t * (c + t) ^ 2)) * (t * (c + t) ^ 2) = 1 := by field_simp
    exact_mod_cast hr
  rwa [hcancel, one_smul] at hunscale

/-- **Theorem 4b (Weighted Two-Projector Operator Positivity Inequality):**
For any orthogonal projections `P, Q ∈ M_idx(ℂ)`, any `c ∈ [0, 1]` with `(P + Q)^2 ⪰ (1 - c)(P + Q)`,
and any weight parameter `t > 0`, `{P, Q} + c(t P + t⁻¹ Q)` is positive semidefinite. -/
theorem two_projector_weighted_posSemidef {idx : Type} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q)
    {c t : ℝ} (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (ht0 : 0 < t)
    (hgap : HasOperatorGap (P + Q) (1 - c)) :
    (symmAnticomm P Q + (c : ℂ) • ((t : ℂ) • P + ((1 / t : ℝ) : ℂ) • Q)).PosSemidef := by
  by_cases ht1 : t ≤ 1
  · exact two_projector_weighted_le_one hP hQ hc0 ht0 ht1 hgap
  · have ht1' : 1 < t := lt_of_not_ge ht1
    have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht0
    have hinv_le1 : 1 / t ≤ 1 := div_le_one_of_le₀ (le_of_lt ht1') (le_of_lt ht0)
    have hgap_symm : HasOperatorGap (Q + P) (1 - c) := by
      rwa [add_comm Q P]
    have hswap := two_projector_weighted_le_one hQ hP hc0 hinv_pos hinv_le1 hgap_symm
    have hinv_inv : (1 / (1 / t) : ℝ) = t := one_div_one_div t
    rw [hinv_inv, symmAnticomm_comm Q P, add_comm (((1 / t : ℝ) : ℂ) • Q) ((t : ℂ) • P)] at hswap
    exact hswap

/-! ## 2. Theorem 5(1)–(2): Collatz–Wielandt Conflict-Graph Spectral Gap Criterion -/

/-- **Theorem 5(1) (Weighted Collatz–Wielandt Conflict-Graph Spectral Gap Criterion):**
For any finite family of orthogonal projections `{h_e}_{e ∈ E}` commuting outside an irreflexive
symmetric conflict relation `adj`, with symmetric pairwise parameters `c_{e,e'} ∈ [0, 1]` satisfying
`HasOperatorGap (h_e + h_{e'}) (1 - c_{e,e'})` whenever `adj e e'`, and any positive weights `w > 0`:
if `(A_c w)_e ≤ ρ w_e` for every `e ∈ E`, then `HasOperatorGap (∑_e h_e) (1 - ρ)`. -/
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
    HasOperatorGap (∑ e : E, h e) (1 - ρ) := by
  let H : Matrix idx idx ℂ := ∑ e : E, h e
  let sDiag : Finset (E × E) := Finset.univ.filter (fun p => p.1 = p.2)
  let sAdj : Finset (E × E) := Finset.univ.filter (fun p => adj p.1 p.2)
  let sComm : Finset (E × E) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ adj p.1 p.2)
  have hd01 : Disjoint sDiag sAdj := by
    rw [Finset.disjoint_left]; rintro ⟨e1, e2⟩ h0 h1
    simp only [sDiag, sAdj, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    subst h0; exact hirrefl e1 h1
  have hd012 : Disjoint (sDiag ∪ sAdj) sComm := by
    rw [Finset.disjoint_left]; intro p h01 h2
    simp only [sDiag, sAdj, sComm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h01 h2
    rcases h01 with h0 | h1
    · exact h2.1 h0
    · exact h2.2 h1
  have hcover : (Finset.univ : Finset (E × E)) = (sDiag ∪ sAdj) ∪ sComm := by
    ext p
    simp only [sDiag, sAdj, sComm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    by_cases heq : p.1 = p.2
    · left; left; exact heq
    · by_cases hadj : adj p.1 p.2
      · left; right; exact hadj
      · right; exact ⟨heq, hadj⟩
  have hH2 : H * H =
      (∑ e : E, h e) + (∑ p ∈ sAdj, h p.1 * h p.2) + (∑ p ∈ sComm, h p.1 * h p.2) := by
    have hprod : H * H = ∑ p : E × E, h p.1 * h p.2 := by
      dsimp [H]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [hprod]
    conv_lhs => rw [hcover]
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
    congr 2
    have hdiag_im : sDiag = Finset.univ.image (fun e : E => (e, e)) := by
      ext ⟨a, b⟩; simp [sDiag, eq_comm]
    rw [hdiag_im, Finset.sum_image (fun x _ y _ hxy => (Prod.mk.inj hxy).1)]
    exact Finset.sum_congr rfl fun e _ => (hproj e).mul_self
  -- Swap bijection on sAdj:
  have hswap_adj : ∀ f : E × E → Matrix idx idx ℂ,
      (∑ p ∈ sAdj, f (p.2, p.1)) = ∑ p ∈ sAdj, f p := by
    intro f
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [sAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hsymm p.1 p.2 hp
    · intro a _ b _ hab
      ext
      · exact (Prod.mk.inj hab).2
      · exact (Prod.mk.inj hab).1
    · intro b hb
      refine ⟨(b.2, b.1), ?_, by ext <;> rfl⟩
      simp only [sAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hsymm b.1 b.2 hb
    · intro _ _; rfl
  have hsAdj_anti :
      (∑ p ∈ sAdj, h p.1 * h p.2) =
        (1 / 2 : ℂ) • ∑ p ∈ sAdj, symmAnticomm (h p.1) (h p.2) := by
    have h2 : (∑ p ∈ sAdj, symmAnticomm (h p.1) (h p.2)) =
        (∑ p ∈ sAdj, h p.1 * h p.2) + (∑ p ∈ sAdj, h p.2 * h p.1) := by
      unfold symmAnticomm; rw [Finset.sum_add_distrib]
    have hrev := hswap_adj (fun p => h p.1 * h p.2)
    dsimp only at hrev
    rw [h2, hrev]
    module
  -- Weighted penalty sum over sAdj equals ∑_e ((A_c w)_e / w_e) h_e:
  let penTerm : E × E → Matrix idx idx ℂ := fun p =>
    (c p.1 p.2 : ℂ) •
      ((((w p.2 / w p.1 : ℝ) : ℂ) • h p.1) + (((w p.1 / w p.2 : ℝ) : ℂ) • h p.2))
  have hpen_sum :
      (1 / 2 : ℂ) • (∑ p ∈ sAdj, penTerm p) =
        ∑ e : E, ((((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e := by
    have hpen_split :
        (∑ p ∈ sAdj, penTerm p) =
          (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1)) +
            (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.1 / w p.2) : ℝ) : ℂ) • h p.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold penTerm
      rw [smul_add, smul_smul, smul_smul]
      push_cast; rfl
    have hsecond_eq :
        (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.1 / w p.2) : ℝ) : ℂ) • h p.2)) =
          (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1)) := by
      rw [← hswap_adj (fun p => (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1))]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [sAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hce := (hc_edge p.1 p.2 hp).2.2.1
      dsimp only
      rw [hce]
    rw [hpen_split, hsecond_eq]
    have hhalf :
        (1 / 2 : ℂ) • ((∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1)) +
            (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1))) =
          ∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1) := by module
    rw [hhalf]
    -- Group sAdj by first coordinate e : E:
    have hgroup :
        (∑ p ∈ sAdj, (((c p.1 p.2 * (w p.2 / w p.1) : ℝ) : ℂ) • h p.1)) =
          ∑ e : E, ∑ e' : E,
            if adj e e' then (((c e e' * (w e' / w e) : ℝ) : ℂ) • h e) else 0 := by
      simp only [sAdj, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    rw [hgroup]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hpull :
        (∑ e' : E, if adj e e' then (((c e e' * (w e' / w e) : ℝ) : ℂ) • h e) else 0) =
          (∑ e' : E, ((if adj e e' then c e e' * (w e' / w e) else 0 : ℝ) : ℂ)) • h e := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> simp
    rw [hpull]
    congr 1
    have hmv : ((weightedConflictMatrix adj c).mulVec w) e / w e =
        ∑ e' : E, (if adj e e' then c e e' * (w e' / w e) else 0) := by
      simp only [weightedConflictMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    rw [hmv]
    push_cast; rfl
  -- Assemble the full SOS identity for H^2 - (1 - ρ) H:
  unfold HasOperatorGap loewnerGe
  change (H * H - ((1 - ρ : ℝ) : ℂ) • H).PosSemidef
  have hdecomp :
      H * H - ((1 - ρ : ℝ) : ℂ) • H =
        (1 / 2 : ℂ) • (∑ p ∈ sAdj, (symmAnticomm (h p.1) (h p.2) + penTerm p)) +
          (∑ p ∈ sComm, h p.1 * h p.2) +
          (∑ e : E, (((ρ - ((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e)) := by
    rw [hH2, hsAdj_anti, Finset.sum_add_distrib, smul_add, hpen_sum]
    have hH_unfold : ((1 - ρ : ℝ) : ℂ) • H = ∑ e : E, ((1 - ρ : ℝ) : ℂ) • h e :=
      Finset.smul_sum
    rw [hH_unfold]
    have he_comb :
        (∑ e : E, h e) - (∑ e : E, ((1 - ρ : ℝ) : ℂ) • h e) =
          (∑ e : E, ((((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e) +
            (∑ e : E, (((ρ - ((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      push_cast; module
    calc
      (∑ e : E, h e) + (1 / 2 : ℂ) • (∑ p ∈ sAdj, symmAnticomm (h p.1) (h p.2)) +
          (∑ p ∈ sComm, h p.1 * h p.2) - (∑ e : E, ((1 - ρ : ℝ) : ℂ) • h e)
        = (1 / 2 : ℂ) • (∑ p ∈ sAdj, symmAnticomm (h p.1) (h p.2)) +
            (∑ p ∈ sComm, h p.1 * h p.2) +
            ((∑ e : E, h e) - (∑ e : E, ((1 - ρ : ℝ) : ℂ) • h e)) := by abel
      _ = (1 / 2 : ℂ) • (∑ x ∈ sAdj, symmAnticomm (h x.1) (h x.2)) +
            (∑ e : E, ((((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e) +
            (∑ p ∈ sComm, h p.1 * h p.2) +
            (∑ e : E, (((ρ - ((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e)) := by
          rw [he_comb]; abel
  rw [hdecomp]
  have hp_adj : ((1 / 2 : ℂ) • (∑ p ∈ sAdj, (symmAnticomm (h p.1) (h p.2) + penTerm p))).PosSemidef := by
    have hhalf_c : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf_c]
    refine posSemidef_complex_smul (Matrix.posSemidef_sum sAdj fun p hp => ?_) (r := 1 / 2) (by norm_num)
    simp only [sAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hc0, hc1, _, hgap_p⟩ := hc_edge p.1 p.2 hp
    have ht_pos : 0 < w p.2 / w p.1 := div_pos (hw p.2) (hw p.1)
    have hinv_t : (1 / (w p.2 / w p.1) : ℝ) = w p.1 / w p.2 := one_div_div (w p.2) (w p.1)
    have h4 := two_projector_weighted_posSemidef (hproj p.1) (hproj p.2) hc0 hc1 ht_pos hgap_p
    rwa [hinv_t] at h4
  have hp_comm : (∑ p ∈ sComm, h p.1 * h p.2).PosSemidef := by
    refine Matrix.posSemidef_sum sComm fun p hp => ?_
    simp only [sComm, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (hproj p.1).posSemidef_mul_of_comm (hproj p.2) (hcomm p.1 p.2 hp.1 hp.2)
  have hp_slack : (∑ e : E, (((ρ - ((weightedConflictMatrix adj c).mulVec w) e / w e : ℝ) : ℂ) • h e)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun e _ => ?_
    have hle : ((weightedConflictMatrix adj c).mulVec w) e / w e ≤ ρ :=
      (div_le_iff₀ (hw e)).mpr (hrow e)
    exact posSemidef_complex_smul (hproj e).posSemidef (sub_nonneg.mpr hle)
  exact (hp_adj.add hp_comm).add hp_slack

/-- Every nonempty real symmetric matrix `A ∈ M_E(ℝ)` possesses a largest eigenvalue `μ` satisfying
`IsLargestEigenvalue A μ`. -/
theorem exists_largestEigenvalue_of_isHermitian {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {A : Matrix E E ℝ} (hA : A.IsHermitian) :
    ∃ μ : ℝ, IsLargestEigenvalue A μ := by
  have hcard : 0 < Fintype.card E := Fintype.card_pos
  let i₀ : Fin (Fintype.card E) := ⟨0, hcard⟩
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card E))
  let e₀ : E := eqv i₀
  let μ : ℝ := hA.eigenvalues e₀
  have hμ_eq : μ = hA.eigenvalues₀ i₀ := by
    dsimp [μ, Matrix.IsHermitian.eigenvalues, e₀]
    rw [Equiv.symm_apply_apply]
  refine ⟨μ, hA, ?_, ?_⟩
  · refine ⟨⇑(hA.eigenvectorBasis e₀), ?_, ?_⟩
    · exact (WithLp.ofLp_eq_zero 2).ne.mpr (hA.eigenvectorBasis.orthonormal.ne_zero e₀)
    · simpa using hA.mulVec_eigenvectorBasis e₀
  · -- Show μ • 1 - A is PosSemidef via spectral diagonalization:
    let U : Matrix E E ℝ := (hA.eigenvectorUnitary : Matrix E E ℝ)
    have hUU : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hspec : A = U * diagonal hA.eigenvalues * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA.spectral_theorem
    have hdiff_eq : μ • (1 : Matrix E E ℝ) - A =
        U * diagonal (fun e => μ - hA.eigenvalues e) * Uᴴ := by
      conv_lhs => rw [← hUU, hspec]
      calc
        μ • (U * Uᴴ) - U * diagonal hA.eigenvalues * Uᴴ
            = U * (μ • (1 : Matrix E E ℝ) - diagonal hA.eigenvalues) * Uᴴ := by
              simp only [mul_sub, sub_mul, Matrix.mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul]
        _ = U * diagonal (fun e => μ - hA.eigenvalues e) * Uᴴ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [Matrix.diagonal, hij]
    rw [hdiff_eq]
    refine (Matrix.PosSemidef.diagonal fun e => ?_).mul_mul_conjTranspose_same U
    rw [hμ_eq]
    dsimp [Matrix.IsHermitian.eigenvalues]
    have hle0 : i₀ ≤ eqv.symm e := Fin.zero_le _
    exact sub_nonneg.mpr (hA.eigenvalues₀_antitone hle0)

/-- **Theorem 5(2) (Spectral Conflict-Graph Operator-Gap Criterion):**
Under the shared finite undirected conflict-graph (`adj` irreflexive and symmetric),
orthogonal-projection (`hproj`), non-adjacent commutation (`hcomm`), and pairwise edge-gap
(`hc_edge`) hypotheses of Theorem 5(1) — replacing the positive row-weight certificate
`w > 0, A_c w ≤ ρ w` with the spectral condition `ρ ≥ 0` and `(ρ I - A_c(Γ)).PosSemidef`
(valid down to `ρ = λ_max(A_c(Γ))`, giving a positive gap when `ρ < 1`) —
`HasOperatorGap (∑_e h_e) (1 - ρ)` holds. -/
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
    HasOperatorGap (∑ e : E, h e) (1 - ρ) := by
  let A : Matrix E E ℝ := weightedConflictMatrix adj c
  have hA_herm : A.IsHermitian := by
    ext e e'
    simp only [A, weightedConflictMatrix, conjTranspose_apply, star_trivial,
      Matrix.of_apply]
    by_cases hadj : adj e' e
    · simp [hadj, hsymm e' e hadj, (hc_edge e' e hadj).2.2.1]
    · have hadj' : ¬ adj e e' := fun h1 => hadj (hsymm e e' h1)
      simp [hadj, hadj']
  have hA_nonneg : ∀ e e' : E, 0 ≤ A e e' := by
    intro e e'
    dsimp [A, weightedConflictMatrix]
    split_ifs with hadj
    · exact (hc_edge e e' hadj).1
    · exact le_refl 0
  -- Unit norm v ⬝ᵥ v = 1 for every eigenvectorBasis element:
  have heigvec_dot : ∀ i : E,
      (⇑(hA_herm.eigenvectorBasis i) : E → ℝ) ⬝ᵥ (⇑(hA_herm.eigenvectorBasis i) : E → ℝ) = 1 := by
    intro i
    have hon := hA_herm.eigenvectorBasis.orthonormal.1 i
    have h1 : @inner ℝ (EuclideanSpace ℝ E) _
        (hA_herm.eigenvectorBasis i) (hA_herm.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hon, one_pow]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h1
  -- Bound every eigenvalue |λ_i| ≤ ρ of nonnegative symmetric A:
  have heig_abs_le : ∀ i : E, |hA_herm.eigenvalues i| ≤ ρ := by
    intro i
    let v : E → ℝ := ⇑(hA_herm.eigenvectorBasis i)
    have hv_norm : v ⬝ᵥ v = 1 := heigvec_dot i
    have hv_eig : A.mulVec v = (hA_herm.eigenvalues i) • v := by
      simpa using hA_herm.mulVec_eigenvectorBasis i
    -- Upper bound λ_i ≤ ρ:
    have hup : hA_herm.eigenvalues i ≤ ρ := by
      have h1 := hdom.dotProduct_mulVec_nonneg v
      change 0 ≤ star v ⬝ᵥ ((ρ • (1 : Matrix E E ℝ) - A).mulVec v) at h1
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hv_eig,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h1
      linarith
    -- Lower bound -ρ ≤ λ_i via |v|:
    let av : E → ℝ := fun e => |v e|
    have hav_norm : av ⬝ᵥ av = 1 := by
      have hsq : av ⬝ᵥ av = v ⬝ᵥ v := by
        simp [dotProduct, av]
      rw [hsq, hv_norm]
    have hav_dom : av ⬝ᵥ (A.mulVec av) ≤ ρ := by
      have h1 := hdom.dotProduct_mulVec_nonneg av
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hav_norm, mul_one] at h1
      linarith
    have hquad_eq : v ⬝ᵥ (A.mulVec v) = hA_herm.eigenvalues i := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hquad_abs : -(av ⬝ᵥ (A.mulVec av)) ≤ v ⬝ᵥ (A.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => ?_
      dsimp [av]
      have hnn := hA_nonneg e e'
      have habs : -( |v e| * (A e e' * |v e'|) ) ≤ v e * (A e e' * v e') := by
        have hle_abs : |v e * (A e e' * v e')| ≤ |v e| * (A e e' * |v e'|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hnn]
        exact neg_le_of_abs_le hle_abs
      exact habs
    exact abs_le.mpr ⟨by linarith, hup⟩
  -- Spectral entry bound on powers A^k: |(A^k)_{e, e'}| ≤ card(E) * ρ^k:
  let U : Matrix E E ℝ := (hA_herm.eigenvectorUnitary : Matrix E E ℝ)
  have hU_entry : ∀ e i : E, |U e i| ≤ 1 := by
    intro e i
    have hsum1 : (∑ x : E, (U x i) ^ 2) = 1 := by
      simpa [dotProduct, U, sq] using heigvec_dot i
    have hle1 : (U e i) ^ 2 ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (fun x _ => sq_nonneg (U x i)) (Finset.mem_univ e)
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hUU_star : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
  have hApow_spec : ∀ k : ℕ, A ^ k = U * diagonal (fun i => (hA_herm.eigenvalues i) ^ k) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, diagonal_one, mul_one]
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary).symm
    | succ k ih =>
      have hspec1 : A = U * diagonal hA_herm.eigenvalues * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hA_herm.spectral_theorem
      conv_lhs => rw [pow_succ, ih]; enter [2]; rw [hspec1]
      calc
        (U * diagonal (fun i => hA_herm.eigenvalues i ^ k) * Uᴴ) *
            (U * diagonal hA_herm.eigenvalues * Uᴴ)
            = U * diagonal (fun i => hA_herm.eigenvalues i ^ k) * (Uᴴ * U) *
                diagonal hA_herm.eigenvalues * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => hA_herm.eigenvalues i ^ k) * diagonal hA_herm.eigenvalues) * Uᴴ := by
              rw [hUU_star, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => hA_herm.eigenvalues i ^ (k + 1)) * Uᴴ := by
              rw [diagonal_mul_diagonal]
              refine congrArg (fun d => U * d * Uᴴ) (congrArg diagonal (funext fun i => ?_))
              exact (pow_succ _ _).symm
  have hApow_nonneg : ∀ (k : ℕ) (e e' : E), 0 ≤ (A ^ k) e e' := by
    intro k
    induction k with
    | zero =>
      intro e e'
      by_cases he : e = e'
      · subst he; simp
      · simp [Matrix.one_apply_ne he]
    | succ k ih =>
      intro e e'
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih e x) (hA_nonneg x e')
  have hApow_le : ∀ (k : ℕ) (e e' : E), (A ^ k) e e' ≤ (Fintype.card E : ℝ) * ρ ^ k := by
    intro k e e'
    rw [hApow_spec k, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, star_trivial]
    calc
      (∑ i : E, U e i * hA_herm.eigenvalues i ^ k * U e' i)
          ≤ ∑ i : E, |U e i * hA_herm.eigenvalues i ^ k * U e' i| :=
            Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : E, ρ ^ k := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, abs_pow]
            have hpow : |hA_herm.eigenvalues i| ^ k ≤ ρ ^ k :=
              pow_le_pow_left₀ (abs_nonneg _) (heig_abs_le i) k
            have h1 := hU_entry e i
            have h2 := hU_entry e' i
            have hu12 : |U e i| * |U e' i| ≤ 1 := by
              simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            calc
              |U e i| * |hA_herm.eigenvalues i| ^ k * |U e' i|
                  = (|U e i| * |U e' i|) * |hA_herm.eigenvalues i| ^ k := by ring
              _ ≤ 1 * ρ ^ k := mul_le_mul hu12 hpow (pow_nonneg (abs_nonneg _) k) zero_le_one
              _ = ρ ^ k := one_mul _
      _ = (Fintype.card E : ℝ) * ρ ^ k := by simp
  -- For every ε > 0, build truncated Neumann positive vector w^(K) proving HasOperatorGap H (1 - (ρ + ε)):
  have h_eps : ∀ ε : ℝ, 0 < ε → HasOperatorGap (∑ e : E, h e) (1 - (ρ + ε)) := by
    intro ε hε
    let r : ℝ := ρ / (ρ + ε)
    have hρε_pos : 0 < ρ + ε := by linarith
    have hr0 : 0 ≤ r := div_nonneg hρ0 (le_of_lt hρε_pos)
    have hr1 : r < 1 := (div_lt_one hρε_pos).mpr (by linarith)
    -- Pick K so (card E)^2 * r^(K + 1) < 1:
    have htend : Filter.Tendsto (fun K : ℕ => ((Fintype.card E : ℝ) ^ 2) * r ^ (K + 1))
        Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have hp1 := hp.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [mul_zero] using hp1.const_mul ((Fintype.card E : ℝ) ^ 2)
    have hev := (tendsto_order.mp htend).2 1 zero_lt_one
    rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
    have hsmall : (Fintype.card E : ℝ) ^ 2 * r ^ (K + 1) < 1 := hK K (le_refl K)
    let ones : E → ℝ := fun _ => 1
    let wK : E → ℝ := fun e =>
      ∑ k ∈ Finset.range (K + 1), (1 / (ρ + ε)) ^ k * ((A ^ k).mulVec ones e)
    have hwK_pos : ∀ e : E, 0 < wK e := by
      intro e
      dsimp [wK]
      rw [Finset.sum_range_succ']
      have h0 : (1 / (ρ + ε)) ^ 0 * ((A ^ 0).mulVec ones e) = 1 := by
        simp [ones]
      rw [h0]
      have hrest : 0 ≤ ∑ k ∈ Finset.range K, (1 / (ρ + ε)) ^ (k + 1) * ((A ^ (k + 1)).mulVec ones e) := by
        refine Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_
        simp only [Matrix.mulVec, dotProduct, ones, mul_one]
        exact Finset.sum_nonneg fun e' _ => hApow_nonneg (k + 1) e e'
      linarith
    have hrow_K : ∀ e : E, (A.mulVec wK) e ≤ (ρ + ε) * wK e := by
      intro e
      -- Telescoping: A *ᵥ wK = ∑_{k=0}^K (ρ+ε)^{-k} A^{k+1} *ᵥ ones
      --            = (ρ+ε) * (wK - ones + (ρ+ε)^{-(K+1)} A^{K+1} *ᵥ ones):
      have hAw : (A.mulVec wK) e =
          ∑ k ∈ Finset.range (K + 1), (1 / (ρ + ε)) ^ k * ((A ^ (k + 1)).mulVec ones e) := by
        have hstep_all : ∀ k : ℕ,
            (1 / (ρ + ε)) ^ k * ((A ^ (k + 1)).mulVec ones e) =
              ∑ x : E, A e x * ((1 / (ρ + ε)) ^ k * ((A ^ k).mulVec ones x)) := by
          intro k
          have hs : (A ^ (k + 1)).mulVec ones e = A.mulVec ((A ^ k).mulVec ones) e := by
            rw [pow_succ', Matrix.mulVec_mulVec]
          rw [hs]
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [hstep_all]
        rw [← Finset.sum_comm]
        dsimp [wK, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      have htele :
          (ρ + ε) * wK e - (A.mulVec wK) e =
            (ρ + ε) * (1 - (1 / (ρ + ε)) ^ (K + 1) * ((A ^ (K + 1)).mulVec ones e)) := by
        rw [hAw]
        dsimp [wK]
        have hs1 := Finset.sum_range_succ'
          (fun k => (1 / (ρ + ε)) ^ k * ((A ^ k).mulVec ones e)) K
        have hs2 := Finset.sum_range_succ
          (fun k => (1 / (ρ + ε)) ^ k * ((A ^ (k + 1)).mulVec ones e)) K
        rw [hs1, hs2]
        have h0 : (1 / (ρ + ε)) ^ 0 * ((A ^ 0).mulVec ones e) = 1 := by simp [ones]
        rw [h0]
        have hmatch :
            (ρ + ε) * (∑ k ∈ Finset.range K, (1 / (ρ + ε)) ^ (k + 1) * ((A ^ (k + 1)).mulVec ones e)) =
              ∑ k ∈ Finset.range K, (1 / (ρ + ε)) ^ k * ((A ^ (k + 1)).mulVec ones e) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ]
          field_simp [ne_of_gt hρε_pos]
        have hlast :
            (ρ + ε) * ((1 / (ρ + ε)) ^ (K + 1) * ((A ^ (K + 1)).mulVec ones e)) =
              (1 / (ρ + ε)) ^ K * ((A ^ (K + 1)).mulVec ones e) := by
          rw [pow_succ]
          field_simp [ne_of_gt hρε_pos]
        linarith
      -- Bound (1/(ρ+ε))^(K+1) * ((A^(K+1)).mulVec ones e) ≤ (card E)^2 * r^(K+1) < 1:
      have hrem_lt1 : (1 / (ρ + ε)) ^ (K + 1) * ((A ^ (K + 1)).mulVec ones e) ≤ 1 := by
        have hmv_le : ((A ^ (K + 1)).mulVec ones e) ≤ (Fintype.card E : ℝ) ^ 2 * ρ ^ (K + 1) := by
          simp only [Matrix.mulVec, dotProduct, ones, mul_one]
          calc
            (∑ e' : E, (A ^ (K + 1)) e e')
                ≤ ∑ _e' : E, (Fintype.card E : ℝ) * ρ ^ (K + 1) :=
                  Finset.sum_le_sum fun e' _ => hApow_le (K + 1) e e'
            _ = (Fintype.card E : ℝ) ^ 2 * ρ ^ (K + 1) := by simp; ring
        have hprod_le :
            (1 / (ρ + ε)) ^ (K + 1) * ((A ^ (K + 1)).mulVec ones e) ≤
              (Fintype.card E : ℝ) ^ 2 * r ^ (K + 1) := by
          calc
            (1 / (ρ + ε)) ^ (K + 1) * ((A ^ (K + 1)).mulVec ones e)
                ≤ (1 / (ρ + ε)) ^ (K + 1) * ((Fintype.card E : ℝ) ^ 2 * ρ ^ (K + 1)) :=
                  mul_le_mul_of_nonneg_left hmv_le (by positivity)
            _ = (Fintype.card E : ℝ) ^ 2 * r ^ (K + 1) := by
                  dsimp [r]; rw [div_pow, div_pow, one_pow]; ring
        exact le_of_lt (lt_of_le_of_lt hprod_le hsmall)
      have hdiff_nonneg : 0 ≤ (ρ + ε) * wK e - (A.mulVec wK) e := by
        rw [htele]
        exact mul_nonneg (le_of_lt hρε_pos) (sub_nonneg.mpr hrem_lt1)
      linarith
    exact collatz_wielandt_conflict_gap adj hirrefl hsymm h hproj hcomm c hc_edge wK hwK_pos hrow_K
  -- Let ε → 0⁺ via quadratic form positivity:
  let H : Matrix idx idx ℂ := ∑ e : E, h e
  have hH_psd : H.PosSemidef := Matrix.posSemidef_sum Finset.univ fun e _ => (hproj e).posSemidef
  have hG_herm : (H * H - ((1 - ρ : ℝ) : ℂ) • H).IsHermitian := by
    have hH2_h : (H * H).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, hH_psd.isHermitian.eq]
    have hHs_h : (((1 - ρ : ℝ) : ℂ) • H).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hH_psd.isHermitian.eq]; simp
    exact hH2_h.sub hHs_h
  unfold HasOperatorGap loewnerGe
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hG_herm, fun ψ => ?_⟩
  let M : Matrix idx idx ℂ := H * H - ((1 - ρ : ℝ) : ℂ) • H
  change 0 ≤ star ψ ⬝ᵥ (M.mulVec ψ)
  have him0 : Complex.im (star ψ ⬝ᵥ (M.mulVec ψ)) = 0 := by
    have hself : star (star ψ ⬝ᵥ (M.mulVec ψ)) = star ψ ⬝ᵥ (M.mulVec ψ) := by
      calc
        star (star ψ ⬝ᵥ (M.mulVec ψ))
            = star (M.mulVec ψ) ⬝ᵥ ψ := by rw [star_dotProduct, star_star]
        _ = (star ψ ᵥ* Mᴴ) ⬝ᵥ ψ := by rw [star_mulVec]
        _ = (star ψ ᵥ* M) ⬝ᵥ ψ := by rw [hG_herm.eq]
        _ = star ψ ⬝ᵥ (M.mulVec ψ) := (dotProduct_mulVec _ _ _).symm
    exact Complex.conj_eq_iff_im.mp hself
  rw [Complex.nonneg_iff]
  refine ⟨?_, him0.symm⟩
  have h_forall : ∀ δ : ℝ, 0 < δ →
      0 ≤ Complex.re (star ψ ⬝ᵥ (M.mulVec ψ)) + δ := by
    intro δ hδ
    let qH : ℝ := Complex.re (star ψ ⬝ᵥ (H.mulVec ψ))
    have hqH0 : 0 ≤ qH := hH_psd.re_dotProduct_nonneg ψ
    let ε : ℝ := δ / (qH + 1)
    have hε_pos : 0 < ε := div_pos hδ (by linarith)
    have hge_eps := (h_eps ε hε_pos).re_dotProduct_nonneg ψ
    change 0 ≤ Complex.re (star ψ ⬝ᵥ ((H * H - ((1 - (ρ + ε) : ℝ) : ℂ) • H).mulVec ψ)) at hge_eps
    have hexp_eps :
        Complex.re (star ψ ⬝ᵥ ((H * H - ((1 - (ρ + ε) : ℝ) : ℂ) • H).mulVec ψ)) =
          Complex.re (star ψ ⬝ᵥ (M.mulVec ψ)) + ε * qH := by
      have hmat : H * H - ((1 - (ρ + ε) : ℝ) : ℂ) • H = M + (ε : ℂ) • H := by
        simp only [M, Complex.coe_smul]
        ext i j; simp; ring
      rw [hmat, add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp_eps] at hge_eps
    have hεq_le : ε * qH ≤ δ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  exact le_of_forall_pos_le_add h_forall

/-! ## 3. Theorem 5(3): Concrete Lattice Bounds Beating Maximum-Degree Criteria -/

/-- **Threshold Improvement on 2D Lieb Lattice (`k_max = 4`):** `3/4 < 5/6`. -/
theorem lieb_threshold_lt_maxDegree :
    (3 : ℝ) / 4 < maxDegreePairThreshold 4 ∧ maxDegreePairThreshold 4 = 5 / 6 := by
  unfold maxDegreePairThreshold
  norm_num

/-- **Threshold Improvement on 2D Heavy-Hex Lattice (`k_max = 3`):** `2/3 < 3/4`. -/
theorem heavyHex_threshold_lt_maxDegree :
    (2 : ℝ) / 3 < maxDegreePairThreshold 3 ∧ maxDegreePairThreshold 3 = 3 / 4 := by
  unfold maxDegreePairThreshold
  norm_num

/-- **Threshold Improvement on 1D Periodic Comb Lattice (`k_max = 3`):** `(5 - √5)/4 < 3/4`. -/
theorem comb_threshold_lt_maxDegree :
    (5 - Real.sqrt 5) / 4 < maxDegreePairThreshold 3 ∧ maxDegreePairThreshold 3 = 3 / 4 := by
  unfold maxDegreePairThreshold
  refine ⟨?_, by norm_num⟩
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem sharesVertex_irrefl {V E : Type} (src dst : E → V) (e : E) :
    ¬ sharesVertex src dst e e :=
  fun h => h.1 rfl

theorem sharesVertex_symm {V E : Type} (src dst : E → V) (e e' : E) :
    sharesVertex src dst e e' → sharesVertex src dst e' e := by
  rintro ⟨hne, h1 | h2 | h3 | h4⟩
  · exact ⟨hne.symm, Or.inl h1.symm⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h2.symm))⟩
  · exact ⟨hne.symm, Or.inr (Or.inl h3.symm)⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h4.symm))⟩

/-- General biregular bipartite line-graph degree lemma: if `src` and `dst` take values in disjoint
vertex sets, `(src, dst)` is injective, every `src e` has fiber size `dA`, and every `dst e` has
fiber size `dB`, then every bond `e` has exact conflict degree `(dA - 1) + (dB - 1)`. -/
private theorem biregular_bipartite_line_degree {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (dA dB : ℕ) (_hdA : 1 ≤ dA) (_hdB : 1 ≤ dB)
    (hdisj_part : ∀ e e' : E, src e ≠ dst e')
    (hinj_pair : ∀ e e' : E, src e = src e' → dst e = dst e' → e = e')
    (hfibA : ∀ e : E, (Finset.univ.filter (fun e' : E => src e' = src e)).card = dA)
    (hfibB : ∀ e : E, (Finset.univ.filter (fun e' : E => dst e' = dst e)).card = dB)
    (e : E) :
    (Finset.univ.filter (sharesVertex src dst e)).card = (dA - 1) + (dB - 1) := by
  let fA : Finset E := (Finset.univ.filter (fun e' : E => src e' = src e)).erase e
  let fB : Finset E := (Finset.univ.filter (fun e' : E => dst e' = dst e)).erase e
  have heq_set : Finset.univ.filter (sharesVertex src dst e) = fA ∪ fB := by
    ext e'
    simp only [fA, fB, sharesVertex, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h1 | h2 | h3 | h4⟩
      · left; exact ⟨hne.symm, h1.symm⟩
      · exact absurd h2 (hdisj_part e e')
      · exact absurd h3.symm (hdisj_part e' e)
      · right; exact ⟨hne.symm, h4.symm⟩
    · rintro (⟨hne, hs⟩ | ⟨hne, hd⟩)
      · exact ⟨hne.symm, Or.inl hs.symm⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr hd.symm))⟩
  have hdisj_AB : Disjoint fA fB := by
    rw [Finset.disjoint_left]
    intro e' heA heB
    simp only [fA, fB, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
    exact heA.1 (hinj_pair e' e heA.2 heB.2)
  have hmemA : e ∈ Finset.univ.filter (fun e' : E => src e' = src e) := by simp
  have hmemB : e ∈ Finset.univ.filter (fun e' : E => dst e' = dst e) := by simp
  rw [heq_set, Finset.card_union_of_disjoint hdisj_AB,
    Finset.card_erase_of_mem hmemA, Finset.card_erase_of_mem hmemB, hfibA e, hfibB e]

/-- Exact conflict degree `4` on the `Lx × Ly` 2D Lieb lattice torus (`Lx, Ly ≥ 2`). -/
theorem lieb_conflict_degree {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (b : LiebBond Lx Ly) :
    (Finset.univ.filter (sharesVertex liebSrc liebDst b)).card = 4 := by
  refine Eq.trans
    (biregular_bipartite_line_degree liebSrc liebDst 4 2 (by decide) (by decide) ?_ ?_ ?_ ?_ b) rfl
  · rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ h
    have hk := congrArg (fun v : LiebVertex Lx Ly => v.2.2) h
    fin_cases k1 <;> fin_cases k2 <;> simp [liebSrc, liebDst] at hk
  · rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ hs hd
    fin_cases k1 <;> fin_cases k2 <;> simp [liebSrc, liebDst] at hs hd
    · rcases hd with ⟨rfl, rfl⟩; rfl
    · rcases hd with ⟨rfl, rfl⟩
      have hnx : x1 = cycStep 1 x1 := hs.1
      have hv : x1.val = (x1.val + 1) % Lx := congrArg Fin.val hnx
      have hlt := x1.isLt
      by_cases h1 : x1.val + 1 < Lx
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have hxm : x1.val + 1 = Lx := by omega
        rw [hxm, Nat.mod_self] at hv; omega
    · rcases hd with ⟨rfl, rfl⟩
      have hnx : cycStep 1 x1 = x1 := hs.1
      have hv : (x1.val + 1) % Lx = x1.val := congrArg Fin.val hnx
      have hlt := x1.isLt
      by_cases h1 : x1.val + 1 < Lx
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have hxm : x1.val + 1 = Lx := by omega
        rw [hxm, Nat.mod_self] at hv; omega
    · rcases hd with ⟨rfl, rfl⟩; rfl
    · rcases hd with ⟨rfl, rfl⟩; rfl
    · rcases hd with ⟨rfl, rfl⟩
      have hny : y1 = cycStep 1 y1 := hs.2
      have hv : y1.val = (y1.val + 1) % Ly := congrArg Fin.val hny
      have hlt := y1.isLt
      by_cases h1 : y1.val + 1 < Ly
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have hym : y1.val + 1 = Ly := by omega
        rw [hym, Nat.mod_self] at hv; omega
    · rcases hd with ⟨rfl, rfl⟩
      have hny : cycStep 1 y1 = y1 := hs.2
      have hv : (y1.val + 1) % Ly = y1.val := congrArg Fin.val hny
      have hlt := y1.isLt
      by_cases h1 : y1.val + 1 < Ly
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have hym : y1.val + 1 = Ly := by omega
        rw [hym, Nat.mod_self] at hv; omega
    · rcases hd with ⟨rfl, rfl⟩; rfl
  · -- Fiber of liebSrc over (ux, uy, 0) has exact size 4:
    intro b₀
    let u := liebSrc b₀
    have hu_sub : u.2.2 = 0 := by
      rcases b₀ with ⟨x, y, k⟩
      fin_cases k <;> rfl
    let ux := u.1
    let uy := u.2.1
    let px : Fin Lx := cycStep (Lx - 1) ux
    let py : Fin Ly := cycStep (Ly - 1) uy
    have hpx : ∀ x : Fin Lx, cycStep 1 x = ux ↔ x = px := by
      intro x; constructor
      · intro h
        have := congrArg (cycStep (Lx - 1)) h
        dsimp [px]; rw [← this, cycStep_add, show 1 + (Lx - 1) = Lx by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      · rintro rfl
        dsimp [px]; rw [cycStep_add, show Lx - 1 + 1 = Lx by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt ux.isLt]
    have hpy : ∀ y : Fin Ly, cycStep 1 y = uy ↔ y = py := by
      intro y; constructor
      · intro h
        have := congrArg (cycStep (Ly - 1)) h
        dsimp [py]; rw [← this, cycStep_add, show 1 + (Ly - 1) = Ly by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      · rintro rfl
        dsimp [py]; rw [cycStep_add, show Ly - 1 + 1 = Ly by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt uy.isLt]
    let g : Fin 4 → LiebBond Lx Ly := fun k =>
      if k = 0 then (ux, uy, 0)
      else if k = 1 then (px, uy, 1)
      else if k = 2 then (ux, uy, 2)
      else (ux, py, 3)
    have hfib_eq : Finset.univ.filter (fun b' : LiebBond Lx Ly => liebSrc b' = u) =
        Finset.univ.image g := by
      ext ⟨x, y, k⟩
      have hu_eq : u = (ux, uy, 0) := by
        rcases u with ⟨a, b_y, c_k⟩
        dsimp [ux, uy] at hu_sub ⊢
        subst hu_sub; rfl
      rw [hu_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      fin_cases k
      · dsimp [liebSrc]; simp only [Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨0, by simp [g]⟩
        · rintro ⟨m, hm⟩; fin_cases m <;> simp [g] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
      · dsimp [liebSrc]; simp only [Prod.mk.injEq, and_true, hpx]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨1, by simp [g]⟩
        · rintro ⟨m, hm⟩; fin_cases m <;> simp [g] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
      · dsimp [liebSrc]; simp only [Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨2, by simp [g]⟩
        · rintro ⟨m, hm⟩; fin_cases m <;> simp [g] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
      · dsimp [liebSrc]; simp only [Prod.mk.injEq, and_true, hpy]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨3, by simp [g]⟩
        · rintro ⟨m, hm⟩; fin_cases m <;> simp [g] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
    rw [hfib_eq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hk := congrArg (fun p : LiebBond Lx Ly => p.2.2) hab
      fin_cases a <;> fin_cases b <;> simp [g] at hk ⊢
  · -- Fiber of liebDst over liebDst b₀ has exact size 2:
    intro ⟨x₀, y₀, k₀⟩
    fin_cases k₀ <;> dsimp only
    · have hfib : Finset.univ.filter (fun b' : LiebBond Lx Ly =>
          liebDst b' = liebDst (x₀, y₀, ⟨0, by decide⟩)) = {(x₀, y₀, 0), (x₀, y₀, 1)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [liebDst] <;> simp
      rw [hfib, Finset.card_pair (by simp)]
    · have hfib : Finset.univ.filter (fun b' : LiebBond Lx Ly =>
          liebDst b' = liebDst (x₀, y₀, ⟨1, by decide⟩)) = {(x₀, y₀, 0), (x₀, y₀, 1)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [liebDst] <;> simp
      rw [hfib, Finset.card_pair (by simp)]
    · have hfib : Finset.univ.filter (fun b' : LiebBond Lx Ly =>
          liebDst b' = liebDst (x₀, y₀, ⟨2, by decide⟩)) = {(x₀, y₀, 2), (x₀, y₀, 3)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [liebDst] <;> simp
      rw [hfib, Finset.card_pair (by simp)]
    · have hfib : Finset.univ.filter (fun b' : LiebBond Lx Ly =>
          liebDst b' = liebDst (x₀, y₀, ⟨3, by decide⟩)) = {(x₀, y₀, 2), (x₀, y₀, 3)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [liebDst] <;> simp
      rw [hfib, Finset.card_pair (by simp)]

/-- Exact conflict degree `3` on the `Lx × Ly` 2D heavy-hex lattice torus (`Lx, Ly ≥ 2`). -/
theorem heavyHex_conflict_degree {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (_hLx : 2 ≤ Lx) (_hLy : 2 ≤ Ly) (b : HeavyHexBond Lx Ly) :
    (Finset.univ.filter (sharesVertex heavyHexSrc heavyHexDst b)).card = 3 := by
  refine Eq.trans
    (biregular_bipartite_line_degree heavyHexSrc heavyHexDst 3 2 (by decide) (by decide) ?_ ?_ ?_ ?_ b) rfl
  · rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ h
    have hk := congrArg (fun v : HeavyHexVertex Lx Ly => v.2.2) h
    fin_cases k1 <;> fin_cases k2 <;> simp [heavyHexSrc, heavyHexDst] at hk
  · rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ hs hd
    fin_cases k1 <;> fin_cases k2 <;> simp [heavyHexSrc, heavyHexDst] at hs hd
    all_goals { rcases hd with ⟨rfl, rfl⟩; rfl }
  · -- Fiber of heavyHexSrc has exact size 3:
    intro ⟨x₀, y₀, k₀⟩
    have hpx_iff : ∀ u x : Fin Lx, cycStep 1 x = u ↔ x = cycStep (Lx - 1) u := by
      intro u x; constructor
      · intro h
        have := congrArg (cycStep (Lx - 1)) h
        rw [← this, cycStep_add, show 1 + (Lx - 1) = Lx by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      · rintro rfl
        rw [cycStep_add, show Lx - 1 + 1 = Lx by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hpy_iff : ∀ u y : Fin Ly, cycStep 1 y = u ↔ y = cycStep (Ly - 1) u := by
      intro u y; constructor
      · intro h
        have := congrArg (cycStep (Ly - 1)) h
        rw [← this, cycStep_add, show 1 + (Ly - 1) = Ly by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      · rintro rfl
        rw [cycStep_add, show Ly - 1 + 1 = Ly by omega]
        ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have fib0 : ∀ ux : Fin Lx, ∀ uy : Fin Ly,
        (Finset.univ.filter (fun b' : HeavyHexBond Lx Ly => heavyHexSrc b' = (ux, uy, 0))).card = 3 := by
      intro ux uy
      let g0 : Fin 3 → HeavyHexBond Lx Ly := fun m =>
        if m = 0 then (ux, uy, 0)
        else if m = 1 then (cycStep (Lx - 1) ux, uy, 3)
        else (ux, cycStep (Ly - 1) uy, 5)
      have heq0 : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly => heavyHexSrc b' = (ux, uy, 0)) =
          Finset.univ.image g0 := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        fin_cases k <;> dsimp [heavyHexSrc]
        · simp only [Prod.mk.injEq, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨0, by simp [g0, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g0] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
        · simp only [Prod.mk.injEq, show (1 : Fin 5) ≠ 0 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g0] at hm
        · simp only [Prod.mk.injEq, show (1 : Fin 5) ≠ 0 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g0] at hm
        · simp only [Prod.mk.injEq, and_true, hpx_iff ux x]
          exact ⟨fun ⟨hx, hy⟩ => ⟨1, by simp [g0, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g0] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
        · simp only [Prod.mk.injEq, show (1 : Fin 5) ≠ 0 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g0] at hm
        · simp only [Prod.mk.injEq, and_true, hpy_iff uy y]
          exact ⟨fun ⟨hx, hy⟩ => ⟨2, by simp [g0, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g0] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
      rw [heq0, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hk := congrArg (fun p : HeavyHexBond Lx Ly => p.2.2) hab
        fin_cases a <;> fin_cases b <;> simp [g0] at hk ⊢
    have fib1 : ∀ ux : Fin Lx, ∀ uy : Fin Ly,
        (Finset.univ.filter (fun b' : HeavyHexBond Lx Ly => heavyHexSrc b' = (ux, uy, 1))).card = 3 := by
      intro ux uy
      let g1 : Fin 3 → HeavyHexBond Lx Ly := fun m =>
        if m = 0 then (ux, uy, 1)
        else if m = 1 then (ux, uy, 2)
        else (ux, uy, 4)
      have heq1 : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly => heavyHexSrc b' = (ux, uy, 1)) =
          Finset.univ.image g1 := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        fin_cases k <;> dsimp [heavyHexSrc]
        · simp only [Prod.mk.injEq, show (0 : Fin 5) ≠ 1 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g1] at hm
        · simp only [Prod.mk.injEq, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨0, by simp [g1, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g1] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
        · simp only [Prod.mk.injEq, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨1, by simp [g1, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g1] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
        · simp only [Prod.mk.injEq, show (0 : Fin 5) ≠ 1 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g1] at hm
        · simp only [Prod.mk.injEq, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨2, by simp [g1, hx, hy]⟩,
            fun ⟨m, hm⟩ => by fin_cases m <;> simp [g1] at hm; exact ⟨hm.1.symm, hm.2.symm⟩⟩
        · simp only [Prod.mk.injEq, show (0 : Fin 5) ≠ 1 by decide, and_false, false_iff]
          rintro ⟨m, hm⟩; fin_cases m <;> simp [g1] at hm
      rw [heq1, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hk := congrArg (fun p : HeavyHexBond Lx Ly => p.2.2) hab
        fin_cases a <;> fin_cases b <;> simp [g1] at hk ⊢
    fin_cases k₀
    · exact fib0 x₀ y₀
    · exact fib1 x₀ y₀
    · exact fib1 x₀ y₀
    · exact fib0 (cycStep 1 x₀) y₀
    · exact fib1 x₀ y₀
    · exact fib0 x₀ (cycStep 1 y₀)
  · -- Fiber of heavyHexDst has exact size 2:
    intro ⟨x₀, y₀, k₀⟩
    fin_cases k₀ <;> dsimp only
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨0, by decide⟩)) = {(x₀, y₀, 0), (x₀, y₀, 1)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨1, by decide⟩)) = {(x₀, y₀, 0), (x₀, y₀, 1)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨2, by decide⟩)) = {(x₀, y₀, 2), (x₀, y₀, 3)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨3, by decide⟩)) = {(x₀, y₀, 2), (x₀, y₀, 3)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨4, by decide⟩)) = {(x₀, y₀, 4), (x₀, y₀, 5)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]
    · have hf : Finset.univ.filter (fun b' : HeavyHexBond Lx Ly =>
          heavyHexDst b' = heavyHexDst (x₀, y₀, ⟨5, by decide⟩)) = {(x₀, y₀, 4), (x₀, y₀, 5)} := by
        ext ⟨x, y, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases k <;> dsimp [heavyHexDst] <;> simp
      rw [hf, Finset.card_pair (by simp)]

/-- Exact Perron eigenvector equation `(A w)_b = (1 + √5) w_b` on the `N`-cell periodic comb
conflict graph (`N ≥ 3`) with golden-ratio spine weight `(1 + √5)/2` and unit leaf weight `1`. -/
theorem comb_perron_row_sum {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (b : CombBond N) :
    ((graphAdjMatrix (sharesVertex combSrc (combDst (N := N)))).mulVec combPerronWeight) b =
      (1 + Real.sqrt 5) * combPerronWeight b := by
  have hprev_iff : ∀ u x : Fin N, cycStep 1 x = u ↔ x = cycStep (N - 1) u := by
    intro u x; constructor
    · intro h
      have := congrArg (cycStep (N - 1)) h
      rw [← this, cycStep_add, show 1 + (N - 1) = N by omega]
      ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · rintro rfl
      rw [cycStep_add, show N - 1 + 1 = N by omega]
      ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  simp only [graphAdjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  cases b with
  | inl i =>
    let prev : Fin N := cycStep (N - 1) i
    let next : Fin N := cycStep 1 i
    have hprev_step : cycStep 1 prev = i := (hprev_iff i prev).mpr rfl
    have hprev_ne_i : prev ≠ i := by
      intro heq
      rw [heq] at hprev_step
      exact not_both_cycStep_one hN3 i i ⟨hprev_step.symm, hprev_step.symm⟩
    have hnext_ne_i : next ≠ i :=
      fun heq => not_both_cycStep_one hN3 i i ⟨heq.symm, heq.symm⟩
    have hprev_ne_next : prev ≠ next := by
      intro heq
      rw [heq] at hprev_step
      exact not_both_cycStep_one hN3 i next ⟨rfl, hprev_step.symm⟩
    have hset :
        Finset.univ.filter (sharesVertex combSrc (combDst (N := N)) (Sum.inl i)) =
          {Sum.inl prev, Sum.inl next, Sum.inr i, Sum.inr next} := by
      ext b'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases b' with
      | inl j =>
        dsimp [sharesVertex, combSrc, combDst]
        simp only [Sum.inl.injEq, reduceCtorEq, or_false, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨hne, hij | hi_step | hstep_j | hstep_eq⟩
          · exact absurd hij hne
          · left; exact (hprev_iff i j).mp hi_step.symm
          · right; exact hstep_j.symm
          · exact absurd ((cycStep_bijective 1).1 hstep_eq) hne
        · rintro (rfl | rfl)
          · exact ⟨hprev_ne_i.symm, Or.inr (Or.inl hprev_step.symm)⟩
          · exact ⟨hnext_ne_i.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      | inr j =>
        dsimp [sharesVertex, combSrc, combDst]
        simp only [reduceCtorEq, not_false_eq_true, true_and, Sum.inr.injEq,
          Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, or_false]
        tauto
    rw [hset]
    rw [Finset.sum_insert (by simp [hprev_ne_next]),
      Finset.sum_insert (by simp),
      Finset.sum_pair (by simp [hnext_ne_i.symm])]
    dsimp [combPerronWeight]
    nlinarith [hsq5]
  | inr i =>
    let prev : Fin N := cycStep (N - 1) i
    have hprev_step : cycStep 1 prev = i := (hprev_iff i prev).mpr rfl
    have hprev_ne_i : prev ≠ i := by
      intro heq
      rw [heq] at hprev_step
      exact not_both_cycStep_one hN3 i i ⟨hprev_step.symm, hprev_step.symm⟩
    have hset :
        Finset.univ.filter (sharesVertex combSrc (combDst (N := N)) (Sum.inr i)) =
          {Sum.inl prev, Sum.inl i} := by
      ext b'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases b' with
      | inl j =>
        dsimp [sharesVertex, combSrc, combDst]
        simp only [reduceCtorEq, not_false_eq_true, true_and, Sum.inl.injEq,
          Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, or_false]
        constructor
        · rintro (rfl | hi_step)
          · right; rfl
          · left; exact (hprev_iff i j).mp hi_step.symm
        · rintro (rfl | rfl)
          · exact Or.inr hprev_step.symm
          · exact Or.inl rfl
      | inr j =>
        dsimp [sharesVertex, combSrc, combDst]
        simp only [Sum.inr.injEq, reduceCtorEq, false_or, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_self]
        tauto
    rw [hset, Finset.sum_pair (by simp [hprev_ne_i])]
    dsimp [combPerronWeight]
    ring

/-- **Theorem 5(3a) (2D Lieb Lattice Spectral Gap Criterion — Threshold `3/4 < 5/6`):**
For any orthogonal projections `h : LiebBond Lx Ly → M_idx(ℂ)` (`Lx, Ly ≥ 2`) commuting on
non-incident bonds with uniform pairwise gap `γ₂ ∈ [0, 1]`,
`HasOperatorGap (∑_b h_b) (4 γ₂ - 3)` (strictly positive whenever `γ₂ > 3/4`). -/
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
    HasOperatorGap (∑ b : LiebBond Lx Ly, h b) (4 * γ₂ - 3) := by
  let c_unif : LiebBond Lx Ly → LiebBond Lx Ly → ℝ := fun _ _ => 1 - γ₂
  have hc_edge : ∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
      0 ≤ c_unif b b' ∧ c_unif b b' ≤ 1 ∧ c_unif b b' = c_unif b' b ∧
        HasOperatorGap (h b + h b') (1 - c_unif b b') := by
    intro b b' hb
    dsimp [c_unif]
    refine ⟨by linarith, by linarith, rfl, ?_⟩
    simpa using hpair b b' hb
  have hrow : ∀ b : LiebBond Lx Ly,
      ((weightedConflictMatrix (sharesVertex liebSrc liebDst) c_unif).mulVec (fun _ => (1 : ℝ))) b ≤
        (4 * (1 - γ₂)) * 1 := by
    intro b
    simp only [weightedConflictMatrix, c_unif, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, lieb_conflict_degree hLx hLy b]
    push_cast; linarith
  have hcw := collatz_wielandt_conflict_gap (sharesVertex liebSrc liebDst)
    (sharesVertex_irrefl liebSrc liebDst) (sharesVertex_symm liebSrc liebDst)
    h hproj hcomm c_unif hc_edge (fun _ => 1) (fun _ => zero_lt_one) hrow
  have hval : 1 - 4 * (1 - γ₂) = 4 * γ₂ - 3 := by ring
  rwa [hval] at hcw

/-- **Theorem 5(3b) (2D Heavy-Hex Lattice Spectral Gap Criterion — Threshold `2/3 < 3/4`):**
For any orthogonal projections `h : HeavyHexBond Lx Ly → M_idx(ℂ)` (`Lx, Ly ≥ 2`) commuting on
non-incident bonds with uniform pairwise gap `γ₂ ∈ [0, 1]`,
`HasOperatorGap (∑_b h_b) (3 γ₂ - 2)` (strictly positive whenever `γ₂ > 2/3`). -/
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
    HasOperatorGap (∑ b : HeavyHexBond Lx Ly, h b) (3 * γ₂ - 2) := by
  let c_unif : HeavyHexBond Lx Ly → HeavyHexBond Lx Ly → ℝ := fun _ _ => 1 - γ₂
  have hc_edge : ∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
      0 ≤ c_unif b b' ∧ c_unif b b' ≤ 1 ∧ c_unif b b' = c_unif b' b ∧
        HasOperatorGap (h b + h b') (1 - c_unif b b') := by
    intro b b' hb
    dsimp [c_unif]
    refine ⟨by linarith, by linarith, rfl, ?_⟩
    simpa using hpair b b' hb
  have hrow : ∀ b : HeavyHexBond Lx Ly,
      ((weightedConflictMatrix (sharesVertex heavyHexSrc heavyHexDst) c_unif).mulVec (fun _ => (1 : ℝ))) b ≤
        (3 * (1 - γ₂)) * 1 := by
    intro b
    simp only [weightedConflictMatrix, c_unif, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, heavyHex_conflict_degree hLx hLy b]
    push_cast; linarith
  have hcw := collatz_wielandt_conflict_gap (sharesVertex heavyHexSrc heavyHexDst)
    (sharesVertex_irrefl heavyHexSrc heavyHexDst) (sharesVertex_symm heavyHexSrc heavyHexDst)
    h hproj hcomm c_unif hc_edge (fun _ => 1) (fun _ => zero_lt_one) hrow
  have hval : 1 - 3 * (1 - γ₂) = 3 * γ₂ - 2 := by ring
  rwa [hval] at hcw

/-- **Theorem 5(3c) (1D Periodic Comb / Kondo-Necklace Spectral Gap Criterion — Threshold `(5 - √5)/4 < 3/4`):**
For any orthogonal projections `h : CombBond N → M_idx(ℂ)` (`N ≥ 3`) commuting on non-incident bonds
with uniform pairwise gap `γ₂ ∈ [0, 1]`,
`HasOperatorGap (∑_b h_b) (1 - (1 + √5)(1 - γ₂))`, which is strictly positive whenever `γ₂ > (5 - √5)/4`. -/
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
      ((5 - Real.sqrt 5) / 4 < γ₂ → 0 < 1 - (1 + Real.sqrt 5) * (1 - γ₂)) := by
  let adj := sharesVertex combSrc (combDst (N := N))
  let c_unif : CombBond N → CombBond N → ℝ := fun _ _ => 1 - γ₂
  have hc_edge : ∀ b b' : CombBond N, adj b b' →
      0 ≤ c_unif b b' ∧ c_unif b b' ≤ 1 ∧ c_unif b b' = c_unif b' b ∧
        HasOperatorGap (h b + h b') (1 - c_unif b b') := by
    intro b b' hb
    dsimp [c_unif]
    refine ⟨by linarith, by linarith, rfl, ?_⟩
    simpa using hpair b b' hb
  have hw_pos : ∀ b : CombBond N, 0 < combPerronWeight b := by
    intro b
    cases b <;> dsimp [combPerronWeight]
    · positivity
    · exact zero_lt_one
  have hrow : ∀ b : CombBond N,
      ((weightedConflictMatrix adj c_unif).mulVec combPerronWeight) b ≤
        ((1 + Real.sqrt 5) * (1 - γ₂)) * combPerronWeight b := by
    intro b
    have hscale : ((weightedConflictMatrix adj c_unif).mulVec combPerronWeight) b =
        (1 - γ₂) * ((graphAdjMatrix adj).mulVec combPerronWeight) b := by
      simp only [weightedConflictMatrix, graphAdjMatrix, c_unif, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      split_ifs <;> ring
    rw [hscale, comb_perron_row_sum hN3 b]
    linarith
  have hcw := collatz_wielandt_conflict_gap adj
    (sharesVertex_irrefl combSrc (combDst (N := N)))
    (sharesVertex_symm combSrc (combDst (N := N)))
    h hproj hcomm c_unif hc_edge combPerronWeight hw_pos hrow
  refine ⟨hcw, fun hgt => ?_⟩
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5_pos : 0 < 1 + Real.sqrt 5 := by positivity
  have h1m : 1 - γ₂ < 1 / (1 + Real.sqrt 5) := by
    have hid : 1 - (5 - Real.sqrt 5) / 4 = 1 / (1 + Real.sqrt 5) := by
      field_simp [ne_of_gt hs5_pos]
      nlinarith [hsq5]
    linarith
  have hprod_lt : (1 + Real.sqrt 5) * (1 - γ₂) < 1 := by
    exact (lt_div_iff₀' hs5_pos).mp h1m
  linarith

/-! ## 4. Theorem 6: Universal Spectral-Factorization Gram Rank-One Tightness on Every Finite Graph -/

/-- **Theorem 6 (Universal Gram Rank-One Tightness on Arbitrary Finite Conflict Graphs):**
For every finite simple graph `(E, adj)` with at least one edge (`∃ e₁ e₂, adj e₁ e₂`), every
`μ` with `IsLargestEigenvalue (graphAdjMatrix adj) μ` satisfies `1 ≤ μ`, and for every
`c ∈ (0, 1 / μ)` there exist rank-1 orthogonal projections `P : E → M_{Option E}(ℂ)` such that:
1. `IsFrustrationFree P` and `∀ e, (P e).trace = 1` (there exists a nonzero common zero-energy
   ground state; in the library proof this is witnessed by `Pi.single none 1`),
2. `∀ e e', e ≠ e' → ¬ adj e e' → P e * P e' = 0` (exact conflict-graph commutativity),
3. `∀ e e', adj e e' → HasExactSpectralGap (P e + P e') (1 - c)` (exact pairwise gap `1 - c`),
4. `HasExactSpectralGap (∑_e P_e) (1 - c * μ)` (exact global spectral gap `1 - c λ_max(Γ)`). -/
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
        HasExactSpectralGap (∑ e : E, P e) (1 - c * μ) := by
  let A : Matrix E E ℝ := graphAdjMatrix adj
  rcases hμ with ⟨hA_herm, ⟨v_max, hv_ne, hv_eig⟩, hdom_μ⟩
  -- Prove 1 ≤ μ by testing μ I - A ⪰ 0 on e₁ + e₂ for an edge adj e₁ e₂:
  have hμ_ge1 : 1 ≤ μ := by
    rcases hedge with ⟨e₁, e₂, he12⟩
    have hne12 : e₁ ≠ e₂ := fun h => hirrefl e₁ (h ▸ he12)
    let x : E → ℝ := Pi.single e₁ 1 + Pi.single e₂ 1
    have hq := hdom_μ.dotProduct_mulVec_nonneg x
    change 0 ≤ star x ⬝ᵥ ((μ • (1 : Matrix E E ℝ) - A).mulVec x) at hq
    have hxx : x ⬝ᵥ x = 2 := by
      dsimp [x]
      rw [add_dotProduct, dotProduct_add, dotProduct_add]
      simp [hne12, hne12.symm]
      norm_num
    have hxAx : x ⬝ᵥ (A.mulVec x) = 2 := by
      dsimp [x]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp [A, graphAdjMatrix, hirrefl e₁, hirrefl e₂,
        he12, hsymm e₁ e₂ he12]
      norm_num
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hxx, hxAx] at hq
    linarith
  refine ⟨hμ_ge1, ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  have h1cm_pos : 0 < 1 - c * μ := by
    have hcm : c * μ < 1 := (lt_div_iff₀ hμ_pos).mp hc_lt
    linarith
  have hc_lt1 : c < 1 := by
    have hcm : c * μ < 1 := (lt_div_iff₀ hμ_pos).mp hc_lt
    nlinarith
  -- Construct positive definite Gram matrix G = I - c A and spectral factor B = U D^{1/2} with B * Bᴴ = G:
  let G : Matrix E E ℝ := (1 : Matrix E E ℝ) - c • A
  have hG_eq_split : G = (1 - c * μ) • (1 : Matrix E E ℝ) + c • (μ • (1 : Matrix E E ℝ) - A) := by
    dsimp [G]; module
  have hG_posDef : G.PosDef := by
    rw [hG_eq_split]
    exact (Matrix.PosDef.one.smul h1cm_pos).add_posSemidef (hdom_μ.smul (le_of_lt hc0))
  have hG_herm : G.IsHermitian := hG_posDef.isHermitian
  let U : Matrix E E ℝ := (hG_herm.eigenvectorUnitary : Matrix E E ℝ)
  let Dsqrt : Matrix E E ℝ := diagonal (fun i => Real.sqrt (hG_herm.eigenvalues i))
  let B : Matrix E E ℝ := U * Dsqrt
  have hBBt : B * Bᴴ = G := by
    dsimp [B, Dsqrt]
    calc
      (U * diagonal (fun i => Real.sqrt (hG_herm.eigenvalues i))) *
          (U * diagonal (fun i => Real.sqrt (hG_herm.eigenvalues i)))ᴴ
          = U * (diagonal (fun i => Real.sqrt (hG_herm.eigenvalues i)) *
              diagonal (fun i => Real.sqrt (hG_herm.eigenvalues i))) * Uᴴ := by
            rw [conjTranspose_mul, diagonal_conjTranspose]
            simp only [star_trivial, Matrix.mul_assoc]
      _ = U * diagonal hG_herm.eigenvalues * Uᴴ := by
            rw [diagonal_mul_diagonal]
            refine congrArg (fun d => U * d * Uᴴ) (congrArg diagonal (funext fun i => ?_))
            exact Real.mul_self_sqrt (le_of_lt (hG_posDef.eigenvalues_pos i))
      _ = G := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
              hG_herm.spectral_theorem.symm
  -- Embed row vectors ṽ_e = 0 ⊕ B_{e, ·} into Option E → ℂ and define rank-1 projections P_e:
  let vVec : E → (Option E → ℂ) := fun e x =>
    match x with
    | none => 0
    | some k => (B e k : ℂ)
  let ketBra : (Option E → ℂ) → (Option E → ℂ) → Matrix (Option E) (Option E) ℂ :=
    fun u w => Matrix.of fun x y => u x * star (w y)
  let P : E → Matrix (Option E) (Option E) ℂ := fun e => ketBra (vVec e) (vVec e)
  -- Fundamental inner-product lemma ⟨ṽ_e, ṽ_{e'}⟩ = G_{e, e'}:
  have hv_inner : ∀ e e' : E, star (vVec e) ⬝ᵥ vVec e' = (G e e' : ℂ) := by
    intro e e'
    have hreal : G e e' = ∑ k : E, B e k * B e' k := by
      have h1 := congrFun (congrFun hBBt e) e'
      rw [← h1, Matrix.mul_apply]
      simp [conjTranspose_apply]
    rw [hreal]
    simp only [dotProduct, Fintype.sum_option, vVec, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal]
    push_cast; simp
  have hketBra_mul : ∀ u₁ u₂ w₁ w₂ : Option E → ℂ,
      ketBra u₁ w₁ * ketBra u₂ w₂ = (star w₁ ⬝ᵥ u₂) • ketBra u₁ w₂ := by
    intro u₁ u₂ w₁ w₂
    ext x y
    simp only [ketBra, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hketBra_mulVec : ∀ (u w ψ : Option E → ℂ),
      (ketBra u w).mulVec ψ = (star w ⬝ᵥ ψ) • u := by
    intro u w ψ
    ext x
    simp only [ketBra, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hketBra_herm : ∀ u : Option E → ℂ, (ketBra u u).IsHermitian := by
    intro u
    ext x y
    simp [ketBra, conjTranspose_apply, mul_comm]
  have hG_diag : ∀ e : E, G e e = 1 := by
    intro e
    simp [G, A, graphAdjMatrix, Matrix.sub_apply, hirrefl e]
  have hP_mul : ∀ e e' : E, P e * P e' = (G e e' : ℂ) • ketBra (vVec e) (vVec e') := by
    intro e e'
    unfold P
    rw [hketBra_mul, hv_inner]
  have hP_proj : ∀ e : E, IsOrthoProj (P e) := by
    intro e
    refine ⟨hketBra_herm (vVec e), ?_⟩
    rw [hP_mul e e, hG_diag e, Complex.ofReal_one, one_smul]
  -- Ground state ψ₀ = Pi.single none 1:
  let ψ₀ : Option E → ℂ := Pi.single none 1
  have hψ0_ne : ψ₀ ≠ 0 := by
    intro h0; have hc := congrFun h0 none; simp [ψ₀] at hc
  have hP_ψ0 : ∀ e : E, (P e).mulVec ψ₀ = 0 := by
    intro e
    dsimp [P]
    rw [hketBra_mulVec]
    have hdot0 : star (vVec e) ⬝ᵥ ψ₀ = 0 := by
      simp [dotProduct, Fintype.sum_option, vVec, ψ₀]
    rw [hdot0, zero_smul]
  refine ⟨P, ⟨hP_proj, ψ₀, hψ0_ne, hP_ψ0⟩, ?_, ?_, ?_, ?_⟩
  · -- (1b) Trace = 1 (rank-1):
    intro e
    have htr : (P e).trace = star (vVec e) ⬝ᵥ vVec e := by
      simp [Matrix.trace, Matrix.diag, P, ketBra, dotProduct, mul_comm]
    rw [htr, hv_inner e e, hG_diag e, Complex.ofReal_one]
  · -- (2) Exact conflict-graph orthogonality P e * P e' = 0 outside adj:
    intro e e' hne hnot
    have hG0 : G e e' = 0 := by
      simp [G, A, graphAdjMatrix, Matrix.sub_apply,
        Matrix.one_apply_ne hne, hnot]
    rw [hP_mul e e', hG0, Complex.ofReal_zero, zero_smul]
  · -- (3) Exact pairwise spectral gap 1 - c on every edge adj e e':
    intro e e' hadj
    have hne : e ≠ e' := fun h => hirrefl e (h ▸ hadj)
    have hGee' : G e e' = -c := by
      simp [G, A, graphAdjMatrix, Matrix.sub_apply,
        Matrix.one_apply_ne hne, hadj]
    have hGe'e : G e' e = -c := by
      simp [G, A, graphAdjMatrix, Matrix.sub_apply,
        Matrix.one_apply_ne hne.symm, hsymm e e' hadj]
    let Qpair : Matrix (Option E) (Option E) ℂ := P e + P e'
    have hQ_psd : Qpair.PosSemidef := (hP_proj e).posSemidef.add (hP_proj e').posSemidef
    let diffVec : Option E → ℂ := vVec e - vVec e'
    have hQ_gap : HasOperatorGap Qpair (1 - c) := by
      unfold HasOperatorGap loewnerGe
      have hid_pair :
          Qpair * Qpair - ((1 - c : ℝ) : ℂ) • Qpair =
            (c : ℂ) • ketBra diffVec diffVec := by
        change (P e + P e') * (P e + P e') - ((1 - c : ℝ) : ℂ) • (P e + P e') =
          (c : ℂ) • ketBra diffVec diffVec
        rw [add_mul, mul_add, mul_add, (hP_proj e).mul_self, (hP_proj e').mul_self,
          hP_mul e e', hP_mul e' e, hGee', hGe'e]
        ext x y
        simp only [P, ketBra, diffVec, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Pi.sub_apply, star_sub, smul_eq_mul]
        push_cast; ring
      rw [hid_pair]
      have hkb_psd : (ketBra diffVec diffVec).PosSemidef := by
        let Mdiff : Matrix (Option E) Unit ℂ := Matrix.of fun x _ => diffVec x
        have hkb_eq : ketBra diffVec diffVec = Mdiff * Mdiffᴴ := by
          ext x y
          simp [ketBra, Mdiff, Matrix.mul_apply, conjTranspose_apply]
        rw [hkb_eq]
        exact Matrix.posSemidef_self_mul_conjTranspose Mdiff
      exact posSemidef_complex_smul hkb_psd (le_of_lt hc0)
    -- Excited eigenvector ψ_+ = ṽ_e + ṽ_{e'} with eigenvalue 1 - c:
    let sumVec : Option E → ℂ := vVec e + vVec e'
    have hsum_norm : star sumVec ⬝ᵥ sumVec = ((2 * (1 - c) : ℝ) : ℂ) := by
      dsimp [sumVec]
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hv_inner e e, hv_inner e e', hv_inner e' e, hv_inner e' e',
        hG_diag e, hG_diag e', hGee', hGe'e]
      push_cast; ring
    have hsum_ne : sumVec ≠ 0 := by
      intro h0
      rw [h0, star_zero, zero_dotProduct] at hsum_norm
      have hr : (2 * (1 - c) : ℝ) = 0 := Complex.ofReal_eq_zero.mp hsum_norm.symm
      linarith
    have hsum_eig : Qpair.mulVec sumVec = ((1 - c : ℝ) : ℂ) • sumVec := by
      change (P e + P e').mulVec sumVec = ((1 - c : ℝ) : ℂ) • sumVec
      unfold P sumVec
      rw [add_mulVec, hketBra_mulVec, hketBra_mulVec,
        dotProduct_add, dotProduct_add,
        hv_inner e e, hv_inner e e', hv_inner e' e, hv_inner e' e',
        hG_diag e, hG_diag e', hGee', hGe'e]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hQ_ψ0 : Qpair.mulVec ψ₀ = 0 := by
      dsimp [Qpair]; rw [add_mulVec, hP_ψ0 e, hP_ψ0 e', add_zero]
    have h1c_ne : (1 - c : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have horth := orthog_ker_of_eigenvalue_ne_zero hQ_psd.isHermitian h1c_ne hsum_eig
    exact ⟨hQ_psd, hQ_gap, ⟨ψ₀, hψ0_ne, hQ_ψ0⟩, ⟨sumVec, hsum_ne, horth, hsum_eig⟩⟩
  · -- (4) Exact global spectral gap 1 - c * μ:
    let Htot : Matrix (Option E) (Option E) ℂ := ∑ e : E, P e
    have hH_psd : Htot.PosSemidef := Matrix.posSemidef_sum Finset.univ fun e _ => (hP_proj e).posSemidef
    have hH_gap : HasOperatorGap Htot (1 - c * μ) := by
      let c_unif : E → E → ℝ := fun _ _ => c
      have hc_edge : ∀ e e' : E, adj e e' →
          0 ≤ c_unif e e' ∧ c_unif e e' ≤ 1 ∧ c_unif e e' = c_unif e' e ∧
            HasOperatorGap (P e + P e') (1 - c_unif e e') := by
        intro e e' hadj
        dsimp [c_unif]
        have hne : e ≠ e' := fun h => hirrefl e (h ▸ hadj)
        have hGee' : G e e' = -c := by
          simp [G, A, graphAdjMatrix, Matrix.sub_apply,
            Matrix.one_apply_ne hne, hadj]
        have hGe'e : G e' e = -c := by
          simp [G, A, graphAdjMatrix, Matrix.sub_apply,
            Matrix.one_apply_ne hne.symm, hsymm e e' hadj]
        have hid_pair :
            (P e + P e') * (P e + P e') - ((1 - c : ℝ) : ℂ) • (P e + P e') =
              (c : ℂ) • ketBra (vVec e - vVec e') (vVec e - vVec e') := by
          rw [add_mul, mul_add, mul_add, (hP_proj e).mul_self, (hP_proj e').mul_self,
            hP_mul e e', hP_mul e' e, hGee', hGe'e]
          ext x y
          simp only [P, ketBra, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Pi.sub_apply, star_sub, smul_eq_mul]
          push_cast; ring
        have hkb_psd : (ketBra (vVec e - vVec e') (vVec e - vVec e')).PosSemidef := by
          let Mdiff : Matrix (Option E) Unit ℂ := Matrix.of fun x _ => (vVec e - vVec e') x
          have hkb_eq : ketBra (vVec e - vVec e') (vVec e - vVec e') = Mdiff * Mdiffᴴ := by
            ext x y; simp [ketBra, Mdiff, Matrix.mul_apply, conjTranspose_apply]
          rw [hkb_eq]; exact Matrix.posSemidef_self_mul_conjTranspose Mdiff
        refine ⟨le_of_lt hc0, le_of_lt hc_lt1, rfl, ?_⟩
        unfold HasOperatorGap loewnerGe
        rw [hid_pair]
        exact posSemidef_complex_smul hkb_psd (le_of_lt hc0)
      have hcomm_P : ∀ e e' : E, e ≠ e' → ¬ adj e e' → P e * P e' = P e' * P e := by
        intro e e' hne hnot
        have hnot' : ¬ adj e' e := fun h1 => hnot (hsymm e' e h1)
        have hG1 : G e e' = 0 := by
          simp [G, A, graphAdjMatrix, Matrix.sub_apply,
            Matrix.one_apply_ne hne, hnot]
        have hG2 : G e' e = 0 := by
          simp [G, A, graphAdjMatrix, Matrix.sub_apply,
            Matrix.one_apply_ne hne.symm, hnot']
        rw [hP_mul e e', hP_mul e' e, hG1, hG2]
        simp
      have hAc_eq : weightedConflictMatrix adj c_unif = c • A := by
        ext e e'
        simp only [weightedConflictMatrix, c_unif, A, graphAdjMatrix, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      have hdom_cm : ((c * μ) • (1 : Matrix E E ℝ) - weightedConflictMatrix adj c_unif).PosSemidef := by
        rw [hAc_eq]
        have hsc : (c * μ) • (1 : Matrix E E ℝ) - c • A = c • (μ • (1 : Matrix E E ℝ) - A) := by
          module
        rw [hsc]
        exact hdom_μ.smul (le_of_lt hc0)
      exact collatz_wielandt_spectral_gap adj hirrefl hsymm P hP_proj hcomm_P c_unif hc_edge
        (mul_nonneg (le_of_lt hc0) (le_of_lt hμ_pos)) hdom_cm
    -- Ground state ψ₀ = Pi.single none 1:
    have hH_ψ0 : Htot.mulVec ψ₀ = 0 := by
      dsimp [Htot]
      have hmv : ∀ (s : Finset E), (∑ e ∈ s, P e).mulVec ψ₀ = ∑ e ∈ s, (P e).mulVec ψ₀ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, add_mulVec, ih, Finset.sum_insert ha]
      rw [hmv, Finset.sum_eq_zero (fun e _ => hP_ψ0 e)]
    -- Exact global excited eigenvector ψ₁ = ∑_e v_max(e) ṽ_e with eigenvalue 1 - c * μ:
    let ψ₁ : Option E → ℂ := ∑ e : E, (v_max e : ℂ) • vVec e
    have hGv : G.mulVec v_max = (1 - c * μ) • v_max := by
      dsimp [G]
      rw [sub_mulVec, one_mulVec, smul_mulVec, hv_eig, smul_smul]
      ext e; simp; ring
    have hinner_ψ1 : ∀ e' : E, star (vVec e') ⬝ᵥ ψ₁ = (((1 - c * μ) * v_max e' : ℝ) : ℂ) := by
      intro e'
      change star (vVec e') ⬝ᵥ (∑ e : E, (v_max e : ℂ) • vVec e) = _
      rw [dotProduct_sum]
      have h1 : (∑ e : E, star (vVec e') ⬝ᵥ ((v_max e : ℂ) • vVec e)) =
          ((G.mulVec v_max e' : ℝ) : ℂ) := by
        have hterm : ∀ e : E,
            star (vVec e') ⬝ᵥ ((v_max e : ℂ) • vVec e) = ((G e' e * v_max e : ℝ) : ℂ) := by
          intro e
          rw [dotProduct_smul, hv_inner e' e, smul_eq_mul]
          push_cast; ring
        simp_rw [hterm]
        simp [Matrix.mulVec, dotProduct]
      rw [h1, hGv]
      simp
    have hψ1_norm : star ψ₁ ⬝ᵥ ψ₁ = (((1 - c * μ) * (v_max ⬝ᵥ v_max) : ℝ) : ℂ) := by
      have h1 : star ψ₁ ⬝ᵥ ψ₁ = ∑ e : E, star ((v_max e : ℂ) • vVec e) ⬝ᵥ ψ₁ := by
        change star (∑ e : E, (v_max e : ℂ) • vVec e) ⬝ᵥ ψ₁ = _
        rw [star_sum, sum_dotProduct]
      rw [h1]
      have h2 : (∑ e : E, star ((v_max e : ℂ) • vVec e) ⬝ᵥ ψ₁) =
          ∑ e : E, (v_max e : ℂ) * (((1 - c * μ) * v_max e : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [star_smul, smul_dotProduct, smul_eq_mul, hinner_ψ1 e]
        simp
      rw [h2]
      simp only [dotProduct]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hψ1_ne : ψ₁ ≠ 0 := by
      intro h0
      rw [h0, star_zero, zero_dotProduct] at hψ1_norm
      have hr : (1 - c * μ) * (v_max ⬝ᵥ v_max) = 0 := Complex.ofReal_eq_zero.mp hψ1_norm.symm
      have hvv_pos : 0 < v_max ⬝ᵥ v_max := by
        rcases Function.ne_iff.mp hv_ne with ⟨e₀, he₀⟩
        exact Finset.sum_pos' (fun e _ => mul_self_nonneg (v_max e))
          ⟨e₀, Finset.mem_univ e₀, mul_self_pos.mpr he₀⟩
      nlinarith
    have hH_ψ1 : Htot.mulVec ψ₁ = ((1 - c * μ : ℝ) : ℂ) • ψ₁ := by
      change (∑ e' : E, P e').mulVec ψ₁ = _
      have hmv : ∀ (s : Finset E), (∑ e' ∈ s, P e').mulVec ψ₁ = ∑ e' ∈ s, (P e' ).mulVec ψ₁ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, add_mulVec, ih, Finset.sum_insert ha]
      rw [hmv]
      have hterms : (∑ e' : E, (P e').mulVec ψ₁) =
          ∑ e' : E, (((1 - c * μ) * v_max e' : ℝ) : ℂ) • vVec e' := by
        refine Finset.sum_congr rfl fun e' _ => ?_
        unfold P
        rw [hketBra_mulVec, hinner_ψ1 e']
      rw [hterms]
      change _ = ((1 - c * μ : ℝ) : ℂ) • ∑ e' : E, (v_max e' : ℂ) • vVec e'
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [smul_smul]; push_cast; rfl
    have horth := orthog_ker_of_eigenvalue_ne_zero hH_psd.isHermitian (ne_of_gt h1cm_pos) hH_ψ1
    exact ⟨hH_psd, hH_gap, ⟨ψ₀, hψ0_ne, hH_ψ0⟩, ⟨ψ₁, hψ1_ne, horth, hH_ψ1⟩⟩

end FrustrationFreeGaps
