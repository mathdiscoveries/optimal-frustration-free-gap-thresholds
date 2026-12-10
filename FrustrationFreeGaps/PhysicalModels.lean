/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FrustrationFreeGaps.Defs
public import FrustrationFreeGaps.RingDecomposition
public import FrustrationFreeGaps.FourSiteOptimal
public import FrustrationFreeGaps.HeisenbergTightness
public import FrustrationFreeGaps.TwoProjectorAndGraph

import Mathlib.Tactic

/-!
# Theorem 7: Physical Spin Chain & Non-Regular Lattice Gap Certificates (`FrustrationFreeGaps.PhysicalModels`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Establishes:
1. **Theorem 7(1) (`pvbs_seven_eighths_open_four_exact_gap`, `pvbs_seven_eighths_ring_gap_certificate`):**
   At `q = 7 / 8`, the 4-site open ferromagnetic `q`-XXZ kink cluster with rank-one two-site interactions (Koma–Nachtergaele 1997)
   has exact spectral gap `1 - 56√2 / 113 ∈ (1 - 1/√2, 3/10)` — strictly below both Knabe's `1/3` and
   Gosset–Mozgunov's `3/10` thresholds. For every ring length `m ≥ 5`, the product vacuum `|0⟩^⊗m`
   (`pvbsRing_isFrustrationFree`) certifies frustration-freeness independently, while Theorem 2 certifies
   the uniform operator-gap bounds `H^2 ⪰ g H` with `g = 9(113 - √12569) / 904 ≥ 225 / 25538 > 0`.
2. **Theorem 7(2) (`entangledExcitedBondProj_isOrthoProj`, `entangledExcitedBondProj_comm_of_disjoint`,
   `entangledExcitedGraph_isFrustrationFree`, `entangledExcited_incident_hasExactSpectralGap`,
   `heavyHex_entangled_d5_gap_certificate`, `comb_entangled_d5_gap_certificate`,
   `lieb_entangled_d6_gap_certificate`):**
   On finite loop-free graphs (`∀ e, src e ≠ dst e`), the maximally entangled excited-subspace qudit
   witness constructions `H_G^(d)` are certified frustration-free via `|0⟩^⊗V` (`d ≥ 2`,
   `entangledExcitedGraph_isFrustrationFree`); when the graph is also simple (no parallel edges
   between the same unordered pair of vertices) and `d ≥ 3`, every pair of incident edges has exact
   pairwise gap `1 - 1 / (d - 1)` (`entangledExcited_incident_hasExactSpectralGap`), and via
   Theorem 5 the resulting models satisfy positive global operator-gap bounds on 2D heavy-hex
   (`d = 5`, `≥ 1/4`), 1D periodic comb (`d = 5`, `≥ (3 - √5)/4`), and 2D Lieb (`d = 6`, `≥ 1/5`)
   lattices at parameters where maximum-degree criteria give zero or negative bounds.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace FrustrationFreeGaps

/-! ## 1. Theorem 7(1): Spin-1/2 Ferromagnetic `q`-XXZ Kink Ring (Rank-One Bonds) at `q = 7 / 8` -/

/-- **Theorem 7(1a) (Exact 4-Site Open Gap at `q = 7 / 8` Below `3 / 10` and `1 / 3`):**
At `q = 7 / 8`, `pvbsOpenFourHam (7 / 8)` has exact spectral gap `1 - 56√2 / 113`, which strictly
exceeds `optimalFourSiteThreshold = 1 - 1/√2` while lying strictly below `3 / 10` and `1 / 3`. -/
theorem pvbs_seven_eighths_open_four_exact_gap :
    HasExactSpectralGap (pvbsOpenFourHam (7 / 8)) (1 - 56 * Real.sqrt 2 / 113) ∧
      optimalFourSiteThreshold < 1 - 56 * Real.sqrt 2 / 113 ∧
      1 - 56 * Real.sqrt 2 / 113 < 3 / 10 ∧
      (3 : ℝ) / 10 < 1 / 3 := by
  have hexact := pvbsOpenFour_hasExactSpectralGap (q := (7 : ℝ) / 8) (by norm_num)
  have hval : 1 - Real.sqrt 2 * ((7 : ℝ) / 8) / (1 + ((7 : ℝ) / 8) ^ 2) =
      1 - 56 * Real.sqrt 2 / 113 := by ring
  rw [hval] at hexact
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hgt_opt : optimalFourSiteThreshold < 1 - 56 * Real.sqrt 2 / 113 := by
    unfold optimalFourSiteThreshold
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp
      nlinarith [hsq2]
    rw [hinv]
    linarith
  have hlt_gm : 1 - 56 * Real.sqrt 2 / 113 < 3 / 10 := by
    -- Equivalent to 791 < 560 * √2; 791^2 = 625681 < 627200 = (560 * √2)^2:
    have hdiff_sq : (560 * Real.sqrt 2) ^ 2 - 791 ^ 2 = (1519 : ℝ) := by
      nlinarith [hsq2]
    have h791 : (791 : ℝ) < 560 * Real.sqrt 2 := by nlinarith [hdiff_sq]
    linarith
  exact ⟨hexact, hgt_opt, hlt_gm, by norm_num⟩

/-- **Theorem 7(1b) (Uniform Periodic Ring Spectral Gap Certificate at `q = 7 / 8` for All `m ≥ 5`):**
For every ring length `m ≥ 5`, the spin-1/2 `q = 7 / 8` ferromagnetic `q`-XXZ kink periodic ring with rank-one two-site interactions
(`pvbsRingHam m (7 / 8)`) is frustration-free (via `|0⟩^⊗m`) and satisfies both the explicit radical operator-gap lower bound
`9(113 - √12569) / 904` and the explicit rational operator-gap lower bound `225 / 25538 > 0`. -/
theorem pvbs_seven_eighths_ring_gap_certificate {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) :
    IsFrustrationFree (fun i : Fin m => pvbsBondProj m (7 / 8) i (cycStep 1 i)) ∧
      0 < (225 : ℝ) / 25538 ∧
      (225 : ℝ) / 25538 ≤ 9 * (113 - Real.sqrt 12569) / 904 ∧
      HasOperatorGap (pvbsRingHam m (7 / 8)) (9 * (113 - Real.sqrt 12569) / 904) ∧
      HasOperatorGap (pvbsRingHam m (7 / 8)) (225 / 25538) := by
  let q : ℝ := 7 / 8
  let h : Fin m → Matrix (SpinChainState m) (SpinChainState m) ℂ :=
    fun i => pvbsBondProj m q i (cycStep 1 i)
  have hff : IsFrustrationFree h := pvbsRing_isFrustrationFree (by omega) q
  have hcomm : ∀ i j : Fin m, 2 ≤ cyclicDist i j → h i * h j = h j * h i :=
    fun _ _ hd => pvbsRing_comm_of_cyclicDist_ge_two (by omega) q hd
  let ε₄ : ℝ := 1 - 56 * Real.sqrt 2 / 113
  have hlo : optimalFourSiteThreshold < ε₄ := pvbs_seven_eighths_open_four_exact_gap.2.1
  have hhi : ε₄ ≤ 1 := by
    dsimp [ε₄]
    have hp : 0 ≤ 56 * Real.sqrt 2 / 113 := by positivity
    linarith
  have hlocal : ∀ i : Fin m, HasOperatorGap (h i + h (cycStep 1 i) + h (cycStep 2 i)) ε₄ := by
    intro i
    have hw := pvbsRing_three_bond_window_gap hm5 (q := q) (by norm_num) i
    have hval : 1 - Real.sqrt 2 * q / (1 + q ^ 2) = ε₄ := by
      dsimp [q, ε₄]; ring
    rw [hval] at hw
    change HasOperatorGap
      (pvbsBondProj m q i (cycStep 1 i) +
        pvbsBondProj m q (cycStep 1 i) (cycStep 1 (cycStep 1 i)) +
        pvbsBondProj m q (cycStep 2 i) (cycStep 1 (cycStep 2 i))) ε₄
    rw [cycStep_add 1 1 i, cycStep_add 1 2 i]
    exact hw
  have hsharp := (optimal_four_site_ring_sharp_bound hm5 h hff.1 hcomm hlo hhi hlocal).2
  obtain ⟨_, hle_gen, hrat⟩ := optimal_four_site_ring_rational_bound hm5 h hff.1 hcomm hlo hhi hlocal
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1m_sq : (1 - ε₄) ^ 2 = 6272 / 12769 := by
    dsimp [ε₄]
    nlinarith [hsq2]
  have hrat_val : 1 / 2 - (1 - ε₄) ^ 2 = 225 / 25538 := by
    rw [h1m_sq]; norm_num
  have hsharp_val :
      (9 - 3 * Real.sqrt (16 * (1 - ε₄) ^ 2 + 1)) / 8 =
        9 * (113 - Real.sqrt 12569) / 904 := by
    have hrad : 16 * (1 - ε₄) ^ 2 + 1 = ((3 : ℝ) / 113) ^ 2 * 12569 := by
      rw [h1m_sq]; norm_num
    have hsqrt : Real.sqrt (16 * (1 - ε₄) ^ 2 + 1) = (3 / 113) * Real.sqrt 12569 := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; ring
  rw [hsharp_val] at hsharp hle_gen
  rw [hrat_val] at hrat hle_gen
  have hH_eq : pvbsRingHam m (7 / 8) = periodicRingHam h := rfl
  rw [← hH_eq] at hsharp hrat
  exact ⟨hff, by norm_num, hle_gen, hsharp, hrat⟩

/-! ## 2. Maximally Entangled Excited Qudit Projectors (`entangledExcitedBondProj`) -/

/-- Auxiliary update setting qudit states `su` at `u` and `sv` at `v`. -/
def setTwoQudits {V : Type} [DecidableEq V] {d : ℕ} (u v : V) (su sv : Fin d)
    (σ : QuditLatticeState V d) : QuditLatticeState V d :=
  Function.update (Function.update σ u su) v sv

private theorem setTwoQudits_first {V : Type} [DecidableEq V] {d : ℕ} {u v : V} (huv : u ≠ v)
    (su sv : Fin d) (σ : QuditLatticeState V d) :
    setTwoQudits u v su sv σ u = su := by
  simp [setTwoQudits, huv]

private theorem setTwoQudits_second {V : Type} [DecidableEq V] {d : ℕ} (u v : V)
    (su sv : Fin d) (σ : QuditLatticeState V d) :
    setTwoQudits u v su sv σ v = sv := by
  simp [setTwoQudits]

private theorem setTwoQudits_other {V : Type} [DecidableEq V] {d : ℕ} {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) (su sv : Fin d) (σ : QuditLatticeState V d) :
    setTwoQudits u v su sv σ w = σ w := by
  simp [setTwoQudits, hwu, hwv]

/-- Symmetry of `entangledExcitedBondProj d u v` under endpoint swap `u ↔ v`. -/
theorem entangledExcitedBondProj_symm {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (u v : V) :
    entangledExcitedBondProj d u v = entangledExcitedBondProj d v u := by
  ext σ τ
  simp only [entangledExcitedBondProj, Matrix.of_apply]
  have hcond :
      ((∀ w : V, w ≠ u → w ≠ v → σ w = τ w) ∧
        σ u = σ v ∧ 1 ≤ (σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val) ↔
      ((∀ w : V, w ≠ v → w ≠ u → σ w = τ w) ∧
        σ v = σ u ∧ 1 ≤ (σ v).val ∧ τ v = τ u ∧ 1 ≤ (τ v).val) := by
    constructor
    · rintro ⟨hw, hsu, hs1, htu, ht1⟩
      exact ⟨fun w h1 h2 => hw w h2 h1, hsu.symm, hsu ▸ hs1, htu.symm, htu ▸ ht1⟩
    · rintro ⟨hw, hsv, hs1, htv, ht1⟩
      exact ⟨fun w h1 h2 => hw w h2 h1, hsv.symm, hsv ▸ hs1, htv.symm, htv ▸ ht1⟩
  simp only [hcond]

private theorem card_excited_qudits {d : ℕ} (hd2 : 2 ≤ d) :
    (Finset.univ.filter (fun s : Fin d => 1 ≤ s.val)).card = d - 1 := by
  have heq : Finset.univ.filter (fun s : Fin d => 1 ≤ s.val) =
      (Finset.univ : Finset (Fin d)).erase ⟨0, by omega⟩ := by
    ext ⟨sv, hsv⟩
    simp
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem entangledExcitedBondProj_mul_apply {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} {u v : V} (huv : u ≠ v)
    (A : Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ)
    (σ τ : QuditLatticeState V d) :
    (entangledExcitedBondProj d u v * A) σ τ =
      if σ u = σ v ∧ 1 ≤ (σ u).val then
        (1 / ((d : ℂ) - 1)) *
          ∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            A (setTwoQudits u v s s σ) τ
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hσ
  · rcases hσ with ⟨hsu, hs1⟩
    let exc : Finset (Fin d) := Finset.univ.filter (fun s : Fin d => 1 ≤ s.val)
    let g : Fin d → QuditLatticeState V d := fun s => setTwoQudits u v s s σ
    have hg_inj : Function.Injective g := by
      intro s1 s2 hs
      simpa [g, setTwoQudits_first huv] using congrFun hs u
    have hsupp : (∑ ρ : QuditLatticeState V d, entangledExcitedBondProj d u v σ ρ * A ρ τ) =
        ∑ ρ ∈ exc.image g, entangledExcitedBondProj d u v σ ρ * A ρ τ := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro ρ _ hnot
      simp only [exc, g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hz : entangledExcitedBondProj d u v σ ρ = 0 := by
        simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨hw, _, _, hru, hr1⟩
        exfalso
        apply hnot
        refine ⟨ρ u, hr1, ?_⟩
        ext w
        by_cases hwv : w = v
        · subst hwv; simp [setTwoQudits_second, hru.symm]
        · by_cases hwu : w = u
          · subst hwu; simp [setTwoQudits_first huv]
          · rw [setTwoQudits_other hwu hwv, hw w hwu hwv]
      rw [hz, zero_mul]
    rw [hsupp, Finset.sum_image (fun x _ y _ hxy => hg_inj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    change s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val) at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hentry : entangledExcitedBondProj d u v σ (g s) = 1 / ((d : ℂ) - 1) := by
      simp only [entangledExcitedBondProj, Matrix.of_apply, g]
      have hcond : (∀ w : V, w ≠ u → w ≠ v → σ w = setTwoQudits u v s s σ w) ∧
          σ u = σ v ∧ 1 ≤ (σ u).val ∧
          setTwoQudits u v s s σ u = setTwoQudits u v s s σ v ∧
          1 ≤ (setTwoQudits u v s s σ u).val := by
        refine ⟨fun w hwu hwv => (setTwoQudits_other hwu hwv s s σ).symm, hsu, hs1, ?_, ?_⟩
        · rw [setTwoQudits_first huv, setTwoQudits_second]
        · rw [setTwoQudits_first huv]; exact hs
      exact ite_eq_left hcond
    rw [hentry]
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    have hz : entangledExcitedBondProj d u v σ ρ = 0 := by
      simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, hsu, hs1, _, _⟩
      exact absurd ⟨hsu, hs1⟩ hσ
    rw [hz, zero_mul]

private theorem entangledExcitedBondProj_mulVec_apply {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} {u v : V} (huv : u ≠ v)
    (ψ : QuditLatticeState V d → ℂ) (σ : QuditLatticeState V d) :
    (entangledExcitedBondProj d u v).mulVec ψ σ =
      if σ u = σ v ∧ 1 ≤ (σ u).val then
        (1 / ((d : ℂ) - 1)) *
          ∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            ψ (setTwoQudits u v s s σ)
      else 0 := by
  let Mψ : Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
    Matrix.of fun ρ _ => ψ ρ
  have hmul := entangledExcitedBondProj_mul_apply huv Mψ σ σ
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mψ] using hmul

/-- Every `entangledExcitedBondProj d u v` (`d ≥ 2`, `u ≠ v`) is an orthogonal projection. -/
theorem entangledExcitedBondProj_isOrthoProj {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd2 : 2 ≤ d) {u v : V} (huv : u ≠ v) :
    IsOrthoProj (entangledExcitedBondProj d u v) := by
  have hd1_ne : ((d : ℂ) - 1) ≠ 0 := by
    have hr : ((d : ℝ) - 1) ≠ 0 := by
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    exact_mod_cast hr
  constructor
  · ext σ τ
    simp only [conjTranspose_apply, entangledExcitedBondProj, Matrix.of_apply]
    have hiff :
        ((∀ w : V, w ≠ u → w ≠ v → τ w = σ w) ∧
          τ u = τ v ∧ 1 ≤ (τ u).val ∧ σ u = σ v ∧ 1 ≤ (σ u).val) ↔
        ((∀ w : V, w ≠ u → w ≠ v → σ w = τ w) ∧
          σ u = σ v ∧ 1 ≤ (σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val) := by
      constructor
      · rintro ⟨hw, htu, ht1, hsu, hs1⟩
        exact ⟨fun w h1 h2 => (hw w h1 h2).symm, hsu, hs1, htu, ht1⟩
      · rintro ⟨hw, hsu, hs1, htu, ht1⟩
        exact ⟨fun w h1 h2 => (hw w h1 h2).symm, htu, ht1, hsu, hs1⟩
    simp only [hiff]
    split_ifs <;> simp
  · ext σ τ
    rw [entangledExcitedBondProj_mul_apply huv]
    split_ifs with hσ
    · rcases hσ with ⟨hsu, hs1⟩
      by_cases hrest : (∀ w : V, w ≠ u → w ≠ v → σ w = τ w) ∧ τ u = τ v ∧ 1 ≤ (τ u).val
      · rcases hrest with ⟨hw, htu, ht1⟩
        have hconst : ∀ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            entangledExcitedBondProj d u v (setTwoQudits u v s s σ) τ = 1 / ((d : ℂ) - 1) := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [entangledExcitedBondProj, Matrix.of_apply]
          have hc : (∀ w : V, w ≠ u → w ≠ v → setTwoQudits u v s s σ w = τ w) ∧
              setTwoQudits u v s s σ u = setTwoQudits u v s s σ v ∧
              1 ≤ (setTwoQudits u v s s σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val := by
            refine ⟨fun w h1 h2 => (setTwoQudits_other h1 h2 s s σ).trans (hw w h1 h2), ?_, ?_, htu, ht1⟩
            · rw [setTwoQudits_first huv, setTwoQudits_second]
            · rw [setTwoQudits_first huv]; exact hs
          exact ite_eq_left hc
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_excited_qudits hd2, nsmul_eq_mul]
        have hcard_c : (((d - 1 : ℕ) : ℂ)) = (d : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcard_c]
        have hrhs : entangledExcitedBondProj d u v σ τ = 1 / ((d : ℂ) - 1) := by
          simp only [entangledExcitedBondProj, Matrix.of_apply]
          exact ite_eq_left ⟨hw, hsu, hs1, htu, ht1⟩
        rw [hrhs, ← mul_assoc, one_div_mul_cancel hd1_ne, one_mul]
      · have hzero : ∀ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            entangledExcitedBondProj d u v (setTwoQudits u v s s σ) τ = 0 := by
          intro s _
          simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨hw_s, _, _, htu, ht1⟩
          exfalso; apply hrest
          exact ⟨fun w h1 h2 => (setTwoQudits_other h1 h2 s s σ).symm.trans (hw_s w h1 h2), htu, ht1⟩
        rw [Finset.sum_eq_zero hzero, mul_zero]
        simp only [entangledExcitedBondProj, Matrix.of_apply]
        exact (ite_eq_right fun h => hrest ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩).symm
    · simp only [entangledExcitedBondProj, Matrix.of_apply]
      exact (ite_eq_right fun h => hσ ⟨h.2.1, h.2.2.1⟩).symm

/-- Disjoint-edge commutativity of `entangledExcitedBondProj` on `{u₁, v₁} ∩ {u₂, v₂} = ∅`. -/
theorem entangledExcitedBondProj_comm_of_disjoint {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) {u₁ v₁ u₂ v₂ : V} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) :
    entangledExcitedBondProj d u₁ v₁ * entangledExcitedBondProj d u₂ v₂ =
      entangledExcitedBondProj d u₂ v₂ * entangledExcitedBondProj d u₁ v₁ := by
  rcases hdisj with ⟨huu, huv2, hvu2, hvv⟩
  ext σ τ
  rw [entangledExcitedBondProj_mul_apply h1, entangledExcitedBondProj_mul_apply h2]
  by_cases hc1 : σ u₁ = σ v₁ ∧ 1 ≤ (σ u₁).val <;> by_cases hc2 : σ u₂ = σ v₂ ∧ 1 ≤ (σ u₂).val
  · rw [ite_eq_left hc1, ite_eq_left hc2]
    by_cases hgood : (∀ w : V, w ≠ u₁ → w ≠ v₁ → w ≠ u₂ → w ≠ v₂ → σ w = τ w) ∧
        τ u₁ = τ v₁ ∧ 1 ≤ (τ u₁).val ∧ τ u₂ = τ v₂ ∧ 1 ≤ (τ u₂).val
    · rcases hgood with ⟨hw4, htu1, ht1_pos, htu2, ht2_pos⟩
      have hlhs_sum :
          (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
              entangledExcitedBondProj d u₂ v₂ (setTwoQudits u₁ v₁ s s σ) τ) =
            1 / ((d : ℂ) - 1) := by
        rw [Finset.sum_eq_single (τ u₁)]
        · simp only [entangledExcitedBondProj, Matrix.of_apply]
          have hok : (∀ w : V, w ≠ u₂ → w ≠ v₂ → setTwoQudits u₁ v₁ (τ u₁) (τ u₁) σ w = τ w) ∧
              setTwoQudits u₁ v₁ (τ u₁) (τ u₁) σ u₂ = setTwoQudits u₁ v₁ (τ u₁) (τ u₁) σ v₂ ∧
              1 ≤ (setTwoQudits u₁ v₁ (τ u₁) (τ u₁) σ u₂).val ∧ τ u₂ = τ v₂ ∧ 1 ≤ (τ u₂).val := by
            refine ⟨?_, ?_, ?_, htu2, ht2_pos⟩
            · intro w hwu2 hwv2
              by_cases hwv1 : w = v₁
              · subst hwv1; simp [setTwoQudits_second, htu1]
              · by_cases hwu1 : w = u₁
                · subst hwu1; simp [setTwoQudits_first h1]
                · rw [setTwoQudits_other hwu1 hwv1]
                  exact hw4 w hwu1 hwv1 hwu2 hwv2
            · rw [setTwoQudits_other huu.symm hvu2.symm, setTwoQudits_other huv2.symm hvv.symm]
              exact hc2.1
            · rw [setTwoQudits_other huu.symm hvu2.symm]
              exact hc2.2
          exact ite_eq_left hok
        · intro s _ hs_ne
          simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨hw_s, _, _, _, _⟩
          have hu1_eq := hw_s u₁ huu huv2
          rw [setTwoQudits_first h1] at hu1_eq
          exact absurd hu1_eq hs_ne
        · intro hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact absurd ht1_pos hnot
      have hrhs_sum :
          (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
              entangledExcitedBondProj d u₁ v₁ (setTwoQudits u₂ v₂ s s σ) τ) =
            1 / ((d : ℂ) - 1) := by
        rw [Finset.sum_eq_single (τ u₂)]
        · simp only [entangledExcitedBondProj, Matrix.of_apply]
          have hok : (∀ w : V, w ≠ u₁ → w ≠ v₁ → setTwoQudits u₂ v₂ (τ u₂) (τ u₂) σ w = τ w) ∧
              setTwoQudits u₂ v₂ (τ u₂) (τ u₂) σ u₁ = setTwoQudits u₂ v₂ (τ u₂) (τ u₂) σ v₁ ∧
              1 ≤ (setTwoQudits u₂ v₂ (τ u₂) (τ u₂) σ u₁).val ∧ τ u₁ = τ v₁ ∧ 1 ≤ (τ u₁).val := by
            refine ⟨?_, ?_, ?_, htu1, ht1_pos⟩
            · intro w hwu1 hwv1
              by_cases hwv2 : w = v₂
              · subst hwv2; simp [setTwoQudits_second, htu2]
              · by_cases hwu2 : w = u₂
                · subst hwu2; simp [setTwoQudits_first h2]
                · rw [setTwoQudits_other hwu2 hwv2]
                  exact hw4 w hwu1 hwv1 hwu2 hwv2
            · rw [setTwoQudits_other huu huv2, setTwoQudits_other hvu2 hvv]
              exact hc1.1
            · rw [setTwoQudits_other huu huv2]
              exact hc1.2
          exact ite_eq_left hok
        · intro s _ hs_ne
          simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨hw_s, _, _, _, _⟩
          have hu2_eq := hw_s u₂ huu.symm hvu2.symm
          rw [setTwoQudits_first h2] at hu2_eq
          exact absurd hu2_eq hs_ne
        · intro hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact absurd ht2_pos hnot
      rw [hlhs_sum, hrhs_sum]
    · have hl0 : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
          entangledExcitedBondProj d u₂ v₂ (setTwoQudits u₁ v₁ s s σ) τ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨hw_s, _, _, htu2, ht2_pos⟩
        exfalso; apply hgood
        have htu1_s : s = τ u₁ := by
          have h_eq := hw_s u₁ huu huv2
          rwa [setTwoQudits_first h1] at h_eq
        have htv1_s : s = τ v₁ := by
          have h_eq := hw_s v₁ hvu2 hvv
          rwa [setTwoQudits_second] at h_eq
        refine ⟨?_, htu1_s.symm.trans htv1_s, htu1_s ▸ hs, htu2, ht2_pos⟩
        intro w hwu1 hwv1 hwu2 hwv2
        rw [← setTwoQudits_other hwu1 hwv1 s s σ]
        exact hw_s w hwu2 hwv2
      have hr0 : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
          entangledExcitedBondProj d u₁ v₁ (setTwoQudits u₂ v₂ s s σ) τ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨hw_s, _, _, htu1, ht1_pos⟩
        exfalso; apply hgood
        have htu2_s : s = τ u₂ := by
          have h_eq := hw_s u₂ huu.symm hvu2.symm
          rwa [setTwoQudits_first h2] at h_eq
        have htv2_s : s = τ v₂ := by
          have h_eq := hw_s v₂ huv2.symm hvv.symm
          rwa [setTwoQudits_second] at h_eq
        refine ⟨?_, htu1, ht1_pos, htu2_s.symm.trans htv2_s, htu2_s ▸ hs⟩
        intro w hwu1 hwv1 hwu2 hwv2
        rw [← setTwoQudits_other hwu2 hwv2 s s σ]
        exact hw_s w hwu1 hwv1
      rw [hl0, hr0]
  · rw [ite_eq_left hc1, ite_eq_right hc2]
    have hl0 : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
        entangledExcitedBondProj d u₂ v₂ (setTwoQudits u₁ v₁ s s σ) τ) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, hsu2, hs2_pos, _, _⟩
      rw [setTwoQudits_other huu.symm hvu2.symm, setTwoQudits_other huv2.symm hvv.symm] at hsu2
      rw [setTwoQudits_other huu.symm hvu2.symm] at hs2_pos
      exact absurd ⟨hsu2, hs2_pos⟩ hc2
    rw [hl0, mul_zero]
  · rw [ite_eq_right hc1, ite_eq_left hc2]
    have hr0 : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
        entangledExcitedBondProj d u₁ v₁ (setTwoQudits u₂ v₂ s s σ) τ) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, hsu1, hs1_pos, _, _⟩
      rw [setTwoQudits_other huu huv2, setTwoQudits_other hvu2 hvv] at hsu1
      rw [setTwoQudits_other huu huv2] at hs1_pos
      exact absurd ⟨hsu1, hs1_pos⟩ hc1
    rw [hr0, mul_zero]
  · rw [ite_eq_right hc1, ite_eq_right hc2]

/-- Every loop-free graph Hamiltonian `entangledExcitedGraphHam d src dst` (`d ≥ 2`) is
frustration-free, with `|0⟩^⊗V` as an exact zero-energy ground state. -/
theorem entangledExcitedGraph_isFrustrationFree {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {d : ℕ} (hd2 : 2 ≤ d) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e) :
    IsFrustrationFree (fun e : E => entangledExcitedBondProj d (src e) (dst e)) := by
  let z0 : QuditLatticeState V d := fun _ => ⟨0, by omega⟩
  refine ⟨fun e => entangledExcitedBondProj_isOrthoProj hd2 (hne e), Pi.single z0 1, ?_, ?_⟩
  · intro h0
    have hc := congrFun h0 z0
    simp at hc
  · intro e
    ext σ
    rw [Matrix.mulVec, dotProduct]
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : τ = z0
    · subst hτ
      have hz : entangledExcitedBondProj d (src e) (dst e) σ z0 = 0 := by
        simp [entangledExcitedBondProj, z0]
      rw [hz, zero_mul]
    · simp [Pi.single_eq_of_ne hτ]

/-! ## 3. Exact Incident-Pair Spectral Gap `1 - 1 / (d - 1)` via Two-Square Decomposition -/

/-- **Exact Pairwise Gap on Any Two Incident Bonds `(u, v)` and `(u, w)` (`d ≥ 3`):**
For distinct vertices `u, v, w : V` and `d ≥ 3`, `entangledExcitedBondProj d u v + entangledExcitedBondProj d u w`
has exact spectral gap `1 - 1 / (d - 1)`. -/
theorem entangledExcited_vee_hasExactSpectralGap {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd3 : 3 ≤ d) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    HasExactSpectralGap (entangledExcitedBondProj d u v + entangledExcitedBondProj d u w)
      (1 - 1 / ((d : ℝ) - 1)) := by
  let h₁ := entangledExcitedBondProj d u v
  let h₂ := entangledExcitedBondProj d u w
  have hd2 : 2 ≤ d := by omega
  have hp1 := entangledExcitedBondProj_isOrthoProj hd2 huv
  have hp2 := entangledExcitedBondProj_isOrthoProj hd2 huw
  let r : ℝ := (d : ℝ) - 1
  have hr_ge2 : (2 : ℝ) ≤ r := by
    dsimp [r]
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hr_pos : 0 < r := by linarith
  have hrc_eq : (r : ℂ) = (d : ℂ) - 1 := by dsimp [r]; push_cast; rfl
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hd1c_ne : ((d : ℂ) - 1) ≠ 0 := hrc_eq ▸ hrc_ne
  -- Auxiliary diagonal projection P_w onto `1 ≤ (σ w).val`:
  let P_w : Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
    diagonal (fun σ => if 1 ≤ (σ w).val then 1 else 0)
  have hh1_def : h₁ = entangledExcitedBondProj d u v := rfl
  have hh2_def : h₂ = entangledExcitedBondProj d u w := rfl
  have hp1_h : h₁ᴴ = h₁ := hp1.conjTranspose_eq
  have hp2_h : h₂ᴴ = h₂ := hp2.conjTranspose_eq
  have hp1_sq : h₁ * h₁ = h₁ := hp1.mul_self
  have hp2_sq : h₂ * h₂ = h₂ := hp2.mul_self
  have hPw_h : P_wᴴ = P_w := by
    ext σ τ
    by_cases h : σ = τ
    · subst h; simp [P_w]
    · simp [P_w, Matrix.diagonal, h, Ne.symm h]
  have hPw_sq : P_w * P_w = P_w := by
    dsimp [P_w]
    rw [diagonal_mul_diagonal]
    congr 1; ext σ; split_ifs <;> ring
  have hh1_Pw_comm : h₁ * P_w = P_w * h₁ := by
    ext σ τ
    rw [hh1_def]
    simp only [P_w, Matrix.mul_diagonal, Matrix.diagonal_mul, entangledExcitedBondProj,
      Matrix.of_apply]
    by_cases hc : (∀ z : V, z ≠ u → z ≠ v → σ z = τ z) ∧
        σ u = σ v ∧ 1 ≤ (σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val
    · have hw_eq : σ w = τ w := hc.1 w huw.symm hvw.symm
      rw [ite_eq_left hc, hw_eq]
      ring
    · rw [ite_eq_right hc]
      split_ifs <;> ring
  -- Key sandwich identity: h₁ * h₂ * h₁ = (1 / r^2) • (h₁ * P_w):
  have h121 : h₁ * h₂ * h₁ = ((1 / r ^ 2 : ℝ) : ℂ) • (h₁ * P_w) := by
    have hh21 : ∀ ρ τ : QuditLatticeState V d,
        (h₂ * h₁) ρ τ =
          if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → ρ z = τ z) ∧
              ρ u = ρ w ∧ 1 ≤ (ρ u).val ∧ ρ v = τ w ∧ 1 ≤ (τ w).val ∧
              τ u = τ v ∧ 1 ≤ (τ u).val then
            (1 / ((d : ℂ) - 1)) ^ 2
          else 0 := by
      intro ρ τ
      rw [hh2_def, hh1_def, entangledExcitedBondProj_mul_apply huw]
      by_cases hρ : ρ u = ρ w ∧ 1 ≤ (ρ u).val
      · rw [ite_eq_left hρ]
        by_cases hfull : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → ρ z = τ z) ∧
            ρ u = ρ w ∧ 1 ≤ (ρ u).val ∧ ρ v = τ w ∧ 1 ≤ (τ w).val ∧
            τ u = τ v ∧ 1 ≤ (τ u).val
        · rw [ite_eq_left hfull]
          rcases hfull with ⟨hz3, _, _, hrv_tw, htw1, htuv, htu1⟩
          have hsum_single :
              (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
                  entangledExcitedBondProj d u v (setTwoQudits u w s s ρ) τ) =
                1 / ((d : ℂ) - 1) := by
            rw [Finset.sum_eq_single (τ w)]
            · simp only [entangledExcitedBondProj, Matrix.of_apply]
              have hok : (∀ z : V, z ≠ u → z ≠ v → setTwoQudits u w (τ w) (τ w) ρ z = τ z) ∧
                  setTwoQudits u w (τ w) (τ w) ρ u = setTwoQudits u w (τ w) (τ w) ρ v ∧
                  1 ≤ (setTwoQudits u w (τ w) (τ w) ρ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val := by
                refine ⟨?_, ?_, ?_, htuv, htu1⟩
                · intro z hzu hzv
                  by_cases hzw : z = w
                  · subst hzw; simp [setTwoQudits_second]
                  · rw [setTwoQudits_other hzu hzw]
                    exact hz3 z hzu hzv hzw
                · rw [setTwoQudits_first huw, setTwoQudits_other huv.symm hvw]
                  exact hrv_tw.symm
                · rw [setTwoQudits_first huw]; exact htw1
              exact ite_eq_left hok
            · intro s _ hs_ne
              simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨hw_s, _, _, _, _⟩
              have hw_eq := hw_s w huw.symm hvw.symm
              rw [setTwoQudits_second] at hw_eq
              exact absurd hw_eq hs_ne
            · intro hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact absurd htw1 hnot
          rw [hsum_single]; ring
        · rw [ite_eq_right hfull]
          have hz : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
              entangledExcitedBondProj d u v (setTwoQudits u w s s ρ) τ) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            simp only [entangledExcitedBondProj, Matrix.of_apply, ite_eq_right_iff]
            rintro ⟨hw_s, hsu_sv, _, htuv, htu1⟩
            exfalso; apply hfull
            have hs_tw : s = τ w := by
              have h1 := hw_s w huw.symm hvw.symm
              rwa [setTwoQudits_second] at h1
            have hs_rv : s = ρ v := by
              rw [setTwoQudits_first huw, setTwoQudits_other huv.symm hvw] at hsu_sv
              exact hsu_sv
            refine ⟨?_, hρ.1, hρ.2, hs_rv.symm.trans hs_tw, hs_tw ▸ hs, htuv, htu1⟩
            intro z hzu hzv hzw
            rw [← setTwoQudits_other hzu hzw s s ρ]
            exact hw_s z hzu hzv
          rw [hz, mul_zero]
      · rw [ite_eq_right hρ]
        exact (ite_eq_right fun hf => hρ ⟨hf.2.1, hf.2.2.1⟩).symm
    ext σ τ
    have hlhs : (h₁ * h₂ * h₁) σ τ = (entangledExcitedBondProj d u v * (h₂ * h₁)) σ τ := by
      rw [Matrix.mul_assoc, hh1_def]
    rw [hlhs, entangledExcitedBondProj_mul_apply huv]
    simp_rw [hh21]
    simp only [P_w, Matrix.smul_apply, Matrix.mul_diagonal, hh1_def, entangledExcitedBondProj,
      Matrix.of_apply, smul_eq_mul]
    by_cases hσ : σ u = σ v ∧ 1 ≤ (σ u).val
    · rw [ite_eq_left hσ]
      by_cases h1_cond : (∀ z : V, z ≠ u → z ≠ v → σ z = τ z) ∧
          σ u = σ v ∧ 1 ≤ (σ u).val ∧ τ u = τ v ∧ 1 ≤ (τ u).val
      · rw [ite_eq_left h1_cond]
        by_cases htw : 1 ≤ (τ w).val
        · rw [ite_eq_left htw]
          rcases h1_cond with ⟨hz_all, _, _, htuv, htu1⟩
          have hsw_eq : σ w = τ w := hz_all w huw.symm hvw.symm
          have hsum_single :
              (∑ t ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
                  if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v t t σ z = τ z) ∧
                      setTwoQudits u v t t σ u = setTwoQudits u v t t σ w ∧
                      1 ≤ (setTwoQudits u v t t σ u).val ∧
                      setTwoQudits u v t t σ v = τ w ∧ 1 ≤ (τ w).val ∧
                      τ u = τ v ∧ 1 ≤ (τ u).val then
                    (1 / ((d : ℂ) - 1)) ^ 2
                  else 0) =
                (1 / ((d : ℂ) - 1)) ^ 2 := by
            rw [Finset.sum_eq_single (τ w)]
            · have hok : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v (τ w) (τ w) σ z = τ z) ∧
                  setTwoQudits u v (τ w) (τ w) σ u = setTwoQudits u v (τ w) (τ w) σ w ∧
                  1 ≤ (setTwoQudits u v (τ w) (τ w) σ u).val ∧
                  setTwoQudits u v (τ w) (τ w) σ v = τ w ∧ 1 ≤ (τ w).val ∧
                  τ u = τ v ∧ 1 ≤ (τ u).val := by
                refine ⟨?_, ?_, ?_, ?_, htw, htuv, htu1⟩
                · intro z hzu hzv _
                  rw [setTwoQudits_other hzu hzv]
                  exact hz_all z hzu hzv
                · rw [setTwoQudits_first huv, setTwoQudits_other huw.symm hvw.symm]
                  exact hsw_eq.symm
                · rw [setTwoQudits_first huv]; exact htw
                · rw [setTwoQudits_second]
              exact ite_eq_left hok
            · intro t _ ht_ne
              simp only [ite_eq_right_iff]
              rintro ⟨_, _, _, htv_tw, _, _, _⟩
              rw [setTwoQudits_second] at htv_tw
              exact absurd htv_tw ht_ne
            · intro hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact absurd htw hnot
          rw [hsum_single]
          have hrc2 : ((1 / r ^ 2 : ℝ) : ℂ) = (1 / ((d : ℂ) - 1)) ^ 2 := by
            rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, hrc_eq,
              _root_.one_div_pow]
          rw [hrc2]; ring
        · rw [ite_eq_right htw]
          have hz : (∑ t ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
              if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v t t σ z = τ z) ∧
                  setTwoQudits u v t t σ u = setTwoQudits u v t t σ w ∧
                  1 ≤ (setTwoQudits u v t t σ u).val ∧
                  setTwoQudits u v t t σ v = τ w ∧ 1 ≤ (τ w).val ∧
                  τ u = τ v ∧ 1 ≤ (τ u).val then
                (1 / ((d : ℂ) - 1)) ^ 2
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            exact ite_eq_right fun hf => htw hf.2.2.2.2.1
          rw [hz]; simp
      · rw [ite_eq_right h1_cond]
        have hz : (∑ t ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v t t σ z = τ z) ∧
                setTwoQudits u v t t σ u = setTwoQudits u v t t σ w ∧
                1 ≤ (setTwoQudits u v t t σ u).val ∧
                setTwoQudits u v t t σ v = τ w ∧ 1 ≤ (τ w).val ∧
                τ u = τ v ∧ 1 ≤ (τ u).val then
              (1 / ((d : ℂ) - 1)) ^ 2
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          simp only [ite_eq_right_iff]
          rintro ⟨hz3, htu_sw, _, htv_tw, _, htuv, htu1⟩
          exfalso; apply h1_cond
          rw [setTwoQudits_first huv, setTwoQudits_other huw.symm hvw.symm] at htu_sw
          rw [setTwoQudits_second] at htv_tw
          refine ⟨?_, hσ.1, hσ.2, htuv, htu1⟩
          intro z hzu hzv
          by_cases hzw : z = w
          · subst hzw; exact htu_sw.symm.trans htv_tw
          · have h1 := hz3 z hzu hzv hzw
            rwa [setTwoQudits_other hzu hzv] at h1
        rw [hz]; simp
    · rw [ite_eq_right hσ, ite_eq_right (fun hf => hσ ⟨hf.2.1, hf.2.2.1⟩)]
      simp
  -- Two-square operator gap identity:
  -- (h₁ + h₂)^2 - (1 - 1/r)(h₁ + h₂) = Xᴴ * X + (1/r) • (Yᴴ * Y):
  let X : Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
    ((1 / Real.sqrt r : ℝ) : ℂ) • h₂ + (Real.sqrt r : ℂ) • (h₂ * h₁)
  let Y : Matrix (QuditLatticeState V d) (QuditLatticeState V d) ℂ :=
    h₁ * (1 - P_w)
  have hX_sq : Xᴴ * X =
      ((1 / r : ℝ) : ℂ) • h₂ + h₂ * h₁ + h₁ * h₂ + ((1 / r : ℝ) : ℂ) • (h₁ * P_w) := by
    have hX_h : Xᴴ = ((1 / Real.sqrt r : ℝ) : ℂ) • h₂ + (Real.sqrt r : ℂ) • (h₁ * h₂) := by
      change (((1 / Real.sqrt r : ℝ) : ℂ) • h₂ + (Real.sqrt r : ℂ) • (h₂ * h₁))ᴴ = _
      rw [conjTranspose_add, conjTranspose_smul (M := h₂), conjTranspose_smul (M := h₂ * h₁),
        conjTranspose_mul, hp1_h, hp2_h]
      simp [RCLike.star_def]
    calc
      Xᴴ * X = (((1 / Real.sqrt r : ℝ) : ℂ) • h₂ + (Real.sqrt r : ℂ) • (h₁ * h₂)) *
          (((1 / Real.sqrt r : ℝ) : ℂ) • h₂ + (Real.sqrt r : ℂ) • (h₂ * h₁)) := by rw [hX_h]
      _ = ((1 / r : ℝ) : ℂ) • h₂ + h₂ * h₁ + h₁ * h₂ + ((1 / r : ℝ) : ℂ) • (h₁ * P_w) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp2_sq]
        have hm1 : h₂ * (h₂ * h₁) = h₂ * h₁ := by rw [← Matrix.mul_assoc, hp2_sq]
        have hm2 : (h₁ * h₂) * h₂ = h₁ * h₂ := by rw [Matrix.mul_assoc, hp2_sq]
        have hm3 : (h₁ * h₂) * (h₂ * h₁) = ((1 / r ^ 2 : ℝ) : ℂ) • (h₁ * P_w) := by
          calc (h₁ * h₂) * (h₂ * h₁) = h₁ * (h₂ * h₂) * h₁ := by simp only [Matrix.mul_assoc]
          _ = h₁ * h₂ * h₁ := by rw [hp2_sq]
          _ = ((1 / r ^ 2 : ℝ) : ℂ) • (h₁ * P_w) := h121
        rw [hm1, hm2, hm3]
        simp only [smul_add, smul_smul, ← mul_assoc]
        have hs_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
        have hc1 : ((1 / Real.sqrt r : ℝ) : ℂ) * ((1 / Real.sqrt r : ℝ) : ℂ) = ((1 / r : ℝ) : ℂ) := by
          have hreal : (1 / Real.sqrt r) * (1 / Real.sqrt r) = 1 / r := by
            field_simp
            nlinarith [hs_sq]
          exact_mod_cast hreal
        have hc2 : ((1 / Real.sqrt r : ℝ) : ℂ) * (Real.sqrt r : ℂ) = 1 := by
          have hreal : (1 / Real.sqrt r) * Real.sqrt r = 1 := by field_simp
          exact_mod_cast hreal
        have hc3 : (Real.sqrt r : ℂ) * ((1 / Real.sqrt r : ℝ) : ℂ) = 1 := by
          rw [mul_comm]; exact hc2
        have hc4 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) * ((1 / r ^ 2 : ℝ) : ℂ) = ((1 / r : ℝ) : ℂ) := by
          have hreal : Real.sqrt r * Real.sqrt r * (1 / r ^ 2) = 1 / r := by
            rw [hs_sq]; field_simp
          exact_mod_cast hreal
        rw [hc1, hc2, hc3, hc4, one_smul, one_smul]
        abel
  have hY_sq : Yᴴ * Y = h₁ - h₁ * P_w := by
    change (h₁ * (1 - P_w))ᴴ * (h₁ * (1 - P_w)) = _
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPw_h, hp1_h]
    have h1Pw_idem : (1 - P_w) * (1 - P_w) = 1 - P_w := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hPw_sq]
      abel
    calc
      ((1 - P_w) * h₁) * (h₁ * (1 - P_w))
          = (1 - P_w) * (h₁ * h₁) * (1 - P_w) := by simp only [Matrix.mul_assoc]
      _ = ((1 - P_w) * h₁) * (1 - P_w) := by rw [hp1_sq]
      _ = (h₁ * (1 - P_w)) * (1 - P_w) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, hh1_Pw_comm]
      _ = h₁ * ((1 - P_w) * (1 - P_w)) := by rw [Matrix.mul_assoc]
      _ = h₁ - h₁ * P_w := by rw [h1Pw_idem, mul_sub, mul_one]
  have hH_psd : (h₁ + h₂).PosSemidef := hp1.posSemidef.add hp2.posSemidef
  have hH_gap : HasOperatorGap (h₁ + h₂) (1 - 1 / ((d : ℝ) - 1)) := by
    unfold HasOperatorGap loewnerGe
    have hid2 :
        (h₁ + h₂) * (h₁ + h₂) - ((1 - 1 / ((d : ℝ) - 1) : ℝ) : ℂ) • (h₁ + h₂) =
          Xᴴ * X + ((1 / r : ℝ) : ℂ) • (Yᴴ * Y) := by
      have hr_def : (d : ℝ) - 1 = r := rfl
      rw [hr_def, hX_sq, hY_sq]
      simp only [add_mul, mul_add, hp1_sq, hp2_sq, smul_sub, Complex.coe_smul]
      module
    rw [hid2]
    exact (Matrix.posSemidef_conjTranspose_mul_self X).add
      (posSemidef_complex_smul (Matrix.posSemidef_conjTranspose_mul_self Y)
        (r := 1 / r) (by positivity))
  -- Ground state |0⟩^⊗V:
  let z0 : QuditLatticeState V d := fun _ => ⟨0, by omega⟩
  have hz0 : ∃ ψ₀ : QuditLatticeState V d → ℂ, ψ₀ ≠ 0 ∧ (h₁ + h₂).mulVec ψ₀ = 0 := by
    refine ⟨Pi.single z0 1, ?_, ?_⟩
    · intro h0; have hc := congrFun h0 z0; simp at hc
    · have hh1_0 : h₁.mulVec (Pi.single z0 1) = 0 := by
        ext σ; rw [Matrix.mulVec, dotProduct]; simp only [Pi.zero_apply]
        refine Finset.sum_eq_zero fun τ _ => ?_
        by_cases hτ : τ = z0
        · subst hτ; simp [h₁, entangledExcitedBondProj, z0]
        · simp [Pi.single_eq_of_ne hτ]
      have hh2_0 : h₂.mulVec (Pi.single z0 1) = 0 := by
        ext σ; rw [Matrix.mulVec, dotProduct]; simp only [Pi.zero_apply]
        refine Finset.sum_eq_zero fun τ _ => ?_
        by_cases hτ : τ = z0
        · subst hτ; simp [h₂, entangledExcitedBondProj, z0]
        · simp [Pi.single_eq_of_ne hτ]
      rw [add_mulVec, hh1_0, hh2_0, add_zero]
  -- Exact excited eigenvector ψ₁ = φ₁ - φ₂ with eigenvalue 1 - 1 / (d - 1):
  let s₁ : Fin d := ⟨1, by omega⟩
  let s₂ : Fin d := ⟨2, by omega⟩
  let φ₁ : QuditLatticeState V d → ℂ := fun σ =>
    if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
        σ w = s₁ ∧ σ u = σ v ∧ 1 ≤ (σ u).val then 1 else 0
  let φ₂ : QuditLatticeState V d → ℂ := fun σ =>
    if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
        σ v = s₁ ∧ σ u = σ w ∧ 1 ≤ (σ u).val then 1 else 0
  let ψ₁ : QuditLatticeState V d → ℂ := φ₁ - φ₂
  have hψ1_ne : ψ₁ ≠ 0 := by
    intro h0
    let σ_test : QuditLatticeState V d :=
      Function.update (Function.update (Function.update z0 w s₁) v s₂) u s₂
    have hc := congrFun h0 σ_test
    have hφ1_t : φ₁ σ_test = 1 := by
      dsimp only [φ₁]
      have hcond : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ_test z = ⟨0, by omega⟩) ∧
          σ_test w = s₁ ∧ σ_test u = σ_test v ∧ 1 ≤ (σ_test u).val := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro z hzu hzv hzw; simp [σ_test, z0, hzu, hzv, hzw]
        · simp [σ_test, huw.symm, hvw.symm]
        · simp [σ_test, huv.symm]
        · simp [σ_test, s₂]
      exact ite_eq_left hcond
    have hφ2_t : φ₂ σ_test = 0 := by
      dsimp [φ₂, σ_test]
      simp only [ite_eq_right_iff]
      rintro ⟨_, hv_eq, _, _⟩
      have hv_s2 : Function.update (Function.update (Function.update z0 w s₁) v s₂) u s₂ v = s₂ := by
        simp [huv.symm]
      rw [hv_s2] at hv_eq
      have hval := congrArg Fin.val hv_eq
      dsimp [s₁, s₂] at hval
      omega
    dsimp [ψ₁] at hc
    rw [hφ1_t, hφ2_t, sub_zero] at hc
    exact one_ne_zero hc
  have hh1_φ1 : h₁.mulVec φ₁ = φ₁ := by
    ext σ
    change (entangledExcitedBondProj d u v).mulVec φ₁ σ = φ₁ σ
    rw [entangledExcitedBondProj_mulVec_apply huv]
    have hφ1_σ : φ₁ σ =
        if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
            σ w = s₁ ∧ σ u = σ v ∧ 1 ≤ (σ u).val then (1 : ℂ) else 0 := rfl
    rw [hφ1_σ]
    by_cases hσ : σ u = σ v ∧ 1 ≤ (σ u).val
    · rw [ite_eq_left hσ]
      by_cases hbg : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
          σ w = s₁ ∧ σ u = σ v ∧ 1 ≤ (σ u).val
      · rw [ite_eq_left hbg]
        rcases hbg with ⟨hz3, hsw, _, _⟩
        have hconst : ∀ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₁ (setTwoQudits u v s s σ) = 1 := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u v s s σ w = s₁ ∧
              setTwoQudits u v s s σ u = setTwoQudits u v s s σ v ∧
              1 ≤ (setTwoQudits u v s s σ u).val then (1 : ℂ) else 0) = 1
          refine ite_eq_left ⟨?_, ?_, ?_, ?_⟩
          · intro z hzu hzv hzw; rw [setTwoQudits_other hzu hzv]; exact hz3 z hzu hzv hzw
          · rw [setTwoQudits_other huw.symm hvw.symm]; exact hsw
          · rw [setTwoQudits_first huv, setTwoQudits_second]
          · rw [setTwoQudits_first huv]; exact hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_excited_qudits hd2, nsmul_eq_mul,
          mul_one]
        have hcard_c : (((d - 1 : ℕ) : ℂ)) = (d : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcard_c]
        exact one_div_mul_cancel hd1c_ne
      · rw [ite_eq_right hbg]
        have hz : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₁ (setTwoQudits u v s s σ)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u v s s σ w = s₁ ∧
              setTwoQudits u v s s σ u = setTwoQudits u v s s σ v ∧
              1 ≤ (setTwoQudits u v s s σ u).val then (1 : ℂ) else 0) = 0
          refine ite_eq_right fun ⟨hz3_s, hsw_s, _, _⟩ => hbg ⟨?_, ?_, hσ.1, hσ.2⟩
          · intro z hzu hzv hzw; rw [← setTwoQudits_other hzu hzv s s σ]; exact hz3_s z hzu hzv hzw
          · rw [← setTwoQudits_other huw.symm hvw.symm s s σ]; exact hsw_s
        rw [hz, mul_zero]
    · rw [ite_eq_right hσ, ite_eq_right (fun hbg => hσ ⟨hbg.2.2.1, hbg.2.2.2⟩)]
  have hh1_φ2 : h₁.mulVec φ₂ = (1 / ((d : ℂ) - 1)) • φ₁ := by
    ext σ
    change (entangledExcitedBondProj d u v).mulVec φ₂ σ = (1 / ((d : ℂ) - 1)) * φ₁ σ
    rw [entangledExcitedBondProj_mulVec_apply huv]
    have hφ1_σ : φ₁ σ =
        if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
            σ w = s₁ ∧ σ u = σ v ∧ 1 ≤ (σ u).val then (1 : ℂ) else 0 := rfl
    rw [hφ1_σ]
    by_cases hσ : σ u = σ v ∧ 1 ≤ (σ u).val
    · rw [ite_eq_left hσ]
      by_cases hbg : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
          σ w = s₁ ∧ σ u = σ v ∧ 1 ≤ (σ u).val
      · rw [ite_eq_left hbg]
        rcases hbg with ⟨hz3, hsw, _, _⟩
        have hsingle : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₂ (setTwoQudits u v s s σ)) = 1 := by
          rw [Finset.sum_eq_single s₁]
          · change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w →
                  setTwoQudits u v s₁ s₁ σ z = ⟨0, by omega⟩) ∧
                setTwoQudits u v s₁ s₁ σ v = s₁ ∧
                setTwoQudits u v s₁ s₁ σ u = setTwoQudits u v s₁ s₁ σ w ∧
                1 ≤ (setTwoQudits u v s₁ s₁ σ u).val then (1 : ℂ) else 0) = 1
            refine ite_eq_left ⟨?_, setTwoQudits_second _ _ _ _ _, ?_, ?_⟩
            · intro z hzu hzv hzw; rw [setTwoQudits_other hzu hzv]; exact hz3 z hzu hzv hzw
            · rw [setTwoQudits_first huv, setTwoQudits_other huw.symm hvw.symm, hsw]
            · rw [setTwoQudits_first huv]
          · intro s _ hs_ne
            change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w →
                  setTwoQudits u v s s σ z = ⟨0, by omega⟩) ∧
                setTwoQudits u v s s σ v = s₁ ∧
                setTwoQudits u v s s σ u = setTwoQudits u v s s σ w ∧
                1 ≤ (setTwoQudits u v s s σ u).val then (1 : ℂ) else 0) = 0
            refine ite_eq_right fun ⟨_, hsv, _, _⟩ => ?_
            rw [setTwoQudits_second] at hsv
            exact hs_ne hsv
          · intro hnot
            simp [s₁] at hnot
        rw [hsingle]
      · rw [ite_eq_right hbg]
        have hz : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₂ (setTwoQudits u v s s σ)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u v s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u v s s σ v = s₁ ∧
              setTwoQudits u v s s σ u = setTwoQudits u v s s σ w ∧
              1 ≤ (setTwoQudits u v s s σ u).val then (1 : ℂ) else 0) = 0
          refine ite_eq_right fun ⟨hz3_s, hsv_s, hsu_sw, _⟩ => ?_
          rw [setTwoQudits_second] at hsv_s
          rw [setTwoQudits_first huv, setTwoQudits_other huw.symm hvw.symm, hsv_s] at hsu_sw
          refine hbg ⟨?_, hsu_sw.symm, hσ.1, hσ.2⟩
          intro z hzu hzv hzw; rw [← setTwoQudits_other hzu hzv s s σ]; exact hz3_s z hzu hzv hzw
        rw [hz]
    · rw [ite_eq_right hσ, ite_eq_right (fun hbg => hσ ⟨hbg.2.2.1, hbg.2.2.2⟩), mul_zero]
  have hh2_φ2 : h₂.mulVec φ₂ = φ₂ := by
    ext σ
    change (entangledExcitedBondProj d u w).mulVec φ₂ σ = φ₂ σ
    rw [entangledExcitedBondProj_mulVec_apply huw]
    have hφ2_σ : φ₂ σ =
        if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
            σ v = s₁ ∧ σ u = σ w ∧ 1 ≤ (σ u).val then (1 : ℂ) else 0 := rfl
    rw [hφ2_σ]
    by_cases hσ : σ u = σ w ∧ 1 ≤ (σ u).val
    · rw [ite_eq_left hσ]
      by_cases hbg : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
          σ v = s₁ ∧ σ u = σ w ∧ 1 ≤ (σ u).val
      · rw [ite_eq_left hbg]
        rcases hbg with ⟨hz3, hsv, _, _⟩
        have hconst : ∀ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₂ (setTwoQudits u w s s σ) = 1 := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u w s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u w s s σ v = s₁ ∧
              setTwoQudits u w s s σ u = setTwoQudits u w s s σ w ∧
              1 ≤ (setTwoQudits u w s s σ u).val then (1 : ℂ) else 0) = 1
          refine ite_eq_left ⟨?_, ?_, ?_, ?_⟩
          · intro z hzu hzv hzw; rw [setTwoQudits_other hzu hzw]; exact hz3 z hzu hzv hzw
          · rw [setTwoQudits_other huv.symm hvw]; exact hsv
          · rw [setTwoQudits_first huw, setTwoQudits_second]
          · rw [setTwoQudits_first huw]; exact hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_excited_qudits hd2, nsmul_eq_mul,
          mul_one]
        have hcard_c : (((d - 1 : ℕ) : ℂ)) = (d : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcard_c]
        exact one_div_mul_cancel hd1c_ne
      · rw [ite_eq_right hbg]
        have hz : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₂ (setTwoQudits u w s s σ)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u w s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u w s s σ v = s₁ ∧
              setTwoQudits u w s s σ u = setTwoQudits u w s s σ w ∧
              1 ≤ (setTwoQudits u w s s σ u).val then (1 : ℂ) else 0) = 0
          refine ite_eq_right fun ⟨hz3_s, hsv_s, _, _⟩ => hbg ⟨?_, ?_, hσ.1, hσ.2⟩
          · intro z hzu hzv hzw; rw [← setTwoQudits_other hzu hzw s s σ]; exact hz3_s z hzu hzv hzw
          · rw [← setTwoQudits_other huv.symm hvw s s σ]; exact hsv_s
        rw [hz, mul_zero]
    · rw [ite_eq_right hσ, ite_eq_right (fun hbg => hσ ⟨hbg.2.2.1, hbg.2.2.2⟩)]
  have hh2_φ1 : h₂.mulVec φ₁ = (1 / ((d : ℂ) - 1)) • φ₂ := by
    ext σ
    change (entangledExcitedBondProj d u w).mulVec φ₁ σ = (1 / ((d : ℂ) - 1)) * φ₂ σ
    rw [entangledExcitedBondProj_mulVec_apply huw]
    have hφ2_σ : φ₂ σ =
        if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
            σ v = s₁ ∧ σ u = σ w ∧ 1 ≤ (σ u).val then (1 : ℂ) else 0 := rfl
    rw [hφ2_σ]
    by_cases hσ : σ u = σ w ∧ 1 ≤ (σ u).val
    · rw [ite_eq_left hσ]
      by_cases hbg : (∀ z : V, z ≠ u → z ≠ v → z ≠ w → σ z = ⟨0, by omega⟩) ∧
          σ v = s₁ ∧ σ u = σ w ∧ 1 ≤ (σ u).val
      · rw [ite_eq_left hbg]
        rcases hbg with ⟨hz3, hsv, _, _⟩
        have hsingle : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₁ (setTwoQudits u w s s σ)) = 1 := by
          rw [Finset.sum_eq_single s₁]
          · change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w →
                  setTwoQudits u w s₁ s₁ σ z = ⟨0, by omega⟩) ∧
                setTwoQudits u w s₁ s₁ σ w = s₁ ∧
                setTwoQudits u w s₁ s₁ σ u = setTwoQudits u w s₁ s₁ σ v ∧
                1 ≤ (setTwoQudits u w s₁ s₁ σ u).val then (1 : ℂ) else 0) = 1
            refine ite_eq_left ⟨?_, setTwoQudits_second _ _ _ _ _, ?_, ?_⟩
            · intro z hzu hzv hzw; rw [setTwoQudits_other hzu hzw]; exact hz3 z hzu hzv hzw
            · rw [setTwoQudits_first huw, setTwoQudits_other huv.symm hvw, hsv]
            · rw [setTwoQudits_first huw]
          · intro s _ hs_ne
            change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w →
                  setTwoQudits u w s s σ z = ⟨0, by omega⟩) ∧
                setTwoQudits u w s s σ w = s₁ ∧
                setTwoQudits u w s s σ u = setTwoQudits u w s s σ v ∧
                1 ≤ (setTwoQudits u w s s σ u).val then (1 : ℂ) else 0) = 0
            refine ite_eq_right fun ⟨_, hsw, _, _⟩ => ?_
            rw [setTwoQudits_second] at hsw
            exact hs_ne hsw
          · intro hnot
            simp [s₁] at hnot
        rw [hsingle]
      · rw [ite_eq_right hbg]
        have hz : (∑ s ∈ Finset.univ.filter (fun s : Fin d => 1 ≤ s.val),
            φ₁ (setTwoQudits u w s s σ)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          change (if (∀ z : V, z ≠ u → z ≠ v → z ≠ w → setTwoQudits u w s s σ z = ⟨0, by omega⟩) ∧
              setTwoQudits u w s s σ w = s₁ ∧
              setTwoQudits u w s s σ u = setTwoQudits u w s s σ v ∧
              1 ≤ (setTwoQudits u w s s σ u).val then (1 : ℂ) else 0) = 0
          refine ite_eq_right fun ⟨hz3_s, hsw_s, hsu_sv, _⟩ => ?_
          rw [setTwoQudits_second] at hsw_s
          rw [setTwoQudits_first huw, setTwoQudits_other huv.symm hvw, hsw_s] at hsu_sv
          refine hbg ⟨?_, hsu_sv.symm, hσ.1, hσ.2⟩
          intro z hzu hzv hzw; rw [← setTwoQudits_other hzu hzw s s σ]; exact hz3_s z hzu hzv hzw
        rw [hz]
    · rw [ite_eq_right hσ, ite_eq_right (fun hbg => hσ ⟨hbg.2.2.1, hbg.2.2.2⟩), mul_zero]
  have heig : (h₁ + h₂).mulVec ψ₁ = ((1 - 1 / ((d : ℝ) - 1) : ℝ) : ℂ) • ψ₁ := by
    change (h₁ + h₂).mulVec (φ₁ - φ₂) = ((1 - 1 / ((d : ℝ) - 1) : ℝ) : ℂ) • (φ₁ - φ₂)
    rw [add_mulVec, mulVec_sub, mulVec_sub, hh1_φ1, hh1_φ2, hh2_φ1, hh2_φ2]
    ext σ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hγ_pos : 0 < 1 - 1 / ((d : ℝ) - 1) := by
    have hd_r : (d : ℝ) - 1 = r := rfl
    rw [hd_r]
    have hlt1 : 1 / r < 1 := (div_lt_one hr_pos).mpr (by linarith)
    linarith
  have horth := orthog_ker_of_eigenvalue_ne_zero hH_psd.isHermitian (ne_of_gt hγ_pos) heig
  exact ⟨hH_psd, hH_gap, hz0, ⟨ψ₁, hψ1_ne, horth, heig⟩⟩

/-- **Exact Incident-Edge Pairwise Gap on Any Simple Loop-Free Graph (`d ≥ 3`):**
For any simple loop-free graph `(src, dst)` and any `d ≥ 3`, every pair of incident edges
`sharesVertex src dst e e'` satisfies
`HasExactSpectralGap (entangledExcitedBondProj d (src e) (dst e) + entangledExcitedBondProj d (src e') (dst e')) (1 - 1 / (d - 1))`. -/
theorem entangledExcited_incident_hasExactSpectralGap {V E : Type}
    [Fintype V] [DecidableEq V] {d : ℕ} (hd3 : 3 ≤ d)
    (src dst : E → V)
    (hloop : ∀ e : E, src e ≠ dst e)
    (hsimple : ∀ e e' : E,
      (src e = src e' ∧ dst e = dst e') ∨ (src e = dst e' ∧ dst e = src e') → e = e')
    {e e' : E} (hadj : sharesVertex src dst e e') :
    HasExactSpectralGap
      (entangledExcitedBondProj d (src e) (dst e) + entangledExcitedBondProj d (src e') (dst e'))
      (1 - 1 / ((d : ℝ) - 1)) := by
  rcases hadj with ⟨hne, hs1 | hs2 | hs3 | hs4⟩
  · have hvw : dst e ≠ dst e' := fun hd => hne (hsimple e e' (Or.inl ⟨hs1, hd⟩))
    rw [← hs1]
    exact entangledExcited_vee_hasExactSpectralGap hd3 (hloop e) (hs1 ▸ hloop e') hvw
  · have hvw : dst e ≠ src e' := fun hd => hne (hsimple e e' (Or.inr ⟨hs2, hd⟩))
    rw [entangledExcitedBondProj_symm d (src e') (dst e'), ← hs2]
    exact entangledExcited_vee_hasExactSpectralGap hd3 (hloop e) (hs2 ▸ (hloop e').symm) hvw
  · have hvw : src e ≠ dst e' := fun hs => hne (hsimple e e' (Or.inr ⟨hs, hs3⟩))
    rw [entangledExcitedBondProj_symm d (src e) (dst e), hs3]
    exact entangledExcited_vee_hasExactSpectralGap hd3 (hs3 ▸ (hloop e).symm) (hloop e') hvw
  · have hvw : src e ≠ src e' := fun hs => hne (hsimple e e' (Or.inl ⟨hs, hs4⟩))
    rw [entangledExcitedBondProj_symm d (src e) (dst e),
      entangledExcitedBondProj_symm d (src e') (dst e'), ← hs4]
    exact entangledExcited_vee_hasExactSpectralGap hd3 (hs4 ▸ (hloop e).symm)
      (hs4 ▸ (hloop e').symm) hvw

/-- Non-incident bonds of any graph commute under `entangledExcitedBondProj`. -/
theorem entangledExcited_comm_of_not_sharesVertex {V E : Type}
    [Fintype V] [DecidableEq V] (d : ℕ) (src dst : E → V)
    (hloop : ∀ e : E, src e ≠ dst e)
    {e e' : E} (hne : e ≠ e') (hnot : ¬ sharesVertex src dst e e') :
    entangledExcitedBondProj d (src e) (dst e) * entangledExcitedBondProj d (src e') (dst e') =
      entangledExcitedBondProj d (src e') (dst e') * entangledExcitedBondProj d (src e) (dst e) := by
  have h1 : src e ≠ src e' := fun h => hnot ⟨hne, Or.inl h⟩
  have h2 : src e ≠ dst e' := fun h => hnot ⟨hne, Or.inr (Or.inl h)⟩
  have h3 : dst e ≠ src e' := fun h => hnot ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
  have h4 : dst e ≠ dst e' := fun h => hnot ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
  exact entangledExcitedBondProj_comm_of_disjoint d (hloop e) (hloop e') ⟨h1, h2, h3, h4⟩

/-! ## 4. Theorem 7(2): Non-Regular Lattice Certificates Where Max-Degree Criteria Fail -/

/-- **Theorem 7(2a) (2D Heavy-Hex Lattice at `d = 5` — Certified Gap `≥ 1/4` Where Max-Degree Bound Equals `0`):**
On any `Lx × Ly` 2D heavy-hex torus (`Lx, Ly ≥ 2`) at local qudit dimension `d = 5`:
1. `H_{heavy-hex}^(5)` is frustration-free,
2. Every pair of incident bonds has exact spectral gap `3 / 4 = maxDegreePairThreshold 3`
   (at which Hunter-Jones & Lemm's maximum-degree criterion yields bound `0`),
3. Theorem 5 certifies `HasOperatorGap (entangledExcitedGraphHam 5 heavyHexSrc heavyHexDst) (1 / 4)`. -/
theorem heavyHex_entangled_d5_gap_certificate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let h := fun b : HeavyHexBond Lx Ly =>
      entangledExcitedBondProj 5 (heavyHexSrc b) (heavyHexDst b)
    IsFrustrationFree h ∧
      (∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
        HasExactSpectralGap (h b + h b') (3 / 4)) ∧
      (3 : ℝ) / 4 = maxDegreePairThreshold 3 ∧
      HasOperatorGap (entangledExcitedGraphHam 5 heavyHexSrc (heavyHexDst (Lx := Lx) (Ly := Ly)))
        (1 / 4) := by
  intro h
  have hdisj_sub : ∀ b b' : HeavyHexBond Lx Ly, heavyHexSrc b ≠ heavyHexDst b' := by
    rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ heq
    have hk := congrArg (fun v : HeavyHexVertex Lx Ly => v.2.2) heq
    fin_cases k1 <;> fin_cases k2 <;> simp [heavyHexSrc, heavyHexDst] at hk
  have hloop : ∀ b : HeavyHexBond Lx Ly, heavyHexSrc b ≠ heavyHexDst b :=
    fun b => hdisj_sub b b
  have hsimple : ∀ b b' : HeavyHexBond Lx Ly,
      (heavyHexSrc b = heavyHexSrc b' ∧ heavyHexDst b = heavyHexDst b') ∨
        (heavyHexSrc b = heavyHexDst b' ∧ heavyHexDst b = heavyHexSrc b') → b = b' := by
    rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ (⟨hs, hd⟩ | ⟨hsd, _⟩)
    · fin_cases k1 <;> fin_cases k2 <;> simp [heavyHexSrc, heavyHexDst] at hs hd
      all_goals { rcases hd with ⟨rfl, rfl⟩; rfl }
    · exact absurd hsd (hdisj_sub _ _)
  have hff : IsFrustrationFree h :=
    entangledExcitedGraph_isFrustrationFree (by decide) heavyHexSrc heavyHexDst hloop
  have hpair_exact : ∀ b b' : HeavyHexBond Lx Ly, sharesVertex heavyHexSrc heavyHexDst b b' →
      HasExactSpectralGap (h b + h b') (3 / 4) := by
    intro b b' hb
    have hex := entangledExcited_incident_hasExactSpectralGap (d := 5) (by decide)
      heavyHexSrc heavyHexDst hloop hsimple hb
    have hval : 1 - 1 / (((5 : ℕ) : ℝ) - 1) = 3 / 4 := by norm_num
    rw [hval] at hex
    exact hex
  have hcomm : ∀ b b' : HeavyHexBond Lx Ly, b ≠ b' →
      ¬ sharesVertex heavyHexSrc heavyHexDst b b' → h b * h b' = h b' * h b :=
    fun _ _ hne hnot => entangledExcited_comm_of_not_sharesVertex 5 heavyHexSrc heavyHexDst hloop hne hnot
  have hglob := heavyHex_conflict_gap_bound hLx hLy h hff.1 hcomm
    (γ₂ := 3 / 4) (by norm_num) (by norm_num) (fun b b' hb => (hpair_exact b b' hb).2.1)
  have hval_g : 3 * ((3 : ℝ) / 4) - 2 = 1 / 4 := by norm_num
  rw [hval_g] at hglob
  exact ⟨hff, hpair_exact, heavyHex_threshold_lt_maxDegree.2.symm, hglob⟩

/-- **Theorem 7(2b) (1D Periodic Comb Lattice at `d = 5` — Certified Gap `≥ (3 - √5)/4 > 0` Where Max-Degree Bound Equals `0`):**
On any `N`-cell periodic comb / Kondo-necklace lattice (`N ≥ 3`) at local qudit dimension `d = 5`:
1. `H_{comb}^(5)` is frustration-free,
2. Every pair of incident bonds has exact spectral gap `3 / 4 = maxDegreePairThreshold 3`,
3. Theorem 5 certifies `HasOperatorGap (entangledExcitedGraphHam 5 combSrc combDst) ((3 - √5) / 4)`
   with `0 < (3 - √5) / 4`. -/
theorem comb_entangled_d5_gap_certificate {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) :
    let h := fun b : CombBond N =>
      entangledExcitedBondProj 5 (combSrc b) (combDst b)
    IsFrustrationFree h ∧
      (∀ b b' : CombBond N, sharesVertex combSrc (combDst (N := N)) b b' →
        HasExactSpectralGap (h b + h b') (3 / 4)) ∧
      (3 : ℝ) / 4 = maxDegreePairThreshold 3 ∧
      0 < (3 - Real.sqrt 5) / 4 ∧
      HasOperatorGap (entangledExcitedGraphHam 5 combSrc (combDst (N := N)))
        ((3 - Real.sqrt 5) / 4) := by
  intro h
  have hloop : ∀ b : CombBond N, combSrc b ≠ combDst b := by
    intro b
    cases b with
    | inl i =>
      intro heq
      have hi : i = cycStep 1 i := (Prod.mk.inj heq).1
      exact not_both_cycStep_one hN3 i i ⟨hi, hi⟩
    | inr i => simp [combSrc, combDst]
  have hsimple : ∀ b b' : CombBond N,
      (combSrc b = combSrc b' ∧ combDst b = combDst b') ∨
        (combSrc b = combDst b' ∧ combDst b = combSrc b') → b = b' := by
    intro b b' hcases
    cases b with
    | inl i =>
      cases b' with
      | inl j =>
        rcases hcases with ⟨hs, _⟩ | ⟨hsd, hds⟩
        · simp [combSrc] at hs; subst hs; rfl
        · simp [combSrc, combDst] at hsd hds
          exfalso; exact not_both_cycStep_one hN3 i j ⟨hds.symm, hsd⟩
      | inr j =>
        rcases hcases with ⟨_, hd⟩ | ⟨hsd, _⟩
        · simp [combDst] at hd
        · simp [combSrc, combDst] at hsd
    | inr i =>
      cases b' with
      | inl j =>
        rcases hcases with ⟨_, hd⟩ | ⟨_, hds⟩
        · simp [combDst] at hd
        · simp [combSrc, combDst] at hds
      | inr j =>
        rcases hcases with ⟨hs, _⟩ | ⟨hsd, _⟩
        · simp [combSrc] at hs; subst hs; rfl
        · simp [combSrc, combDst] at hsd
  have hff : IsFrustrationFree h :=
    entangledExcitedGraph_isFrustrationFree (by decide) combSrc (combDst (N := N)) hloop
  have hpair_exact : ∀ b b' : CombBond N, sharesVertex combSrc (combDst (N := N)) b b' →
      HasExactSpectralGap (h b + h b') (3 / 4) := by
    intro b b' hb
    have hex := entangledExcited_incident_hasExactSpectralGap (d := 5) (by decide)
      combSrc (combDst (N := N)) hloop hsimple hb
    have hval : 1 - 1 / (((5 : ℕ) : ℝ) - 1) = 3 / 4 := by norm_num
    rw [hval] at hex
    exact hex
  have hcomm : ∀ b b' : CombBond N, b ≠ b' →
      ¬ sharesVertex combSrc (combDst (N := N)) b b' → h b * h b' = h b' * h b :=
    fun _ _ hne hnot =>
      entangledExcited_comm_of_not_sharesVertex 5 combSrc (combDst (N := N)) hloop hne hnot
  obtain ⟨hglob, hpos_fn⟩ := comb_conflict_gap_bound hN3 h hff.1 hcomm
    (γ₂ := 3 / 4) (by norm_num) (by norm_num) (fun b b' hb => (hpair_exact b b' hb).2.1)
  have hthresh : (5 - Real.sqrt 5) / 4 < 3 / 4 := by
    have h1 := comb_threshold_lt_maxDegree
    linarith
  have hpos : 0 < 1 - (1 + Real.sqrt 5) * (1 - (3 : ℝ) / 4) := hpos_fn hthresh
  have hval_g : 1 - (1 + Real.sqrt 5) * (1 - (3 : ℝ) / 4) = (3 - Real.sqrt 5) / 4 := by ring
  rw [hval_g] at hglob hpos
  exact ⟨hff, hpair_exact, comb_threshold_lt_maxDegree.2.symm, hpos, hglob⟩

/-- **Theorem 7(2c) (2D Lieb Lattice at `d = 6` — Certified Gap `≥ 1/5` Where Max-Degree Bound Is Negative):**
On any `Lx × Ly` 2D Lieb lattice torus (`Lx, Ly ≥ 2`) at local qudit dimension `d = 6`:
1. `H_{Lieb}^(6)` is frustration-free,
2. Every pair of incident bonds has exact spectral gap `4 / 5 < 5 / 6 = maxDegreePairThreshold 4`
   (strictly below Hunter-Jones & Lemm's maximum-degree threshold),
3. Theorem 5 certifies `HasOperatorGap (entangledExcitedGraphHam 6 liebSrc liebDst) (1 / 5)`. -/
theorem lieb_entangled_d6_gap_certificate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let h := fun b : LiebBond Lx Ly =>
      entangledExcitedBondProj 6 (liebSrc b) (liebDst b)
    IsFrustrationFree h ∧
      (∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
        HasExactSpectralGap (h b + h b') (4 / 5)) ∧
      (4 : ℝ) / 5 < maxDegreePairThreshold 4 ∧
      HasOperatorGap (entangledExcitedGraphHam 6 liebSrc (liebDst (Lx := Lx) (Ly := Ly)))
        (1 / 5) := by
  intro h
  have hdisj_sub : ∀ b b' : LiebBond Lx Ly, liebSrc b ≠ liebDst b' := by
    rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ heq
    have hk := congrArg (fun v : LiebVertex Lx Ly => v.2.2) heq
    fin_cases k1 <;> fin_cases k2 <;> simp [liebSrc, liebDst] at hk
  have hloop : ∀ b : LiebBond Lx Ly, liebSrc b ≠ liebDst b :=
    fun b => hdisj_sub b b
  have hstep_ne_x : ∀ x : Fin Lx, x ≠ cycStep 1 x := by
    intro x hx
    have hv : x.val = (x.val + 1) % Lx := congrArg Fin.val hx
    have hlt := x.isLt
    by_cases h1 : x.val + 1 < Lx
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hxm : x.val + 1 = Lx := by omega
      rw [hxm, Nat.mod_self] at hv; omega
  have hstep_ne_y : ∀ y : Fin Ly, y ≠ cycStep 1 y := by
    intro y hy
    have hv : y.val = (y.val + 1) % Ly := congrArg Fin.val hy
    have hlt := y.isLt
    by_cases h1 : y.val + 1 < Ly
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hym : y.val + 1 = Ly := by omega
      rw [hym, Nat.mod_self] at hv; omega
  have hsimple : ∀ b b' : LiebBond Lx Ly,
      (liebSrc b = liebSrc b' ∧ liebDst b = liebDst b') ∨
        (liebSrc b = liebDst b' ∧ liebDst b = liebSrc b') → b = b' := by
    rintro ⟨x1, y1, k1⟩ ⟨x2, y2, k2⟩ (⟨hs, hd⟩ | ⟨hsd, _⟩)
    · fin_cases k1 <;> fin_cases k2 <;> simp [liebSrc, liebDst] at hs hd
      · rcases hd with ⟨rfl, rfl⟩; rfl
      · rcases hd with ⟨rfl, rfl⟩; exact absurd hs.1 (hstep_ne_x x1)
      · rcases hd with ⟨rfl, rfl⟩; exact absurd hs.1.symm (hstep_ne_x x1)
      · rcases hd with ⟨rfl, rfl⟩; rfl
      · rcases hd with ⟨rfl, rfl⟩; rfl
      · rcases hd with ⟨rfl, rfl⟩; exact absurd hs.2 (hstep_ne_y y1)
      · rcases hd with ⟨rfl, rfl⟩; exact absurd hs.2.symm (hstep_ne_y y1)
      · rcases hd with ⟨rfl, rfl⟩; rfl
    · exact absurd hsd (hdisj_sub _ _)
  have hff : IsFrustrationFree h :=
    entangledExcitedGraph_isFrustrationFree (by decide) liebSrc liebDst hloop
  have hpair_exact : ∀ b b' : LiebBond Lx Ly, sharesVertex liebSrc liebDst b b' →
      HasExactSpectralGap (h b + h b') (4 / 5) := by
    intro b b' hb
    have hex := entangledExcited_incident_hasExactSpectralGap (d := 6) (by decide)
      liebSrc liebDst hloop hsimple hb
    have hval : 1 - 1 / (((6 : ℕ) : ℝ) - 1) = 4 / 5 := by norm_num
    rw [hval] at hex
    exact hex
  have hcomm : ∀ b b' : LiebBond Lx Ly, b ≠ b' →
      ¬ sharesVertex liebSrc liebDst b b' → h b * h b' = h b' * h b :=
    fun _ _ hne hnot => entangledExcited_comm_of_not_sharesVertex 6 liebSrc liebDst hloop hne hnot
  have hglob := lieb_conflict_gap_bound hLx hLy h hff.1 hcomm
    (γ₂ := 4 / 5) (by norm_num) (by norm_num) (fun b b' hb => (hpair_exact b b' hb).2.1)
  have hval_g : 4 * ((4 : ℝ) / 5) - 3 = 1 / 5 := by norm_num
  rw [hval_g] at hglob
  have hlt_max : (4 : ℝ) / 5 < maxDegreePairThreshold 4 := by
    unfold maxDegreePairThreshold; norm_num
  exact ⟨hff, hpair_exact, hlt_max, hglob⟩

end FrustrationFreeGaps
