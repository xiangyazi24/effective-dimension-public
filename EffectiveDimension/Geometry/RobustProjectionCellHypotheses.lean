/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionCircleSlopes

/-!
# The cell hypotheses of a ball union

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Theorem 1.3.

A finite union `E` of radius-`δ` balls in `B(0, u⁻¹)`, with area at most `δ^a` and the
non-concentration `|E ∩ B(x, r)| ≤ u⁻¹ r^β |E|` for `x ∈ E`, `r ≥ δ`, is dilated by the factor
`L = 2 u⁻¹` into the unit square.  The grid of side `δ / 2` becomes the grid of side
`h = δ u / 4`.  The occupied squares then satisfy the hypotheses of the cell theorem
`robust_projection`, with the non-concentration exponent `min β 2`, provided the numerical
conditions `hW1`, `hW2`, `h4` hold.  The same numerical conditions give the non-concentration of
the slope measures of the charts of the circle.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The coefficient of the dilated non-concentration inequality. -/
theorem cell_coeff_le {u W β r : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hβ : 0 < β) (hr : 0 < r)
    (hA : 4096 * u⁻¹ ^ 3 ≤ W) (hB : 64 ≤ W * u ^ 2) :
    (if 4 * (2 * u⁻¹ * r) ≤ 1 then 64 * (u⁻¹ * (4 * (2 * u⁻¹ * r)) ^ β) else 1) ≤
      W * r ^ (min β 2) := by
  have hui : 1 ≤ u⁻¹ := one_le_inv_iff₀.2 ⟨hu, hu1⟩
  have hu' : u ≠ 0 := hu.ne'
  have hm0 : 0 < min β 2 := lt_min hβ (by norm_num)
  have hW0 : 0 ≤ W := by
    have : 0 ≤ 4096 * u⁻¹ ^ 3 := by positivity
    linarith
  have hr0 : 0 ≤ r ^ (min β 2) := Real.rpow_nonneg hr.le _
  split_ifs with h4
  · have hx0 : 0 < 4 * (2 * u⁻¹ * r) := by positivity
    have h1 : (4 * (2 * u⁻¹ * r)) ^ β ≤ (4 * (2 * u⁻¹ * r)) ^ (min β 2) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 h4 (min_le_left _ _)
    have e : 4 * (2 * u⁻¹ * r) = (8 * u⁻¹) * r := by ring
    have h2 : (4 * (2 * u⁻¹ * r)) ^ (min β 2) = (8 * u⁻¹) ^ (min β 2) * r ^ (min β 2) := by
      rw [e, Real.mul_rpow (by positivity) hr.le]
    have h3 : (8 * u⁻¹) ^ (min β 2) ≤ 64 * u⁻¹ ^ 2 := by
      calc (8 * u⁻¹) ^ (min β 2) ≤ (8 * u⁻¹) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_right _ _)
        _ = 64 * u⁻¹ ^ 2 := by rw [Real.rpow_two]; ring
    calc 64 * (u⁻¹ * (4 * (2 * u⁻¹ * r)) ^ β)
        ≤ 64 * (u⁻¹ * ((8 * u⁻¹) ^ (min β 2) * r ^ (min β 2))) := by
          rw [← h2]; gcongr
      _ ≤ 64 * (u⁻¹ * ((64 * u⁻¹ ^ 2) * r ^ (min β 2))) := by gcongr
      _ = (4096 * u⁻¹ ^ 3) * r ^ (min β 2) := by ring
      _ ≤ W * r ^ (min β 2) := by gcongr
  · push Not at h4
    have hru : u / 8 < r := by
      have h8 : (u / 8) * 1 < (u / 8) * (4 * (2 * u⁻¹ * r)) :=
        mul_lt_mul_of_pos_left h4 (by positivity)
      have e : (u / 8) * (4 * (2 * u⁻¹ * r)) = r := by field_simp; norm_num
      linarith
    have h5 : (u / 8) ^ (min β 2) ≤ r ^ (min β 2) :=
      Real.rpow_le_rpow (by positivity) hru.le hm0.le
    have h6 : (u / 8) ^ (2 : ℝ) ≤ (u / 8) ^ (min β 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (min_le_right _ _)
    rw [Real.rpow_two] at h6
    have h7 : u ^ 2 / 64 ≤ r ^ (min β 2) := by
      have : (u / 8) ^ 2 = u ^ 2 / 64 := by ring
      linarith
    calc (1 : ℝ) ≤ W * (u ^ 2 / 64) := by nlinarith
      _ ≤ W * r ^ (min β 2) := by gcongr

/-- The non-concentration of the slope measure of a chart. -/
theorem chartMeasure_frostman_cell {ν : Measure PlanePoint} {κ u W : ℝ}
    (hν : oswCircleMeasure κ u⁻¹ ν) (hκ : 0 < κ) (ch : SlopeChart) (hu : 0 < u) (hu1 : u ≤ 1)
    (hA : ENNReal.ofReal (u ^ 2) ≤ ν ch.A) (hprob : IsProbabilityMeasure (chartMeasure ν ch))
    (hW : 4096 * u⁻¹ ^ 3 ≤ W) :
    ∀ x r : ℝ, 0 < r → chartMeasure ν ch (ball x r) ≤ ENNReal.ofReal (W * r ^ (min κ 1)) := by
  intro x r hr
  have hui : 1 ≤ u⁻¹ := one_le_inv_iff₀.2 ⟨hu, hu1⟩
  have hm0 : 0 < min κ 1 := lt_min hκ one_pos
  have hu3 : 1 ≤ u⁻¹ ^ 3 := one_le_pow₀ hui
  have hr0 : 0 ≤ r ^ (min κ 1) := Real.rpow_nonneg hr.le _
  by_cases h4 : 4 * r ≤ 1
  · refine (chartMeasure_ball_le hν (inv_nonneg.2 hu.le) ch (by positivity) hA x hr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (4 * r) ^ κ ≤ (4 * r) ^ (min κ 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) h4 (min_le_left _ _)
    have h2 : (4 * r) ^ (min κ 1) = 4 ^ (min κ 1) * r ^ (min κ 1) :=
      Real.mul_rpow (by norm_num) hr.le
    have h3 : (4 : ℝ) ^ (min κ 1) ≤ 4 := by
      calc (4 : ℝ) ^ (min κ 1) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_right _ _)
        _ = 4 := Real.rpow_one _
    have h4' : (4 * r) ^ κ ≤ 4 * r ^ (min κ 1) := by
      calc (4 * r) ^ κ ≤ 4 ^ (min κ 1) * r ^ (min κ 1) := h1.trans h2.le
        _ ≤ 4 * r ^ (min κ 1) := by gcongr
    calc (u ^ 2)⁻¹ * (2 * (u⁻¹ * (4 * r) ^ κ))
        ≤ (u ^ 2)⁻¹ * (2 * (u⁻¹ * (4 * r ^ (min κ 1)))) := by gcongr
      _ = 8 * u⁻¹ ^ 3 * r ^ (min κ 1) := by ring
      _ ≤ W * r ^ (min κ 1) := by gcongr; linarith
  · push Not at h4
    have := hprob
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h5 : (1 / 4 : ℝ) ^ (min κ 1) ≤ r ^ (min κ 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hm0.le
    have h6 : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (min κ 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (min_le_right _ _)
    rw [Real.rpow_one] at h6
    nlinarith

/-- The occupied squares of a ball union satisfy the hypotheses of the cell theorem, after the
dilation by `2 u⁻¹`. -/
theorem cellHyps_ballUnion {s : Finset PlanePoint} {δ u a β εT : ℝ} (hs : s.Nonempty)
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1) (ha2 : a ≤ 2) (hβ : 0 < β)
    (hE : ballUnionOf s δ ⊆ ball 0 u⁻¹)
    (hvol : volume (ballUnionOf s δ) ≤ ENNReal.ofReal (δ ^ a))
    (hF : ∀ x ∈ ballUnionOf s δ, ∀ r : ℝ, δ ≤ r →
      volume (ballUnionOf s δ ∩ ball x r) ≤
        ENNReal.ofReal (u⁻¹ * r ^ β) * volume (ballUnionOf s δ))
    (h4 : 4 * u ^ 2 ≤ u ^ a) (hW1 : 4096 * u⁻¹ ^ 3 ≤ (δ * u / 4) ^ (-εT))
    (hW2 : 64 ≤ (δ * u / 4) ^ (-εT) * u ^ 2) :
    CellHyps (δ * u / 4) εT (min β 2) a (ballCells s δ) := by
  have hL : 0 < 2 * u⁻¹ := by positivity
  have hLh : 2 * u⁻¹ * (δ * u / 4) = δ / 2 := by
    calc 2 * u⁻¹ * (δ * u / 4) = (δ / 2) * (u * u⁻¹) := by ring
      _ = δ / 2 := by rw [mul_inv_cancel₀ hu.ne', mul_one]
  refine ⟨hs.image (cellOf (δ / 2)), ?_, ?_, ?_⟩
  · intro z hz
    have hz' : (2 * u⁻¹) • z ∈ cellUnion2 (δ / 2) (ballCells s δ) := by
      rw [← hLh, cellUnion2_smul hL]; exact Set.smul_mem_smul_set hz
    have hmem := hE (planeCells_subset hδ ⟨_, hz', rfl⟩)
    have hd := mem_ball.1 hmem
    have c0 := abs_coord0_le_dist (planePair ((2 * u⁻¹) • z)) 0
    have c1 := abs_coord1_le_dist (planePair ((2 * u⁻¹) • z)) 0
    simp only [PiLp.zero_apply, sub_zero, planePair_zero, planePair_one, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at c0 c1
    rw [abs_mul, abs_of_pos hL] at c0 c1
    have hui : 0 < u⁻¹ := inv_pos.2 hu
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hui (sub_pos.2 hcon)]
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hui (sub_pos.2 hcon)]
  · have h1 := (volume_cells_le (s := s) hδ).trans hvol
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hδa : 0 < δ ^ a := Real.rpow_pos_of_pos hδ a
    have hca : (4 : ℝ) ^ a ≤ 16 := by
      calc (4 : ℝ) ^ a ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha2
        _ = 16 := by rw [Real.rpow_two]; norm_num
    have e : (δ * u / 4) ^ a = δ ^ a * u ^ a / 4 ^ a := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hδ.le hu.le]
    have h4a : (0 : ℝ) < 4 ^ a := Real.rpow_pos_of_pos (by norm_num) a
    rw [e, le_div_iff₀ h4a]
    have A : (δ * u / 4) ^ 2 * (ballCells s δ).card = (u ^ 2 / 4) * ((δ / 2) ^ 2 * (ballCells s δ).card) := by
      ring
    have B : (u ^ 2 / 4) * ((δ / 2) ^ 2 * (ballCells s δ).card) ≤ (u ^ 2 / 4) * δ ^ a :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (δ * u / 4) ^ 2 * (ballCells s δ).card * 4 ^ a
        = ((u ^ 2 / 4) * ((δ / 2) ^ 2 * (ballCells s δ).card)) * 4 ^ a := by rw [A]
      _ ≤ ((u ^ 2 / 4) * δ ^ a) * 16 := mul_le_mul B hca h4a.le (by positivity)
      _ = (4 * u ^ 2) * δ ^ a := by ring
      _ ≤ u ^ a * δ ^ a := mul_le_mul_of_nonneg_right h4 hδa.le
      _ = δ ^ a * u ^ a := mul_comm _ _
  · obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun R =>
        if 4 * R ≤ 1 then 64 * (u⁻¹ * (4 * R) ^ β) else 1 := ⟨_, rfl⟩
    have H' : ∀ x ∈ cellUnion2 (δ / 2) (ballCells s δ), ∀ R : ℝ, δ / 2 ≤ R →
        volume (cellUnion2 (δ / 2) (ballCells s δ) ∩ ball x R) ≤
          ENNReal.ofReal (c R) * volume (cellUnion2 (δ / 2) (ballCells s δ)) := by
      intro x hx R hR
      by_cases h4R : 4 * R ≤ 1
      · rw [hc]
        dsimp only
        simp only [h4R, ↓reduceIte]
        exact volume_cellUnion_inter_ball_le hδ (inv_nonneg.2 hu.le) hF hx hR
      · rw [hc]
        dsimp only
        simp only [h4R, ↓reduceIte, ENNReal.ofReal_one, one_mul]
        exact measure_mono inter_subset_left
    have H : ∀ x ∈ cellUnion2 (2 * u⁻¹ * (δ * u / 4)) (ballCells s δ),
        ∀ R : ℝ, 2 * u⁻¹ * (δ * u / 4) ≤ R →
        volume (cellUnion2 (2 * u⁻¹ * (δ * u / 4)) (ballCells s δ) ∩ ball x R) ≤
          ENNReal.ofReal (c R) * volume (cellUnion2 (2 * u⁻¹ * (δ * u / 4)) (ballCells s δ)) := by
      rw [hLh]; exact H'
    intro x hx r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    refine (cell_frostman_scaled hL (ballCells s δ) c H x hx r hr).trans ?_
    gcongr
    rw [hc]
    exact cell_coeff_le hu hu1 hβ hr0 hW1 hW2

end Kolmogorov.PointToSet
