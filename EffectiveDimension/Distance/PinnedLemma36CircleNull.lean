/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedAngularGeometry
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- Arc-length on the planar unit circle, as a measure on the ambient plane. -/
def pinnedUnitCircleArc : Measure PlanePoint :=
  (μH[1] : Measure PlanePoint).restrict (Metric.sphere 0 1)

/-- Both semicircles have chart images controlled by intervals of
radius twice the ball radius, even if the centre is off the circle. -/
theorem pinnedUnitCircleArc_ball_le (q : PlanePoint) (ρ : ℝ) :
    pinnedUnitCircleArc (Metric.ball q ρ) ≤ 16 * ENNReal.ofReal ρ := by
  let t := q 0 / (1 + |q 1|)
  let I := Set.Icc (t - 2 * ρ) (t + 2 * ρ)
  have hcover : Metric.ball q ρ ∩ Metric.sphere 0 1 ⊆
      pinnedAngularChart 1 '' I ∪ pinnedAngularChart (-1) '' I := by
    intro e he
    have hball : dist q e < ρ := by
      rw [dist_comm]
      exact he.1
    have hnorm : ‖e‖ = 1 := by
      have h : dist e 0 = 1 := he.2
      rwa [dist_zero_right] at h
    have hchart (s : ℝ) (hs : s ^ 2 = 1) (hpos : 0 ≤ s * e 1) :
        e ∈ pinnedAngularChart s '' I := by
      let a := e 0 / (1 + s * e 1)
      have ht : |t - a| < 2 * ρ :=
        pinnedAngularParameter_near e q hnorm s ρ hs hpos hball
      obtain ⟨htl, htr⟩ := abs_lt.mp ht
      refine ⟨a, ⟨by linarith only [htr], by linarith only [htl]⟩, ?_⟩
      exact (pinnedAngularChart_of_unit e hnorm s hs hpos).symm
    by_cases hp : 0 ≤ e 1
    · exact Or.inl (hchart 1 (by norm_num) (by simpa using hp))
    · exact Or.inr (hchart (-1) (by norm_num) (by simpa using (neg_nonneg.mpr (le_of_not_ge hp))))
  have hI : (μH[1] : Measure ℝ) I = 4 * ENNReal.ofReal ρ := by
    rw [hausdorffMeasure_real]
    change volume (Set.Icc _ _) = _
    rw [Real.volume_Icc, show t + 2 * ρ - (t - 2 * ρ) = 4 * ρ by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hImage (s : ℝ) (hs : s^2 = 1) :
      (μH[1] : Measure PlanePoint) (pinnedAngularChart s '' I) ≤ 8 * ENNReal.ofReal ρ := by
    have hLip : LipschitzWith 2 (pinnedAngularChart s) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        simpa only [NNReal.coe_ofNat, Real.dist_eq] using pinnedAngularChart_dist s a b hs
    have h := hLip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) I
    rw [hI] at h
    simp only [ENNReal.rpow_one, ENNReal.coe_ofNat, ← mul_assoc] at h
    norm_num at h ⊢
    exact h
  rw [pinnedUnitCircleArc, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ 8 * ENNReal.ofReal ρ + 8 * ENNReal.ofReal ρ :=
      add_le_add (hImage 1 (by norm_num)) (hImage (-1) (by norm_num))
    _ = 16 * ENNReal.ofReal ρ := by rw [← add_mul]; norm_num

private theorem unitCircle_dyadic_ofReal (n : ℕ) :
    ENNReal.ofReal (dyadicRadius n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [dyadicRadius, ENNReal.ofReal_pow (by positivity)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The entire union of deficit levels is covered at once using
one ball per natural output of the oracle machine. -/
theorem pinnedCircle_deficit_measure_le (A : Set ℕ) (k : ℕ) :
    pinnedUnitCircleArc {e | ∃ r : ℕ,
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + k ≤ r} ≤
      16 * (2 : ℝ≥0∞)⁻¹ ^ k := by
  let U (i : ℕ) := Metric.ball ((euclideanPresentation 2).ι i)
    (dyadicRadius (oracleNatComplexity A i + k))
  have hcover : {e : PlanePoint | ∃ r : ℕ,
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + k ≤ r} ⊆
      ⋃ i, U i := by
    intro e he
    obtain ⟨r, hr⟩ := he
    obtain ⟨i, hi, hk⟩ := staticPointDimensions_attained
      (euclideanPresentation 2) A e (dyadicRadius r) (dyadicRadius_pos r)
    have hKr : precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) =
        oracleNatComplexity A i := by simp [precisionComplexityNat, hk]
    rw [hKr] at hr
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change dist e _ < _
    rw [dist_comm e]
    exact hi.trans_le (dyadicRadius_antitone hr)
  refine (measure_mono hcover).trans ((measure_iUnion_le U).trans ?_)
  calc
    (∑' i, pinnedUnitCircleArc (U i)) ≤
        ∑' i : ℕ, (16 * (2 : ℝ≥0∞)⁻¹ ^ k) * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
      apply ENNReal.tsum_le_tsum
      intro i
      have h := pinnedUnitCircleArc_ball_le ((euclideanPresentation 2).ι i)
        (dyadicRadius (oracleNatComplexity A i + k))
      dsimp [U]
      rw [unitCircle_dyadic_ofReal, pow_add] at h
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h
    _ = (16 * (2 : ℝ≥0∞)⁻¹ ^ k) *
          (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i) := ENNReal.tsum_mul_left
    _ ≤ 16 * (2 : ℝ≥0∞)⁻¹ ^ k := by
      calc
        _ ≤ (16 * (2 : ℝ≥0∞)⁻¹ ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (oracle_kraft A) (by positivity)
        _ = _ := mul_one _

/-- Almost all directions have constant, not merely logarithmic,
precision deficit against any one fixed oracle. -/
theorem pinnedCircle_lowerPrecision_ae (A : Set ℕ) :
    ∀ᵐ e ∂pinnedUnitCircleArc, ∃ k : ℕ, ∀ r : ℕ,
      r ≤ precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + k := by
  rw [ae_iff]
  let Bad := {e : PlanePoint | ¬ ∃ k : ℕ, ∀ r : ℕ,
    r ≤ precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + k}
  change pinnedUnitCircleArc Bad = 0
  have hB (k : ℕ) : pinnedUnitCircleArc Bad ≤ 16 * (2 : ℝ≥0∞)⁻¹ ^ k := by
    refine (measure_mono ?_).trans (pinnedCircle_deficit_measure_le A k)
    intro e he
    change ¬ ∃ k : ℕ, ∀ r : ℕ,
      r ≤ precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + k at he
    push Not at he
    obtain ⟨r, hr⟩ := he k
    exact ⟨r, hr.le⟩
  have htR : Tendsto (fun k : ℕ => 16 * dyadicRadius k) atTop (𝓝 (0 : ℝ)) := by
    simpa [dyadicRadius] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul 16
  have ht : Tendsto (fun k : ℕ => 16 * (2 : ℝ≥0∞)⁻¹ ^ k) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 16 by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_zero, unitCircle_dyadic_ofReal] using
      ENNReal.tendsto_ofReal htR
  exact le_antisymm (ge_of_tendsto' ht hB) bot_le

end

end Kolmogorov.PointToSet
