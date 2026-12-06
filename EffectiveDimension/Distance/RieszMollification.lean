/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszFourierEnergy

/-! Probability mollification does not increase Riesz energy. -/
namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Convolving by any probability measure contracts the finite-dimensional
Riesz pair energy, with no energy or smoothness hypothesis on the mollifier. -/
theorem rieszPairEnergy_conv_le (μ κ : Measure V) [IsFiniteMeasure μ] [IsProbabilityMeasure κ]
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ V : ℝ)) :
    (∫⁻ z : V × V, (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s) ∂((μ ∗ κ).prod (μ ∗ κ))) ≤
      ∫⁻ z : V × V, (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s) ∂(μ.prod μ) := by
  let A := ENNReal.ofReal (Real.pi ^ ((Module.finrank ℝ V : ℝ)/2) * Real.Gamma (s/2) * 4^(s/2))
  have hA : 0 < A := by
    change 0 < ENNReal.ofReal _
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hA' : A ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right hA.ne' hA']
  rw [rieszPairEnergy_charFun_identity _ s hs hsd, rieszPairEnergy_charFun_identity _ s hs hsd]
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro ξ
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  rw [charFun_conv, norm_mul]
  gcongr
  exact (mul_le_mul_of_nonneg_left (norm_charFun_le_one (μ := κ) ξ) (norm_nonneg _)).trans_eq
    (mul_one _)

/-- Support separation survives convolution by a probability carried by a
small ball; this is the geometric support premise of the cutoff limit. -/
theorem ae_separated_conv (μ κ : Measure V) [IsFiniteMeasure κ]
    (x : V) (δ : ℝ)
    (hμ : ∀ᵐ y ∂μ, 2*δ ≤ ‖y-x‖)
    (hκ : ∀ᵐ y ∂κ, ‖y‖ ≤ δ) :
    ∀ᵐ y ∂(μ ∗ κ), δ ≤ ‖y-x‖ := by
  have hm : MeasurableSet {y : V | δ ≤ ‖y-x‖} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hm' : MeasurableSet {p : V × V | δ ≤ ‖p.1+p.2-x‖} :=
    measurableSet_le measurable_const ((continuous_fst.add continuous_snd).sub continuous_const).norm.measurable
  unfold Measure.conv
  have hadd : Measurable (fun z : V × V => z.1+z.2) := (continuous_fst.add continuous_snd).measurable
  rw [ae_map_iff hadd.aemeasurable hm]
  rw [Measure.ae_prod_iff_ae_ae hm']
  filter_upwards [hμ] with y hy
  filter_upwards [hκ] with z hz
  have hT := norm_sub_le (y+z-x) z
  have hh : y+z-x-z = y-x := by abel
  rw [hh] at hT
  linarith

end Kolmogorov.PointToSet


