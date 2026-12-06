/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Frequency pairing bounded by the two restricted energies -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped ENNReal

/-- Cauchy–Schwarz on an arbitrary restricted frequency region. The two
amplitudes need only be measurable; finiteness is established separately. -/
theorem lintegral_norm_frequencyPairing_le (S : Set (ℝ × ℝ))
    (G P : ℝ × ℝ → ℂ) (hG : Measurable G) (hP : Measurable P) :
    (∫⁻ f : ℝ × ℝ in S, ENNReal.ofReal ‖G f * P f‖) ≤
      (∫⁻ f : ℝ × ℝ in S, ENNReal.ofReal (‖G f‖^2)) ^ (1/2 : ℝ) *
      (∫⁻ f : ℝ × ℝ in S, ENNReal.ofReal (‖P f‖^2)) ^ (1/2 : ℝ) := by
  have hn (z w : ℂ) : ENNReal.ofReal ‖z*w‖ = ENNReal.ofReal ‖z‖ * ENNReal.ofReal ‖w‖ := by
    rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  have hs (z : ℂ) : (ENNReal.ofReal ‖z‖)^2 = ENNReal.ofReal (‖z‖^2) :=
    (ENNReal.ofReal_pow (norm_nonneg _) _).symm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
    Real.HolderConjugate.two_two hG.norm.ennreal_ofReal.aemeasurable
    hP.norm.ennreal_ofReal.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hs, hn] using h

end EffectiveDimension
