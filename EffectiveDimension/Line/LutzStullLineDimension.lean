/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.PointsOnLines
import EffectiveDimension.Spectrum.LineSpectrumEndpoints

/-!
# Lutz–Stull, Bounding the Dimension of Points on a Line, Theorem 1

The lower bound in Section 3 of arXiv:1612.00143v3 takes the abscissa
dimension relative to the joined oracle in its final term. The
unrelativized statement also gives equality for almost every abscissa.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal Topology
open Kolmogorov.Gale (natRate eventually_real_lt_of_limsup_natRate_lt)

/-- Theorem 1, Section 3, with the base oracle in the final term. -/
theorem lutzStull1612_theorem1 (A : Set ℕ) (a b x : ℝ) :
    conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
      min (staticPointDimensions (euclideanPresentation 2) A (lineParameters a b)).1
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle A a b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A (linePoint a b x)).1 :=
  linePoint_dimension_lower_conditional A a b x

private theorem lineAbscissa_eventual_upper_rate (x : ℝ) :
    ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤ (1 + ζ) * (r : ℝ) := by
  let P := euclideanPresentation 1
  let z := euclideanOne x
  let f : ℕ → ℕ := fun r => precisionComplexityNat P ∅ z (dyadicRadius r)
  have hscale : (staticPointDimensions P ∅ z).2 =
      limsup (fun r : ℕ => normalizedPrecisionComplexity P ∅ z (dyadicRadius r)) atTop :=
    dimension_along_scales_upper P ∅ z dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hdim : (staticPointDimensions P ∅ z).2 = limsup (natRate f) atTop := by
    rw [hscale, ← limsup_nat_add _ 1, ← limsup_nat_add (natRate f) 1]
    congr 1
    funext r
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P ∅ z (r + 1) (by omega)]
    have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    simp only [natRate, f, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast]
  have hlim : limsup (natRate f) atTop ≤ 1 := by
    rw [← hdim]
    exact_mod_cast euclidean_upper_relative_dimension_le_ambient 1 ∅ z
  intro ζ hζ
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ζ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_real_lt_of_limsup_natRate_lt f (1 + ζ) (hlim.trans_lt hlt))
  exact ⟨R, fun r hr => (hR r hr).le⟩

/-- The almost-everywhere equality in Theorem 1. The one-dimensional
Euclidean presentation identifies its sole coordinate with the abscissa. -/
theorem lutzStull1612_theorem1_ae_euclidean (a b : ℝ) :
    ∀ᵐ z : RealPoint ∂(volume : Measure RealPoint),
      (staticPointDimensions (euclideanPresentation 2) ∅ (linePoint a b (z 0))).1 =
        1 + min (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 1 := by
  let d := (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1
  have hambient (w : PlanePoint) : (staticPointDimensions (euclideanPresentation 2) ∅ w).1 ≤ 2 := by
    simpa only [Nat.cast_ofNat] using
      (euclidean_lower_relative_dimension_le_upper 2 ∅ w).trans
        (euclidean_upper_relative_dimension_le_ambient 2 ∅ w)
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (hambient (lineParameters a b))
  have hd' : ENNReal.ofReal d.toReal = d := ENNReal.ofReal_toReal hd
  filter_upwards [euclidean_ae_full_relative_dimension 1 (lineParameterOracle ∅ a b)] with z hz
  have hz' : euclideanOne (z 0) = z := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  have hlow := linePoint_dimension_lower_unrelativized a b (z 0)
  rw [hz'] at hlow
  simp only [hz, Nat.cast_one] at hlow
  apply le_antisymm _ hlow
  have hu := linePoint_dimension_upper_of_rate a b d.toReal 1 (z 0)
    hd'.symm ENNReal.toReal_nonneg (lineAbscissa_eventual_upper_rate (z 0))
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, hd', ENNReal.ofReal_one] at hu
  rcases le_total d 1 with h | h
  · rw [show (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = d by rfl,
      min_eq_left h, add_comm]
    exact hu
  · rw [show (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = d by rfl,
      min_eq_right h, one_add_one_eq_two]
    exact hambient _

/-- Theorem 1 in the introduction, with Lebesgue measure on the real
abscissa. -/
theorem lutzStull1612_theorem1_ae (a b : ℝ) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      (staticPointDimensions (euclideanPresentation 2) ∅ (linePoint a b x)).1 =
        1 + min (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 1 := by
  have h : MeasurePreserving euclideanOne (volume : Measure ℝ) (volume : Measure RealPoint) :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))
  exact h.quasiMeasurePreserving.ae (lutzStull1612_theorem1_ae_euclidean a b)

end Kolmogorov.PointToSet
