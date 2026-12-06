/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaRingExpansion
import EffectiveDimension.Geometry.RobustProjectionParams

/-! # Empty-set obstruction to O'Regan–Shmerkin–Wang, Theorem 1.2 -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

/-- O'Regan–Shmerkin–Wang, Theorem 1.2, as printed: the finite union of
radius-δ balls need not be nonempty. -/
def OSWTheorem12Printed : Prop :=
  ∀ κ σ : ℝ, 0 < κ → κ ≤ σ → σ < 1 →
    ∃ c ε δ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ),
        IsDeltaKappaSet δ κ (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κ (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A)

/-- O'Regan–Shmerkin–Wang, Theorem 1.2: the empty finite union obeys the set
hypotheses at arbitrarily small scales, with an admissible interval probability
for the permitted choice κ = σ = 1/2. -/
theorem osw_thm12_empty_instance {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      IsDeltaKappaSet δ (1 / 2) (δ ^ (-ε)) (∅ : Set ℝ) ∧
      volume (∅ : Set ℝ) ≤ ENNReal.ofReal (δ ^ (1 - (1 / 2 : ℝ))) ∧
      IsKappaMeasure (1 / 2) (δ ^ (-ε)) (volume.restrict (Icc 0 1 : Set ℝ)) ∧
      (volume.restrict (Icc 0 1 : Set ℝ)) (Icc 0 1)ᶜ = 0 := by
  obtain ⟨d, hd, _, hK⟩ := eventually_le_rpow_neg 2 hε
  let δ := min d δ₀ / 2
  have hδ : 0 < δ := half_pos (lt_min hd hδ₀)
  have hδd : δ < d := (half_lt_self (lt_min hd hδ₀)).trans_le (min_le_left _ _)
  have hδsmall : δ < δ₀ := (half_lt_self (lt_min hd hδ₀)).trans_le (min_le_right _ _)
  have hC : 2 ≤ δ ^ (-ε) := hK δ hδ hδd
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  refine ⟨δ, hδ, hδsmall, ⟨⟨∅, by simp⟩, by simp⟩, by simp, ⟨hprob, ?_⟩, ?_⟩
  · intro x _ r hr
    rcases le_or_gt r 1 with hr1 | hr1
    · have hpow : r ≤ r ^ (1 / 2 : ℝ) := by
        calc
          r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ r ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
      calc
        μ (ball x r) ≤ volume (ball x r) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal (2 * r) := Real.volume_ball x r
        _ ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ (1 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
            (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _))
    · have hpow : 1 ≤ r ^ (1 / 2 : ℝ) := Real.one_le_rpow hr1.le (by norm_num)
      calc
        μ (ball x r) ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := hprob.measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ (1 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_nonneg (show 0 ≤ δ ^ (-ε) - 2 by linarith) (sub_nonneg.mpr hpow)]
  · simp [Measure.restrict_apply measurableSet_Icc.compl]

/-- O'Regan–Shmerkin–Wang, Theorem 1.2, is false as printed: the strict
expansion conclusion for the empty set would require 0 < 0. -/
theorem osw_thm12_printed_false : ¬ OSWTheorem12Printed := by
  intro h
  obtain ⟨c, ε, δ₀, _, _, hε, _, hδ₀, _, hstep⟩ :=
    h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, hsmall, hA, hvol, hμ, hsupp⟩ := osw_thm12_empty_instance hε hδ₀
  obtain ⟨x, _, hx⟩ :=
    hstep δ hδ hsmall ∅ (volume.restrict (Icc 0 1)) hA hvol hμ hsupp
  simp [vol] at hx

end Kolmogorov.PointToSet
