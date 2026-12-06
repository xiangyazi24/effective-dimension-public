/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import EffectiveDimension.Projections.ProjectionOracleOrder

/-! # Consequences of a dyadic projection estimate
The source/projection estimate is an input, not proved by this module. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

private theorem projectionScale_log_div_tendsto_zero :
    Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 2) / (r : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using h

/-- A fixed logarithmic error fits into every positive slope gap
on a tail of dyadic precisions. -/
theorem projectionScale_log_error_eventually (C D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop,
      C * Real.logb 2 ((r : ℝ) + 2) + D ≤ δ * (r : ℝ) := by
  have hnat : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hnat
  have h : Tendsto
      (fun r : ℕ => C * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) + D * (r : ℝ)⁻¹)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (projectionScale_log_div_tendsto_zero.const_mul C).add (hi.const_mul D)
  filter_upwards [h.eventually_lt_const hδ, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr1
  apply le_of_lt
  apply (div_lt_iff₀ hpos).mp
  convert hr using 1
  ring

private theorem projectionScale_positive
    {Y : Type*} [MetricSpace Y] (Q : Presentation Y) (A : Set ℕ) (y : Y)
    (b : ℝ) (lower : Bool) :
    (let H := fun r : ℕ => b * (r : ℝ) ≤
      (precisionComplexityNat Q A y (dyadicRadius r) : ℝ)
     if lower then (∀ᶠ r in atTop, H r) else (∃ᶠ r in atTop, H r)) →
    ENNReal.ofReal b ≤ (if lower then (staticPointDimensions Q A y).1
      else (staticPointDimensions Q A y).2) := by
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpoint (r : ℕ) (hr : 1 ≤ r)
      (h : b * (r : ℝ) ≤ (precisionComplexityNat Q A y (dyadicRadius r) : ℝ)) :
      ENNReal.ofReal b ≤ normalizedPrecisionComplexity Q A y (dyadicRadius r) := by
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div Q A y r hr]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2 h)
  cases lower with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    intro h
    rw [dimension_along_scales_upper Q A y dyadicRadius dyadicRadius_pos hz
      tendsto_log_dyadicRadius_succ_div]
    exact le_limsup_of_frequently_le
      ((h.and_eventually (eventually_ge_atTop (1 : ℕ))).mono fun r hr => hpoint r hr.2 hr.1)
      (by isBoundedDefault)
  | true =>
    simp only [ite_true]
    intro h
    rw [dimension_along_scales Q A y dyadicRadius dyadicRadius_pos hz
      tendsto_log_dyadicRadius_succ_div]
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with r hr hr1
    exact hpoint r hr1 hr

/-- An eventual slope bound with a logarithmic error survives as
a lower effective dimension bound at any strictly smaller slope. -/
theorem projectionScale_lower_dimension
    {Y : Type*} [MetricSpace Y] (Q : Presentation Y) (A : Set ℕ) (y : Y)
    {a b C D : ℝ} (hb : b < a)
    (h : ∀ᶠ r : ℕ in atTop, a * (r : ℝ) - (C * Real.logb 2 ((r : ℝ)+2) + D) ≤
      (precisionComplexityNat Q A y (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal b ≤ (staticPointDimensions Q A y).1 := by
  apply projectionScale_positive Q A y b true
  filter_upwards [h, projectionScale_log_error_eventually C D (sub_pos.mpr hb)] with r hr hs
  linarith only [hr, hs]

/-- A cofinal slope bound with a logarithmic error survives as
an upper effective dimension bound at any strictly smaller slope. -/
theorem projectionScale_upper_dimension
    {Y : Type*} [MetricSpace Y] (Q : Presentation Y) (A : Set ℕ) (y : Y)
    {a b C D : ℝ} (hb : b < a)
    (h : ∃ᶠ r : ℕ in atTop, a * (r : ℝ) - (C * Real.logb 2 ((r : ℝ)+2) + D) ≤
      (precisionComplexityNat Q A y (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal b ≤ (staticPointDimensions Q A y).2 := by
  apply projectionScale_positive Q A y b false
  apply (h.and_eventually (projectionScale_log_error_eventually C D (sub_pos.mpr hb))).mono
  intro r hr
  linarith only [hr.1, hr.2]

/-- Arbitrary-set scale assembly for one test oracle. The base oracle
controls the source's upper dimension in the eventual case and its
lower dimension in the cofinal case. The multiplier of the linear
error must be shared across source points, since the witness may
depend on the requested error. The logarithmic coefficient need
not be shared across source points. -/
theorem projectionScale_imageSup_ge {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y) (E : Set X) (p : X → Y)
    (B O A : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (lower : Bool) (s : ℝ) (hs : ENNReal.ofReal s ≤ dimH E)
    (hbase : ∀ z ∈ E, (if lower then (staticPointDimensions P B z).2
      else (staticPointDimensions P B z).1) ≤ ENNReal.ofReal s)
    (hscale : ∀ η : ℝ, 0 ≤ η → η < 1 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ E, ENNReal.ofReal η < (staticPointDimensions P O z).1 →
        ∃ (C : ℝ) (N : ℕ), ∀ (ε : ℝ) (r : ℕ), 0 < ε → N ≤ r →
          (precisionComplexityNat P B z (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
            (precisionComplexityNat P O z (dyadicRadius r) : ℝ) →
          (η - M*ε) * (r : ℝ) - (C * Real.logb 2 ((r : ℝ)+2) + C) ≤
            (precisionComplexityNat Q O (p z) (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal (min s 1) ≤ ⨆ z ∈ E,
      (if lower then (staticPointDimensions Q A (p z)).1 else (staticPointDimensions Q A (p z)).2) := by
  let f : X → ℝ≥0∞ := fun z =>
    if lower then (staticPointDimensions Q A (p z)).1 else (staticPointDimensions Q A (p z)).2
  let H := ⨆ z ∈ E, f z
  change ENNReal.ofReal (min s 1) ≤ H
  by_contra! hH
  have ht : H ≠ ∞ := ne_top_of_lt hH
  have hm : 0 < min s 1 := by
    by_contra! h
    rw [ENNReal.ofReal_eq_zero.mpr h] at hH
    exact (not_lt_of_ge bot_le) hH
  have hr : H.toReal < min s 1 := by
    have h := (ENNReal.toReal_lt_toReal ht ENNReal.ofReal_ne_top).2 hH
    rwa [ENNReal.toReal_ofReal hm.le] at h
  obtain ⟨b,hb,Hb⟩ := exists_between hr
  obtain ⟨η,hηb,hηmin⟩ := exists_between Hb
  have hb₀ : 0 ≤ b := ENNReal.toReal_nonneg.trans hb.le
  have hη₀ : 0 ≤ η := hb₀.trans hηb.le
  have hη₁ : η < 1 := hηmin.trans_le (min_le_right _ _)
  have hηs : η < s := hηmin.trans_le (min_le_left _ _)
  obtain ⟨M,hM,hMscale⟩ := hscale η hη₀ hη₁
  let ε : ℝ := (η-b)/(2*(M+1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hηb) (by positivity)
  have hgap : b < η - M*ε := by
    have h := (div_mul_cancel₀ (η-b) (show 2*(M+1) ≠ 0 by positivity))
    change ε * (2*(M+1)) = η-b at h
    nlinarith only [h, hε, mul_nonneg hM hε.le]
  let a := s - min (ε/2) ((s-η)/2)
  have haη : η < a := by
    have h := min_le_right (ε/2) ((s-η)/2)
    dsimp [a]
    linarith
  have has : a < s := sub_lt_self _ (lt_min (by positivity) (by linarith))
  have ha₀ : 0 ≤ a := hη₀.trans haη.le
  have ha' : ENNReal.ofReal a < dimH E :=
    ((ENNReal.ofReal_lt_ofReal_iff (ha₀.trans_lt has)).2 has).trans_le hs
  obtain ⟨z,hz,hzdim⟩ : ∃ z ∈ E, ENNReal.ofReal a < (staticPointDimensions P O z).1 := by
    by_contra! h
    exact (not_le_of_gt ha') ((hausdorffLeSupPointDimension P E O).trans (iSup₂_le h))
  have hzη : ENNReal.ofReal η < (staticPointDimensions P O z).1 :=
    (ENNReal.ofReal_le_ofReal haη.le).trans_lt hzdim
  obtain ⟨C,N,hC⟩ := hMscale z hz hzη
  obtain ⟨k,hk⟩ := oracle_monotonicity A O hAO
  have hcast (r : ℕ) : (precisionComplexityNat Q O (p z) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat Q A (p z) (dyadicRadius r) : ℝ) + (k : ℝ) := by
    exact_mod_cast (precisionComplexityNat_le_of_oracleNatComplexity_le Q A O k (fun i => hk (natBits i))
      (p z) (dyadicRadius r) (dyadicRadius_pos r))
  have hspos : 0 < s := hηs.trans_le' hη₀
  have hεupper : ENNReal.ofReal s < ENNReal.ofReal (s + ε/2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hslack : s + ε/2 - a ≤ ε := by
    have h := min_le_left (ε/2) ((s-η)/2)
    dsimp [a]
    linarith
  have hStep (r : ℕ) (hrN : N ≤ r)
      (hNI : (precisionComplexityNat P B z (dyadicRadius r) : ℝ) -
        (s+ε/2-a) * (r : ℝ) ≤ (precisionComplexityNat P O z (dyadicRadius r) : ℝ)) :
      (η-M*ε) * (r : ℝ) - (C * Real.logb 2 ((r : ℝ)+2) + (C+(k : ℝ))) ≤
        (precisionComplexityNat Q A (p z) (dyadicRadius r) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg (α := ℝ) r)
    have hh := hC ε r hε hrN (by linarith only [hNI, hmul])
    linarith only [hh, hcast r]
  have hof : ENNReal.ofReal b ≤ f z := by
    cases lower with
    | false =>
      have hUpper : (staticPointDimensions P B z).1 < ENNReal.ofReal (s+ε/2) :=
        (by simpa using hbase z hz : (staticPointDimensions P B z).1 ≤ ENNReal.ofReal s).trans_lt hεupper
      exact projectionScale_upper_dimension Q A (p z) hgap
        (((precisionDyadic_noninterference_frequently P B O z hzdim hUpper).and_eventually
          (eventually_ge_atTop N)).mono fun r h => hStep r h.2 h.1)
    | true =>
      have hUpper : (staticPointDimensions P B z).2 < ENNReal.ofReal (s+ε/2) :=
        (by simpa using hbase z hz : (staticPointDimensions P B z).2 ≤ ENNReal.ofReal s).trans_lt hεupper
      exact projectionScale_lower_dimension Q A (p z) hgap
        (((precisionDyadic_noninterference_eventually P B O z hzdim hUpper).and
          (eventually_ge_atTop N)).mono fun r h => hStep r h.2 h.1)
  have hHb : H < ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal ht]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hb)).2 hb
  exact (not_le_of_gt hHb) (hof.trans (le_iSup₂ (f := fun z _ => f z) z hz))

end Kolmogorov.PointToSet
