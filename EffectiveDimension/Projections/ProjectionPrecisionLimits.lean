/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-!
# Precision scales for projection bounds

Lutz–Stull, *Projection Theorems Using Effective Dimension*, expanded §4.1.
Theorem 1.2 compares complexities on a tail; Theorem 1.3 compares them on
a cofinal set drawn from the lower source dimension. This file separates
that quantifier step from the geometry or decoder of Theorem 4.1.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem projectionDyadic_tendsto_zero :
    Tendsto dyadicRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem precisionDyadic_lt_upperScale
    {X : Type*} [MetricSpace X] (P : Presentation X) (B : Set ℕ) (x : X)
    {b : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (h : normalizedPrecisionComplexity P B x (dyadicRadius r) < ENNReal.ofReal b) :
    (precisionComplexityNat P B x (dyadicRadius r) : ℝ) ≤ b * (r : ℝ) := by
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P B x r hr] at h
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  apply (div_le_iff₀ hrpos).mp
  exact le_of_not_gt fun hbad =>
    (not_le_of_gt h) (ENNReal.ofReal_le_ofReal hbad.le)

/-- A slope strictly above the lower dimension is an upper bound at
cofinally many scales. Lutz–Stull §4.1, proof of Theorem 1.3, Eq. (20). -/
theorem precisionDyadic_frequently_le_of_lowerDimension_lt
    {X : Type*} [MetricSpace X] (P : Presentation X) (B : Set ℕ) (x : X)
    {b : ℝ} (h : (staticPointDimensions P B x).1 < ENNReal.ofReal b) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) ≤ b * (r : ℝ) := by
  rw [dimension_along_scales P B x dyadicRadius dyadicRadius_pos
    projectionDyadic_tendsto_zero tendsto_log_dyadicRadius_succ_div] at h
  have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) h
  exact (hf.and_eventually (eventually_ge_atTop (1 : ℕ))).mono
    (fun r hpair => precisionDyadic_lt_upperScale P B x hpair.2 hpair.1)

/-- A slope strictly above the upper dimension is an upper bound
eventually. Lutz–Stull §4.1, proof of Theorem 1.2, Eq. (11)–(14). -/
theorem precisionDyadic_eventually_le_of_upperDimension_lt
    {X : Type*} [MetricSpace X] (P : Presentation X) (B : Set ℕ) (x : X)
    {b : ℝ} (h : (staticPointDimensions P B x).2 < ENNReal.ofReal b) :
    ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) ≤ b * (r : ℝ) := by
  rw [dimension_along_scales_upper P B x dyadicRadius dyadicRadius_pos
    projectionDyadic_tendsto_zero tendsto_log_dyadicRadius_succ_div] at h
  have hf := eventually_lt_of_limsup_lt h (by isBoundedDefault)
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  exact precisionDyadic_lt_upperScale P B x hr1 hr

/-- Cofinal dyadic lower bounds imply a lower bound on the upper effective
dimension. Lutz–Stull §4.1, concluding limsup in Theorem 1.3. -/
theorem upperDimension_of_precisionDyadic_frequently_ge
    {X : Type*} [MetricSpace X] (P : Presentation X) (B : Set ℕ) (x : X)
    (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℕ in atTop,
      (b - ε) * (r : ℝ) ≤ (precisionComplexityNat P B x (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal b ≤ (staticPointDimensions P B x).2 := by
  rw [dimension_along_scales_upper P B x dyadicRadius dyadicRadius_pos
    projectionDyadic_tendsto_zero tendsto_log_dyadicRadius_succ_div]
  let u : ℕ → ℝ≥0∞ := fun r => normalizedPrecisionComplexity P B x (dyadicRadius r)
  have hs (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (b - ε) ≤ limsup u atTop := by
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    apply ((h ε hε).and_eventually (eventually_ge_atTop (1 : ℕ))).mono
    intro r hr
    dsimp [u]
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P B x r hr.2]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (by exact_mod_cast hr.2 : (0 : ℝ) < r)).mpr hr.1
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (b - δ n))
      atTop (𝓝 (ENNReal.ofReal b)) :=
    ENNReal.continuous_ofReal.tendsto b |>.comp (by simpa using ht.const_sub b)
  exact le_of_tendsto' hb (fun n => hs (δ n) (hδ n))

/-- Lower dimension for the stronger oracle and upper dimension for the
base oracle imply dyadic noninterference on a tail. Lutz–Stull §4.1,
Theorem 1.2. No
uniformity in the selected point is required. -/
theorem precisionDyadic_noninterference_eventually
    {X : Type*} [MetricSpace X] (P : Presentation X) (B O : Set ℕ) (x : X)
    {a b : ℝ}
    (hLower : ENNReal.ofReal a < (staticPointDimensions P O x).1)
    (hUpper : (staticPointDimensions P B x).2 < ENNReal.ofReal b) :
    ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) - (b - a) * r ≤
        (precisionComplexityNat P O x (dyadicRadius r) : ℝ) := by
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt P O x hLower
  filter_upwards [eventually_ge_atTop N,
    precisionDyadic_eventually_le_of_upperDimension_lt P B x hUpper] with r hr hu
  have hh := hN r hr
  linarith only [hu, hh]

/-- Using only the lower base dimension gives the same noninterference
bound on a cofinal set, not on a tail. Lutz–Stull §4.1, Theorem 1.3,
Eq. (19)–(21). -/
theorem precisionDyadic_noninterference_frequently
    {X : Type*} [MetricSpace X] (P : Presentation X) (B O : Set ℕ) (x : X)
    {a b : ℝ}
    (hLower : ENNReal.ofReal a < (staticPointDimensions P O x).1)
    (hUpper : (staticPointDimensions P B x).1 < ENNReal.ofReal b) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) - (b - a) * r ≤
        (precisionComplexityNat P O x (dyadicRadius r) : ℝ) := by
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt P O x hLower
  apply (Frequently.and_eventually
    (precisionDyadic_frequently_le_of_lowerDimension_lt P B x hUpper)
    (eventually_ge_atTop N)).mono
  intro r hr
  have hu := hr.1
  have hl := hN r hr.2
  linarith only [hu, hl]

end Kolmogorov.PointToSet
