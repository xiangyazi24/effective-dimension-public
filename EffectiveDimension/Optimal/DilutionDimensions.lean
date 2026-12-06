/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DilutionScale
import EffectiveDimension.Spectrum.DilutedRealRelative
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import EffectiveDimension.OuterMeasure.LocalDimensions

/-!
# Point dimensions of diluted reals

For `0 < ρ < 1`, a real `t ∈ [0,1)` and every oracle `B`, the lower and upper
dimensions of the diluted real `dilutedReal ρ t` relative to `B` are `ρ` times
those of `t`. The proof compares precision profiles along the copy count
(`dilutedReal_extraction_precision`, `dilutedReal_insertion_precision_oracle`)
and transfers linear bounds with `DilutionScale`.

Reference: D. M. Stull (2022), Theorem 9, and the proof of Theorem 41 of
D. M. Stull, *Optimal Oracles for Point-to-Set Principles*.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem dilution_dyadic_tendsto_zero :
    Tendsto dyadicRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Cofinal dyadic upper bounds give an upper bound on the lower dimension. -/
theorem lowerDimension_le_of_precisionDyadic_frequently_le
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    (c : ℝ)
    (h : ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤ c * (r : ℝ)) :
    (staticPointDimensions P A x).1 ≤ ENNReal.ofReal c := by
  rw [dimension_along_scales P A x dyadicRadius dyadicRadius_pos
    dilution_dyadic_tendsto_zero tendsto_log_dyadicRadius_succ_div]
  refine liminf_le_of_frequently_le' ?_
  refine (h.and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
  rintro r ⟨hr, hr1⟩
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr1]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (by exact_mod_cast hr1 : (0 : ℝ) < r)).2 hr

/-- Eventual dyadic upper bounds give an upper bound on the upper
dimension. -/
theorem upperDimension_le_of_precisionDyadic_eventually_le
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    (c : ℝ)
    (h : ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤ c * (r : ℝ)) :
    (staticPointDimensions P A x).2 ≤ ENNReal.ofReal c := by
  rw [dimension_along_scales_upper P A x dyadicRadius dyadicRadius_pos
    dilution_dyadic_tendsto_zero tendsto_log_dyadicRadius_succ_div]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr1]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (by exact_mod_cast hr1 : (0 : ℝ) < r)).2 hr

/-- A lower bound on the lower dimension gives eventual dyadic lower
bounds with an arbitrary margin. -/
theorem precisionDyadic_eventually_of_ofReal_le_lower
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    {b : ℝ}
    (h : ENNReal.ofReal b ≤ (staticPointDimensions P A x).1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      (b - ε) * (r : ℝ) ≤
        (precisionComplexityNat P A x (dyadicRadius r) : ℝ) := by
  by_cases hle : b - ε ≤ 0
  · exact ⟨0, fun r _ => (mul_nonpos_of_nonpos_of_nonneg hle
      (Nat.cast_nonneg r)).trans (Nat.cast_nonneg _)⟩
  · have hpos : 0 < b - ε := lt_of_not_ge hle
    have hlt : ENNReal.ofReal (b - ε) < ENNReal.ofReal b :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hpos, hε])).2
        (by linarith only [hε])
    exact pinnedDyadicEventually_of_dimension_gt P A x
      (lt_of_lt_of_le hlt h)

/-- A lower bound on the upper dimension gives cofinal dyadic lower bounds
with an arbitrary margin. -/
theorem precisionDyadic_frequently_of_ofReal_le_upper
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    {b : ℝ}
    (h : ENNReal.ofReal b ≤ (staticPointDimensions P A x).2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ r : ℕ in atTop,
      (b - ε) * (r : ℝ) ≤
        (precisionComplexityNat P A x (dyadicRadius r) : ℝ) := by
  by_cases hle : b - ε ≤ 0
  · exact Eventually.frequently (Eventually.of_forall fun r =>
      (mul_nonpos_of_nonpos_of_nonneg hle
        (Nat.cast_nonneg r)).trans (Nat.cast_nonneg _))
  · have hpos : 0 < b - ε := lt_of_not_ge hle
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
          (b - ε) * (r : ℝ) := hnot.mono fun r hr => (not_le.1 hr).le
    have hup := upperDimension_le_of_precisionDyadic_eventually_le P A x
      (b - ε) hev
    have := (ENNReal.ofReal_le_ofReal_iff hpos.le).1 (h.trans hup)
    linarith only [this, hε]

/-- An upper bound for every positive margin is an upper bound. -/
theorem ennreal_le_ofReal_of_forall_add {a : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal (c + ε)) :
    a ≤ ENNReal.ofReal c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h1 := h ε (by exact_mod_cast hε)
  rwa [ENNReal.ofReal_add hc ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1

/-- Every number of copied bits is attained at some precision. -/
theorem dilutionCount_hit (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    ∃ r : ℕ, n ≤ r ∧ dilutionCount ρ r = n := by
  classical
  obtain ⟨C, _, hrate⟩ := dilutionCount_rate_bounds ρ hρ0.le hρ1
  have htend : Tendsto (dilutionCount ρ) atTop atTop :=
    dilutionScale_tendsto hρ0 (fun r => (hrate r).1)
  have hex : ∃ r : ℕ, n ≤ dilutionCount ρ r :=
    ((tendsto_atTop.1 htend n).exists)
  obtain ⟨r, hr, hmin⟩ : ∃ r : ℕ, n ≤ dilutionCount ρ r ∧
      ∀ k < r, ¬ n ≤ dilutionCount ρ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hle := dilutionCount_le ρ r
  refine ⟨r, hr.trans hle, ?_⟩
  rcases r with _ | k
  · have h0 : dilutionCount ρ 0 = 0 := by simp [dilutionCount]
    omega
  · have h1 := hmin k (Nat.lt_succ_self k)
    have h2 := dilutionCount_succ ρ k
    have h3 : dilutionCount ρ (k + 1) ≤ dilutionCount ρ k + 1 := by
      rw [h2]
      split_ifs <;> omega
    omega

/-- The precision profiles of a real and of its dilution are related by the
copy count. -/
theorem dilutedReal_scale (B : Set ℕ) {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ C : ℝ, DilutionScale
      (fun n : ℕ => (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne t) (dyadicRadius n) : ℝ))
      (fun r : ℕ => (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (dilutedReal ρ t)) (dyadicRadius r) : ℝ))
      ρ C (dilutionCount ρ) := by
  obtain ⟨C1, hC1, h1⟩ :=
    dilutedReal_extraction_precision B ρ t hρ0.le hρ1 ht0 ht1
  obtain ⟨C2, hC2, h2⟩ :=
    dilutedReal_insertion_precision_oracle B ρ t hρ0.le hρ1 ht0 ht1
  obtain ⟨C3, hC3, h3⟩ := dilutionCount_rate_bounds ρ hρ0.le hρ1.le
  have hL : ∀ r : ℕ, 0 ≤ Real.logb 2 ((r : ℝ) + 2) := fun r => by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [this]
  refine ⟨C1 + C2 + C3, ?_⟩
  refine ⟨fun n => Nat.cast_nonneg _, hρ0, ?_, ?_, ?_, ?_,
    dilutionCount_hit ρ hρ0 hρ1.le⟩
  · intro r
    have := h1 r
    have := mul_le_mul_of_nonneg_right (show C1 ≤ C1 + C2 + C3 by linarith only [hC2, hC3]) (hL r)
    nlinarith only [h1 r, this, hC1, hC2, hC3]
  · intro r
    have := mul_le_mul_of_nonneg_right (show C2 ≤ C1 + C2 + C3 by linarith only [hC1, hC3]) (hL r)
    nlinarith only [h2 r, this, hC1, hC2, hC3]
  · intro r
    have := mul_le_mul_of_nonneg_right (show C3 ≤ C1 + C2 + C3 by linarith only [hC1, hC2]) (hL r)
    nlinarith only [(h3 r).1, this, hC1, hC2, hC3]
  · intro r
    exact (h3 r).2

/-- Dilution by `ρ` multiplies both relative point dimensions by `ρ`. -/
theorem dilutedReal_staticPointDimensions (B : Set ℕ) {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (staticPointDimensions (euclideanPresentation 1) B
        (euclideanOne (dilutedReal ρ t))).1 =
      ENNReal.ofReal ρ *
        (staticPointDimensions (euclideanPresentation 1) B
          (euclideanOne t)).1 ∧
    (staticPointDimensions (euclideanPresentation 1) B
        (euclideanOne (dilutedReal ρ t))).2 =
      ENNReal.ofReal ρ *
        (staticPointDimensions (euclideanPresentation 1) B
          (euclideanOne t)).2 := by
  obtain ⟨C, hS⟩ := dilutedReal_scale B hρ0 hρ1 ht0 ht1
  have hfin := staticPointDimensions_euclidean_ne_top 1 B (euclideanOne t)
  constructor
  · obtain ⟨d, hd, hdl⟩ : ∃ d : ℝ, 0 ≤ d ∧ ENNReal.ofReal d =
        (staticPointDimensions (euclideanPresentation 1) B
          (euclideanOne t)).1 :=
      ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.1⟩
    rw [← hdl, ← ENNReal.ofReal_mul hρ0.le]
    apply le_antisymm
    · apply ennreal_le_ofReal_of_forall_add (mul_nonneg hρ0.le hd)
      intro ε hε
      apply lowerDimension_le_of_precisionDyadic_frequently_le
      refine hS.lower_le hd ?_ ε hε
      intro ε' hε'
      apply precisionDyadic_frequently_le_of_lowerDimension_lt
      rw [← hdl]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hd, hε'])).2
        (by linarith only [hε'])
    · apply pinnedDyadicLowerDimension_of_eventual
      intro ε hε
      have hev := hS.lower_ge (d := d) (fun ε' hε' => by
        obtain ⟨N, hN⟩ := precisionDyadic_eventually_of_ofReal_le_lower
          (euclideanPresentation 1) B (euclideanOne t) hdl.le ε' hε'
        exact eventually_atTop.2 ⟨N, hN⟩) ε hε
      exact eventually_atTop.1 hev
  · obtain ⟨d, hd, hdl⟩ : ∃ d : ℝ, 0 ≤ d ∧ ENNReal.ofReal d =
        (staticPointDimensions (euclideanPresentation 1) B
          (euclideanOne t)).2 :=
      ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.2⟩
    rw [← hdl, ← ENNReal.ofReal_mul hρ0.le]
    apply le_antisymm
    · apply ennreal_le_ofReal_of_forall_add (mul_nonneg hρ0.le hd)
      intro ε hε
      apply upperDimension_le_of_precisionDyadic_eventually_le
      refine hS.upper_le hd ?_ ε hε
      intro ε' hε'
      apply precisionDyadic_eventually_le_of_upperDimension_lt
      rw [← hdl]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hd, hε'])).2
        (by linarith only [hε'])
    · apply upperDimension_of_precisionDyadic_frequently_ge
      intro ε hε
      exact hS.upper_ge (d := d) (fun ε' hε' =>
        precisionDyadic_frequently_of_ofReal_le_upper
          (euclideanPresentation 1) B (euclideanOne t) hdl.le ε' hε') ε hε

/-- The same scaling for the real presentation. -/
theorem dilutedReal_staticPointDimensions_real (B : Set ℕ) {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (staticPointDimensions realPresentation B (dilutedReal ρ t)).1 =
      ENNReal.ofReal ρ * (staticPointDimensions realPresentation B t).1 ∧
    (staticPointDimensions realPresentation B (dilutedReal ρ t)).2 =
      ENNReal.ofReal ρ * (staticPointDimensions realPresentation B t).2 := by
  have h := dilutedReal_staticPointDimensions B hρ0 hρ1 ht0 ht1
  rwa [staticPointDimensions_real_euclideanOne,
    staticPointDimensions_real_euclideanOne] at h

end Kolmogorov.PointToSet
