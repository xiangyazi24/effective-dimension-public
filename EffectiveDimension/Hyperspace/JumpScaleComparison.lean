/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.GaugedMinkowskiCriticalIndex
import EffectiveDimension.Hyperspace.GaugedCoverLimits
import EffectiveDimension.Gauge.JumpGauge

/-!
# Comparing a gauge family with its jump

Lutz, Lutz and Mayordomo (2023), Theorem 5.2 states its scale condition for the jump `ψ`
of a gauge family `φ`, whereas the lower bound for the hyperspace uses `φ` itself. A family
`Ψ` is the jump of `φ` at positive radii when `Ψ_s(r) = 2^(-1/φ_s(r))`.

* `gaugeCrossScale_of_jump`: the cross-parameter scale condition for the jump implies the one
  for the base family (this is the passage from the jump estimate (3.2) to equation (4.2)).
* `eventually_weight_le_mul_of_gaugeCrossScale`: iterating the condition, a power of two
  at the radius is dominated by any positive multiple of a smaller index.
* `gaugedUpperMinkowskiDimension_eq_gaugedJumpUpperMinkowskiDimension`: the upper Minkowski
  dimension of the jump family is the jump-gauged upper Minkowski dimension.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal

/-- `Ψ` is the jump of `φ` at positive real radii: `Ψ_s(r) = 2^(-1/φ_s(r))`.
Lutz–Lutz–Mayordomo (2023), equation (1.2) of the specified-radius note, Observation 3.3. -/
def IsJumpOf (φ Ψ : GaugeFamily) : Prop :=
  ∀ (s : PositiveGaugeIndex) (r : ℝ), 0 < r →
    (Ψ.gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal ((2 : ℝ) ^
        (-(1 : ℝ) / ((φ.gaugeAt s).weight (ENNReal.ofReal r)).toReal))

/-- The jump gauge family is the jump. Lutz–Lutz–Mayordomo, Observation 3.3. -/
theorem isJumpOf_jumpGauge (φ : GaugeFamily) : IsJumpOf φ (jumpGauge φ) :=
  fun s _ hr => jumpGauge_weight_ofReal φ s hr

/-- The cross-parameter scale condition for the jump implies it for the base family.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.2). -/
theorem gaugeCrossScale_of_jump {φ Ψ : GaugeFamily} (hJ : IsJumpOf φ Ψ)
    (h : GaugeCrossScale Ψ) : GaugeCrossScale φ := by
  intro s t hst
  obtain ⟨M, hM, hev⟩ := h s t hst
  refine ⟨2, two_pos, ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set L : ℝ := Real.logb 2 (M : ℝ) with hL
  have hbtend : Tendsto
      (fun r : ℝ => ((φ.gaugeAt s).weight (ENNReal.ofReal r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((φ.gaugeAt s).weight_tendsto_zero_ofReal)
    rw [ENNReal.toReal_zero] at h
    exact h
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ((φ.gaugeAt s).weight (ENNReal.ofReal r)).toReal < 1 / (2 * (|L| + 1)) :=
    hbtend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, hsmall, self_mem_nhdsWithin] with r hr hb hr0
  have hr0' : 0 < r := hr0
  have hpos : ∀ (s' : PositiveGaugeIndex) (x : ℝ), 0 < x →
      0 < ((φ.gaugeAt s').weight (ENNReal.ofReal x)).toReal := fun s' x hx =>
    ENNReal.toReal_pos
      ((φ.gaugeAt s').pos_finite _ (ENNReal.ofReal_pos.mpr hx) ENNReal.ofReal_lt_top).1.ne'
      ((φ.gaugeAt s').pos_finite _ (ENNReal.ofReal_pos.mpr hx) ENNReal.ofReal_lt_top).2.ne
  set a := ((φ.gaugeAt t).weight (ENNReal.ofReal (2 * r))).toReal with ha
  set b := ((φ.gaugeAt s).weight (ENNReal.ofReal r)).toReal with hb'
  have ha0 : 0 < a := hpos t _ (by positivity)
  have hb0 : 0 < b := hpos s _ hr0'
  rw [hJ t (2 * r) (by positivity), hJ s r hr0'] at hr
  have hr' : (2 : ℝ) ^ (-(1 : ℝ) / a) ≤ M * (2 : ℝ) ^ (-(1 : ℝ) / b) := by
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / a)) ≤
        ENNReal.ofReal ((M : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / b)) := by
      rw [ENNReal.ofReal_mul hMpos.le, ENNReal.ofReal_coe_nnreal]
      exact hr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hM2 : (M : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hMpos).symm
  rw [hM2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hr'
  have h3 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hr'
  have hbne : b ≠ 0 := hb0.ne'
  have h8 : -(1 : ℝ) / a = -(1 / a) := by ring
  have h9 : -(1 : ℝ) / b = -(1 / b) := by ring
  rw [h8, h9] at h3
  have h4 : 2 * (|L| + 1) < 1 / b := by
    rw [lt_div_iff₀ hb0]
    rw [lt_div_iff₀ (by positivity)] at hb
    linarith
  have h5 : L ≤ |L| := le_abs_self L
  have h6 : 1 / (2 * b) = (1 / b) / 2 := by field_simp
  have h7 : 1 / (2 * b) ≤ 1 / a := by
    rw [h6]
    linarith
  have h10 : a ≤ 2 * b := (one_div_le_one_div (by positivity : 0 < 2 * b) ha0).mp h7
  calc (φ.gaugeAt t).weight (ENNReal.ofReal (2 * r))
      = ENNReal.ofReal a := (ENNReal.ofReal_toReal
        ((φ.gaugeAt t).pos_finite _ (ENNReal.ofReal_pos.mpr (by positivity))
          ENNReal.ofReal_lt_top).2.ne).symm
    _ ≤ ENNReal.ofReal (2 * b) := ENNReal.ofReal_le_ofReal h10
    _ = ((2 : ℝ≥0) : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
        rw [ENNReal.ofReal_mul (by norm_num), hb', ENNReal.ofReal_toReal
          ((φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr0') ENNReal.ofReal_lt_top).2.ne]
        simp

/-- Iterating the cross-parameter scale condition: a power of two at the radius is
dominated by any positive multiple of a smaller index.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.2). -/
theorem eventually_weight_le_mul_of_gaugeCrossScale (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (k : ℕ) (s t : PositiveGaugeIndex) (hst : s.1 < t.1) (c : ℝ≥0) (hc : 0 < c) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt t).weight (ENNReal.ofReal ((2 : ℝ) ^ k * r)) ≤
        (c : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
  induction k generalizing t c with
  | zero =>
    have hT : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds))
    simpa only [pow_zero, one_mul] using hT.eventually (φ.little_o s t hst c hc)
  | succ k ih =>
    obtain ⟨u, hsu, hut⟩ := exists_between hst
    let v : PositiveGaugeIndex := ⟨u, s.2.trans hsu⟩
    obtain ⟨M, hM, hD⟩ := hφ v t hut
    have hpow : 0 < (2 : ℝ) ^ k := by positivity
    have hD' := eventually_nhdsGT_zero_mul_left hpow hD
    have hh := ih v hsu (c / M) (div_pos hc hM)
    filter_upwards [hD', hh] with r ha hb
    rw [pow_succ', mul_assoc]
    calc (φ.gaugeAt t).weight (ENNReal.ofReal (2 * ((2 : ℝ) ^ k * r)))
        ≤ (M : ℝ≥0∞) * (φ.gaugeAt v).weight (ENNReal.ofReal ((2 : ℝ) ^ k * r)) := ha
      _ ≤ (M : ℝ≥0∞) * (((c / M : ℝ≥0) : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal r)) :=
        mul_le_mul' le_rfl hb
      _ = (c : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hM.ne']

/-- The scalar jump agrees with the jump formula at positive finite arguments.
Lutz–Lutz–Mayordomo (2023), Observation 3.3. -/
theorem coverJumpWeight_eq_ofReal {a : ℝ≥0∞} (h0 : a ≠ 0) :
    coverJumpWeight a = ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / a.toReal)) := by
  have h2 : coverJumpWeight a = (2 : ℝ≥0∞) ^ (-a.toReal⁻¹) := by simp [coverJumpWeight, h0]
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

variable {Y : Type*} [MetricSpace Y]

/-- The upper Minkowski dimension of the jump family is the jump-gauged upper Minkowski
dimension. Lutz–Lutz–Mayordomo (2023), Theorem 5.2. -/
theorem gaugedUpperMinkowskiDimension_eq_gaugedJumpUpperMinkowskiDimension {φ Ψ : GaugeFamily}
    (hJ : IsJumpOf φ Ψ) (C : Set Y) :
    gaugedUpperMinkowskiDimension Ψ C = gaugedJumpUpperMinkowskiDimension φ C := by
  have key : ∀ s : PositiveGaugeIndex,
      limsup (fun r : ℝ => openBallCoveringNumber C r * (Ψ.gaugeAt s).weight (ENNReal.ofReal r))
          (𝓝[>] (0 : ℝ)) =
        limsup (fun r : ℝ => openBallCoveringNumber C r *
          coverJumpWeight ((φ.gaugeAt s).weight (ENNReal.ofReal r))) (𝓝[>] (0 : ℝ)) := by
    intro s
    refine limsup_congr ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hp := (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr') ENNReal.ofReal_lt_top
    rw [hJ s r hr', coverJumpWeight_eq_ofReal hp.1.ne']
  unfold gaugedUpperMinkowskiDimension gaugedJumpUpperMinkowskiDimension gaugedCoverCriticalIndex
  show (⨅ s : PositiveGaugeIndex, ⨅ (_ : limsup (fun r : ℝ => openBallCoveringNumber C r *
      (Ψ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1) =
    ⨅ s : PositiveGaugeIndex, ⨅ (_ : limsup (fun r : ℝ => openBallCoveringNumber C r *
      coverJumpWeight ((φ.gaugeAt s).weight (ENNReal.ofReal r))) (𝓝[>] (0 : ℝ)) = 0),
        ENNReal.ofReal s.1
  simp only [key]

end Kolmogorov.PointToSet
