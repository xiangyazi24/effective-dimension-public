/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.MetricEnergy
import EffectiveDimension.Geometry.BourgainProjection
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Kaufman's energy estimate for the projections `p_t(x,y) = x + t y`

O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 2.9, cites Kaufman's estimate
`∫ I_κ(π_θ μ) dν(θ) ≲ C I_κ(μ)` for an `(α,C)`-measure `ν` on `S¹` and `κ < α`. The repaired route of
Proposition 5.2 parametrises directions by `t ∈ [−1,1]` and projects with
`p_t(x,y) = x + t y` (`bourgainProj`). In this form the estimate is elementary: for `v ≠ 0` with
`m = max(|v₁|,|v₂|)`, either `|v₂| ≥ m/4` and `|p_t v| = |v₂| |t − c|`, so the kernel bound of
`MetricEnergy` applies at the centre `c = −v₁/v₂`, or `|v₂| < m/4` and `|p_t v| ≥ 3m/4` on `[−1,1]`.
Tonelli finishes. No Fourier analysis is needed.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

variable {ν : Measure ℝ} {α κ C : ℝ}

/-- The constant of Kaufman's estimate. -/
noncomputable def kaufmanConst (ν : Measure ℝ) (κ α C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 : ℝ) ^ κ) * (ν univ + ENNReal.ofReal C * energyConst κ α)

private theorem ofReal_rpow_neg_le {a m κ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) (ha : m / 4 ≤ a) :
    (ENNReal.ofReal a) ^ (-κ) ≤ ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ) := by
  have hm4 : 0 < m / 4 := by positivity
  have ha0 : 0 < a := hm4.trans_le ha
  rw [ENNReal.ofReal_rpow_of_pos ha0, ENNReal.ofReal_rpow_of_pos hm,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc a ^ (-κ) ≤ (m / 4) ^ (-κ) := Real.rpow_le_rpow_of_nonpos hm4 ha (by linarith)
    _ = (4 : ℝ) ^ κ * m ^ (-κ) := by
      rw [Real.div_rpow hm.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_eq_mul_inv, inv_inv, mul_comm]

/-- The one-dimensional kernel bound: `∫ |v₁ + t v₂|^{−κ} dν(t) ≲ max(|v₁|,|v₂|)^{−κ}`. -/
theorem lintegral_proj_kernel_le (hκ : 0 ≤ κ) (hκα : κ < α) (hC : 0 ≤ C)
    (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (hνI : ν (Icc (-1) 1)ᶜ = 0) (v : ℝ × ℝ) (hv : 0 < max |v.1| |v.2|) :
    ∫⁻ t, (ENNReal.ofReal |v.1 + t * v.2|) ^ (-κ) ∂ν ≤
      kaufmanConst ν κ α C * (ENNReal.ofReal (max |v.1| |v.2|)) ^ (-κ) := by
  set m := max |v.1| |v.2| with hmdef
  set B := ν univ + ENNReal.ofReal C * energyConst κ α
  unfold kaufmanConst
  rcases le_or_gt (m / 4) |v.2| with h2 | h2
  · -- transversal case: `|v₁ + t v₂| = |v₂| · dist c t`
    have hv2 : 0 < |v.2| := (by positivity : (0 : ℝ) < m / 4).trans_le h2
    have hv2' : v.2 ≠ 0 := abs_pos.1 hv2
    set c := -v.1 / v.2
    have heq : ∀ t : ℝ, (ENNReal.ofReal |v.1 + t * v.2|) ^ (-κ) =
        (ENNReal.ofReal |v.2|) ^ (-κ) * (ENNReal.ofReal (dist c t)) ^ (-κ) := by
      intro t
      have : |v.1 + t * v.2| = |v.2| * dist c t := by
        rw [dist_comm, Real.dist_eq, ← abs_mul]
        congr 1
        simp only [c]; field_simp; ring
      rw [this, ENNReal.ofReal_mul hv2.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ (by
      rw [ENNReal.ofReal_rpow_of_pos hv2]; exact ENNReal.ofReal_ne_top)]
    calc (ENNReal.ofReal |v.2|) ^ (-κ) * ∫⁻ t, (ENNReal.ofReal (dist c t)) ^ (-κ) ∂ν
        ≤ (ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ)) * B := by
          gcongr
          · exact ofReal_rpow_neg_le hκ (by positivity) h2
          · exact lintegral_kernel_le hC hκ hκα (hν c)
      _ = _ := by ring
  · -- `|v₂| < m/4`: the projections stay at distance `≥ 3m/4` on `[−1,1]`
    have hm1 : m = |v.1| := by
      rcases max_choice |v.1| |v.2| with h | h
      · exact h
      · exfalso; rw [← hmdef] at h; linarith
    have hm : 0 < m := hv
    have hae : ∀ᵐ t ∂ν, (ENNReal.ofReal |v.1 + t * v.2|) ^ (-κ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ) := by
      have : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hνI
      filter_upwards [this] with t ht
      apply ofReal_rpow_neg_le hκ hm
      have ht' : |t * v.2| ≤ |v.2| := by
        rw [abs_mul]
        calc |t| * |v.2| ≤ 1 * |v.2| := by gcongr; exact abs_le.2 ⟨ht.1, ht.2⟩
          _ = |v.2| := one_mul _
      have := abs_sub_abs_le_abs_sub v.1 (-(t * v.2))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    calc ∫⁻ t, (ENNReal.ofReal |v.1 + t * v.2|) ^ (-κ) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ) ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ) * ν univ := lintegral_const _
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ κ) * (ENNReal.ofReal m) ^ (-κ) * B := by
          gcongr; exact le_self_add
      _ = _ := by ring

/-- The pointwise kernel bound in the form used under the integral. -/
theorem lintegral_proj_dist_le (hκ : 0 < κ) (hκα : κ < α) (hC : 0 ≤ C)
    (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (hνI : ν (Icc (-1) 1)ᶜ = 0) (z w : ℝ × ℝ) :
    ∫⁻ t, (ENNReal.ofReal (dist (bourgainProj t z) (bourgainProj t w))) ^ (-κ) ∂ν ≤
      kaufmanConst ν κ α C * (ENNReal.ofReal (dist z w)) ^ (-κ) := by
  have hd : ∀ t, dist (bourgainProj t z) (bourgainProj t w) = |(z - w).1 + t * (z - w).2| := by
    intro t; simp only [bourgainProj, Real.dist_eq, Prod.fst_sub, Prod.snd_sub]; congr 1; ring
  simp_rw [hd]
  have hdist : dist z w = max |(z - w).1| |(z - w).2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; rfl
  rcases eq_or_ne z w with rfl | hzw
  · by_cases hν0 : ν univ = 0
    · rw [Measure.measure_univ_eq_zero.1 hν0, lintegral_zero_measure]; exact zero_le
    · have hK : kaufmanConst ν κ α C ≠ 0 := by
        unfold kaufmanConst
        refine mul_ne_zero (by simp; positivity) ?_
        exact fun h => hν0 (le_antisymm (h ▸ le_self_add) zero_le)
      rw [dist_self, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.mul_top hK]
      exact le_top
  · rw [hdist]
    refine lintegral_proj_kernel_le hκ.le hκα hC hν hνI (z - w) ?_
    rw [← hdist]; exact dist_pos.2 hzw

theorem measurable_proj_kernel (κ : ℝ) :
    Measurable fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      (ENNReal.ofReal (dist (bourgainProj p.1 p.2.1) (bourgainProj p.1 p.2.2))) ^ (-κ) := by
  have h : Continuous fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      dist (bourgainProj p.1 p.2.1) (bourgainProj p.1 p.2.2) := by
    unfold bourgainProj; fun_prop
  exact h.measurable.ennreal_ofReal.pow_const _

theorem metricEnergy_map_bourgainProj (μ : Measure (ℝ × ℝ)) [SFinite μ] (t κ : ℝ) :
    metricEnergy (μ.map (bourgainProj t)) κ =
      ∫⁻ z, ∫⁻ w, (ENNReal.ofReal (dist (bourgainProj t z) (bourgainProj t w))) ^ (-κ) ∂μ ∂μ := by
  have hp := (continuous_bourgainProj t).measurable
  have hk : Measurable fun q : ℝ × ℝ => (ENNReal.ofReal (dist q.1 q.2)) ^ (-κ) :=
    (continuous_dist.measurable.ennreal_ofReal).pow_const _
  unfold metricEnergy
  rw [lintegral_map (hk.lintegral_prod_right' (ν := μ.map (bourgainProj t))) hp]
  congr 1; ext z
  exact lintegral_map (hk.comp (measurable_const.prodMk measurable_id)) hp

/-- **Kaufman's estimate** (OSW Theorem 2.9) for the projections `p_t`, `t ∈ [−1,1]`:
`∫ I_κ(p_t μ) dν(t) ≤ K · I_κ(μ)` for `0 < κ < α` and `ν(B(x,r)) ≤ C r^α` at every centre. -/
theorem lintegral_metricEnergy_map_le (hκ : 0 < κ) (hκα : κ < α) (hC : 0 ≤ C)
    (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (hνI : ν (Icc (-1) 1)ᶜ = 0) [SFinite ν] (μ : Measure (ℝ × ℝ)) [SFinite μ] :
    ∫⁻ t, metricEnergy (μ.map (bourgainProj t)) κ ∂ν ≤
      kaufmanConst ν κ α C * metricEnergy μ κ := by
  let K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun t z w =>
    (ENNReal.ofReal (dist (bourgainProj t z) (bourgainProj t w))) ^ (-κ)
  have hmap : ∀ t, metricEnergy (μ.map (bourgainProj t)) κ = ∫⁻ z, ∫⁻ w, K t z w ∂μ ∂μ :=
    fun t => metricEnergy_map_bourgainProj μ t κ
  simp only [hmap]
  have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => ∫⁻ w, K p.1 p.2 w ∂μ := by
    have hc : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        dist (bourgainProj q.1.1 q.1.2) (bourgainProj q.1.1 q.2) := by
      unfold bourgainProj; fun_prop
    exact (hc.measurable.ennreal_ofReal.pow_const (-κ)).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun t z => ∫⁻ w, K t z w ∂μ) h1.aemeasurable]
  unfold metricEnergy
  have hk2 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => (ENNReal.ofReal (dist q.1 q.2)) ^ (-κ) :=
    (continuous_dist.measurable.ennreal_ofReal).pow_const _
  calc ∫⁻ z, ∫⁻ t, ∫⁻ w, K t z w ∂μ ∂ν ∂μ
      = ∫⁻ z, ∫⁻ w, ∫⁻ t, K t z w ∂ν ∂μ ∂μ := by
        apply lintegral_congr; intro z
        have hc : Continuous fun p : ℝ × (ℝ × ℝ) =>
            dist (bourgainProj p.1 z) (bourgainProj p.1 p.2) := by
          unfold bourgainProj; fun_prop
        have : Measurable fun p : ℝ × (ℝ × ℝ) => K p.1 z p.2 :=
          hc.measurable.ennreal_ofReal.pow_const (-κ)
        exact lintegral_lintegral_swap (f := fun t w => K t z w) this.aemeasurable
    _ ≤ ∫⁻ z, ∫⁻ w, kaufmanConst ν κ α C * (ENNReal.ofReal (dist z w)) ^ (-κ) ∂μ ∂μ := by
        gcongr with z w
        exact lintegral_proj_dist_le hκ hκα hC hν hνI z w
    _ = ∫⁻ z, kaufmanConst ν κ α C * ∫⁻ w, (ENNReal.ofReal (dist z w)) ^ (-κ) ∂μ ∂μ := by
        apply lintegral_congr; intro z
        exact lintegral_const_mul _ (hk2.comp (measurable_const.prodMk measurable_id))
    _ = _ := lintegral_const_mul _ hk2.lintegral_prod_right'

/-- A ball bound at support points gives one at every centre, with radius doubled. -/
theorem ball_le_of_support {ν : Measure ℝ} {C α : ℝ}
    (hν : ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (y r : ℝ) (hr : 0 < r) : ν (ball y r) ≤ ENNReal.ofReal (C * 2 ^ α * r ^ α) := by
  by_cases h : (ball y r ∩ ν.support).Nonempty
  · obtain ⟨x, hxy, hx⟩ := h
    have hsub : ball y r ⊆ ball x (2 * r) := by
      intro z hz
      rw [mem_ball] at hz hxy ⊢
      calc dist z x ≤ dist z y + dist x y := dist_triangle_right _ _ _
        _ < 2 * r := by linarith
    calc ν (ball y r) ≤ ν (ball x (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ α) := hν x hx _ (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]
  · rw [not_nonempty_iff_eq_empty] at h
    have : ball y r ⊆ ν.supportᶜ := fun z hz hzs => (h ▸ (⟨hz, hzs⟩ : z ∈ ball y r ∩ ν.support) :
      z ∈ (∅ : Set ℝ))
    rw [measure_mono_null this (Measure.measure_compl_support)]
    exact zero_le

end Kolmogorov.PointToSet
