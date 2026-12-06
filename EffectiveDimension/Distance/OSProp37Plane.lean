/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp36

/-!
# Orponen–Shmerkin, Proposition 3.7: product measures in the plane

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 3.7 (text l. 857–899). The measures
`ρᵢ = μ̄ᵢ × νᵢ` are products of measures on the line, placed in `PlanePoint` by `pt2 a b = (a, b)`.

* `prodPlane_ball_le`: an `(s, M₁)`- and a `(t, M₂)`-Frostman measure give an `(s + t, M₁ M₂)`-Frostman product;
* `prodPlane_tube_le`: "due to the product structure", `ρ(T) ≤ 2M r^{min(s,t)}` for every tube of width `r`
  (one coordinate section of a tube is an interval of length at most `4r`). With smoothed factors this holds at
  every scale, which gives the seed of Proposition 3.6.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- The point `(a, b)` of the plane. -/
noncomputable def pt2 (a b : ℝ) : PlanePoint := WithLp.toLp 2 ![a, b]

@[simp] theorem pt2_ofLp_zero (a b : ℝ) : (pt2 a b).ofLp 0 = a := rfl
@[simp] theorem pt2_ofLp_one (a b : ℝ) : (pt2 a b).ofLp 1 = b := rfl

theorem continuous_pt2 : Continuous fun p : ℝ × ℝ => pt2 p.1 p.2 := by
  unfold pt2
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem measurable_pt2 : Measurable fun p : ℝ × ℝ => pt2 p.1 p.2 := continuous_pt2.measurable

theorem abs_ofLp_zero_le_norm (u : PlanePoint) : |u.ofLp 0| ≤ ‖u‖ := by
  have h := plane_norm_sq u
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (u.ofLp 1)]) (norm_nonneg _) |>.elim
    (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)

theorem abs_ofLp_one_le_norm (u : PlanePoint) : |u.ofLp 1| ≤ ‖u‖ := by
  have h := plane_norm_sq u
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (u.ofLp 0)]) (norm_nonneg _) |>.elim
    (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)

/-- The product of two measures on the line, as a measure on the plane. -/
noncomputable def prodPlane (μ ν : Measure ℝ) : Measure PlanePoint := (μ.prod ν).map fun p => pt2 p.1 p.2

instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (prodPlane μ ν) := by
  unfold prodPlane; infer_instance

theorem prodPlane_apply (μ ν : Measure ℝ) {S : Set PlanePoint} (hS : MeasurableSet S) :
    prodPlane μ ν S = (μ.prod ν) ((fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' S) :=
  Measure.map_apply measurable_pt2 hS

/-- **Frostman products.** -/
theorem prodPlane_ball_le {μ ν : Measure ℝ} [SFinite ν] {s t M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hμ : ∀ x r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (M₁ * r ^ s))
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (M₂ * r ^ t)) (z : PlanePoint) {r : ℝ}
    (hr : 0 < r) : prodPlane μ ν (ball z r) ≤ ENNReal.ofReal (M₁ * M₂ * r ^ (s + t)) := by
  rw [prodPlane_apply μ ν measurableSet_ball]
  have hsub : (fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' ball z r ⊆ ball (z.ofLp 0) r ×ˢ ball (z.ofLp 1) r := by
    intro p hp
    simp only [mem_preimage, mem_ball, dist_eq_norm] at hp
    simp only [mem_prod, mem_ball, Real.dist_eq]
    constructor
    · have := abs_ofLp_zero_le_norm (pt2 p.1 p.2 - z)
      simp only [PiLp.sub_apply, pt2_ofLp_zero] at this
      linarith
    · have := abs_ofLp_one_le_norm (pt2 p.1 p.2 - z)
      simp only [PiLp.sub_apply, pt2_ofLp_one] at this
      linarith
  calc (μ.prod ν) ((fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' ball z r)
      ≤ (μ.prod ν) (ball (z.ofLp 0) r ×ˢ ball (z.ofLp 1) r) := measure_mono hsub
    _ = μ (ball (z.ofLp 0) r) * ν (ball (z.ofLp 1) r) := Measure.prod_prod _ _
    _ ≤ ENNReal.ofReal (M₁ * r ^ s) * ENNReal.ofReal (M₂ * r ^ t) := by
        gcongr
        · exact hμ _ _ hr
        · exact hν _ _ hr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr]; congr 1; ring

/-- One coordinate section of a tube: for `e₀² ≥ 1/2` and fixed `a`, the `b` with `(a, b)` in the tube lie in
a ball of radius `2r`. -/
theorem tube_section_subset_ball {x e : PlanePoint} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (h0 : 1 / 2 ≤ e.ofLp 0 ^ 2) (a : ℝ) :
    {b : ℝ | pt2 a b ∈ pinLineTube x e r} ⊆
      ball (x.ofLp 1 + (a - x.ofLp 0) * e.ofLp 1 / e.ofLp 0) (2 * r) := by
  intro b hb
  rw [mem_ofPred_eq, mem_pinLineTube_iff he, planeCross] at hb
  simp only [PiLp.sub_apply, pt2_ofLp_zero, pt2_ofLp_one] at hb
  have he0 : 0 < |e.ofLp 0| := by
    rw [abs_pos]; intro h; rw [h] at h0; norm_num at h0
  have habs : 1 / 2 ≤ |e.ofLp 0| := by
    by_contra hc; push Not at hc
    have : e.ofLp 0 ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (e.ofLp 0)]
    linarith
  rw [mem_ball, Real.dist_eq]
  have e1 : b - (x.ofLp 1 + (a - x.ofLp 0) * e.ofLp 1 / e.ofLp 0) =
      -((a - x.ofLp 0) * e.ofLp 1 - (b - x.ofLp 1) * e.ofLp 0) / e.ofLp 0 := by
    have hne : e.ofLp 0 ≠ 0 := abs_pos.1 he0
    field_simp; ring
  rw [e1, abs_div, abs_neg, div_lt_iff₀ he0]
  calc _ < r := hb
    _ ≤ 2 * r * |e.ofLp 0| := by nlinarith

theorem tube_section_subset_ball' {x e : PlanePoint} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (h1 : 1 / 2 ≤ e.ofLp 1 ^ 2) (b : ℝ) :
    {a : ℝ | pt2 a b ∈ pinLineTube x e r} ⊆
      ball (x.ofLp 0 + (b - x.ofLp 1) * e.ofLp 0 / e.ofLp 1) (2 * r) := by
  intro a ha
  rw [mem_ofPred_eq, mem_pinLineTube_iff he, planeCross] at ha
  simp only [PiLp.sub_apply, pt2_ofLp_zero, pt2_ofLp_one] at ha
  have he0 : 0 < |e.ofLp 1| := by
    rw [abs_pos]; intro h; rw [h] at h1; norm_num at h1
  have habs : 1 / 2 ≤ |e.ofLp 1| := by
    by_contra hc; push Not at hc
    have : e.ofLp 1 ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (e.ofLp 1)]
    linarith
  rw [mem_ball, Real.dist_eq]
  have e1 : a - (x.ofLp 0 + (b - x.ofLp 1) * e.ofLp 0 / e.ofLp 1) =
      ((a - x.ofLp 0) * e.ofLp 1 - (b - x.ofLp 1) * e.ofLp 0) / e.ofLp 1 := by
    have hne : e.ofLp 1 ≠ 0 := abs_pos.1 he0
    field_simp; ring
  rw [e1, abs_div, div_lt_iff₀ he0]
  calc _ < r := ha
    _ ≤ 2 * r * |e.ofLp 1| := by nlinarith

/-- **Tubes and products** ("due to the product structure of `ρᵢ`"). -/
theorem prodPlane_tube_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s t M : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : min s t ≤ 1) (hM : 1 ≤ M)
    (hμ : ∀ x r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (M * r ^ s))
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (M * r ^ t)) (x e : PlanePoint) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) : prodPlane μ ν (pinLineTube x e r) ≤ ENNReal.ofReal (2 * M * r ^ min s t) := by
  set u := min s t
  have hu : 0 < u := lt_min hs ht
  -- the bound at radius `2r`
  have hpow : ∀ v : ℝ, u ≤ v → M * (2 * r) ^ v ≤ 2 * M * r ^ u ∨ 1 ≤ 2 * M * r ^ u := by
    intro v huv
    rcases le_or_gt (2 * r) 1 with h1 | h1
    · left
      calc M * (2 * r) ^ v ≤ M * (2 * r) ^ u :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 huv) (by linarith)
        _ = M * (2 ^ u * r ^ u) := by rw [Real.mul_rpow (by norm_num) hr.le]
        _ ≤ M * (2 * r ^ u) := by
            gcongr
            calc (2 : ℝ) ^ u ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hst
              _ = 2 := Real.rpow_one 2
        _ = 2 * M * r ^ u := by ring
    · right
      have h2 : 1 ≤ (2 * r) ^ u := Real.one_le_rpow h1.le hu.le
      calc (1 : ℝ) ≤ M * (2 * r) ^ u := one_le_mul_of_one_le_of_one_le hM h2
        _ = M * (2 ^ u * r ^ u) := by rw [Real.mul_rpow (by norm_num) hr.le]
        _ ≤ M * (2 * r ^ u) := by
            gcongr
            calc (2 : ℝ) ^ u ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hst
              _ = 2 := Real.rpow_one 2
        _ = 2 * M * r ^ u := by ring
  have hS : MeasurableSet ((fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' pinLineTube x e r) :=
    measurable_pt2 (measurableSet_pinLineTube' x e r)
  have hunit := unit_coord_sq he
  rw [prodPlane_apply μ ν (measurableSet_pinLineTube' x e r)]
  rcases le_total (1 / 2) (e.ofLp 0 ^ 2) with h0 | h0
  · -- sections in `b`
    rcases hpow t (min_le_right s t) with hb | hb
    · rw [Measure.prod_apply hS]
      calc ∫⁻ a, ν (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' pinLineTube x e r)) ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal (M * (2 * r) ^ t) ∂μ := by
            refine lintegral_mono fun a => ?_
            exact (measure_mono (tube_section_subset_ball he hr h0 a)).trans (hν _ _ (by positivity))
        _ = ENNReal.ofReal (M * (2 * r) ^ t) := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hb
    · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hb)
  · have h1 : 1 / 2 ≤ e.ofLp 1 ^ 2 := by linarith
    rcases hpow s (min_le_left s t) with hb | hb
    · rw [Measure.prod_apply_symm hS]
      calc ∫⁻ b, μ ((fun a => (a, b)) ⁻¹' ((fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' pinLineTube x e r)) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (M * (2 * r) ^ s) ∂ν := by
            refine lintegral_mono fun b => ?_
            exact (measure_mono (tube_section_subset_ball' he hr h1 b)).trans (hμ _ _ (by positivity))
        _ = ENNReal.ofReal (M * (2 * r) ^ s) := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hb
    · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hb)

end Kolmogorov.PointToSet
