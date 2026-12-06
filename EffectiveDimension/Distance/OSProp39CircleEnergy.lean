/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Plane
import EffectiveDimension.Geometry.RobustProjectionEnergy

/-!
# Circular direction energy in Orponen–Shmerkin, Proposition 3.9

The perpendicular directions to a nonzero vector are antipodal. On either
hemicircle the absolute projection controls the distance to the corresponding
perpendicular direction. Integrating the resulting two kernels against the
Frostman direction measure and then using Tonelli gives the circular average.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- The scalar orthogonal projection in Orponen–Shmerkin, Proposition 3.9. -/
def os39CircleProj (e : PlanePoint) (p : ℝ × ℝ) : ℝ :=
  e.ofLp 0 * p.1 + e.ofLp 1 * p.2

/-- The projection in Orponen–Shmerkin, Proposition 3.9 is continuous. -/
theorem continuous_os39CircleProj (e : PlanePoint) : Continuous (os39CircleProj e) := by
  unfold os39CircleProj
  fun_prop

private theorem continuous_os39CircleProj_joint :
    Continuous fun p : PlanePoint × (ℝ × ℝ) => os39CircleProj p.1 p.2 := by
  unfold os39CircleProj
  fun_prop

private theorem circleDist_le_cross_of_nonneg {e c : PlanePoint}
    (he : ‖e‖ = 1) (hc : ‖c‖ = 1) (h : 0 ≤ planeInner e c) :
    dist e c ≤ 2 * |planeCross e c| := by
  have h1 := norm_sub_smul_sq hc e 1
  rw [one_smul, ← dist_eq_norm] at h1
  have h2 := planeInner_sq_add_planeCross_sq e c
  rw [he, hc] at h2
  have h3 := abs_planeInner_le e c
  rw [he, hc, one_mul] at h3
  have h4 : planeInner e c ≤ 1 := (le_abs_self _).trans h3
  have h5 : 0 ≤ planeInner e c * (1 - planeInner e c) :=
    mul_nonneg h (sub_nonneg.mpr h4)
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, sq_abs, h1]
  nlinarith [sq_nonneg (planeCross e c)]

private theorem circleDist_le_cross {e c : PlanePoint}
    (he : ‖e‖ = 1) (hc : ‖c‖ = 1) :
    dist e c ≤ 2 * |planeCross e c| ∨ dist e (-c) ≤ 2 * |planeCross e c| := by
  by_cases h : 0 ≤ planeInner e c
  · exact Or.inl (circleDist_le_cross_of_nonneg he hc h)
  · right
    have hneg : planeInner e (-c) = -planeInner e c := by
      simp only [planeInner, PiLp.neg_apply]
      ring
    have hcross : planeCross e (-c) = -planeCross e c := by
      simp only [planeCross, PiLp.neg_apply]
      ring
    have hh := circleDist_le_cross_of_nonneg he (c := -c) (by simpa using hc)
      (by rw [hneg]; linarith)
    rwa [hcross, abs_neg] at hh

private theorem scaled_kernel_le {κ d a b : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hd : 0 < d)
    (hb : 0 ≤ b) (hab : d / 2 * b ≤ a) :
    (ENNReal.ofReal a) ^ (-κ) ≤ 2 * (ENNReal.ofReal d) ^ (-κ) * (ENNReal.ofReal b) ^ (-κ) := by
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top]
    · exact le_top
    · rw [ENNReal.ofReal_rpow_of_pos hd]
      positivity
  have hp : 0 < d / 2 * b := by positivity
  have ha := hp.trans_le hab
  rw [ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hd, ENNReal.ofReal_rpow_of_pos hb,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc a ^ (-κ) ≤ (d / 2 * b) ^ (-κ) := Real.rpow_le_rpow_of_nonpos hp hab (by linarith)
    _ = (2 : ℝ) ^ κ * d ^ (-κ) * b ^ (-κ) := by
      rw [Real.mul_rpow (by positivity) hb.le, Real.div_rpow hd.le (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv, mul_comm ((d : ℝ) ^ (-κ))]
    _ ≤ _ := by
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hκ1

private theorem circle_kernel_pointwise {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {z w : ℝ × ℝ} (hzw : z ≠ w) :
    ∃ c : PlanePoint, ∀ e : PlanePoint, ‖e‖ = 1 →
      (ENNReal.ofReal (dist (os39CircleProj e z) (os39CircleProj e w))) ^ (-κ) ≤
      2 * (ENNReal.ofReal (dist z w)) ^ (-κ) *
        ((ENNReal.ofReal (dist e c)) ^ (-κ) + (ENNReal.ofReal (dist e (-c))) ^ (-κ)) := by
  let u := pt2 (z.1 - w.1) (z.2 - w.2)
  let R := ‖u‖
  have hD : 0 < dist z w := dist_pos.mpr hzw
  have hDR : dist z w ≤ R := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (by simpa [u, R] using abs_ofLp_zero_le_norm u)
      (by simpa [u, R] using abs_ofLp_one_le_norm u)
  have hR : 0 < R := hD.trans_le hDR
  let c := R⁻¹ • pt2 (z.2 - w.2) (-(z.1 - w.1))
  have hnorm : ‖pt2 (z.2 - w.2) (-(z.1 - w.1))‖ = R := by
    apply le_antisymm
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
      simp only [plane_norm_sq, u, pt2_ofLp_zero, pt2_ofLp_one]
      ring_nf
      exact le_rfl
    · apply (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp
      simp only [plane_norm_sq, u, pt2_ofLp_zero, pt2_ofLp_one]
      ring_nf
      exact le_rfl
  have hc : ‖c‖ = 1 := by
    rw [show c = R⁻¹ • pt2 (z.2 - w.2) (-(z.1 - w.1)) from rfl,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hnorm, inv_mul_cancel₀ hR.ne']
  refine ⟨c, fun e he => ?_⟩
  have hcross : R * |planeCross e c| = dist (os39CircleProj e z) (os39CircleProj e w) := by
    have hcross' : planeCross e c =
        -(R⁻¹ * (os39CircleProj e z - os39CircleProj e w)) := by
      simp only [c, planeCross, PiLp.smul_apply, smul_eq_mul, pt2_ofLp_zero, pt2_ofLp_one,
        os39CircleProj]
      ring
    rw [hcross', abs_neg, abs_mul, abs_inv, abs_of_pos hR, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul, Real.dist_eq]
  have hb (q : PlanePoint) (hq : dist e q ≤ 2 * |planeCross e c|) :
      dist z w / 2 * dist e q ≤ dist (os39CircleProj e z) (os39CircleProj e w) := by
    calc dist z w / 2 * dist e q ≤ dist z w / 2 * (2 * |planeCross e c|) := by
          exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ = dist z w * |planeCross e c| := by ring
      _ ≤ R * |planeCross e c| := by gcongr
      _ = _ := hcross
  rcases circleDist_le_cross he hc with hh | hh
  · refine (scaled_kernel_le hκ hκ1 hD dist_nonneg (hb c hh)).trans ?_
    gcongr
    exact le_self_add
  · refine (scaled_kernel_le hκ hκ1 hD dist_nonneg (hb (-c) hh)).trans ?_
    gcongr
    exact le_add_self

private theorem circle_kernel_integrated {ν : Measure PlanePoint} [IsProbabilityMeasure ν]
    {κ s C : ℝ} (hκ : 0 < κ) (hκs : κ < s) (hs1 : s < 1) (hC : 1 ≤ C)
    (hν : ∀ x : PlanePoint, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hνunit : ∀ᵐ e ∂ν, ‖e‖ = 1) (z w : ℝ × ℝ) :
    ∫⁻ e, (ENNReal.ofReal (dist (os39CircleProj e z) (os39CircleProj e w))) ^ (-κ) ∂ν ≤
      ENNReal.ofReal (4 * C * (1 + (energyConst κ s).toReal)) * (ENNReal.ofReal (dist z w)) ^ (-κ) := by
  let H := 1 + (energyConst κ s).toReal
  have hCpos : 0 < C := by linarith
  have hHpos : 0 < H := by dsimp [H]; positivity
  rcases eq_or_ne z w with rfl | hzw
  · have hB : ENNReal.ofReal (4 * C * (1 + (energyConst κ s).toReal)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [dist_self z, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hB]
    exact le_top
  obtain ⟨c, hc⟩ := circle_kernel_pointwise hκ (hκs.trans hs1).le hzw
  let K := fun q : PlanePoint => fun e : PlanePoint => (ENNReal.ofReal (dist e q)) ^ (-κ)
  have hK (q : PlanePoint) : Measurable (K q) :=
    (continuous_id.dist continuous_const).measurable.ennreal_ofReal.pow_const _
  have hbound (q : PlanePoint) : ∫⁻ e, K q e ∂ν ≤ ENNReal.ofReal (C * H) := by
    have h0 := lintegral_kernel_le (μ := ν) (x := q) (by linarith : 0 ≤ C) hκ.le hκs (hν q)
    have hq : (fun e : PlanePoint => (ENNReal.ofReal (dist q e)) ^ (-κ)) = K q := by
      funext e
      simp only [K, dist_comm]
    rw [hq, measure_univ] at h0
    refine h0.trans ?_
    rw [← ENNReal.ofReal_toReal (energyConst_lt_top hκs).ne,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ C), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [H]
    calc 1 + C * (energyConst κ s).toReal ≤ C + C * (energyConst κ s).toReal :=
          add_le_add_left hC _
      _ = _ := by ring
  let L := (ENNReal.ofReal (dist z w)) ^ (-κ)
  calc ∫⁻ e, (ENNReal.ofReal (dist (os39CircleProj e z) (os39CircleProj e w))) ^ (-κ) ∂ν
      ≤ ∫⁻ e, 2 * L * (K c e + K (-c) e) ∂ν :=
        lintegral_mono_ae (hνunit.mono fun e he => hc e he)
    _ = 2 * L * ((∫⁻ e, K c e ∂ν) + ∫⁻ e, K (-c) e ∂ν) := by
      have hadd : Measurable fun e : PlanePoint => K c e + K (-c) e :=
        (hK c).add (hK (-c))
      calc _ = 2 * L * ∫⁻ e, (K c e + K (-c) e) ∂ν := lintegral_const_mul _ hadd
        _ = _ := by rw [lintegral_add_left (hK c) (K (-c))]
    _ ≤ 2 * L * (ENNReal.ofReal (C * H) + ENNReal.ofReal (C * H)) := by gcongr <;> apply hbound
    _ = ENNReal.ofReal (4 * C * H) * L := by
      have hh : ENNReal.ofReal (4 * C * H) = 4 * ENNReal.ofReal (C * H) := by
        rw [show 4 * C * H = 4 * (C * H) by ring,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]
      rw [hh]
      ring

private theorem circle_proj_kernel_measurable (κ : ℝ) :
    Measurable fun p : PlanePoint × (ℝ × ℝ) × (ℝ × ℝ) =>
      (ENNReal.ofReal (dist (os39CircleProj p.1 p.2.1) (os39CircleProj p.1 p.2.2))) ^ (-κ) := by
  have h1 : Continuous fun p : PlanePoint × (ℝ × ℝ) × (ℝ × ℝ) =>
      os39CircleProj p.1 p.2.1 :=
    continuous_os39CircleProj_joint.comp (continuous_fst.prodMk continuous_snd.fst)
  have h2 : Continuous fun p : PlanePoint × (ℝ × ℝ) × (ℝ × ℝ) =>
      os39CircleProj p.1 p.2.2 :=
    continuous_os39CircleProj_joint.comp (continuous_fst.prodMk continuous_snd.snd)
  exact (h1.dist h2).measurable.ennreal_ofReal.pow_const _

private theorem circle_energy_map (μ : Measure (ℝ × ℝ)) [SFinite μ] (e : PlanePoint) (κ : ℝ) :
    metricEnergy (μ.map (os39CircleProj e)) κ =
      ∫⁻ z, ∫⁻ w, (ENNReal.ofReal (dist (os39CircleProj e z) (os39CircleProj e w))) ^ (-κ) ∂μ ∂μ := by
  have hp := (continuous_os39CircleProj e).measurable
  have hk : Measurable fun q : ℝ × ℝ => (ENNReal.ofReal (dist q.1 q.2)) ^ (-κ) :=
    continuous_dist.measurable.ennreal_ofReal.pow_const _
  unfold metricEnergy
  rw [lintegral_map (hk.lintegral_prod_right' (ν := μ.map (os39CircleProj e))) hp]
  congr 1
  ext z
  exact lintegral_map (hk.comp (measurable_const.prodMk measurable_id)) hp

/-- Projected energy in Orponen–Shmerkin, Proposition 3.9 is measurable on the direction plane. -/
theorem measurable_os39CircleEnergy (μ : Measure (ℝ × ℝ)) [SFinite μ] (κ : ℝ) :
    Measurable fun e => metricEnergy (μ.map (os39CircleProj e)) κ := by
  let k : PlanePoint × (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal (dist (os39CircleProj p.1 p.2.1) (os39CircleProj p.1 p.2.2))) ^ (-κ)
  have h : Measurable k := circle_proj_kernel_measurable κ
  have h0 : Measurable fun q : (PlanePoint × (ℝ × ℝ)) × (ℝ × ℝ) => k (q.1.1, q.1.2, q.2) :=
    h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h1 : Measurable fun q : PlanePoint × (ℝ × ℝ) => ∫⁻ w, k (q.1, q.2, w) ∂μ :=
    h0.lintegral_prod_right'
  have h2 : Measurable fun e : PlanePoint => ∫⁻ z, ∫⁻ w, k (e, z, w) ∂μ ∂μ :=
    h1.lintegral_prod_right'
  convert h2 using 2 with e
  exact circle_energy_map μ e κ

private theorem triple_integral_bound {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    (ν : Measure E) [SFinite ν] (μ : Measure X) [SFinite μ]
    (K : E → X → X → ℝ≥0∞) (hK : Measurable fun p : E × X × X => K p.1 p.2.1 p.2.2)
    (L : X → X → ℝ≥0∞) (hL : Measurable fun p : X × X => L p.1 p.2)
    (B : ℝ≥0∞) (hb : ∀ z w, ∫⁻ e, K e z w ∂ν ≤ B * L z w) :
    ∫⁻ e, ∫⁻ z, ∫⁻ w, K e z w ∂μ ∂μ ∂ν ≤ B * ∫⁻ z, ∫⁻ w, L z w ∂μ ∂μ := by
  have h0 : Measurable fun p : (E × X) × X => K p.1.1 p.1.2 p.2 := by
    exact hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h1 : Measurable fun p : E × X => ∫⁻ w, K p.1 p.2 w ∂μ :=
    h0.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun e z => ∫⁻ w, K e z w ∂μ) h1.aemeasurable]
  calc ∫⁻ z, ∫⁻ e, ∫⁻ w, K e z w ∂μ ∂ν ∂μ
      = ∫⁻ z, ∫⁻ w, ∫⁻ e, K e z w ∂ν ∂μ ∂μ := by
        apply lintegral_congr
        intro z
        have hz : Measurable fun p : E × X => K p.1 z p.2 :=
          hK.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact lintegral_lintegral_swap (f := fun e w => K e z w) hz.aemeasurable
    _ ≤ ∫⁻ z, ∫⁻ w, B * L z w ∂μ ∂μ :=
        lintegral_mono fun z => lintegral_mono fun w => hb z w
    _ = ∫⁻ z, B * ∫⁻ w, L z w ∂μ ∂μ := by
        apply lintegral_congr
        intro z
        exact lintegral_const_mul _ (hL.comp (measurable_const.prodMk measurable_id))
    _ = _ := lintegral_const_mul _ hL.lintegral_prod_right'

/-- The circular Kaufman average in Orponen–Shmerkin, Proposition 3.9.
The bound has just one subcritical energy constant from the direction measure. -/
theorem os39_circle_average {ν : Measure PlanePoint} [IsProbabilityMeasure ν]
    {κ s C : ℝ} (hκ : 0 < κ) (hκs : κ < s) (hs1 : s < 1) (hC : 1 ≤ C)
    (hν : ∀ x : PlanePoint, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hνunit : ∀ᵐ e ∂ν, ‖e‖ = 1) (μ : Measure (ℝ × ℝ)) [SFinite μ] :
    ∫⁻ e, metricEnergy (μ.map (os39CircleProj e)) κ ∂ν ≤
      ENNReal.ofReal (4 * C * (1 + (energyConst κ s).toReal)) * metricEnergy μ κ := by
  let K : PlanePoint → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun e z w =>
    (ENNReal.ofReal (dist (os39CircleProj e z) (os39CircleProj e w))) ^ (-κ)
  have hmap : ∀ e, metricEnergy (μ.map (os39CircleProj e)) κ = ∫⁻ z, ∫⁻ w, K e z w ∂μ ∂μ :=
    fun e => circle_energy_map μ e κ
  simp only [hmap]
  unfold metricEnergy
  have hL : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (ENNReal.ofReal (dist p.1 p.2)) ^ (-κ) :=
    continuous_dist.measurable.ennreal_ofReal.pow_const _
  exact triple_integral_bound ν μ K (circle_proj_kernel_measurable κ)
    (fun z w => (ENNReal.ofReal (dist z w)) ^ (-κ)) hL _
    (circle_kernel_integrated hκ hκs hs1 hC hν hνunit)

end Kolmogorov.PointToSet
