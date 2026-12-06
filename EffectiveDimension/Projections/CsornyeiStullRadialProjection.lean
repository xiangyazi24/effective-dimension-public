/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialCompactBound
import EffectiveDimension.Projections.RadialLineImage

/-!
# Csörnyei–Stull, Theorem 1.3

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
arXiv:2508.18228v4, Theorem 1.3, both clauses, conditional on the Ren–Wang
incidence estimate (Theorem 2.1). The Orponen–Shmerkin–Wang thin-tube
estimate (Theorem 2.2) is used only with some positive exponent, and that
case is proved (`osw_thin_tubes_positive`). For Borel
`X, Y ⊆ ℝ²` with `dim_H X > 0`:

1. if `X` is not contained in a line,
   `sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min {(dim_H Y + dim_H X)/2, dim_H Y, 1}`
   (`csornyeiStull_radial_noncollinear`);
2. if `X ⊆ L₀` for a line `L₀`, the same with `Y \ L₀` on the right
   (`csornyeiStull_radial_collinear`).

The proof follows the paper with these repairs: the Frostman pieces are taken at strict
subcritical exponents and the final bound is a limit over them; a zero
dimensional target makes the bound trivial; and when the target
measure sits on a line, a pin off that line sees the target piece on the
line without loss of dimension, while a pin set on that line forces the
target piece off it.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The inner product on the plane in coordinates. -/
theorem planeInner_apply (n z : PlanePoint) :
    inner ℝ n z = n 0 * z 0 + n 1 * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem IsPlaneAffineLine.exists_level {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    ∃ (n : PlanePoint) (c : ℝ), ∀ z, z ∈ L ↔ inner ℝ n z = c := by
  obtain ⟨p, e, he, rfl⟩ := hL
  let n : PlanePoint := !₂[-(e 1), e 0]
  refine ⟨n, inner ℝ n p, fun z => ?_⟩
  have hn0 : n 0 = -(e 1) := rfl
  have hn1 : n 1 = e 0 := rfl
  have hN : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := by
    intro h
    apply he
    have h0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have h1 : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  simp only [lineCarrier, mem_ofPred_eq, planeInner_apply, hn0, hn1]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    refine ⟨((z 0 - p 0) * e 0 + (z 1 - p 1) * e 1) / (e 0 ^ 2 + e 1 ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (-(e 1)) * h
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (e 0) * h

theorem IsPlaneAffineLine.isClosed {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    IsClosed L := by
  obtain ⟨n, c, h⟩ := hL.exists_level
  have : L = (fun z => inner ℝ n z) ⁻¹' {c} := by ext z; simp [h]
  rw [this]
  exact isClosed_singleton.preimage (continuous_const.inner continuous_id)

theorem IsPlaneAffineLine.eq_of_two_points {L L' : Set PlanePoint}
    (hL : IsPlaneAffineLine L) (hL' : IsPlaneAffineLine L') {p q : PlanePoint}
    (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) (hp' : p ∈ L') (hq' : q ∈ L') : L = L' := by
  have key : ∀ {M : Set PlanePoint}, IsPlaneAffineLine M → p ∈ M → q ∈ M →
      M = lineCarrier p (q - p) := by
    intro M hM hpM hqM
    obtain ⟨a, e, he, rfl⟩ := hM
    obtain ⟨s, rfl⟩ := hpM
    obtain ⟨t, rfl⟩ := hqM
    have hst : t - s ≠ 0 := by
      intro h; apply hpq; rw [sub_eq_zero.mp h]
    have hqp : (a + t • e) - (a + s • e) = (t - s) • e := by
      rw [sub_smul]; abel
    ext z
    simp only [lineCarrier, mem_ofPred_eq, hqp, smul_smul]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u - s) / (t - s), ?_⟩
      rw [div_mul_cancel₀ _ hst, add_assoc, ← add_smul]
      congr 2; ring
    · rintro ⟨v, rfl⟩
      exact ⟨s + v * (t - s), by rw [add_assoc, ← add_smul]⟩
  rw [key hL hp hq, key hL' hp' hq']



/-- A finite nonzero Frostman witness normalizes to a Frostman probability
measure with the same exponent and support. -/
theorem FrostmanMeasureWitness.exists_probability {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) :
    ∃ μ : Measure PlanePoint, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∃ C : ℝ, FrostmanBallBound μ t C := by
  have := w.finite
  set m := w.measure univ with hm
  have hm0 : m ≠ 0 := Measure.measure_univ_ne_zero.mpr w.nonzero
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  have hmR : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  refine ⟨m⁻¹ • w.measure, isProbabilityMeasure_iff.mpr ?_, ?_,
    w.constant / m.toReal, ⟨w.growth.exponent_pos,
      div_pos w.growth.constant_pos hmR, fun x r hr => ?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul, ← hm, ENNReal.inv_mul_cancel hm0 hmt]
  · rw [Measure.smul_apply, smul_eq_mul, w.supported, mul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    calc m⁻¹ * w.measure (Metric.ball x r)
        ≤ m⁻¹ * ENNReal.ofReal (w.constant * r ^ (t : ℝ)) := by
          gcongr; exact w.growth.bound x r hr
      _ = ENNReal.ofReal (w.constant / m.toReal * r ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_toReal hmt, ← ENNReal.ofReal_inv_of_pos hmR,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hmR.le), ENNReal.toReal_ofReal hmR.le]
          congr 1; ring

/-- Positive Frostman mass forces Hausdorff dimension at least the exponent. -/
theorem FrostmanBallBound.le_dimH_of_pos {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) {s : Set PlanePoint} (hs : 0 < μ s) :
    (t : ℝ≥0∞) ≤ dimH s :=
  not_lt.mp fun hlt => hs.ne' (h.measure_zero_of_dimH_lt hlt)

/-- Seen from a pin off a line, a piece of the target on that line keeps
its Hausdorff dimension under radial projection. -/
theorem dimH_le_radial_of_line_piece {x : PlanePoint} {L Y K : Set PlanePoint}
    (hL : IsPlaneAffineLine L) (hx : x ∉ L) (hK : K ⊆ Y ∩ L) :
    dimH K ≤ dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  obtain ⟨n, c, h⟩ := hL.exists_level
  have hp : inner ℝ n x ≠ c := fun e => hx ((h x).2 e)
  rw [← dimH_pinnedRadialDirection_image_of_inner_level x n c hp K
    (fun z hz => (h z).1 (hK hz).2)]
  refine dimH_mono (image_mono fun z hz => ⟨(hK hz).1, ?_⟩)
  rintro rfl
  exact hx (hK hz).2

/-- Csörnyei–Stull, proof of Theorem 1.3 for compact Frostman pieces of
`X` and `Y`, with the line case. Either the radial bound holds at some pin
of `X`, or the target measure sits on one line containing `X`. -/
theorem radial_compact_or_line (hRW : RenWangIncidenceEstimate)
    {X Y KX KY : Set PlanePoint} (hKX : KX ⊆ X) (hKY : KY ⊆ Y)
    (hcX : IsCompact KX) (hcY : IsCompact KY)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ KXᶜ = 0) (hνY : ν KYᶜ = 0)
    {tX tY : ℝ≥0} {CX CY : ℝ}
    (hμ : FrostmanBallBound μ tX CX) (hν : FrostmanBallBound ν tY CY) :
    (∃ x ∈ X, ENNReal.ofReal (min (tY : ℝ) (min (((tX : ℝ) + tY) / 2) 1)) ≤
      dimH (pinnedRadialDirection x '' (Y \ {x}))) ∨
    ∃ L, IsPlaneAffineLine L ∧ X ⊆ L ∧ ν L = 1 := by
  by_cases hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1
  · obtain ⟨x, hx, hb⟩ := radial_frostman_bound hRW hcX hcY μ ν hμX hνY hμ hν hline
    exact Or.inl ⟨x, hKX hx, hb.trans (dimH_mono (image_mono
      (sdiff_subset_sdiff_left hKY)))⟩
  push Not at hline
  obtain ⟨L, hL, h1⟩ := hline
  have hνL : ν L = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) ≤ μ L * ν L := h1
      _ ≤ 1 * ν L := by gcongr; exact prob_le_one
      _ = ν L := one_mul _
  by_cases hXL : X ⊆ L
  · exact Or.inr ⟨L, hL, hXL, hνL⟩
  obtain ⟨x, hxX, hxL⟩ := not_subset.mp hXL
  have hpos : 0 < ν (KY ∩ L) := by
    have : ν L ≤ ν (KY ∩ L) := by
      calc ν L ≤ ν ((KY ∩ L) ∪ KYᶜ) := measure_mono fun z hz => by
              by_cases hz' : z ∈ KY
              · exact Or.inl ⟨hz', hz⟩
              · exact Or.inr hz'
        _ ≤ ν (KY ∩ L) + ν KYᶜ := measure_union_le _ _
        _ = ν (KY ∩ L) := by rw [hνY, add_zero]
    rw [hνL] at this
    exact lt_of_lt_of_le one_pos this
  refine Or.inl ⟨x, hxX, ?_⟩
  calc ENNReal.ofReal (min (tY : ℝ) (min (((tX : ℝ) + tY) / 2) 1))
      ≤ ENNReal.ofReal (tY : ℝ) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = (tY : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    _ ≤ dimH (KY ∩ L) := hν.le_dimH_of_pos hpos
    _ ≤ _ := dimH_le_radial_of_line_piece hL hxL
        (inter_subset_inter_left _ hKY)

/-- Csörnyei–Stull, Theorem 1.3 at strict subcritical exponents, for analytic
pins and targets, when no line containing the pins meets the targets. -/
theorem radial_analytic_subcritical (hRW : RenWangIncidenceEstimate)
    {X Y : Set PlanePoint} (hX : AnalyticSet X) (hY : AnalyticSet Y)
    (hexcl : ∀ L, IsPlaneAffineLine L → X ⊆ L → Disjoint Y L)
    {aX aY : ℝ≥0} (haX : 0 < aX) (haY : 0 < aY)
    (hlX : (aX : ℝ≥0∞) < dimH X) (hlY : (aY : ℝ≥0∞) < dimH Y) :
    ∃ x ∈ X, ENNReal.ofReal (min (aY : ℝ) (min (((aX : ℝ) + aY) / 2) 1)) ≤
      dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  obtain ⟨KX, hKX, hcX, -, ⟨wX⟩⟩ := exists_compact_frostman_of_analytic hX haX hlX
  obtain ⟨KY, hKY, hcY, -, ⟨wY⟩⟩ := exists_compact_frostman_of_analytic hY haY hlY
  obtain ⟨μ, hμp, hμX, CX, hμ⟩ := wX.exists_probability
  obtain ⟨ν, hνp, hνY, CY, hν⟩ := wY.exists_probability
  rcases radial_compact_or_line hRW hKX hKY hcX hcY μ ν hμX hνY hμ hν with h | h
  · exact h
  obtain ⟨L, hL, hXL, hνL⟩ := h
  have h0 : ν L = 0 := measure_mono_null (fun z hz hzK =>
    (hexcl L hL hXL).ne_of_mem (hKY hzK) hz rfl) hνY
  simp [h0] at hνL

/-- Csörnyei–Stull, Theorem 1.3 for analytic sets, when no line containing
the pins meets the targets:
`sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min {(dim_H Y + dim_H X)/2, dim_H Y, 1}`. -/
theorem radial_analytic (hRW : RenWangIncidenceEstimate)
    {X Y : Set PlanePoint} (hX : AnalyticSet X) (hY : AnalyticSet Y)
    (hXpos : 0 < dimH X)
    (hexcl : ∀ L, IsPlaneAffineLine L → X ⊆ L → Disjoint Y L) :
    min (min ((dimH Y + dimH X) / 2) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  simp only [lt_min_iff] at hc
  obtain ⟨⟨hc2, hcY⟩, hc1⟩ := hc
  set xd := (dimH X).toReal
  set yd := (dimH Y).toReal
  have hdX : dimH X = ENNReal.ofReal xd := (ENNReal.ofReal_toReal (Real.dimH_ne_top X)).symm
  have hdY : dimH Y = ENNReal.ofReal yd := (ENNReal.ofReal_toReal (Real.dimH_ne_top Y)).symm
  have hcT : c ≠ ⊤ := ne_top_of_lt hc1
  set cr := c.toReal
  have hc : c = ENNReal.ofReal cr := (ENNReal.ofReal_toReal hcT).symm
  have hc0 : 0 ≤ cr := ENNReal.toReal_nonneg
  have hx0 : 0 < xd := by
    have : ENNReal.ofReal 0 < ENNReal.ofReal xd := by rw [← hdX]; simpa using hXpos
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg le_rfl).mp this
  have hy0 : 0 ≤ yd := ENNReal.toReal_nonneg
  have hr1 : cr < 1 := by
    rw [hc, ← ENNReal.ofReal_one] at hc1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hc1
  have hrY : cr < yd := by
    rw [hc, hdY] at hcY
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hcY
  have hr2 : cr < (yd + xd) / 2 := by
    have e : (dimH Y + dimH X) / 2 = ENNReal.ofReal ((yd + xd) / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add hy0 hx0.le,
        ← hdX, ← hdY, ENNReal.ofReal_ofNat]
    rw [hc, e] at hc2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hc2
  set δ := min (min (yd - cr) ((xd + yd - 2 * cr) / 2)) xd / 2
  have hm1 := min_le_left (min (yd - cr) ((xd + yd - 2 * cr) / 2)) xd
  have hm2 := min_le_right (min (yd - cr) ((xd + yd - 2 * cr) / 2)) xd
  have hm3 := min_le_left (yd - cr) ((xd + yd - 2 * cr) / 2)
  have hm4 := min_le_right (yd - cr) ((xd + yd - 2 * cr) / 2)
  have hδ : 0 < δ := by
    have : 0 < min (min (yd - cr) ((xd + yd - 2 * cr) / 2)) xd :=
      lt_min (lt_min (by linarith) (by linarith)) hx0
    positivity
  have hδ1 : δ < yd - cr := by simp only [δ]; linarith
  have hδ2 : δ < (xd + yd - 2 * cr) / 2 := by simp only [δ]; linarith
  have hδ3 : δ < xd := by simp only [δ]; linarith
  have hpX : 0 < xd - δ := by linarith
  have hpY : 0 < yd - δ := by linarith
  obtain ⟨x, hxX, hb⟩ := radial_analytic_subcritical hRW hX hY hexcl
    (aX := Real.toNNReal (xd - δ)) (aY := Real.toNNReal (yd - δ))
    (Real.toNNReal_pos.mpr hpX) (Real.toNNReal_pos.mpr hpY)
    (by
      change ENNReal.ofReal (xd - δ) < dimH X
      rw [hdX]; exact (ENNReal.ofReal_lt_ofReal_iff hx0).mpr (by linarith))
    (by
      change ENNReal.ofReal (yd - δ) < dimH Y
      rw [hdY]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [Real.coe_toNNReal _ hpX.le, Real.coe_toNNReal _ hpY.le] at hb
  refine le_trans ?_ (le_iSup₂_of_le x hxX hb)
  rw [hc]
  exact ENNReal.ofReal_le_ofReal (le_min (by linarith) (le_min (by linarith) hr1.le))

/-- **Csörnyei–Stull, Theorem 1.3, (1)**, conditional on the Ren–Wang and
Orponen–Shmerkin–Wang endpoints. For Borel `X, Y ⊆ ℝ²` with `dim_H X > 0`
and `X` not contained in any line,
`sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min {(dim_H Y + dim_H X)/2, dim_H Y, 1}`. -/
theorem csornyeiStull_radial_noncollinear (hRW : RenWangIncidenceEstimate)
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hXL : ∀ L, IsPlaneAffineLine L → ¬ X ⊆ L) :
    min (min ((dimH Y + dimH X) / 2) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  radial_analytic hRW hX.analyticSet hY.analyticSet hXpos
    fun L hL h => (hXL L hL h).elim

/-- **Csörnyei–Stull, Theorem 1.3, (2)**, conditional on the Ren–Wang and
Orponen–Shmerkin–Wang endpoints. For Borel `X, Y ⊆ ℝ²` with `dim_H X > 0`
and `X` contained in a line `L₀`, the bound holds with `Y \ L₀` in place
of `Y` on the right, while the left side still projects all of `Y`. -/
theorem csornyeiStull_radial_collinear (hRW : RenWangIncidenceEstimate)
    {X Y L₀ : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hL₀ : IsPlaneAffineLine L₀) (hXL₀ : X ⊆ L₀) :
    min (min ((dimH (Y \ L₀) + dimH X) / 2) (dimH (Y \ L₀))) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  have hnt : X.Nontrivial := by
    rw [← not_subsingleton_iff]
    intro hs
    simp [hs.dimH_zero] at hXpos
  obtain ⟨p, hp, q, hq, hpq⟩ := hnt
  refine (radial_analytic hRW hX.analyticSet
    (hY.diff hL₀.isClosed.measurableSet).analyticSet hXpos ?_).trans ?_
  · intro L hL hXL
    rw [hL.eq_of_two_points hL₀ hpq (hXL hp) (hXL hq) (hXL₀ hp) (hXL₀ hq)]
    exact disjoint_sdiff_left
  · exact iSup₂_mono fun x _ => dimH_mono (image_mono
      (sdiff_subset_sdiff_left sdiff_subset))

end Kolmogorov.PointToSet
