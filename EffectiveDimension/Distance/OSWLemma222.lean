/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OSWThinLines
import EffectiveDimension.Distance.KaufmanEnergy
import EffectiveDimension.Geometry.RobustProjectionEnergy

/-! # OSW Lemma 2.22: pins on a line, targets off it

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Lemma 2.22: if `μ` lives on a line `ℓ`, `ν` lives off `ℓ`, and both
are `s`-Frostman, then `(μ, ν)` has `σ`-thin tubes for every `σ < s`.

The proof is the paper's second one. In coordinates `a = ⟨y − p, u⟩` along `ℓ` and `b = u × (y − p)` across it,
the chart `Ψ y = (a/b, R/b)` (a projective map sending `ℓ` to infinity) turns the slope of the segment from the
pin `x = p + t u` to `y`, namely `(a(y) − t)/b(y)`, into the linear projection `p_{−t/R}(Ψ y)`. Kaufman's estimate
(`lintegral_metricEnergy_map_le`) bounds `∫ I_σ(π_x ν) dμ(x)` by `I_σ(Ψ ν) < ∞`. A Markov argument gives a set
`G` of positive `μ × ν` measure on which the slope potential `∫ |slope(x,y) − slope(x,w)|^{−σ} dν(w)` is at most
`M`, and every tube through `x` meets the side of `ν` in a set of slopes of width `≲ r`
(`lineSlope_close`), so the fibre of `G` in the tube has mass `≤ M (c r)^σ`.

* `osw_lemma_222_core`: the lemma for a segment of `ℓ` and a strip on one side of it;
* `osw_lemma_222`: `μ(ℓ) > 0` and `ν(ℓᶜ) > 0` for compactly supported finite measures.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-! ## Line coordinates -/

/-- The coordinate along the line through `p` with direction `u`. -/
noncomputable def lineAlong (p u y : PlanePoint) : ℝ := planeInner (y - p) u

/-- The signed coordinate across the line through `p` with direction `u`. -/
noncomputable def lineAcross (p u y : PlanePoint) : ℝ := planeCross u (y - p)

theorem continuous_lineAlong (p u : PlanePoint) : Continuous (lineAlong p u) := by
  unfold lineAlong planeInner; fun_prop

theorem continuous_lineAcross (p u : PlanePoint) : Continuous (lineAcross p u) := by
  unfold lineAcross planeCross; fun_prop

/-- A segment of the line. -/
def oswLineSeg (p u : PlanePoint) (R : ℝ) : Set PlanePoint :=
  {x | lineAcross p u x = 0 ∧ |lineAlong p u x| ≤ R}

/-- A bounded strip on the positive side of the line, at distance `≥ b₀` from it. -/
def oswSide (p u : PlanePoint) (b₀ R : ℝ) : Set PlanePoint :=
  {y | b₀ ≤ lineAcross p u y ∧ lineAcross p u y ≤ R ∧ |lineAlong p u y| ≤ R}

theorem measurableSet_oswLineSeg (p u : PlanePoint) (R : ℝ) : MeasurableSet (oswLineSeg p u R) :=
  ((isClosed_eq (continuous_lineAcross p u) continuous_const).inter
    (isClosed_le (continuous_lineAlong p u).abs continuous_const)).measurableSet

theorem measurableSet_oswSide (p u : PlanePoint) (b₀ R : ℝ) : MeasurableSet (oswSide p u b₀ R) :=
  ((isClosed_le continuous_const (continuous_lineAcross p u)).inter
    ((isClosed_le (continuous_lineAcross p u) continuous_const).inter
      (isClosed_le (continuous_lineAlong p u).abs continuous_const))).measurableSet

/-- Distances in line coordinates. -/
theorem norm_sub_sq_line (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) (y z : PlanePoint) :
    ‖y - z‖ ^ 2 = (lineAlong p u y - lineAlong p u z) ^ 2 + (lineAcross p u y - lineAcross p u z) ^ 2 := by
  have h := planeInner_sq_add_planeCross_sq (y - z) u
  rw [hu, one_pow, mul_one] at h
  rw [← h]
  simp only [lineAlong, lineAcross, planeInner, planeCross, PiLp.sub_apply]
  ring

theorem lineAlong_add_smul (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) (c : ℝ) :
    lineAlong p u (p + c • u) = c := by
  have h := unit_coord_sq hu
  simp only [lineAlong, planeInner, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]
  linear_combination c * h

theorem lineAcross_add_smul (p u : PlanePoint) (c : ℝ) : lineAcross p u (p + c • u) = 0 := by
  simp only [lineAcross, planeCross, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]; ring

theorem lineAlong_self (p u : PlanePoint) : lineAlong p u p = 0 := by
  simp [lineAlong, planeInner]

theorem lineAcross_self (p u : PlanePoint) : lineAcross p u p = 0 := by
  simp [lineAcross, planeCross]

theorem abs_lineAlong_le (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) (y : PlanePoint) :
    |lineAlong p u y| ≤ ‖y - p‖ := by
  have h := norm_sub_sq_line p hu y p
  rw [lineAlong_self, lineAcross_self, sub_zero, sub_zero] at h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (lineAcross p u y)]) (norm_nonneg _)

theorem abs_lineAcross_le (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) (y : PlanePoint) :
    |lineAcross p u y| ≤ ‖y - p‖ := by
  have h := norm_sub_sq_line p hu y p
  rw [lineAlong_self, lineAcross_self, sub_zero, sub_zero] at h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (lineAlong p u y)]) (norm_nonneg _)

/-! ## The projective chart and slopes -/

/-- The chart `y ↦ (a/b, R/b)`. -/
noncomputable def lineChart (p u : PlanePoint) (R : ℝ) (y : PlanePoint) : ℝ × ℝ :=
  (lineAlong p u y / lineAcross p u y, R / lineAcross p u y)

/-- The pin parameter `−a(x)/R`. -/
noncomputable def lineParam (p u : PlanePoint) (R : ℝ) (x : PlanePoint) : ℝ := -(lineAlong p u x / R)

/-- The slope of the segment from the pin `x` to `y`, relative to the line. -/
noncomputable def lineSlope (p u x y : PlanePoint) : ℝ :=
  (lineAlong p u y - lineAlong p u x) / lineAcross p u y

theorem measurable_lineChart (p u : PlanePoint) (R : ℝ) : Measurable (lineChart p u R) :=
  ((continuous_lineAlong p u).measurable.div (continuous_lineAcross p u).measurable).prodMk
    (measurable_const.div (continuous_lineAcross p u).measurable)

theorem measurable_lineParam (p u : PlanePoint) (R : ℝ) : Measurable (lineParam p u R) :=
  ((continuous_lineAlong p u).measurable.div_const R).neg

theorem measurable_lineSlope (p u : PlanePoint) :
    Measurable fun q : PlanePoint × PlanePoint => lineSlope p u q.1 q.2 :=
  (((continuous_lineAlong p u).measurable.comp measurable_snd).sub
    ((continuous_lineAlong p u).measurable.comp measurable_fst)).div
    ((continuous_lineAcross p u).measurable.comp measurable_snd)

theorem measurable_lineSlope_kernel (p u : PlanePoint) (σ : ℝ) :
    Measurable fun q : (PlanePoint × PlanePoint) × PlanePoint =>
      (ENNReal.ofReal |lineSlope p u q.1.1 q.1.2 - lineSlope p u q.1.1 q.2|) ^ (-σ) := by
  have hA := (continuous_lineAlong p u).measurable
  have hB := (continuous_lineAcross p u).measurable
  have h1 : Measurable fun q : (PlanePoint × PlanePoint) × PlanePoint => lineSlope p u q.1.1 q.1.2 := by
    unfold lineSlope
    exact ((hA.comp measurable_fst.snd).sub (hA.comp measurable_fst.fst)).div (hB.comp measurable_fst.snd)
  have h2 : Measurable fun q : (PlanePoint × PlanePoint) × PlanePoint => lineSlope p u q.1.1 q.2 := by
    unfold lineSlope
    exact ((hA.comp measurable_snd).sub (hA.comp measurable_fst.fst)).div (hB.comp measurable_snd)
  exact ((continuous_abs.measurable.comp (h1.sub h2)).ennreal_ofReal).pow_const _

/-- The slope is a linear projection of the chart. -/
theorem bourgainProj_lineChart (p u : PlanePoint) {R : ℝ} (hR : R ≠ 0) (x y : PlanePoint) :
    bourgainProj (lineParam p u R x) (lineChart p u R y) = lineSlope p u x y := by
  simp only [bourgainProj, lineParam, lineChart, lineSlope]
  rw [neg_mul, div_mul_div_comm, mul_comm (lineAlong p u x) R, mul_div_mul_left _ _ hR, sub_div,
    sub_eq_add_neg]

/-- The chart is lower Lipschitz on a strip. -/
theorem norm_sub_le_lineChart (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) {b₀ R : ℝ} (hb₀ : 0 < b₀)
    {y z : PlanePoint} (hy : y ∈ oswSide p u b₀ R) (hz : z ∈ oswSide p u b₀ R) :
    ‖y - z‖ ≤ (2 * R + R ^ 2 / b₀) * dist (lineChart p u R y) (lineChart p u R z) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hz1, hz2, hz3⟩ := hz
  set a1 := lineAlong p u y
  set a2 := lineAlong p u z
  set b1 := lineAcross p u y
  set b2 := lineAcross p u z
  have hR : 0 < R := hb₀.trans_le (hy1.trans hy2)
  have hb1 : 0 < b1 := hb₀.trans_le hy1
  have hb2 : 0 < b2 := hb₀.trans_le hz1
  set m := dist (lineChart p u R y) (lineChart p u R z)
  have hm1 : |a1 / b1 - a2 / b2| ≤ m := by
    rw [← Real.dist_eq]; show _ ≤ dist (lineChart p u R y) (lineChart p u R z)
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hm2 : |R / b2 - R / b1| ≤ m := by
    rw [abs_sub_comm, ← Real.dist_eq]; show _ ≤ dist (lineChart p u R y) (lineChart p u R z)
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hm0 : 0 ≤ m := dist_nonneg
  have eb : b1 - b2 = (R / b2 - R / b1) * (b1 * b2 / R) := by field_simp
  have ea : a1 - a2 = b1 * (a1 / b1 - a2 / b2) + (b1 - b2) * (a2 / b2) := by field_simp; ring
  have hq : b1 * b2 / R ≤ R := by
    rw [div_le_iff₀ hR]; nlinarith
  have hdb : |b1 - b2| ≤ m * R := by
    rw [eb, abs_mul, abs_of_pos (by positivity : 0 < b1 * b2 / R)]
    exact mul_le_mul hm2 hq (by positivity) hm0
  have hab : |a2 / b2| ≤ R / b₀ := by
    rw [abs_div, abs_of_pos hb2]; exact div_le_div₀ hR.le hz3 hb₀ hz1
  have hda : |a1 - a2| ≤ R * m + m * R * (R / b₀) := by
    rw [ea]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hb1]; exact mul_le_mul hy2 hm1 (abs_nonneg _) hR.le
    · rw [abs_mul]; exact mul_le_mul hdb hab (abs_nonneg _) (by positivity)
  have hn := norm_sub_sq_line p hu y z
  have hsum : ‖y - z‖ ≤ |a1 - a2| + |b1 - b2| := by
    have h2 : ‖y - z‖ ^ 2 ≤ (|a1 - a2| + |b1 - b2|) ^ 2 := by
      rw [hn]; nlinarith [abs_nonneg (a1 - a2), abs_nonneg (b1 - b2), sq_abs (a1 - a2), sq_abs (b1 - b2)]
    nlinarith [norm_nonneg (y - z), abs_nonneg (a1 - a2), abs_nonneg (b1 - b2)]
  have hR2 : R * m + m * R * (R / b₀) + m * R = (2 * R + R ^ 2 / b₀) * m := by ring
  linarith

/-- **Tubes through a pin on the line have thin slope sets.** -/
theorem lineSlope_sub_le (p : PlanePoint) {u e : PlanePoint} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {b₀ R r : ℝ}
    (hb₀ : 0 < b₀) (hr : r ≤ b₀ / 2) {x y : PlanePoint} (hx : x ∈ oswLineSeg p u R)
    (hy : y ∈ oswSide p u b₀ R) (hT : y ∈ pinLineTube x e r) :
    |lineSlope p u x y - planeInner e u / planeCross u e| ≤ 6 * R * r / b₀ ^ 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hR : 0 < R := hb₀.trans_le (hy1.trans hy2)
  set z := y - x
  have hα : lineAlong p u y - lineAlong p u x = planeInner z u := by
    simp only [lineAlong, planeInner, z, PiLp.sub_apply]; ring
  have hβ : lineAcross p u y = planeCross u z := by
    have h0 : lineAcross p u x = 0 := hx1
    simp only [lineAcross, planeCross, z, PiLp.sub_apply] at h0 ⊢; linarith
  have hw : |planeCross z e| < r := (mem_pinLineTube_iff he x y r).1 hT
  have hunit := unit_coord_sq hu
  have hid : planeInner z u * planeCross u e - planeCross u z * planeInner e u = planeCross z e := by
    simp only [planeInner, planeCross]
    linear_combination (z.ofLp 0 * e.ofLp 1 - z.ofLp 1 * e.ofLp 0) * hunit
  -- the length of `z`
  have hz : ‖z‖ ≤ 3 * R := by
    have h := norm_sub_sq_line p hu y x
    rw [hx1, sub_zero] at h
    have ha : |lineAlong p u y - lineAlong p u x| ≤ 2 * R :=
      (abs_sub _ _).trans (by linarith)
    have hb : |lineAcross p u y| ≤ R := abs_le.2 ⟨by linarith, hy2⟩
    have h2 : ‖z‖ ^ 2 ≤ (3 * R) ^ 2 := by
      rw [h]; nlinarith [sq_abs (lineAlong p u y - lineAlong p u x), sq_abs (lineAcross p u y),
        abs_nonneg (lineAlong p u y - lineAlong p u x), abs_nonneg (lineAcross p u y)]
    nlinarith [norm_nonneg z]
  -- transversality
  set γ := planeCross u e
  set κ := planeInner e u
  have hdec := planeCross_decomp he u z
  have hue : |planeInner u e| ≤ 1 := by
    have := abs_planeInner_le u e; rwa [hu, he, mul_one] at this
  have hez : |planeInner e z| ≤ 3 * R := by
    have := abs_planeInner_le e z; rw [he, one_mul] at this; exact this.trans hz
  have hcez : |planeCross e z| < r := by rw [planeCross_comm_abs]; exact hw
  have hβlo : b₀ ≤ planeCross u z := hβ ▸ hy1
  have hγ : b₀ / (6 * R) ≤ |γ| := by
    have hle : b₀ ≤ r + |γ| * (3 * R) := by
      calc b₀ ≤ |planeCross u z| := hβlo.trans (le_abs_self _)
        _ = |planeInner u e * planeCross e z + γ * planeInner e z| := by rw [hdec]
        _ ≤ |planeInner u e| * |planeCross e z| + |γ| * |planeInner e z| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * r + |γ| * (3 * R) :=
            add_le_add (mul_le_mul hue hcez.le (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hez (abs_nonneg _))
        _ = r + |γ| * (3 * R) := by ring
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hγ0 : γ ≠ 0 := by
    intro h; rw [h, abs_zero] at hγ; exact absurd hγ (not_le.2 (by positivity))
  have hβ0 : planeCross u z ≠ 0 := (hb₀.trans_le hβlo).ne'
  rw [lineSlope, hα, hβ, div_sub_div _ _ hβ0 hγ0, hid, abs_div, abs_mul,
    abs_of_pos (hb₀.trans_le hβlo)]
  have hden : b₀ ^ 2 / (6 * R) ≤ planeCross u z * |γ| := by
    calc b₀ ^ 2 / (6 * R) = b₀ * (b₀ / (6 * R)) := by ring
      _ ≤ planeCross u z * |γ| := mul_le_mul hβlo hγ (by positivity) (hb₀.le.trans hβlo)
  calc |planeCross z e| / (planeCross u z * |γ|) ≤ r / (b₀ ^ 2 / (6 * R)) :=
        div_le_div₀ (by linarith [abs_nonneg (planeCross z e)]) hw.le (by positivity) hden
    _ = 6 * R * r / b₀ ^ 2 := by field_simp

/-- Two points of the strip in one tube through a pin on the line have close slopes. -/
theorem lineSlope_close (p : PlanePoint) {u e : PlanePoint} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {b₀ R r : ℝ}
    (hb₀ : 0 < b₀) (hr : r ≤ b₀ / 2) {x y₁ y₂ : PlanePoint} (hx : x ∈ oswLineSeg p u R)
    (hy₁ : y₁ ∈ oswSide p u b₀ R) (hy₂ : y₂ ∈ oswSide p u b₀ R) (hT₁ : y₁ ∈ pinLineTube x e r)
    (hT₂ : y₂ ∈ pinLineTube x e r) :
    |lineSlope p u x y₁ - lineSlope p u x y₂| ≤ 12 * R * r / b₀ ^ 2 := by
  have h1 := lineSlope_sub_le p hu he hb₀ hr hx hy₁ hT₁
  have h2 := lineSlope_sub_le p hu he hb₀ hr hx hy₂ hT₂
  calc |lineSlope p u x y₁ - lineSlope p u x y₂|
        ≤ |lineSlope p u x y₁ - planeInner e u / planeCross u e| +
          |lineSlope p u x y₂ - planeInner e u / planeCross u e| := by
          rw [abs_sub_comm (lineSlope p u x y₂)]; exact abs_sub_le _ _ _
    _ ≤ 6 * R * r / b₀ ^ 2 + 6 * R * r / b₀ ^ 2 := add_le_add h1 h2
    _ = 12 * R * r / b₀ ^ 2 := by ring

theorem lineAlong_neg (p u y : PlanePoint) : lineAlong p (-u) y = -lineAlong p u y := by
  simp only [lineAlong, planeInner, PiLp.neg_apply]; ring

theorem lineAcross_neg (p u y : PlanePoint) : lineAcross p (-u) y = -lineAcross p u y := by
  simp only [lineAcross, planeCross, PiLp.neg_apply]; ring

theorem oswLineSeg_neg (p u : PlanePoint) (R : ℝ) : oswLineSeg p (-u) R = oswLineSeg p u R := by
  ext y; simp only [oswLineSeg, mem_ofPred_eq, lineAlong_neg, lineAcross_neg, neg_eq_zero, abs_neg]

/-! ## The two Frostman bounds behind Kaufman's estimate -/

/-- The pin parameters of a segment carry a Frostman measure. -/
theorem lineParam_map_ball_le {μ : Measure PlanePoint} {s : ℝ≥0} {Cμ : ℝ} (hμ : FrostmanBallBound μ s Cμ)
    (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) (t r : ℝ) (hr : 0 < r) :
    ((μ.restrict (oswLineSeg p u R)).map (lineParam p u R)) (ball t r) ≤
      ENNReal.ofReal (Cμ * R ^ (s : ℝ) * r ^ (s : ℝ)) := by
  have hτm := measurable_lineParam p u R
  rw [Measure.map_apply hτm measurableSet_ball, Measure.restrict_apply (hτm measurableSet_ball)]
  refine (measure_mono (t := ball (p + (-(R * t)) • u) (R * r)) ?_).trans
    ((hμ.bound _ _ (by positivity)).trans (le_of_eq ?_))
  · rintro x ⟨hxb, hx1, -⟩
    rw [mem_preimage, mem_ball, Real.dist_eq, lineParam] at hxb
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖x - (p + (-(R * t)) • u)‖ ^ 2 = (lineAlong p u x + R * t) ^ 2 := by
      rw [norm_sub_sq_line p hu, lineAlong_add_smul p hu, lineAcross_add_smul, hx1]; ring
    have hw : |lineAlong p u x + R * t| < R * r := by
      have he : lineAlong p u x + R * t = -R * (-(lineAlong p u x / R) - t) := by field_simp; ring
      rw [he, abs_mul, abs_neg, abs_of_pos hR]
      exact mul_lt_mul_of_pos_left hxb hR
    nlinarith [norm_nonneg (x - (p + (-(R * t)) • u)), sq_abs (lineAlong p u x + R * t),
      abs_nonneg (lineAlong p u x + R * t)]
  · rw [Real.mul_rpow hR.le hr.le]; ring_nf

/-- The chart image of a strip carries a Frostman measure. -/
theorem lineChart_map_ball_le {ν : Measure PlanePoint} {s : ℝ≥0} {Cν : ℝ} (hν : FrostmanBallBound ν s Cν)
    (p : PlanePoint) {u : PlanePoint} (hu : ‖u‖ = 1) {b₀ R : ℝ} (hb₀ : 0 < b₀) (z : ℝ × ℝ) (r : ℝ)
    (hr : 0 < r) :
    ((ν.restrict (oswSide p u b₀ R)).map (lineChart p u R)) (ball z r) ≤
      ENNReal.ofReal (Cν * (2 * (2 * R + R ^ 2 / b₀)) ^ (s : ℝ) * r ^ (s : ℝ)) := by
  have hψm := measurable_lineChart p u R
  rw [Measure.map_apply hψm measurableSet_ball, Measure.restrict_apply (hψm measurableSet_ball)]
  by_cases hne : (lineChart p u R ⁻¹' ball z r ∩ oswSide p u b₀ R).Nonempty
  · obtain ⟨y₀, hy₀b, hy₀Y⟩ := hne
    have hR : 0 < R := hb₀.trans_le (hy₀Y.1.trans hy₀Y.2.1)
    set L := 2 * R + R ^ 2 / b₀
    have hL : 0 < L := by positivity
    refine (measure_mono (t := ball y₀ (2 * L * r)) ?_).trans
      ((hν.bound y₀ _ (by positivity)).trans (le_of_eq ?_))
    · rintro y ⟨hyb, hyY⟩
      rw [mem_preimage, mem_ball] at hyb hy₀b
      rw [mem_ball, dist_eq_norm]
      have hd : dist (lineChart p u R y) (lineChart p u R y₀) < 2 * r :=
        (dist_triangle_right _ _ z).trans_lt (by linarith)
      calc ‖y - y₀‖ ≤ L * dist (lineChart p u R y) (lineChart p u R y₀) :=
            norm_sub_le_lineChart p hu hb₀ hyY hy₀Y
        _ < L * (2 * r) := mul_lt_mul_of_pos_left hd hL
        _ = 2 * L * r := by ring
    · rw [Real.mul_rpow (by positivity) hr.le, mul_assoc]
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le

/-! ## The lemma -/

/-- **OSW Lemma 2.22** for a segment of a line and a strip on one side of it. -/
theorem osw_lemma_222_core {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ≥0}
    {Cμ Cν σ : ℝ} (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν) (hσ : 0 < σ)
    (hσs : σ < s) {p u : PlanePoint} (hu : ‖u‖ = 1) {b₀ R : ℝ} (hb₀ : 0 < b₀) (hb₀R : b₀ ≤ R)
    (hX : 0 < μ (oswLineSeg p u R)) (hY : 0 < ν (oswSide p u b₀ R)) :
    ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ E ⊆ oswLineSeg p u R ×ˢ oswSide p u b₀ R ∧
      0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧ ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ) := by
  have hR : 0 < R := hb₀.trans_le hb₀R
  set X := oswLineSeg p u R with hXdef
  set Y := oswSide p u b₀ R with hYdef
  have hXm : MeasurableSet X := measurableSet_oswLineSeg p u R
  have hYm : MeasurableSet Y := measurableSet_oswSide p u b₀ R
  set μ' := μ.restrict X with hμ'def
  set ν' := ν.restrict Y with hν'def
  have hτm := measurable_lineParam p u R
  have hψm := measurable_lineChart p u R
  set ρ : Measure ℝ := μ'.map (lineParam p u R) with hρdef
  set χ : Measure (ℝ × ℝ) := ν'.map (lineChart p u R) with hχdef
  -- Kaufman's estimate
  have hρI : ρ (Icc (-1) 1)ᶜ = 0 := by
    rw [hρdef, Measure.map_apply hτm measurableSet_Icc.compl,
      Measure.restrict_apply (hτm measurableSet_Icc.compl)]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨hx1, hx2⟩ := hx
    simp only [mem_preimage, mem_compl_iff, mem_Icc] at hx1
    apply hx1
    have h : |lineAlong p u x / R| ≤ 1 := by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hx2.2
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [lineParam]; constructor <;> linarith
  have hK := lintegral_metricEnergy_map_le (κ := σ) (α := s) (C := Cμ * R ^ (s : ℝ)) hσ hσs
    (by have := hμ.constant_pos; positivity) (lineParam_map_ball_le hμ p hu hR) hρI χ
  have hχE : metricEnergy χ σ < ⊤ := by
    have h := metricEnergy_le (μ := χ) (C := Cν * (2 * (2 * R + R ^ 2 / b₀)) ^ (s : ℝ))
      (by have := hν.constant_pos; positivity) hσ.le hσs
      (ae_of_all _ fun z r hr => lineChart_map_ball_le hν p hu hb₀ z r hr)
    exact h.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.add_lt_top.2
      ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energyConst_lt_top hσs)⟩))
  have hKc : kaufmanConst ρ σ s (Cμ * R ^ (s : ℝ)) < ⊤ := by
    unfold kaufmanConst
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energyConst_lt_top hσs)⟩)
  have hI : ∫⁻ t, metricEnergy (χ.map (bourgainProj t)) σ ∂ρ < ⊤ :=
    hK.trans_lt (ENNReal.mul_lt_top hKc hχE)
  -- the slope kernel
  set F : PlanePoint → PlanePoint → PlanePoint → ℝ≥0∞ := fun x y w =>
    (ENNReal.ofReal |lineSlope p u x y - lineSlope p u x w|) ^ (-σ) with hFdef
  have hFm : Measurable fun q : (PlanePoint × PlanePoint) × PlanePoint => F q.1.1 q.1.2 q.2 :=
    measurable_lineSlope_kernel p u σ
  have hEx : ∀ x, metricEnergy (χ.map (bourgainProj (lineParam p u R x))) σ =
      ∫⁻ y, ∫⁻ w, F x y w ∂ν' ∂ν' := by
    intro x
    rw [metricEnergy_map_bourgainProj, hχdef]
    have hk : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (ENNReal.ofReal (dist (bourgainProj (lineParam p u R x) q.1)
          (bourgainProj (lineParam p u R x) q.2))) ^ (-σ) := by
      have hc : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          dist (bourgainProj (lineParam p u R x) q.1) (bourgainProj (lineParam p u R x) q.2) := by
        unfold bourgainProj; fun_prop
      exact hc.measurable.ennreal_ofReal.pow_const _
    rw [lintegral_map hk.lintegral_prod_right' hψm]
    refine lintegral_congr fun y => ?_
    rw [lintegral_map ?_ hψm]
    · refine lintegral_congr fun w => ?_
      simp only [hFdef, bourgainProj_lineChart p u hR.ne', Real.dist_eq]
    · exact hk.comp (measurable_const.prodMk measurable_id)
  have hint : ∫⁻ x, ∫⁻ y, ∫⁻ w, F x y w ∂ν' ∂ν' ∂μ' < ⊤ := by
    have h := lintegral_map (μ := μ') (measurable_metricEnergy_map χ σ) hτm
    simp_rw [hEx] at h
    rw [← h]; exact hI
  -- the potential and a Markov argument
  set φ : PlanePoint × PlanePoint → ℝ≥0∞ := fun q => ∫⁻ w, F q.1 q.2 w ∂ν' with hφdef
  have hφm : Measurable φ := hFm.lintegral_prod_right'
  have hφint : ∫⁻ q, φ q ∂(μ'.prod ν') < ⊤ := by
    rw [lintegral_prod _ hφm.aemeasurable]; exact hint
  have hae : ∀ᵐ q ∂(μ'.prod ν'), φ q < ⊤ := ae_lt_top hφm hφint.ne
  have hpos : 0 < (μ'.prod ν') univ := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos hX.ne' hY.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < (μ'.prod ν') {q | φ q ≤ M} := by
    by_contra hcon
    push Not at hcon
    have h0 : (μ'.prod ν') (⋃ M : ℕ, {q | φ q ≤ M}) = 0 :=
      measure_iUnion_null fun M => le_antisymm (hcon M) zero_le
    have h1 : (μ'.prod ν') {q | ¬ φ q < ⊤} = 0 := ae_iff.1 hae
    have h2 : (univ : Set (PlanePoint × PlanePoint)) ⊆ (⋃ M : ℕ, {q | φ q ≤ M}) ∪ {q | ¬ φ q < ⊤} := by
      intro q _
      by_cases hq : φ q < ⊤
      · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hq.ne
        exact Or.inl (mem_iUnion.2 ⟨M, hM.le⟩)
      · exact Or.inr hq
    exact hpos.ne' (measure_mono_null h2 (measure_union_null h0 h1))
  set G := {q : PlanePoint × PlanePoint | φ q ≤ M} with hGdef
  have hGm : MeasurableSet G := measurableSet_le hφm measurable_const
  set c₀ := 12 * R / b₀ ^ 2 with hc₀def
  set C := max ((M : ℝ) * c₀ ^ σ) ((ν univ).toReal * (2 / b₀) ^ σ) + 1 with hCdef
  have hC1 : (M : ℝ) * c₀ ^ σ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC2 : (ν univ).toReal * (2 / b₀) ^ σ ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_add_of_nonneg_left
    ((by positivity : (0 : ℝ) ≤ (M : ℝ) * c₀ ^ σ).trans (le_max_left _ _)))
  refine ⟨G ∩ X ×ˢ Y, hGm.inter (hXm.prod hYm), inter_subset_right, ?_, C, hCpos, ?_⟩
  · rw [← Measure.restrict_apply hGm, ← Measure.prod_restrict]; exact hM
  intro x e he r hr
  by_cases hxX : x ∈ X
  swap
  · have h : Prod.mk x ⁻¹' (G ∩ X ×ˢ Y) = ∅ := by
      ext y; simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
      exact fun _ h => absurd h hxX
    rw [h, empty_inter, measure_empty]; exact zero_le
  by_cases hrb : b₀ / 2 < r
  · have h1 : 1 ≤ (2 / b₀) ^ σ * r ^ σ := by
      rw [← Real.mul_rpow (by positivity) hr.le]
      exact Real.one_le_rpow (by rw [div_mul_eq_mul_div, le_div_iff₀ hb₀]; linarith) hσ.le
    have h0 : 0 ≤ (ν univ).toReal := ENNReal.toReal_nonneg
    calc ν (Prod.mk x ⁻¹' (G ∩ X ×ˢ Y) ∩ pinLineTube x e r) ≤ ν univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (ν univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * r ^ σ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (ν univ).toReal ≤ (ν univ).toReal * ((2 / b₀) ^ σ * r ^ σ) := le_mul_of_one_le_right h0 h1
          _ = (ν univ).toReal * (2 / b₀) ^ σ * r ^ σ := by ring
          _ ≤ C * r ^ σ := mul_le_mul_of_nonneg_right hC2 (by positivity)
  push Not at hrb
  by_cases hne : (Prod.mk x ⁻¹' (G ∩ X ×ˢ Y) ∩ pinLineTube x e r).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  obtain ⟨y₀, ⟨hy₀G, -, hy₀Y⟩, hy₀T⟩ := hne
  set ρ₀ := c₀ * r with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  set S := {w | |lineSlope p u x y₀ - lineSlope p u x w| ≤ ρ₀} with hSdef
  have hSm : MeasurableSet S := by
    have hA := (continuous_lineAlong p u).measurable
    have hB := (continuous_lineAcross p u).measurable
    refine measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub ?_)) measurable_const
    unfold lineSlope
    exact (hA.sub measurable_const).div hB
  have hsub : Prod.mk x ⁻¹' (G ∩ X ×ˢ Y) ∩ pinLineTube x e r ⊆ S ∩ Y := by
    rintro y ⟨⟨-, -, hyY⟩, hyT⟩
    refine ⟨?_, hyY⟩
    have h := lineSlope_close p hu he hb₀ hrb hxX hy₀Y hyY hy₀T hyT
    show _ ≤ ρ₀
    rw [hρ₀def, hc₀def]; convert h using 1; ring
  set c := (ENNReal.ofReal ρ₀) ^ (-σ) with hcdef
  have hcheb : c * ν' S ≤ M := by
    calc c * ν' S = ∫⁻ w, S.indicator (fun _ => c) w ∂ν' := (lintegral_indicator_const hSm c).symm
      _ ≤ ∫⁻ w, F x y₀ w ∂ν' := lintegral_mono fun w => by
          by_cases hw : w ∈ S
          · rw [indicator_of_mem hw]
            show (ENNReal.ofReal ρ₀) ^ (-σ) ≤
              (ENNReal.ofReal |lineSlope p u x y₀ - lineSlope p u x w|) ^ (-σ)
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hw) hσ.le)
          · rw [indicator_of_notMem hw]; exact zero_le
      _ = φ (x, y₀) := rfl
      _ ≤ M := hy₀G
  have hcinv : (ENNReal.ofReal ρ₀) ^ σ * c = 1 := by
    rw [hcdef, ENNReal.rpow_neg, ENNReal.mul_inv_cancel
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ₀) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hσ.le ENNReal.ofReal_ne_top)]
  calc ν (Prod.mk x ⁻¹' (G ∩ X ×ˢ Y) ∩ pinLineTube x e r) ≤ ν (S ∩ Y) := measure_mono hsub
    _ = ν' S := (Measure.restrict_apply hSm).symm
    _ = (ENNReal.ofReal ρ₀) ^ σ * (c * ν' S) := by rw [← mul_assoc, hcinv, one_mul]
    _ ≤ (ENNReal.ofReal ρ₀) ^ σ * M := by gcongr
    _ = ENNReal.ofReal (M * ρ₀ ^ σ) := by
        rw [ENNReal.ofReal_rpow_of_pos hρ₀, mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * r ^ σ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hρ₀def, Real.mul_rpow (by positivity) hr.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC1 (by positivity)

/-- **OSW Lemma 2.22.** Compactly supported finite `s`-Frostman measures `μ, ν` with `μ(ℓ) > 0` and
`ν(ℓᶜ) > 0` for a line `ℓ` have `σ`-thin tubes for every `0 < σ < s`. -/
theorem osw_lemma_222 {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ≥0}
    {Cμ Cν σ : ℝ} (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν) (hσ : 0 < σ)
    (hσs : σ < s) {R₀ : ℝ} (hμR : μ (closedBall (0 : PlanePoint) R₀)ᶜ = 0)
    (hνR : ν (closedBall (0 : PlanePoint) R₀)ᶜ = 0) {L : Set PlanePoint} (hL : IsPlaneAffineLine L)
    (hμL : 0 < μ L) (hνL : 0 < ν Lᶜ) :
    ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ) := by
  obtain ⟨p, u₀, hu₀, rfl⟩ := hL
  set u := ‖u₀‖⁻¹ • u₀ with hudef
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₀)
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hLeq : lineCarrier p u₀ = {y | lineAcross p u y = 0} := by
    rw [lineCarrier_normalize hu₀]; ext y
    rw [mem_lineCarrier_iff hu0, mem_ofPred_eq, lineAcross,
      show planeCross u (y - p) = -planeCross (y - p) u by simp only [planeCross]; ring, neg_eq_zero]
  set R := |R₀| + ‖p‖ + 1 with hRdef
  have hbd : ∀ y ∈ closedBall (0 : PlanePoint) R₀, ‖y - p‖ ≤ R - 1 := fun y hy => by
    rw [mem_closedBall, dist_zero_right] at hy
    exact (norm_sub_le y p).trans (by linarith [le_abs_self R₀])
  have hseg : 0 < μ (oswLineSeg p u R) := by
    have h : lineCarrier p u₀ ∩ closedBall 0 R₀ ⊆ oswLineSeg p u R := fun y ⟨hyL, hyB⟩ =>
      ⟨by rw [hLeq] at hyL; exact hyL, (abs_lineAlong_le p hu y).trans (by linarith [hbd y hyB])⟩
    rw [← measure_inter_conull hμR] at hμL
    exact hμL.trans_le (measure_mono h)
  have hcov : (lineCarrier p u₀)ᶜ ∩ closedBall 0 R₀ ⊆
      ⋃ k : ℕ, (oswSide p u (1 / ((k : ℝ) + 1)) R ∪ oswSide p (-u) (1 / ((k : ℝ) + 1)) R) := by
    rintro y ⟨hyL, hyB⟩
    rw [hLeq] at hyL
    have hb : lineAcross p u y ≠ 0 := hyL
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hb)
    refine mem_iUnion.2 ⟨k, ?_⟩
    have hbR : |lineAcross p u y| ≤ R := (abs_lineAcross_le p hu y).trans (by linarith [hbd y hyB])
    have haR : |lineAlong p u y| ≤ R := (abs_lineAlong_le p hu y).trans (by linarith [hbd y hyB])
    rcases le_or_gt 0 (lineAcross p u y) with h | h
    · left; rw [abs_of_nonneg h] at hk hbR; exact ⟨hk.le, hbR, haR⟩
    · right; rw [abs_of_neg h] at hk hbR
      exact ⟨by rw [lineAcross_neg]; exact hk.le, by rw [lineAcross_neg]; exact hbR,
        by rw [lineAlong_neg, abs_neg]; exact haR⟩
  have hνpos : 0 < ν ((lineCarrier p u₀)ᶜ ∩ closedBall 0 R₀) := by rwa [measure_inter_conull hνR]
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      0 < ν (oswSide p u (1 / ((k : ℝ) + 1)) R ∪ oswSide p (-u) (1 / ((k : ℝ) + 1)) R) := by
    by_contra hcon
    push Not at hcon
    exact hνpos.ne' (measure_mono_null hcov (measure_iUnion_null fun k => le_antisymm (hcon k) zero_le))
  have hb₀ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hb₀R : 1 / ((k : ℝ) + 1) ≤ R := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [abs_nonneg R₀, norm_nonneg p]
  have key : ∀ u' : PlanePoint, ‖u'‖ = 1 → 0 < μ (oswLineSeg p u' R) →
      0 < ν (oswSide p u' (1 / ((k : ℝ) + 1)) R) →
      ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
        ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
          ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ) := by
    intro u' hu' h1 h2
    obtain ⟨E, hE, -, hpos, C, hC, hb⟩ := osw_lemma_222_core hμ hν hσ hσs hu' hb₀ hb₀R h1 h2
    exact ⟨E, hE, hpos, C, hC, hb⟩
  rcases lt_or_ge 0 (ν (oswSide p u (1 / ((k : ℝ) + 1)) R)) with h | h
  · exact key u hu hseg h
  · have h' : 0 < ν (oswSide p (-u) (1 / ((k : ℝ) + 1)) R) := by
      by_contra hcon; push Not at hcon
      exact hk.ne' (measure_union_null (le_antisymm h zero_le) (le_antisymm hcon zero_le))
    exact key (-u) (by rw [norm_neg, hu]) (by rw [oswLineSeg_neg]; exact hseg) h'

end Kolmogorov.PointToSet
