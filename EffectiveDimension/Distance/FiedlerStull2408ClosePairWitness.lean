/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Theorem35
import EffectiveDimension.Distance.FrostmanTubeStrip
import EffectiveDimension.Projections.RadialOracleRetention
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Full-dimensional close pairs at a fixed pin

Fiedler–Stull (arXiv:2408.00889v2), conditions (C1)–(C4),
Lemmas 33–34 and the finite-endpoint issue in Lemma 25.

A fixed positive multiple of area in the unit disk gives the
empty-oracle grid weight domination and the radial Frostman estimate.
The target is selected anew at each precision, after fixing the pin.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Computability

noncomputable section

private def closePairArea : Measure PlanePoint :=
  ENNReal.ofReal (1 / 16 : ℝ) •
    (volume : Measure PlanePoint).restrict (Metric.closedBall 0 1)

private theorem closePairArea_ball_le (z : PlanePoint) {q : ℝ} (hq : 0 < q) :
    closePairArea (Metric.ball z q) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * q ^ 2) := by
  calc
    _ ≤ ENNReal.ofReal (1 / 16 : ℝ) *
        (volume : Measure PlanePoint) (Metric.ball z q) := by
      rw [closePairArea, Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
    _ = ENNReal.ofReal ((1 / 16 : ℝ) * (q ^ 2 * Real.pi)) := by
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hq.le,
        ← ENNReal.ofReal_mul (sq_nonneg q),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (sq_nonneg q)]

private theorem closePairArea_frostman :
    FrostmanBallBound closePairArea 2 (1 / 4) := by
  refine ⟨by norm_num, by norm_num, fun z q hq => ?_⟩
  simpa only [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, Real.rpow_two] using
    closePairArea_ball_le z hq

private theorem closePairArea_ae_mem :
    ∀ᵐ z ∂closePairArea, z ∈ Metric.closedBall (0 : PlanePoint) 1 := by
  apply mem_ae_iff.mpr
  change closePairArea (Metric.closedBall (0 : PlanePoint) 1)ᶜ = 0
  rw [closePairArea, Measure.smul_apply,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl,
    compl_inter_self, measure_empty, smul_zero]

private theorem closePairArea_ae_norm :
    ∀ᵐ z ∂closePairArea, ‖z‖ ≤ 1 := by
  filter_upwards [closePairArea_ae_mem] with z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz

private theorem closePairArea_univ_le : closePairArea univ ≤ 1 := by
  calc
    _ ≤ closePairArea (Metric.ball (0 : PlanePoint) 2) := by
      apply measure_mono_ae
      filter_upwards [closePairArea_ae_norm] with z hz
      intro _
      exact Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)^2) :=
      closePairArea_ball_le (0 : PlanePoint) (q := 2) (by norm_num)
    _ = 1 := by
      rw [show (1 / 4 : ℝ) * (2 : ℝ)^2 = 1 by norm_num, ENNReal.ofReal_one]

private theorem closePairArea_ball_pos (z : PlanePoint) {q : ℝ} (hq : 0 < q)
    (hsub : Metric.ball z q ⊆ Metric.closedBall (0 : PlanePoint) 1) :
    0 < closePairArea (Metric.ball z q) := by
  rw [closePairArea, Measure.smul_apply, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_left.mpr hsub, smul_eq_mul, EuclideanSpace.volume_ball_fin_two]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 16)).ne'
    (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hq).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'))

private theorem closePairArea_ae_dimension :
    ∀ᵐ z ∂closePairArea,
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) z).1 = 2 := by
  filter_upwards [frostman_point_dimension_ae_of_ball_bound closePairArea_frostman
    (∅ : Set ℕ)] with z hz
  have hu : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) z).2 ≤ 2 := by
    simpa using euclidean_upper_relative_dimension_le_ambient 2 (∅ : Set ℕ) z
  have hl := euclidean_lower_relative_dimension_le_upper 2 (∅ : Set ℕ) z
  exact le_antisymm (hl.trans hu) (by simpa using hz)

-- A direct application of the grid-weight retention theorem, without
-- any enlargement of the base oracle.
private theorem closePairArea_ae_retention (J : Set ℕ) :
    ∀ᵐ z ∂closePairArea, OracleRetention (∅ : Set ℕ) J z := by
  obtain ⟨C, hC, hbox⟩ := euclidean_box_precision_upper 2 (∅ : Set ℕ)
  obtain ⟨c, hgrid⟩ :=
    oracle_coarseGridCode_le_euclideanPrecisionComplexity (∅ : Set ℕ) 2
  let L : ℝ := C + 4 + |c|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let pad (r : ℕ) : ℕ := ⌈L * (Real.logb 2 ((r : ℝ) + 2) + 1)⌉₊
  have hlog (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  refine oracleRetention_ae_of_gridWeights closePairArea ∅ J pad pinnedMeasureScale ?_
    pinnedMeasureScale_mass ?_
  · intro r w
    let S : Set PlanePoint :=
      {z | rationalEuclideanVectorCode 2 (realDyadicGrid z r) = w}
    change closePairArea S ≤ _
    by_cases hS : (S ∩ Metric.closedBall (0 : PlanePoint) 1).Nonempty
    · obtain ⟨y, hyS, hyB⟩ := hS
      have hycode : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w := hyS
      have hynorm : ‖y‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyB
      have hybox (j : Fin 2) : y j ∈ Set.Icc (-1 : ℝ) 1 := by
        have h := (PiLp.norm_apply_le y j).trans hynorm
        exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
      have hk₁ := hbox y hybox r
      have hk₂ := hgrid y r
      rw [hycode] at hk₂
      have hpad := Nat.le_ceil (L * (Real.logb 2 ((r : ℝ) + 2) + 1))
      change L * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤ (pad r : ℝ) at hpad
      have hkR : (oracleComplexity (∅ : Set ℕ) w : ℝ) ≤
          2 * (r : ℝ) + (pad r : ℝ) := by
        change (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ) y
          (dyadicRadius r) : ℝ) ≤
          2 * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C at hk₁
        dsimp only [L] at hpad
        nlinarith only [hk₁, hk₂, hpad, le_abs_self c,
          mul_nonneg (abs_nonneg c) (hlog r)]
      have hkN : oracleComplexity (∅ : Set ℕ) w ≤ 2 * r + pad r := by
        exact_mod_cast hkR
      have hsub : oracleComplexity (∅ : Set ℕ) w - pad r ≤ 2 * r := by omega
      have hcover : S ⊆ Metric.ball (rationalEuclideanPoint (realDyadicGrid y r))
          (2 * dyadicRadius r) := by
        intro z hz
        have hzcode : rationalEuclideanVectorCode 2 (realDyadicGrid z r) = w := hz
        have hEq : realDyadicGrid z r = realDyadicGrid y r := by
          simpa only [rationalEuclideanVectorDecode_code] using
            congrArg (rationalEuclideanVectorDecode 2) (hzcode.trans hycode.symm)
        rw [Metric.mem_ball, ← hEq, dist_comm]
        exact (realDyadicGrid_dist_le z r).trans_lt (mul_lt_mul_of_pos_right
          ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
          (dyadicRadius_pos r))
      calc
        closePairArea S ≤
            closePairArea (Metric.ball (rationalEuclideanPoint (realDyadicGrid y r))
              (2 * dyadicRadius r)) := measure_mono hcover
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (2 * dyadicRadius r)^2) :=
          closePairArea_ball_le _ (by positivity [dyadicRadius_pos r])
        _ = (2 : ℝ≥0∞)⁻¹ ^ (2 * r) := by
          rw [show (1 / 4 : ℝ) * (2 * dyadicRadius r)^2 = (dyadicRadius r)^2 by ring,
            dyadicRadius, ← pow_mul,
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
            ENNReal.ofReal_ofNat, Nat.mul_comm r 2]
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
    · have he : S ∩ Metric.closedBall (0 : PlanePoint) 1 = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hS
      rw [closePairArea, Measure.smul_apply,
        Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet,
        he, measure_empty, smul_zero]
      exact bot_le
  · refine ⟨L + 3, by positivity, fun r => ?_⟩
    have hp : 0 ≤ L * (Real.logb 2 ((r : ℝ) + 2) + 1) :=
      mul_nonneg hL (by linarith [hlog r])
    have hc := Nat.ceil_lt_add_one hp
    change (pad r : ℝ) < L * (Real.logb 2 ((r : ℝ) + 2) + 1) + 1 at hc
    nlinarith only [hc, pinnedMeasureScale_log r, hlog r]

private theorem closePairArea_ae_direction (x : PlanePoint) (hx : ‖x‖ ≤ 1) :
    ∀ᵐ y ∂closePairArea, x ≠ y ∧ FiedlerStull2408C2 (∅ : Set ℕ) (3 / 4) x y := by
  have hneq : ∀ᵐ y ∂closePairArea, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using closePairArea_frostman.measure_singleton_eq_zero x
  have hdist : ∀ᵐ y ∂closePairArea, x ≠ y ∧ dist y x ≤ 2 := by
    filter_upwards [hneq, closePairArea_ae_norm] with y hy hnorm
    have htriangle : dist y x ≤ ‖y‖ + ‖x‖ := by
      simpa only [dist_zero_right, dist_zero_left] using dist_triangle y 0 x
    exact ⟨hy, by linarith⟩
  have htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      closePairArea (pinLineTube x e q) ≤ ENNReal.ofReal (9 * q ^ ((1 : ℝ≥0) : ℝ)) := by
    intro e he q hq
    by_cases hq₁ : q ≤ 1
    · have ht := closePairArea_frostman.pinLineTube_le (R := 1)
        (by norm_num) closePairArea_ae_norm x e he hq hq₁
      norm_num [Real.rpow_natCast, Real.rpow_one] at ht ⊢
      exact ht
    · calc
        _ ≤ closePairArea univ := measure_mono (subset_univ _)
        _ ≤ 1 := closePairArea_univ_le
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          norm_num [Real.rpow_one]
          linarith
  have hf := radialPushforward_frostman_of_pinLineTube closePairArea x
    (τ := 1) (C := 9) (M := 2) (by norm_num) (by norm_num) (by norm_num) hdist htube
  have hs : ENNReal.ofReal (3 / 4 : ℝ) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  filter_upwards [hneq, ae_pinnedRadialDirection_dimension_gt
    (oracleJoin (∅ : Set ℕ) (pointOracle x)) x hs hf] with y hne hdir
  exact ⟨hne, fiedlerStull2408C2_of_dimension_gt (by norm_num) hdir⟩

private theorem profile_le_of_ball_subset (A : Set ℕ) (x y : PlanePoint) (n m : ℕ)
    (h : Metric.ball x (dyadicRadius n) ⊆ Metric.ball y (dyadicRadius m)) :
    pinnedDistancePrecisionProfile A y m ≤ pinnedDistancePrecisionProfile A x n := by
  obtain ⟨i, hi, hk⟩ := staticPointDimensions_attained (euclideanPresentation 2) A x
    (dyadicRadius n) (dyadicRadius_pos n)
  have hj : dist ((euclideanPresentation 2).ι i) y < dyadicRadius m :=
    Metric.mem_ball.mp (h (Metric.mem_ball.mpr hi))
  have hb : precisionComplexity (euclideanPresentation 2) A y (dyadicRadius m) ≤
      (oracleNatComplexity A i : ENat) := iInf_le_of_le i (iInf_le_of_le hj le_rfl)
  have hn : precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius m) ≤
      precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius n) := by
    unfold precisionComplexityNat
    rw [hk]
    exact ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)
  unfold pinnedDistancePrecisionProfile
  exact_mod_cast hn

private theorem dyadicRadius_double_succ (n : ℕ) :
    dyadicRadius n = 2 * dyadicRadius (n + 1) := by
  simp only [dyadicRadius, pow_succ]
  ring

private theorem profile_lower_near (x y : PlanePoint) {r n : ℕ}
    (hxy : dist x y < dyadicRadius r) (hn : 1 ≤ n) (hnr : n ≤ r) :
    pinnedDistancePrecisionProfile ∅ x (n - 1) ≤ pinnedDistancePrecisionProfile ∅ y n := by
  apply profile_le_of_ball_subset ∅ y x n (n - 1)
  intro z hz
  have hzy : dist z y < dyadicRadius n := Metric.mem_ball.mp hz
  have hyx : dist y x < dyadicRadius n := by
    rw [dist_comm]
    exact hxy.trans_le (dyadicRadius_antitone hnr)
  have he := dyadicRadius_double_succ (n - 1)
  rw [show n - 1 + 1 = n by omega] at he
  apply Metric.mem_ball.mpr
  linarith only [dist_triangle z y x, hzy, hyx, he]

private theorem profile_upper_near (x y : PlanePoint) {r n : ℕ}
    (hxy : dist x y < dyadicRadius r) (hnr : n + 1 ≤ r) :
    pinnedDistancePrecisionProfile ∅ y n ≤ pinnedDistancePrecisionProfile ∅ x (n + 1) := by
  apply profile_le_of_ball_subset ∅ x y (n + 1) n
  intro z hz
  have hzx : dist z x < dyadicRadius (n + 1) := Metric.mem_ball.mp hz
  have hxy' := hxy.trans_le (dyadicRadius_antitone hnr)
  apply Metric.mem_ball.mpr
  linarith only [dist_triangle z x y, hzx, hxy', dyadicRadius_double_succ n]

/-- For the finite-endpoint issue of Fiedler–Stull (2408.00889v2),
Lemma 25, one fixed full-dimensional pin has arbitrarily close,
full-dimensional targets satisfying (C2)–(C4) at slope one half,
with the stated high finite-precision profile on the upper half
of the selected scale window. -/
theorem fiedlerStull2408_closePair_profile :
    ∃ x : PlanePoint,
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 = 2 ∧
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 2 ≤ r →
        ∃ y : PlanePoint, x ≠ y ∧ dist x y < dyadicRadius r ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1 = 2 ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2 ≤ 2 ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2 ≤ 2 ∧
          FiedlerStull2408C2 (∅ : Set ℕ) (1/2) x y ∧
          PinnedConditionC4 (∅ : Set ℕ) x y ∧
          FiedlerStull2408C4 (∅ : Set ℕ) (1/2) x y ∧
          (∀ n : ℕ, r ≤ 2*n → n ≤ r →
            (7/4 : ℝ) * n ≤ pinnedDistancePrecisionProfile ∅ y n) ∧
          pinnedDistancePrecisionProfile ∅ y (r/2) ≤ (9/8 : ℝ) * r := by
  have hpinpos : 0 < closePairArea (Metric.ball (0 : PlanePoint) (1 / 2)) :=
    closePairArea_ball_pos 0 (by norm_num) (by
      intro z hz
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by norm_num)))
  obtain ⟨x, hxball, hxlow⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpinpos.ne'
      (ae_restrict_of_ae (μ := closePairArea)
        (s := Metric.ball (0 : PlanePoint) (1 / 2)) closePairArea_ae_dimension)
  have hxnorm : ‖x‖ < 1 / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hxball
  have hxupper : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2 ≤ 2 := by
    simpa using euclidean_upper_relative_dimension_le_ambient 2 (∅ : Set ℕ) x
  have hlt : ENNReal.ofReal (15 / 8 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 := by
    rw [hxlow]
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr
      (by norm_num : (15 / 8 : ℝ) < 2)
    simpa using h
  have hup : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2 <
      ENNReal.ofReal (17 / 8 : ℝ) := by
    refine hxupper.trans_lt ?_
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 17 / 8)).mpr
      (by norm_num : (2 : ℝ) < 17 / 8)
    simpa using h
  obtain ⟨N₁, hN₁⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) (∅ : Set ℕ) x hlt
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (precisionDyadic_eventually_le_of_upperDimension_lt
    (euclideanPresentation 2) (∅ : Set ℕ) x hup)
  have hdir := closePairArea_ae_direction x (by linarith)
  have hret := closePairArea_ae_retention (oracleJoin (∅ : Set ℕ) (pointOracle x))
  refine ⟨x, hxlow, 2 * (N₁ + N₂ + 40), fun r hr hr₂ => ?_⟩
  have hrad : dyadicRadius r ≤ 1 / 4 := by
    calc
      dyadicRadius r ≤ dyadicRadius 2 := dyadicRadius_antitone hr₂
      _ = 1 / 4 := by norm_num [dyadicRadius]
  have hpos : 0 < closePairArea (Metric.ball x (dyadicRadius r)) :=
    closePairArea_ball_pos x (dyadicRadius_pos r) (by
      intro z hz
      have hzx := Metric.mem_ball.mp hz
      apply Metric.mem_closedBall.mpr
      have ht := dist_triangle z x 0
      rw [dist_zero_right x] at ht
      linarith only [ht, hzx, hxnorm, hrad])
  obtain ⟨y, hyball, hylow, ⟨hxy, hc2⟩, hyret⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (μ := closePairArea) (s := Metric.ball x (dyadicRadius r))
        (closePairArea_ae_dimension.and (hdir.and hret)))
  have hclose : dist x y < dyadicRadius r := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hyball
  have hyupper : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2 ≤ 2 := by
    simpa using euclidean_upper_relative_dimension_le_ambient 2 (∅ : Set ℕ) y
  have hc3 : PinnedConditionC4 (∅ : Set ℕ) x y := hyret
  have hdimx : ENNReal.ofReal (3 / 4 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 := by
    exact lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 15 / 8)).mpr
        (by norm_num)) hlt.le
  have hc4 := fiedlerStull2408_lemma34 (∅ : Set ℕ) x y hxy
    (σ := 1 / 2) (σ' := 3 / 4) (D := 2)
    (by norm_num) (by norm_num) (by norm_num) hdimx (by simpa using hxupper) hc2 hc3
  have hc2' : FiedlerStull2408C2 (∅ : Set ℕ) (1 / 2) x y :=
    fiedlerStull2408C2_mono hc2 (by norm_num)
  refine ⟨y, hxy, hclose, hylow, hxupper, hyupper, hc2', hc3, hc4, ?_, ?_⟩
  · intro n hn hnr
    have hn₁ : 1 ≤ n := by omega
    have hN : N₁ ≤ n - 1 := by omega
    have hlo := hN₁ (n - 1) hN
    change (15 / 8 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
      pinnedDistancePrecisionProfile ∅ x (n - 1) at hlo
    rw [Nat.cast_sub hn₁, Nat.cast_one] at hlo
    have hnlarge : (15 : ℝ) ≤ n := by exact_mod_cast (show 15 ≤ n by omega)
    have hc := profile_lower_near x y hclose hn₁ hnr
    linarith only [hlo, hnlarge, hc]
  · have hN : N₂ ≤ r / 2 + 1 := by omega
    have hm : r / 2 + 1 ≤ r := by omega
    have hh := hN₂ (r / 2 + 1) hN
    change pinnedDistancePrecisionProfile ∅ x (r / 2 + 1) ≤
      (17 / 8 : ℝ) * ((r / 2 + 1 : ℕ) : ℝ) at hh
    rw [Nat.cast_add, Nat.cast_one] at hh
    have hhalf : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show 2 * (r / 2) ≤ r by omega)
    have hrlarge : (80 : ℝ) ≤ r := by exact_mod_cast (show 80 ≤ r by omega)
    have hc := profile_upper_near x y hclose hm
    linarith only [hh, hhalf, hrlarge, hc]

end

end Kolmogorov.PointToSet
