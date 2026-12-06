/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CubeMarstrand
import EffectiveDimension.Geometry.RobustProjectionEnergy
import EffectiveDimension.Projections.ScalarProjection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexample to the printed Marstrand upper bound

O'Regan–Shmerkin–Wang, Theorem 2.8: a mixture of uniform disk measures
retains a fixed support while its finite 1-energy grows arbitrarily large.
The sphere measure in the plane is the surface measure induced by Lebesgue
measure, and scalar orthogonal projection preserves length on the projection line.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Kolmogorov.PointToSet

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (volume : Measure P)

private noncomputable def diskHalf (r : ℝ) : Measure P :=
  (ENNReal.ofReal (1 / 2) * (V (ball 0 r))⁻¹) • (V).restrict (ball 0 r)

private theorem diskVolume_pos {r : ℝ} (hr : 0 < r) : 0 < V (ball 0 r) := by
  rw [EuclideanSpace.volume_ball_fin_two]
  positivity

private theorem diskHalf_mass {r : ℝ} (hr : 0 < r) :
    diskHalf r univ = ENNReal.ofReal (1 / 2) := by
  rw [diskHalf, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    mul_assoc, ENNReal.inv_mul_cancel (diskVolume_pos hr).ne' (ne_of_lt measure_ball_lt_top),
    mul_one]

/-- The disk mixture for the counterexample to O'Regan–Shmerkin–Wang,
Theorem 2.8: half the probability lies uniformly on a disk of radius `r`,
and the other half uniformly on the unit disk. -/
noncomputable def marstrandDiskMixture (r : ℝ) : Measure P :=
  diskHalf r + diskHalf 1

private theorem mixture_prob {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (marstrandDiskMixture r) := by
  constructor
  rw [marstrandDiskMixture, Measure.add_apply, diskHalf_mass hr, diskHalf_mass one_pos]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem mixture_energy_finite {r : ℝ} (hr : 0 < r) :
    metricEnergy (marstrandDiskMixture r) 1 < ⊤ := by
  let a : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * (V (ball 0 r))⁻¹
  let b : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * (V (ball 0 1))⁻¹
  have ha : a < ⊤ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.inv_lt_top.2 (diskVolume_pos hr))
  have hb : b < ⊤ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.inv_lt_top.2 (diskVolume_pos one_pos))
  let D := (a + b) * ENNReal.ofReal Real.pi
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ha, hb⟩) ENNReal.ofReal_lt_top
  have hball (x : P) (s : ℝ) (hs : 0 < s) :
      marstrandDiskMixture r (ball x s) ≤ ENNReal.ofReal (D.toReal * s ^ (2 : ℝ)) := by
    rw [marstrandDiskMixture, Measure.add_apply]
    change a * (V).restrict (ball 0 r) (ball x s) +
        b * (V).restrict (ball 0 1) (ball x s) ≤ _
    calc
      _ ≤ a * V (ball x s) + b * V (ball x s) := by
        exact add_le_add
          (mul_le_mul' le_rfl (Measure.le_iff'.1 Measure.restrict_le_self _))
          (mul_le_mul' le_rfl (Measure.le_iff'.1 Measure.restrict_le_self _))
      _ = ENNReal.ofReal (D.toReal * s ^ (2 : ℝ)) := by
        rw [← add_mul, EuclideanSpace.volume_ball_fin_two, Real.rpow_two,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD.ne,
          ENNReal.ofReal_pow hs.le]
        unfold D
        ring
  have := mixture_prob hr
  exact (metricEnergy_le_of_prob ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) (Eventually.of_forall hball)).trans_lt
      (ENNReal.add_lt_top.2 ⟨by norm_num,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energyConst_lt_top (by norm_num))⟩)

private theorem diskHalf_ae {r : ℝ} : ∀ᵐ x ∂diskHalf r, x ∈ ball (0 : P) r := by
  rw [ae_iff]
  change diskHalf r (ball (0 : P) r)ᶜ = 0
  rw [diskHalf, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty, mul_zero]

private theorem mixture_energy_lower {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (8 * r))⁻¹ ≤ metricEnergy (marstrandDiskMixture r) 1 := by
  have hle : diskHalf r ≤ marstrandDiskMixture r := by
    rw [marstrandDiskMixture]
    exact Measure.le_iff'.2 fun s => by rw [Measure.add_apply]; exact le_self_add
  have hK (x y : P) (hx : x ∈ ball (0 : P) r) (hy : y ∈ ball (0 : P) r) :
      (ENNReal.ofReal (2 * r))⁻¹ ≤ (ENNReal.ofReal (dist x y)) ^ (-(1 : ℝ)) := by
    rw [ENNReal.rpow_neg_one]
    apply ENNReal.inv_le_inv.mpr
    apply ENNReal.ofReal_le_ofReal
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    linarith [dist_triangle x (0 : P) y, dist_comm (0 : P) y]
  have hpoint (x : P) (hx : x ∈ ball (0 : P) r) :
      (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (1 / 2) ≤
        ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-(1 : ℝ)) ∂diskHalf r := by
    rw [← diskHalf_mass hr, ← lintegral_const]
    exact lintegral_mono_ae (diskHalf_ae.mono fun y hy => hK x y hx hy)
  have hlow : (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) ≤
      metricEnergy (diskHalf r) 1 := by
    calc
      _ = ∫⁻ _ : P, (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (1 / 2) ∂diskHalf r := by
        rw [lintegral_const, diskHalf_mass hr]
      _ ≤ _ := lintegral_mono_ae (diskHalf_ae.mono hpoint)
  refine le_trans ?_ (hlow.trans (metricEnergy_mono hle 1))
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 8 * r),
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * r)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp; norm_num

private theorem mixture_support_ball (r : ℝ) :
    ball (0 : P) 1 ⊆ (marstrandDiskMixture r).support := by
  intro x hx
  apply Measure.support_mono (show diskHalf 1 ≤ marstrandDiskMixture r from by
    rw [marstrandDiskMixture]; exact Measure.le_iff'.2 fun s => by
      rw [Measure.add_apply]; exact le_add_self)
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [diskHalf, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  apply ENNReal.mul_pos_iff.2
  exact ⟨ENNReal.mul_pos (by positivity) (ENNReal.inv_ne_zero.2 (ne_of_lt measure_ball_lt_top)),
    (V).measure_pos_of_mem_nhds (inter_mem hU (isOpen_ball.mem_nhds hx))⟩

private theorem mixture_support_subset {r : ℝ} (hr : r ≤ 1) :
    (marstrandDiskMixture r).support ⊆ closedBall (0 : P) 1 := by
  apply Measure.support_subset_of_isClosed isClosed_closedBall
  have hzero {s : ℝ} (hs : s ≤ 1) : diskHalf s (closedBall (0 : P) 1)ᶜ = 0 := by
    exact mem_ae_iff.mp (diskHalf_ae.mono fun x hx => mem_closedBall.mpr ((mem_ball.mp hx).le.trans hs))
  rw [mem_ae_iff, marstrandDiskMixture, Measure.add_apply, hzero hr, hzero le_rfl, add_zero]

private theorem sphere_average_lower {r : ℝ} (hr : r ≤ 1) :
    1 ≤ ∫⁻ θ : sphere (0 : P) 1,
      volume (lutzStullProjection (θ : P) '' (marstrandDiskMixture r).support)
      ∂(V).toSphere := by
  have hp (θ : sphere (0 : P) 1) :
      volume (lutzStullProjection (θ : P) '' (marstrandDiskMixture r).support) = 2 := by
    have hθ : ‖(θ : P)‖ = 1 := by simp
    have hsub : Ioo (-1 : ℝ) 1 ⊆
        lutzStullProjection (θ : P) '' (marstrandDiskMixture r).support := by
      intro t ht
      refine ⟨t • (θ : P), mixture_support_ball r ?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs]
        exact abs_lt.2 ht
      · simp [lutzStullProjection, real_inner_smul_right, hθ]
    have hsup : lutzStullProjection (θ : P) '' (marstrandDiskMixture r).support ⊆
        Icc (-1 : ℝ) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using (mixture_support_subset hr hx)
      apply abs_le.mp
      change |inner ℝ (θ : P) x| ≤ 1
      exact (abs_real_inner_le_norm (θ : P) x).trans (by rw [hθ, one_mul]; exact hx')
    apply le_antisymm
    · calc
        _ ≤ volume (Icc (-1 : ℝ) 1) := measure_mono hsup
        _ = 2 := by norm_num [Real.volume_Icc]
    · calc
        2 = volume (Ioo (-1 : ℝ) 1) := by norm_num [Real.volume_Ioo]
        _ ≤ _ := measure_mono hsub
  calc 1 ≤ ∫⁻ _ : sphere (0 : P) 1, (2 : ℝ≥0∞) ∂(V).toSphere := by
        rw [lintegral_const, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
        have hπ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
        norm_num only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
        calc (1 : ℝ≥0∞) ≤ 2 * (2 * 1) := by norm_num
          _ ≤ _ := by gcongr
    _ ≤ _ := lintegral_mono fun θ => (hp θ).ge

/-- O'Regan–Shmerkin–Wang, Theorem 2.8, as printed, is false already in
dimension two: there is no positive constant bounding the sphere-average
projection length by that constant divided by the finite Euclidean 1-energy
of a Borel probability measure. -/
theorem not_sphereMarstrand_upper_bound :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure P, IsProbabilityMeasure μ →
      metricEnergy μ 1 < ⊤ →
      (∫⁻ θ : sphere (0 : P) 1, volume (lutzStullProjection (θ : P) '' μ.support)
        ∂(V).toSphere) ≤ ENNReal.ofReal C / metricEnergy μ 1 := by
  rintro ⟨C, hC, h⟩
  let r : ℝ := 1 / (16 * (C + 1))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_iff₀ (by positivity : 0 < 16 * (C + 1))).2 (by linarith)
  have hup := h (marstrandDiskMixture r) (mixture_prob hr) (mixture_energy_finite hr)
  have hinv : (metricEnergy (marstrandDiskMixture r) 1)⁻¹ ≤ ENNReal.ofReal (8 * r) := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr (mixture_energy_lower hr)
  have hsmall : C * (8 * r) < 1 := by
    dsimp [r]
    have hden : 0 < 16 * (C + 1) := by positivity
    rw [show C * (8 * (1 / (16 * (C + 1)))) = (8 * C) / (16 * (C + 1)) by ring]
    exact (div_lt_iff₀ hden).2 (by linarith)
  have hcontr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * (8 * r)) := by
    refine (sphere_average_lower hr1).trans (hup.trans ?_)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hC.le]
    gcongr
  rw [← ENNReal.ofReal_one] at hcontr
  exact (not_lt_of_ge hcontr) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hsmall)

end Kolmogorov.PointToSet
