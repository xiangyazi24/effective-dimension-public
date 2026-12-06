/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Angle parameterization of the optimal-oracle projection theorem -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped ENNReal Topology RealInnerProductSpace

/-- The unit vector at angle `θ` in the standard Euclidean plane. -/
noncomputable def stullProjectionAngle (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private theorem stullAngle_mem_sphere (θ : ℝ) : stullProjectionAngle θ ∈ Metric.sphere 0 1 := by
  have hs : ‖stullProjectionAngle θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith only [hs, norm_nonneg (stullProjectionAngle θ)]

private theorem stullAngle_dist_sq (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) ^ 2 =
      4 * (Real.sin ((a-b)/2)) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  have hc := Real.cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2)=a-b by ring, Real.cos_sub] at hc
  simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hc, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    Real.sin_sq_add_cos_sq ((a-b)/2)]

private theorem stullAngle_inverse_dist
    {a b : ℝ} (ha : a ∈ Set.Icc 0 Real.pi) (hb : b ∈ Set.Icc 0 Real.pi) :
    dist a b ≤ Real.pi * dist (stullProjectionAngle a) (stullProjectionAngle b) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hab : |(a-b)/2| ≤ Real.pi/2 := by
    apply abs_le.mpr
    exact ⟨by linarith [ha.1,hb.2], by linarith [hb.1,ha.2]⟩
  have hs := Real.mul_abs_le_abs_sin hab
  have hd : dist (stullProjectionAngle a) (stullProjectionAngle b) =
      2 * |Real.sin ((a-b)/2)| := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
    rw [stullAngle_dist_sq, mul_pow, sq_abs]
    norm_num
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))] at hs
  have hmul := (div_le_iff₀ hp).1 (show |a-b| / Real.pi ≤ |Real.sin ((a-b)/2)| from by
    convert hs using 1; ring)
  rw [Real.dist_eq, hd]
  nlinarith only [hmul, mul_nonneg hp.le (abs_nonneg (Real.sin ((a-b)/2)))]

private theorem stullAngle_ae_pullback {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hP : ∀ᵐ e ∂(Measure.hausdorffMeasure (1 : ℝ) : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (Metric.sphere 0 1), P e) :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Set.Icc 0 Real.pi), P (stullProjectionAngle θ) := by
  classical
  let I := Set.Icc (0:ℝ) Real.pi
  let f := stullProjectionAngle
  let S : Set ℝ := {a ∈ I | ¬ P (f a)}
  have hinj : Set.InjOn f I := by
    intro a ha b hb hf
    have hd := stullAngle_inverse_dist ha hb
    change dist a b ≤ Real.pi * dist (f a) (f b) at hd
    rw [hf, dist_self, mul_zero] at hd
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  let g := Function.invFunOn f I
  have hg : Set.LeftInvOn g f I := hinj.leftInvOn_invFunOn
  let K := Real.toNNReal Real.pi
  have hK : LipschitzOnWith K g (f '' S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [hg ha.1, hg hb.1, Real.coe_toNNReal _ Real.pi_pos.le]
    exact stullAngle_inverse_dist ha.1 hb.1
  have hnull : (Measure.hausdorffMeasure (1 : ℝ) : Measure (EuclideanSpace ℝ (Fin 2))) (f '' S) = 0 := by
    have h₀ := ae_iff.mp hP
    rw [Measure.restrict_apply' isClosed_sphere.measurableSet] at h₀
    exact measure_mono_null (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨ha.2,stullAngle_mem_sphere a⟩) h₀
  have hSimg : g '' (f '' S) = S := hg.image_image' (fun _ ha => ha.1)
  have hS : (Measure.hausdorffMeasure (1 : ℝ) : Measure ℝ) S ≤ 0 := by
    simpa [hSimg,hnull] using hK.hausdorffMeasure_image_le (d := 1) (by norm_num)
  apply ae_iff.mpr
  rw [Measure.restrict_apply' isClosed_Icc.measurableSet, ← hausdorffMeasure_real]
  have hsub : {a | ¬ P (f a)} ∩ I ⊆ S := fun _ ha => ⟨ha.2,ha.1⟩
  have hs₀ : (Measure.hausdorffMeasure (1 : ℝ) : Measure ℝ) S = 0 :=
    le_antisymm hS bot_le
  exact measure_mono_null hsub hs₀

/-- Stull's Marstrand theorem in its planar angle form, with Lebesgue
measure on `[0,π]` and scalar projection onto the oriented unit line. -/
theorem stullOptimalOraclesTheorem22 (E : Set (EuclideanSpace ℝ (Fin 2))) (A : Set ℕ)
    (hA : OptimalHausdorffOracle (euclideanPresentation 2) E A) :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Set.Icc 0 Real.pi),
      dimH ((fun z => inner ℝ (stullProjectionAngle θ) z) '' E) = min (dimH E) 1 := by
  apply stullAngle_ae_pullback (P := fun e => dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1)
  simpa using stullProjection_dimH_ae_of_optimalHausdorffOracle 0 E A hA

end Kolmogorov.PointToSet
