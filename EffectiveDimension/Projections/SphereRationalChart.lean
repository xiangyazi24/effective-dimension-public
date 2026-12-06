/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionAveragedMass
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # Rational stereographic parametrization and surface-null sets

Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.
The source of the sampling measure is Lebesgue measure on a unit cube
in the ordinary finite product of real lines. No surface density is
needed. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Squared Euclidean coordinate length of a parameter vector. -/
def sphereChartSquare (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ i, (u i)^2

/-- The denominator of stereographic projection is strictly positive. -/
theorem sphereChartDen_pos (d : ℕ) (u : Fin d → ℝ) :
    0 < 1 + sphereChartSquare d u :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Inverse stereographic projection with the exceptional pole in coordinate zero. -/
def sphereRationalChart (d : ℕ) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d+1)) :=
  WithLp.toLp 2 (Fin.cons
    ((sphereChartSquare d u - 1) / (1 + sphereChartSquare d u))
    (fun i => 2 * u i / (1 + sphereChartSquare d u)))

/-- The pole coordinate of inverse stereographic projection. -/
@[simp] theorem sphereRationalChart_zero (d : ℕ) (u : Fin d → ℝ) :
    sphereRationalChart d u 0 =
      (sphereChartSquare d u - 1) / (1 + sphereChartSquare d u) := by
  simp [sphereRationalChart]

/-- The other coordinates of inverse stereographic projection. -/
@[simp] theorem sphereRationalChart_succ (d : ℕ) (u : Fin d → ℝ) (i : Fin d) :
    sphereRationalChart d u i.succ = 2 * u i / (1 + sphereChartSquare d u) := by
  simp [sphereRationalChart]

/-- The parametrization has unit norm. -/
theorem sphereRationalChart_norm (d : ℕ) (u : Fin d → ℝ) :
    ‖sphereRationalChart d u‖ = 1 := by
  have hden := (sphereChartDen_pos d u).ne'
  have hs : ‖sphereRationalChart d u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [sphereRationalChart_zero, sphereRationalChart_succ]
    have ht :
        (∑ i : Fin d, (2 * u i / (1 + sphereChartSquare d u)) ^ 2) =
          (4 / (1 + sphereChartSquare d u)^2) * sphereChartSquare d u := by
      unfold sphereChartSquare
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow]
      ring
    rw [ht]
    field_simp [hden]
    ring
  nlinarith only [hs, norm_nonneg (sphereRationalChart d u)]

/-- Every unit vector with pole coordinate different from one is in
the range of the rational chart. -/
theorem sphereRationalChart_surj_off_pole (d : ℕ)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (h0 : e 0 ≠ 1) :
    ∃ u : Fin d → ℝ, sphereRationalChart d u = e := by
  let u : Fin d → ℝ := fun i => e i.succ / (1 - e 0)
  have hden : 1 - e 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  have hn := EuclideanSpace.real_norm_sq_eq e
  rw [he, one_pow, Fin.sum_univ_succ] at hn
  have hs : sphereChartSquare d u = (1 + e 0) / (1 - e 0) := by
    calc
      sphereChartSquare d u =
          (∑ i : Fin d, (e i.succ)^2) / (1 - e 0)^2 := by
        unfold sphereChartSquare u
        simp_rw [div_pow]
        rw [Finset.sum_div]
      _ = (1 - (e 0)^2) / (1 - e 0)^2 := by
        congr 1
        linarith only [hn]
      _ = (1 + e 0) / (1 - e 0) := by
        field_simp [hden]
        ring
  have hD : 1 + sphereChartSquare d u = 2 / (1 - e 0) := by
    rw [hs]
    field_simp [hden]
    ring
  refine ⟨u, ?_⟩
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [sphereRationalChart_zero, hD, hs]
    field_simp [hden]
    ring
  · rw [sphereRationalChart_succ, hD]
    dsimp [u]
    field_simp [hden]

/-- The only unit vector with pole coordinate one is the north pole. -/
theorem sphereRationalChart_pole_unique (d : ℕ)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (h0 : e 0 = 1) :
    e = WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun _ : Fin d => 0)) := by
  have hs := EuclideanSpace.real_norm_sq_eq e
  rw [he, one_pow, Fin.sum_univ_succ, h0, one_pow] at hs
  have hz : (∑ i : Fin d, (e i.succ)^2) = 0 := by linarith only [hs]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using h0
  · have hk : (e k.succ)^2 ≤ ∑ j : Fin d, (e j.succ)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (e j.succ)) (Finset.mem_univ k)
    rw [hz] at hk
    have h : e k.succ = 0 := by nlinarith only [hk]
    simpa using h

/-- Inverse stereographic projection is differentiable on the entire
parameter space. -/
theorem sphereRationalChart_differentiable (d : ℕ) :
    Differentiable ℝ (sphereRationalChart d) := by
  have hs : Differentiable ℝ (sphereChartSquare d) := by
    unfold sphereChartSquare
    fun_prop
  have hd : Differentiable ℝ (fun u : Fin d → ℝ => 1 + sphereChartSquare d u) :=
    (differentiable_const _).add hs
  have hn : ∀ u, 1 + sphereChartSquare d u ≠ 0 :=
    fun u => (sphereChartDen_pos d u).ne'
  have hc : Differentiable ℝ (fun u : Fin d → ℝ =>
      (Fin.cons (α := fun _ : Fin (d+1) => ℝ)
        ((sphereChartSquare d u - 1) / (1 + sphereChartSquare d u))
        (fun i => 2 * u i / (1 + sphereChartSquare d u)) : Fin (d+1) → ℝ)) := by
    apply differentiable_pi.mpr
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
      have h1 : Differentiable ℝ (fun u : Fin d → ℝ => sphereChartSquare d u - 1) :=
        hs.sub (differentiable_const _)
      convert h1.mul (hd.inv hn) using 1
      funext u
      exact div_eq_mul_inv _ _
    · simp only [Fin.cons_succ]
      have h1 : Differentiable ℝ (fun u : Fin d → ℝ => 2 * u k) :=
        (differentiable_const _).mul (differentiable_apply k)
      convert h1.mul (hd.inv hn) using 1
      funext u
      exact div_eq_mul_inv _ _
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (d+1) => ℝ)).symm.differentiable.comp hc)

/-- The chart translated by an integer vector. -/
def sphereTranslatedChart (d : ℕ) (a : Fin d → ℤ) (t : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d+1)) :=
  sphereRationalChart d (fun i => t i + (a i : ℝ))

/-- Translated rational charts are everywhere differentiable. -/
theorem sphereTranslatedChart_differentiable (d : ℕ) (a : Fin d → ℤ) :
    Differentiable ℝ (sphereTranslatedChart d a) :=
  (sphereRationalChart_differentiable d).comp
    (differentiable_pi.mpr fun i => (differentiable_apply i).add_const _)

/-- The coordinatewise half-open unit cube. -/
def sphereParameterCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

/-- The parameter cube is measurable. -/
theorem sphereParameterCube_measurable (d : ℕ) :
    MeasurableSet (sphereParameterCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

/-- Lebesgue probability on the parameter cube. -/
def sphereParameterMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (sphereParameterCube d)

/-- The cube has unit mass. -/
theorem sphereParameterMeasure_univ (d : ℕ) :
    sphereParameterMeasure d univ = 1 := by
  rw [sphereParameterMeasure, Measure.restrict_apply_univ, sphereParameterCube,
    Real.volume_pi_Ico]
  simp

instance sphereParameterMeasure_probability (d : ℕ) :
    IsProbabilityMeasure (sphereParameterMeasure d) :=
  ⟨sphereParameterMeasure_univ d⟩

/-- The translated stereographic image of Lebesgue probability. -/
def sphereChartLaw (d : ℕ) (a : Fin d → ℤ) :
    Measure (EuclideanSpace ℝ (Fin (d+1))) :=
  (sphereParameterMeasure d).map (sphereTranslatedChart d a)

/-- Each law has mass one. -/
theorem sphereChartLaw_univ (d : ℕ) (a : Fin d → ℤ) :
    sphereChartLaw d a univ = 1 := by
  rw [sphereChartLaw, Measure.map_apply
    (sphereTranslatedChart_differentiable d a).continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, sphereParameterMeasure_univ]

/-- An enumerable family of all integer translates of the chart. -/
def sphereChartLawAt (d i : ℕ) : Measure (EuclideanSpace ℝ (Fin (d+1))) :=
  sphereChartLaw d ((Encodable.decode (α := Fin d → ℤ) i).getD 0)

/-- The enumerated chart laws are probability measures. -/
theorem sphereChartLawAt_univ (d i : ℕ) :
    sphereChartLawAt d i univ = 1 :=
  sphereChartLaw_univ d _

/-- A null set for a chart law has a Hausdorff-null image from that
chart's parameter cube, even if the target set is not measurable. -/
theorem sphereChartLaw_null_image (d : ℕ) (a : Fin d → ℤ)
    (S : Set (EuclideanSpace ℝ (Fin (d+1))))
    (h : sphereChartLaw d a S = 0) :
    Measure.hausdorffMeasure (d : ℝ)
      (sphereTranslatedChart d a '' ((sphereTranslatedChart d a ⁻¹' S) ∩
        sphereParameterCube d)) = 0 := by
  have hz := Measure.preimage_null_of_map_null
    (μ := sphereParameterMeasure d)
    (sphereTranslatedChart_differentiable d a).continuous.measurable.aemeasurable h
  rw [sphereParameterMeasure, Measure.restrict_apply' (sphereParameterCube_measurable d)] at hz
  have hdim : (Measure.hausdorffMeasure (d : ℝ) :
      Measure (Fin d → ℝ)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin d))
  apply (sphereTranslatedChart_differentiable d a).differentiableOn.hausdorffMeasure_image_eq_zero
    (𝕜 := ℝ) (Nat.cast_nonneg d)
  rw [hdim]
  exact hz

/-- The countably many chart laws jointly dominate spherical Hausdorff
measure in the null-set sense required by Theorem 4.4. -/
theorem sphereChartLawAt_jointNull (d : ℕ) (hd : 0 < d)
    (S : Set (EuclideanSpace ℝ (Fin (d+1))))
    (h : ∀ i, sphereChartLawAt d i S = 0) :
    directionSurfaceMeasure (d+1) S = 0 := by
  classical
  let north : EuclideanSpace ℝ (Fin (d+1)) :=
    WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun _ : Fin d => 0))
  let a (i : ℕ) : Fin d → ℤ := (Encodable.decode (α := Fin d → ℤ) i).getD 0
  let T (i : ℕ) := sphereTranslatedChart d (a i) ''
      ((sphereTranslatedChart d (a i) ⁻¹' S) ∩ sphereParameterCube d)
  have hT (i : ℕ) : Measure.hausdorffMeasure (d : ℝ) (T i) = 0 :=
    sphereChartLaw_null_image d (a i) S (h i)
  have hN : Measure.hausdorffMeasure (d : ℝ) ({north} :
      Set (EuclideanSpace ℝ (Fin (d+1)))) = 0 := by
    have : NullSingletonClass (Measure.hausdorffMeasure (d : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (d+1)))) :=
      Measure.nullSingletonClass_hausdorff _ (by exact_mod_cast hd)
    exact measure_singleton north
  have hcover : S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 ⊆
      {north} ∪ ⋃ i : ℕ, T i := by
    intro e he
    have hnorm : ‖e‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using he.2
    by_cases h0 : e 0 = 1
    · exact Or.inl (sphereRationalChart_pole_unique d e hnorm h0)
    · obtain ⟨u, hu⟩ := sphereRationalChart_surj_off_pole d e hnorm h0
      let b : Fin d → ℤ := fun k => ⌊u k⌋
      let t : Fin d → ℝ := fun k => u k - (b k : ℝ)
      have ht : t ∈ sphereParameterCube d := by
        intro k _
        change 0 ≤ u k - (⌊u k⌋ : ℤ) ∧ u k - (⌊u k⌋ : ℤ) < 1
        constructor
        · linarith only [Int.floor_le (u k)]
        · linarith only [Int.lt_floor_add_one (u k)]
      have hab : a (Encodable.encode b) = b := by
        simp [a, Encodable.encodek]
      have hsum : (fun k => t k + (b k : ℝ)) = u := by
        funext k
        dsimp [t]
        ring
      have hf : sphereTranslatedChart d b t = e := by
        unfold sphereTranslatedChart
        rw [hsum, hu]
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨Encodable.encode b, ?_⟩
      dsimp only [T]
      rw [hab]
      exact ⟨t, ⟨by change sphereTranslatedChart d b t ∈ S; rw [hf]; exact he.1, ht⟩, hf⟩
  have hz : Measure.hausdorffMeasure (d : ℝ)
      ({north} ∪ ⋃ i : ℕ, T i) = 0 := by
    exact measure_union_null hN (measure_iUnion_null hT)
  unfold directionSurfaceMeasure
  simp only [Nat.add_sub_cancel, NNReal.coe_natCast]
  rw [Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
  exact measure_mono_null hcover hz

end

end Kolmogorov.PointToSet
