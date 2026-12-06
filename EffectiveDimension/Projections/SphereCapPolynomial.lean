/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereRationalChart
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! # Rational cap polynomials and their exceptional boundaries

Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.
Every strict ball test on a stereographic chart is a quadratic sign
test. A nonzero polynomial of this special form has null zero set by
one-dimensional fibres. The identically zero polynomial is handled
separately. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

noncomputable section

/-- A quadratic whose squared-coordinate coefficients are all equal. -/
def sphereChartQuadratic {R : Type*} [CommRing R] {d : ℕ}
    (A : R) (B : Fin d → R) (C : R) (u : Fin d → R) : R :=
  (∑ i, (A * (u i)^2 + B i * u i)) + C

/-- Common part of the coefficients of the chart pullback of a ball. -/
def sphereCapBase {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d+1) → R) (ρ : R) : R :=
  1 + (∑ i, (q i)^2) - ρ^2

/-- The common squared-coordinate coefficient. -/
def sphereCapSquare {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d+1) → R) (ρ : R) : R :=
  sphereCapBase q ρ - 2 * q 0

/-- The linear coefficients of the pullback. -/
def sphereCapLinear {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d+1) → R) : Fin d → R :=
  fun i => -(4 : R) * q i.succ

/-- The constant coefficient of the pullback. -/
def sphereCapConstant {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d+1) → R) (ρ : R) : R :=
  sphereCapBase q ρ + 2 * q 0

/-- Multiplying the squared-distance test by its positive
stereographic denominator gives exactly the cap polynomial. -/
theorem sphereCap_polynomial_identity (d : ℕ) (u : Fin d → ℝ)
    (q : EuclideanSpace ℝ (Fin (d+1))) (ρ : ℝ) :
    (1 + sphereChartSquare d u) *
        (dist (sphereRationalChart d u) q ^ 2 - ρ^2) =
      sphereChartQuadratic
        (sphereCapSquare (fun i => q i) ρ)
        (sphereCapLinear (fun i => q i))
        (sphereCapConstant (fun i => q i) ρ) u := by
  let e := sphereRationalChart d u
  let s := sphereChartSquare d u
  have hd : 1 + s ≠ 0 := (sphereChartDen_pos d u).ne'
  have hnorm : (∑ i : Fin (d+1), (e i)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    simp [e, sphereRationalChart_norm]
  have hdist : dist e q ^ 2 = 1 + (∑ i : Fin (d+1), (q i)^2) -
      2 * (∑ i : Fin (d+1), e i * q i) := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply]
    calc
      _ = ∑ i : Fin (d+1), ((e i)^2 + (q i)^2 - 2*(e i*q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm]
  have hinner :
      (1+s)*(∑ i : Fin (d+1), e i*q i) =
        (s-1)*q 0 + 2*(∑ i : Fin d, u i*q i.succ) := by
    rw [Fin.sum_univ_succ, mul_add]
    have h₀ : (1+s)*(e 0*q 0) = (s-1)*q 0 := by
      change (1+s)*(sphereRationalChart d u 0*q 0) = _
      rw [sphereRationalChart_zero]
      change (1+s)*((s-1)/(1+s)*q 0) = _
      field_simp [hd]
    rw [h₀, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (1+s)*(sphereRationalChart d u i.succ*q i.succ) = _
    rw [sphereRationalChart_succ]
    change (1+s)*(2*u i/(1+s)*q i.succ) = _
    field_simp [hd]
  have hpoly :
      sphereChartQuadratic (sphereCapSquare (fun i => q i) ρ)
        (sphereCapLinear (fun i => q i))
        (sphereCapConstant (fun i => q i) ρ) u =
      (sphereCapBase (fun i => q i) ρ - 2*q 0)*s -
        4*(∑ i : Fin d, u i*q i.succ) +
        (sphereCapBase (fun i => q i) ρ + 2*q 0) := by
    unfold sphereChartQuadratic sphereCapSquare sphereCapLinear sphereCapConstant
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (sphereCapBase (fun i => q i) ρ - 2*q 0)*s +
      (∑ i : Fin d, -(4 : ℝ)*q i.succ*u i) +
        (sphereCapBase (fun i => q i) ρ + 2*q 0) = _
    have hB : (∑ i : Fin d, -(4 : ℝ)*q i.succ*u i) =
        -(4 : ℝ)*(∑ i : Fin d, u i*q i.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hB]
    ring
  change (1+s)*(dist e q ^ 2 - ρ^2) = _
  rw [hdist, hpoly]
  calc
    _ = (1+s)*sphereCapBase (fun i => q i) ρ -
          2*((1+s)*(∑ i : Fin (d+1), e i*q i)) := by
      unfold sphereCapBase
      ring
    _ = _ := by rw [hinner]; ring

/-- Strict ball membership is the strict negative sign of the
rational cap polynomial; a zero polynomial gives no membership. -/
theorem sphereCap_ball_iff (d : ℕ) (u : Fin d → ℝ)
    (q : EuclideanSpace ℝ (Fin (d+1))) (ρ : ℝ) (hρ : 0 < ρ) :
    sphereRationalChart d u ∈ Metric.ball q ρ ↔
      sphereChartQuadratic (sphereCapSquare (fun i => q i) ρ)
        (sphereCapLinear (fun i => q i))
        (sphereCapConstant (fun i => q i) ρ) u < 0 := by
  rw [Metric.mem_ball, ← sphereCap_polynomial_identity]
  have hp := sphereChartDen_pos d u
  have hn : 0 ≤ dist (sphereRationalChart d u) q := dist_nonneg
  constructor
  · intro h
    have hs : dist (sphereRationalChart d u) q ^ 2 < ρ^2 := by
      nlinarith only [h, hn, hρ,
        mul_pos (sub_pos.mpr h)
          (show 0 < ρ + dist (sphereRationalChart d u) q by linarith)]
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hs)
  · intro h
    have hs : dist (sphereRationalChart d u) q ^ 2 - ρ^2 < 0 := by
      by_contra! hg
      exact (not_lt_of_ge (mul_nonneg hp.le hg)) h
    by_contra! hg
    have hm := mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ dist (sphereRationalChart d u) q + ρ by linarith)
    nlinarith only [hs, hm]

private theorem sphereQuadratic_one_variable_null (A B C : ℝ)
    (h : A ≠ 0 ∨ B ≠ 0) :
    volume {t : ℝ | A*t^2+B*t+C = 0} = 0 := by
  by_cases hA : A = 0
  · have hB := h.resolve_left (not_not.mpr hA)
    have hsub : {t : ℝ | A*t^2+B*t+C = 0} ⊆ {(-C)/B} := by
      intro t ht
      change A*t^2+B*t+C = 0 at ht
      change t = (-C)/B
      apply (eq_div_iff hB).mpr
      rw [hA, zero_mul, zero_add] at ht
      linarith only [ht]
    exact measure_mono_null hsub (measure_singleton _)
  · by_cases hex : ∃ t : ℝ, A*t^2+B*t+C = 0
    · obtain ⟨r, hr⟩ := hex
      let s := -B/A-r
      have hsub : {t : ℝ | A*t^2+B*t+C = 0} ⊆ {r} ∪ {s} := by
        intro t ht
        change A*t^2+B*t+C = 0 at ht
        have hf : (t-r)*(A*(t+r)+B) = 0 := by
          linear_combination ht - hr
        rcases mul_eq_zero.mp hf with he | he
        · exact Or.inl (sub_eq_zero.mp he)
        · apply Or.inr
          change t = -B/A-r
          have he' : t+r = -B/A := by
            apply (eq_div_iff hA).mpr
            linarith only [he]
          linarith only [he']
      apply measure_mono_null hsub
      exact measure_union_null (measure_singleton _) (measure_singleton _)
    · have he : {t : ℝ | A*t^2+B*t+C = 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hex ⟨t, ht⟩
      rw [he, measure_empty]

private theorem sphereQuadratic_shifted_variable_null (A B C a : ℝ)
    (h : A ≠ 0 ∨ B ≠ 0) :
    volume {t : ℝ | A*(t+a)^2+B*(t+a)+C = 0} = 0 := by
  have he : {t : ℝ | A*(t+a)^2+B*(t+a)+C = 0} =
      {t : ℝ | A*t^2+(2*A*a+B)*t+(A*a^2+B*a+C) = 0} := by
    ext t
    have h' : A*(t+a)^2+B*(t+a)+C =
        A*t^2+(2*A*a+B)*t+(A*a^2+B*a+C) := by ring
    change A*(t+a)^2+B*(t+a)+C = 0 ↔
      A*t^2+(2*A*a+B)*t+(A*a^2+B*a+C) = 0
    rw [h']
  rw [he]
  apply sphereQuadratic_one_variable_null
  rcases h with hA | hB
  · exact Or.inl hA
  · by_cases hA : A = 0
    · exact Or.inr (by simpa [hA] using hB)
    · exact Or.inl hA

/-- The zero set of any nonzero quadratic of the chart form has
Lebesgue measure zero, also after translating its coordinates. -/
theorem sphereQuadratic_volume_null (d : ℕ) (hd : 0 < d)
    (A C : ℝ) (B a : Fin d → ℝ)
    (h : A ≠ 0 ∨ (∃ i, B i ≠ 0) ∨ C ≠ 0) :
    volume {t : Fin d → ℝ |
      sphereChartQuadratic A B C (fun i => t i+a i) = 0} = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  by_cases hex : ∃ i : Fin (k+1), A ≠ 0 ∨ B i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    let D (v : Fin k → ℝ) : ℝ :=
      (∑ j : Fin k, (A*(v j+a (i.succAbove j))^2 +
        B (i.succAbove j)*(v j+a (i.succAbove j))))+C
    let T : Set (ℝ × (Fin k → ℝ)) :=
      {p | A*(p.1+a i)^2+B i*(p.1+a i)+D p.2 = 0}
    have hmeas : MeasurableSet T := by
      apply IsClosed.measurableSet
      apply isClosed_eq
      · dsimp [D]
        fun_prop
      · exact continuous_const
    have hsec (v : Fin k → ℝ) :
        (volume : Measure ℝ) ((fun x : ℝ => (x,v)) ⁻¹' T) = 0 :=
      sphereQuadratic_shifted_variable_null A (B i) (D v) (a i) hi
    have hT : ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) T = 0 := by
      rw [Measure.prod_apply_symm hmeas]
      simp_rw [hsec]
      simp
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
    have hmap : (volume : Measure (Fin (k+1) → ℝ)).map E =
        (volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).map_eq
    have hpre : E ⁻¹' T =
        {t : Fin (k+1) → ℝ | sphereChartQuadratic A B C (fun j => t j+a j) = 0} := by
      ext t
      change A*(t i+a i)^2+B i*(t i+a i)+D (fun j => t (i.succAbove j)) = 0 ↔
        sphereChartQuadratic A B C (fun j => t j+a j) = 0
      unfold sphereChartQuadratic D
      rw [Fin.sum_univ_succAbove
        (fun j => A*(t j+a j)^2+B j*(t j+a j)) i]
      rw [add_assoc _ _ C]
    rw [← hpre, ← Measure.map_apply E.measurable hmeas, hmap]
    exact hT
  · have hA : A = 0 := by
      by_contra ha
      exact hex ⟨0, Or.inl ha⟩
    have hB (i : Fin (k+1)) : B i = 0 := by
      by_contra hb
      exact hex ⟨i, Or.inr hb⟩
    have hC : C ≠ 0 := by
      rcases h with ha | ⟨i, hb⟩ | hc
      · exact (ha hA).elim
      · exact (hb (hB i)).elim
      · exact hc
    simp [sphereChartQuadratic, hA, hB, hC]

/-- A cap boundary has zero chart-law mass unless its polynomial
is identically zero. In the latter case the strict ball test
is false on the entire chart. -/
theorem sphereChartLaw_capBoundary_null (d : ℕ) (hd : 0 < d)
    (a : Fin d → ℤ) (q : EuclideanSpace ℝ (Fin (d+1))) (ρ : ℝ)
    (h : sphereCapSquare (fun i => q i) ρ ≠ 0 ∨
      (∃ i, sphereCapLinear (fun i => q i) i ≠ 0) ∨
      sphereCapConstant (fun i => q i) ρ ≠ 0) :
    sphereChartLaw d a {e | dist e q = ρ} = 0 := by
  let A := sphereCapSquare (fun i => q i) ρ
  let B := sphereCapLinear (fun i => q i)
  let C := sphereCapConstant (fun i => q i) ρ
  let Z : Set (Fin d → ℝ) :=
    {t | sphereChartQuadratic A B C (fun i => t i+(a i : ℝ)) = 0}
  have hz : volume Z = 0 := sphereQuadratic_volume_null d hd A C B
    (fun i => (a i : ℝ)) h
  have hμ : sphereParameterMeasure d Z = 0 := by
    rw [sphereParameterMeasure, Measure.restrict_apply' (sphereParameterCube_measurable d)]
    exact measure_mono_null Set.inter_subset_left hz
  have hmeas : MeasurableSet {e : EuclideanSpace ℝ (Fin (d+1)) | dist e q = ρ} :=
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
  rw [sphereChartLaw, Measure.map_apply
    (sphereTranslatedChart_differentiable d a).continuous.measurable hmeas]
  apply measure_mono_null _ hμ
  intro t ht
  change dist (sphereRationalChart d (fun i => t i+(a i : ℝ))) q = ρ at ht
  change sphereChartQuadratic A B C (fun i => t i+(a i : ℝ)) = 0
  rw [show sphereChartQuadratic A B C (fun i => t i+(a i : ℝ)) =
      (1+sphereChartSquare d (fun i => t i+(a i : ℝ))) *
      (dist (sphereRationalChart d (fun i => t i+(a i : ℝ))) q ^ 2 - ρ^2)
      from (sphereCap_polynomial_identity d _ q ρ).symm, ht, sub_self, mul_zero]

end

end Kolmogorov.PointToSet
