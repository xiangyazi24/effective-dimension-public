/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.PointsOnLinesPrecision
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Line.ConditionalProjection
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.Line.ConditionalDimension
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower dimension of points on lines

For a line with parameters (a,b) in slope/intercept order, the point
(x,a*x+b) has oracle-relative lower dimension at least its conditional
abscissa dimension plus the minimum of the parameter dimension and the
abscissa dimension relative to the parameter oracle.

The coordinates (x,a,b), the output/condition precision order, and the
positive dyadic precision convention are supplied by the line modules.

Reference: N. Lutz and D. M. Stull, Bounding the dimension of points
on a line, Information and Computation 275 (2020), Section 3,
proof of Theorem 1.1.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- The lower oracle dimension of a Euclidean point is the lower
limit of its natural precision costs divided by positive dyadic
precision. Lutz–Stull (2020), Section 3, precision normalization. -/
theorem staticPointDimension_dyadic_succ_liminf
    (n : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).1 =
      liminf (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
          ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation n) A z).1 =
        liminf (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n) A z
            (dyadicRadius k)) atTop :=
    dimension_along_scales (euclideanPresentation n) A z dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  calc
    (staticPointDimensions (euclideanPresentation n) A z).1 =
        liminf (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n) A z
            (dyadicRadius k)) atTop := hscales
    _ = liminf (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n) A z
            (dyadicRadius (k + 1))) atTop :=
      (liminf_nat_add
        (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n) A z
            (dyadicRadius k)) 1).symm
    _ = liminf (fun k : ℕ =>
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (k + 1)) : ℝ≥0∞) /
            ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
      congr 1
      funext k
      rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation n) A z (k + 1) (by omega)]
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos k
      rw [ENNReal.ofReal_div_of_pos hk]
      simp only [ENNReal.ofReal_natCast]

/-- A real number below a static lower dimension supplies an
eventual lower linear bound, extended to all precision levels by
a constant. Lutz–Stull (2020), Section 3, dimension liminf step. -/
theorem staticPointDimension_linear_lower
    (n : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (d : ℝ) (hd : 0 ≤ d)
    (hbound : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation n) A z).1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ,
      (d - ε) * (k : ℝ) - C ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius k) : ℝ) := by
  have hlim :
      ENNReal.ofReal d ≤
        liminf (fun k : ℕ =>
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (k + 1)) : ℝ≥0∞) /
              ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
    rw [← staticPointDimension_dyadic_succ_liminf n A z]
    exact hbound
  obtain ⟨C, hC⟩ :=
    natural_cost_linear_lower_of_liminf
      (fun k : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)))
      (ENNReal.ofReal d) ENNReal.ofReal_ne_top hlim ε hε
  refine ⟨max C 0 + |d - ε|, ?_⟩
  intro k
  cases k with
  | zero =>
      have hnonneg : 0 ≤ max C 0 + |d - ε| :=
        add_nonneg (le_max_right _ _) (abs_nonneg _)
      have hcost : (0 : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius 0) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero, mul_zero, zero_sub]
      linarith only [hnonneg, hcost]
  | succ k =>
      have hk := hC k
      rw [ENNReal.toReal_ofReal hd] at hk
      have hmax : C ≤ max C 0 := le_max_left _ _
      have habs : d - ε ≤ |d - ε| := le_abs_self _
      simp only [Nat.cast_succ]
      linarith only [hk, hmax, habs]

/-- The logarithm of the dyadic precision is negligible relative
to the precision itself. Lutz–Stull (2020), Section 3,
logarithmic coding overhead. -/
private theorem logarithm_over_precision_tendsto_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtwo : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- A fixed logarithmic description overhead divided by precision
tends to zero. Lutz–Stull (2020), Section 3, error terms. -/
private theorem logarithmic_cost_div_tendsto_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have h :
      Tendsto (fun r : ℕ =>
        (C / Real.log 2) *
          (Real.log ((r : ℝ) + 2) / (r : ℝ)) +
            c / (r : ℝ))
        atTop (𝓝 ((C / Real.log 2) * 0 + 0)) :=
    (logarithm_over_precision_tendsto_zero.const_mul (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

/-- The positive-precision logarithmic error has zero extended-real
limit after division by the precision.
Lutz–Stull (2020), Theorem 1.1, liminf calculation. -/
private theorem logarithmic_cost_dyadic_succ_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + C) /
          ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hnat :
      Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hreal :
      Tendsto (fun n : ℕ =>
        (C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + C) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (logarithmic_cost_div_tendsto_zero C C).comp hnat
  simpa using ENNReal.tendsto_ofReal hreal

/-- Dividing a precision-complexity inequality by a positive
integer precision gives an inequality of extended-real rates,
including signed logarithmic slack.
Lutz–Stull (2020), Section 3, liminf normalization. -/
private theorem conditional_precision_cost_div_le
    (K P r : ℕ) (η ρ C : ℝ)
    (hr : 0 < r) (hη : 0 ≤ η)
    (hcost :
      η * (r : ℝ) + (K : ℝ) ≤
        (P : ℝ) + ρ * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C) :
    ENNReal.ofReal η + (K : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (r : ℝ≥0∞) + ENNReal.ofReal ρ +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ) / (r : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hdiv :
      η + (K : ℝ) / (r : ℝ) ≤
        ((P : ℝ) / (r : ℝ) + ρ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
    calc
      η + (K : ℝ) / (r : ℝ) =
          (η * (r : ℝ) + (K : ℝ)) / (r : ℝ) := by
        field_simp
      _ ≤ ((P : ℝ) + ρ * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) :=
        div_le_div_of_nonneg_right hcost hrpos.le
      _ = ((P : ℝ) / (r : ℝ) + ρ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
        field_simp
        ring
  have hleft :
      ENNReal.ofReal (η + (K : ℝ) / (r : ℝ)) =
        ENNReal.ofReal η + (K : ℝ≥0∞) / (r : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add hη hKnonneg,
      ENNReal.ofReal_div_of_pos hrpos]
    simp only [ENNReal.ofReal_natCast]
  have hright :
      ENNReal.ofReal
          (((P : ℝ) / (r : ℝ) + ρ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) ≤
        (P : ℝ≥0∞) / (r : ℝ≥0∞) + ENNReal.ofReal ρ +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal ((P : ℝ) / (r : ℝ) + ρ) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) :=
        ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal ((P : ℝ) / (r : ℝ)) +
          ENNReal.ofReal ρ) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) :=
        add_le_add ENNReal.ofReal_add_le le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hrpos]
        simp only [ENNReal.ofReal_natCast]
  calc
    ENNReal.ofReal η + (K : ℝ≥0∞) / (r : ℝ≥0∞) =
        ENNReal.ofReal (η + (K : ℝ) / (r : ℝ)) := hleft.symm
    _ ≤ ENNReal.ofReal
        (((P : ℝ) / (r : ℝ) + ρ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ _ := hright

/-- A uniform precision inequality implies the corresponding
lower-dimension inequality after letting the positive dyadic
precision tend to infinity. Lutz–Stull (2020), Theorem 1.1,
final liminf step of Lemma 3.1. -/
theorem liminf_lower_of_precision_inequality
    (A : Set ℕ) (a b x η ρ C : ℝ) (R : ℕ)
    (hη : 0 ≤ η) (_hρ : 0 ≤ ρ)
    (hcost : ∀ r : ℕ, R ≤ r →
      η * (r : ℝ) +
        (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius r) : ℝ) +
          ρ * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C) :
    ENNReal.ofReal η +
        conditionalPointDimension A (euclideanOne x) (lineParameters a b) ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 + ENNReal.ofReal ρ := by
  have hterms : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal η +
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b)
          (n + 1) (n + 1) : ℝ≥0∞) /
          ((n + 1 : ℕ) : ℝ≥0∞) ≤
        ((precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) : ℕ) : ℝ≥0∞) /
          ((n + 1 : ℕ) : ℝ≥0∞) + ENNReal.ofReal ρ +
        ENNReal.ofReal
          ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + C) /
            ((n + 1 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop R] with n hn
    exact conditional_precision_cost_div_le
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) A
        (euclideanOne x) (lineParameters a b) (n + 1) (n + 1))
      (precisionComplexityNat (euclideanPresentation 2) A
        (linePoint a b x) (dyadicRadius (n + 1)))
      (n + 1) η ρ C (by omega) hη
      (hcost (n + 1) (by omega))
  have hlog :=
    logarithmic_cost_dyadic_succ_tendsto_zero C
  have hcpd :
      conditionalPointDimension A (euclideanOne x) (lineParameters a b) =
        liminf (fun n : ℕ =>
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
            (euclideanOne x) (lineParameters a b)
            (n + 1) (n + 1) : ℝ≥0∞) /
              ((n + 1 : ℕ) : ℝ≥0∞)) atTop := by
    simp only [conditionalPointDimension, Nat.cast_add, Nat.cast_one]
  calc
    ENNReal.ofReal η +
      conditionalPointDimension A (euclideanOne x) (lineParameters a b) =
        liminf (fun n : ℕ =>
          ENNReal.ofReal η +
            (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
              (euclideanOne x) (lineParameters a b)
              (n + 1) (n + 1) : ℝ≥0∞) /
                ((n + 1 : ℕ) : ℝ≥0∞)) atTop := by
      rw [hcpd]
      exact (liminf_const_add atTop
        (fun n : ℕ =>
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
            (euclideanOne x) (lineParameters a b)
            (n + 1) (n + 1) : ℝ≥0∞) /
              ((n + 1 : ℕ) : ℝ≥0∞))
        (ENNReal.ofReal η)
        (by isBoundedDefault) (by isBoundedDefault)).symm
    _ ≤ liminf (fun n : ℕ =>
        (((precisionComplexityNat (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius (n + 1)) : ℕ) : ℝ≥0∞) /
              ((n + 1 : ℕ) : ℝ≥0∞) + ENNReal.ofReal ρ) +
          ENNReal.ofReal
            ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + C) /
              ((n + 1 : ℕ) : ℝ))) atTop := by
      exact liminf_le_liminf hterms
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun n : ℕ =>
        ((precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) : ℝ≥0∞) /
            ((n + 1 : ℕ) : ℝ≥0∞)) + ENNReal.ofReal ρ) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero hlog _
    _ = (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 + ENNReal.ofReal ρ := by
      rw [liminf_add_const atTop
        (fun n : ℕ =>
          (precisionComplexityNat (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius (n + 1)) : ℝ≥0∞) /
              ((n + 1 : ℕ) : ℝ≥0∞))
        (ENNReal.ofReal ρ)
        (by isBoundedDefault) (by isBoundedDefault)]
      rw [← staticPointDimension_dyadic_succ_liminf
        2 A (linePoint a b x)]

/-- A positive real multiplier strictly below both relevant
lower dimensions gives a conditional lower-dimension bound for
the line point. Lutz–Stull (2020), Section 3, Lemmas 3.1–3.3. -/
theorem linePoint_dimension_lower_of_positive_rate
    (A : Set ℕ) (a b x η : ℝ) (hη : 0 < η)
    (hsmall :
      ENNReal.ofReal η <
        min (staticPointDimensions (euclideanPresentation 2) A
          (lineParameters a b)).1
          (staticPointDimensions (euclideanPresentation 1)
            (lineParameterOracle A a b) (euclideanOne x)).1) :
    conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
        ENNReal.ofReal η ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 := by
  let d : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 2) A
      (lineParameters a b)).1
  let e : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 1)
      (lineParameterOracle A a b) (euclideanOne x)).1
  obtain ⟨t, ht0, hηt, htmin⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hsmall
  have htη : η < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le).mp hηt
  have htd : ENNReal.ofReal t ≤ d :=
    htmin.le.trans (min_le_left d e)
  have hte : ENNReal.ofReal t ≤ e :=
    htmin.le.trans (min_le_right d e)
  have hP : ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ k : ℕ,
      (t - ε') * (k : ℝ) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius k) : ℝ) := by
    intro ε' hε'
    exact staticPointDimension_linear_lower 2 A
      (lineParameters a b) t ht0 htd ε' hε'
  have hX : ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ k : ℕ,
      (t - ε') * (k : ℝ) - C ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (lineParameterOracle A a b)
          (euclideanOne x) (dyadicRadius k) : ℝ) := by
    intro ε' hε'
    exact staticPointDimension_linear_lower 1
      (lineParameterOracle A a b) (euclideanOne x)
      t ht0 hte ε' hε'
  have hδ : 0 < t - η := sub_pos.mpr htη
  obtain ⟨Cenum, hEnum⟩ :=
    lineEnumeration_with_advice A a b x (t - η) hδ
  have hhalf : 0 < (t - η) / 2 := half_pos hδ
  obtain ⟨C0, hP0⟩ := hP ((t - η) / 2) hhalf
  obtain ⟨R0, hR0⟩ := exists_nat_ge (C0 / ((t - η) / 2))
  have hparameter (r : ℕ) (hr : R0 ≤ r) :
      η * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) := by
    have hcast : (R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hratio : C0 / ((t - η) / 2) ≤ (r : ℝ) :=
      hR0.trans hcast
    have hlinear : C0 ≤ ((t - η) / 2) * (r : ℝ) := by
      calc
        C0 ≤ (r : ℝ) * ((t - η) / 2) :=
          (div_le_iff₀ hhalf).mp hratio
        _ = ((t - η) / 2) * (r : ℝ) := mul_comm _ _
    have hcost := hP0 r
    linarith only [hcost, hlinear]
  have hslack (ε : ℝ) (hε : 0 < ε) :
      conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
          ENNReal.ofReal η ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b x)).1 +
          ENNReal.ofReal (4 * ε / (t - η)) := by
    obtain ⟨Denum, hEnumRule⟩ := hEnum ε η hε hη.le
    obtain ⟨Rcap, hCap⟩ :=
      capAdvice_lineEnumeration_hypotheses
        A a b x t t η ε hη htη htη hε hP hX
    obtain ⟨Cprec, hPrec⟩ :=
      linePoint_precision_lower_of_enumeration A a b x
        η (4 * ε / (t - η)) hη.le
    let M : ℝ := |Cenum| + |Denum|
    have hCenum : Cenum ≤ M := by
      dsimp [M]
      linarith only [le_abs_self Cenum, abs_nonneg Denum]
    have hDenum : Denum ≤ M := by
      dsimp [M]
      linarith only [le_abs_self Denum, abs_nonneg Cenum]
    have hbound : ∀ r : ℕ, max Rcap R0 ≤ r →
        η * (r : ℝ) +
          (conditionalPrecisionComplexityNat 1 2
            (by decide) (by decide) A (euclideanOne x)
            (lineParameters a b) r r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius r) : ℝ) +
            (4 * ε / (t - η)) * (r : ℝ) +
              (Cprec + M) * Real.logb 2 ((r : ℝ) + 2) +
                (Cprec + M) := by
      intro r hr
      have hrCap : Rcap ≤ r := (le_max_left _ _).trans hr
      have hr0 : R0 ≤ r := (le_max_right _ _).trans hr
      have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
          (by
            have hnr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
            linarith only [hnr])
      have hmul :
          Cenum * Real.logb 2 ((r : ℝ) + 2) ≤
            M * Real.logb 2 ((r : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hCenum hlog
      obtain ⟨hcheap, hcompete⟩ := hCap r hrCap
      have htriple := hEnumRule
        (advisedCapAdvice 2 (by decide) A
          (lineParameters a b) η r) r hcheap hcompete
      have htripleBound :
          (advisedPrecisionComplexityNat 3 A
            (lineTriplePoint a b x) r
            (advisedCapAdvice 2 (by decide) A
              (lineParameters a b) η r) : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A
              (linePoint a b x) r
              (advisedCapAdvice 2 (by decide) A
                (lineParameters a b) η r) : ℝ) +
              (4 * ε / (t - η)) * (r : ℝ) +
                M * Real.logb 2 ((r : ℝ) + 2) + M := by
        calc
          (advisedPrecisionComplexityNat 3 A
            (lineTriplePoint a b x) r
            (advisedCapAdvice 2 (by decide) A
              (lineParameters a b) η r) : ℝ) ≤
              (advisedPrecisionComplexityNat 2 A
                (linePoint a b x) r
                (advisedCapAdvice 2 (by decide) A
                  (lineParameters a b) η r) : ℝ) +
                (4 * ε / (t - η)) * (r : ℝ) +
                  Cenum * Real.logb 2 ((r : ℝ) + 2) + Denum := htriple
          _ ≤ (advisedPrecisionComplexityNat 2 A
                (linePoint a b x) r
                (advisedCapAdvice 2 (by decide) A
                  (lineParameters a b) η r) : ℝ) +
                (4 * ε / (t - η)) * (r : ℝ) +
                  M * Real.logb 2 ((r : ℝ) + 2) + M := by
            linarith only [hmul, hDenum]
      exact hPrec r M (hparameter r hr0) htripleBound
    have hρ : 0 ≤ 4 * ε / (t - η) := by positivity
    have hlimit :=
      liminf_lower_of_precision_inequality A a b x η
        (4 * ε / (t - η)) (Cprec + M) (max Rcap R0)
        hη.le hρ hbound
    calc
      conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
          ENNReal.ofReal η =
        ENNReal.ofReal η +
          conditionalPointDimension A (euclideanOne x) (lineParameters a b) :=
        add_comm _ _
      _ ≤ (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b x)).1 +
            ENNReal.ofReal (4 * ε / (t - η)) := hlimit
  apply ENNReal.le_of_forall_pos_le_add
  intro ζ hζ _
  let ε : ℝ := ((ζ : ℝ) * (t - η)) / 4
  have hε : 0 < ε := by
    dsimp [ε]
    have hζreal : (0 : ℝ) < (ζ : ℝ) := by exact_mod_cast hζ
    positivity
  have hρ : 4 * ε / (t - η) = (ζ : ℝ) := by
    dsimp [ε]
    field_simp [ne_of_gt hδ]
  have h := hslack ε hε
  rw [hρ] at h
  simpa only [ENNReal.ofReal_coe_nnreal] using h

/-- Extended-real addition preserves approximation of a positive
dimension by strictly smaller real dimensions. This is the
endpoint argument in Lutz–Stull (2020), Theorem 1.1. -/
theorem add_le_of_forall_ofReal_lt
    (c m D : ℝ≥0∞) (hm : 0 < m)
    (h : ∀ η : ℝ, 0 < η →
      ENNReal.ofReal η < m → c + ENNReal.ofReal η ≤ D) :
    c + m ≤ D := by
  obtain ⟨η₀, -, h0, hη₀m⟩ := ENNReal.lt_iff_exists_real_btwn.mp hm
  have hη₀ : 0 < η₀ := ENNReal.ofReal_pos.mp h0
  have : Nonempty {η : ℝ // 0 < η ∧ ENNReal.ofReal η < m} :=
    ⟨⟨η₀, hη₀, hη₀m⟩⟩
  have hsup :
      (⨆ s : {η : ℝ // 0 < η ∧ ENNReal.ofReal η < m},
        ENNReal.ofReal s.1) = m := by
    apply le_antisymm
    · exact iSup_le fun s => s.2.2.le
    · apply le_of_forall_lt_imp_le_of_dense
      intro z hz
      obtain ⟨η, -, hzη, hηm⟩ :=
        ENNReal.lt_iff_exists_real_btwn.mp hz
      have hηpos : 0 < η :=
        ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hzη)
      exact hzη.le.trans (le_iSup_of_le ⟨η, hηpos, hηm⟩ le_rfl)
  calc
    c + m =
        c + ⨆ s : {η : ℝ // 0 < η ∧ ENNReal.ofReal η < m},
          ENNReal.ofReal s.1 := by rw [hsup]
    _ = ⨆ s : {η : ℝ // 0 < η ∧ ENNReal.ofReal η < m},
          (c + ENNReal.ofReal s.1) := by rw [ENNReal.add_iSup]
    _ ≤ D := iSup_le fun s => h s.1 s.2.1 s.2.2

/-- The relativized lower point-dimension bound for a point
on the line with slope a and intercept b.
Lutz–Stull (2020), Theorem 1.1, conditional form. -/
theorem linePoint_dimension_lower_conditional (A : Set ℕ) (a b x : ℝ) :
    conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
        min (staticPointDimensions (euclideanPresentation 2) A
          (lineParameters a b)).1
          (staticPointDimensions (euclideanPresentation 1)
            (lineParameterOracle A a b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 := by
  let c : ℝ≥0∞ :=
    conditionalPointDimension A (euclideanOne x) (lineParameters a b)
  let d : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 2) A
      (lineParameters a b)).1
  let e : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 1)
      (lineParameterOracle A a b) (euclideanOne x)).1
  let D : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 2) A
      (linePoint a b x)).1
  change c + min d e ≤ D
  by_cases hm : min d e = 0
  · have hproj : c ≤ D :=
      conditionalPointDimension_le_linePoint A a b x
    simpa only [hm, add_zero] using hproj
  · have hminpos : 0 < min d e :=
      lt_of_le_of_ne bot_le (Ne.symm hm)
    apply add_le_of_forall_ofReal_lt c (min d e) D hminpos
    intro η hη hηm
    exact linePoint_dimension_lower_of_positive_rate A a b x η hη hηm

/-- The lower effective dimension of a point on a line is
at least the lower conditional abscissa dimension plus the
minimum of the line-parameter dimension and the abscissa
dimension relative to those parameters.
Lutz–Stull (2020), Theorem 1.1, relativized. -/
theorem linePoint_dimension_lower (A : Set ℕ) (a b x : ℝ) :
    (staticPointDimensions (euclideanPresentation 1)
      (lineParameterOracle A a b) (euclideanOne x)).1 +
      min (staticPointDimensions (euclideanPresentation 2) A
        (lineParameters a b)).1
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle A a b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 :=
  linePoint_dimension_lower_of_conditional A a b x
    (linePoint_dimension_lower_conditional A a b x)

/-- The lower effective dimension of a point on a line is
bounded below by the parameter and relative-abscissa
contributions without an ambient oracle.
Lutz–Stull (2020), Theorem 1.1. -/
theorem linePoint_dimension_lower_unrelativized (a b x : ℝ) :
    (staticPointDimensions (euclideanPresentation 1)
      (lineParameterOracle ∅ a b) (euclideanOne x)).1 +
      min (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters a b)).1
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 :=
  linePoint_dimension_lower ∅ a b x

end Kolmogorov.PointToSet
