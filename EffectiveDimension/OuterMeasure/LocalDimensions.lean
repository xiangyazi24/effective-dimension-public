/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalDimensionComparison
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dyadic local dimensions and precision complexity

The exponent comparison implies a vanishing difference between
normalized ball information and normalized precision complexity.
The finite Euclidean ambient dimension permits conversion of the
extended-real dyadic limits to real limits.

An exact ball-weight identity in the same oracle and coding convention
produces the comparison below. Theorem 4.5 and Lemma 4.8 provide the
subexponential ball comparisons used in Theorem 4.10. Those comparisons
give an additive error sublinear in the precision; they do not alone
give an error sublinear in the precision complexity.

Reference: Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5).
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal

/-- The real-valued mass of an open ball at dyadic radius.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
noncomputable def localBallMass {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℝ :=
  (μ (Metric.ball x (dyadicRadius r))).toReal

/-- Two-sided exponential comparison of dyadic ball mass with
oracle-relative precision complexity at one point.
Its lower bound implies eventual strict positivity of the real mass.
An exact ball-weight identity yields this predicate through
localBallMassComparison_of_eq.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
def LocalBallMassComparison {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
    (2 : ℝ) ^ (-((1 + ε) *
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ))) ≤ localBallMass μ x r ∧
    localBallMass μ x r ≤ (2 : ℝ) ^ (-((1 - ε) *
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ)))

/-- An exact dyadic ball-weight identity gives the exponential
comparison at the same point and with the same oracle.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Observation 4.2 and Theorem 4.10. -/
theorem localBallMassComparison_of_eq {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (heq : ∀ᶠ r : ℕ in atTop,
      localBallMass μ x r = (2 : ℝ) ^
        (-(precisionComplexityNat (euclideanPresentation n) A x
          (dyadicRadius r) : ℝ))) :
    LocalBallMassComparison μ A x := by
  intro ε hε
  filter_upwards [heq] with r hr
  simp only [hr]
  have hK : (0 : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
  have hprod : 0 ≤ ε *
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) := mul_nonneg hε.le hK
  constructor <;>
    apply Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2)
  all_goals nlinarith only [hprod]

/-- Exponential ball-mass comparison implies eventual positive
real mass, so the logarithm identities apply on the required tail.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
theorem localBallMassComparison_eventually_pos {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassComparison μ A x) :
    ∀ᶠ r : ℕ in atTop, 0 < localBallMass μ x r := by
  filter_upwards [h 1 one_pos] with r hr
  exact (Real.rpow_pos_of_pos
    (by norm_num : (0 : ℝ) < 2) _).trans_le hr.1

/-- The compared dyadic ball masses are eventually positive and
finite as extended nonnegative reals.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
theorem localBallMassComparison_eventually_pos_finite {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassComparison μ A x) :
    ∀ᶠ r : ℕ in atTop,
      0 < μ (Metric.ball x (dyadicRadius r)) ∧
        μ (Metric.ball x (dyadicRadius r)) < ⊤ := by
  filter_upwards [localBallMassComparison_eventually_pos h] with r hr
  exact ENNReal.toReal_pos_iff.mp hr

/-- Precision complexity at a positive dyadic radius is finite.
This justifies its natural-valued representative in the dyadic
form of Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
theorem precisionComplexity_dyadic_ne_top
    (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    precisionComplexity (euclideanPresentation n) A x
      (dyadicRadius r) ≠ ⊤ := by
  obtain ⟨i, _, hi⟩ :=
    staticPointDimensions_attained (euclideanPresentation n) A x
      (dyadicRadius r) (dyadicRadius_pos r)
  rw [hi]
  exact ENat.natCast_ne_top _

/-- Both static dimensions of a finite-dimensional Euclidean point
are finite. This permits their real-valued formulation in
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
theorem staticPointDimensions_euclidean_ne_top
    (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A x).1 ≠ ⊤ ∧
      (staticPointDimensions (euclideanPresentation n) A x).2 ≠ ⊤ := by
  have hupper :
      (staticPointDimensions (euclideanPresentation n) A x).2 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp)
      (euclidean_upper_relative_dimension_le_ambient n A x)
  exact ⟨ne_top_of_le_ne_top hupper
    (euclidean_lower_relative_dimension_le_upper n A x), hupper⟩

private theorem dyadic_precision_real_limits
    (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) / (r : ℝ) ≤ (n : ℝ) + 1) ∧
    (liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) / (r : ℝ)) atTop =
      ((staticPointDimensions (euclideanPresentation n) A x).1).toReal) ∧
    (limsup (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) / (r : ℝ)) atTop =
      ((staticPointDimensions (euclideanPresentation n) A x).2).toReal) := by
  let K : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r)
  let u : ℕ → ℝ≥0∞ := fun r => (K r : ℝ≥0∞) / (r : ℝ≥0∞)
  have hdyadic :=
    staticPointDimensions_dyadic (euclideanPresentation n) A x
  have hnormalized (r : ℕ) :
      normalizedPrecisionComplexity (euclideanPresentation n) A x
        (dyadicRadius r) = u r := by
    simp only [normalizedPrecisionComplexity, neg_logb_dyadicRadius,
      ENNReal.ofReal_natCast, u, K]
  have hd :
      staticPointDimensions (euclideanPresentation n) A x =
        (liminf u atTop, limsup u atTop) := by
    apply Prod.ext
    · calc
        (staticPointDimensions (euclideanPresentation n) A x).1 =
            liminf (fun r : ℕ =>
              normalizedPrecisionComplexity (euclideanPresentation n) A x
                (dyadicRadius r)) atTop := hdyadic.1
        _ = liminf u atTop :=
          Filter.liminf_congr (Eventually.of_forall hnormalized)
    · calc
        (staticPointDimensions (euclideanPresentation n) A x).2 =
            limsup (fun r : ℕ =>
              normalizedPrecisionComplexity (euclideanPresentation n) A x
                (dyadicRadius r)) atTop := hdyadic.2
        _ = limsup u atTop :=
          Filter.limsup_congr (Eventually.of_forall hnormalized)
  have hu : limsup u atTop ≤ (n : ℝ≥0∞) := by
    have h := euclidean_upper_relative_dimension_le_ambient n A x
    rw [hd] at h
    exact h
  have hstep : (n : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self n
  have hevent :
      ∀ᶠ r : ℕ in atTop, u r < ((n + 1 : ℕ) : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt (hu.trans_lt hstep) (by isBoundedDefault)
  have hbound :
      ∀ᶠ r : ℕ in atTop, u r ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
    hevent.mono fun _ hr => hr.le
  have hfinite : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hbound] with r hr
    have h := ENNReal.toReal_mono hfinite hr
    simpa only [u, K, ENNReal.toReal_div, ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one,
      ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_one] using h
  · have h := ENNReal.liminf_toReal_eq hfinite hbound
    rw [hd]
    simpa only [u, K, ENNReal.toReal_div, ENNReal.toReal_natCast] using h
  · have h := ENNReal.limsup_toReal_eq hfinite hbound
    rw [hd]
    simpa only [u, K, ENNReal.toReal_div, ENNReal.toReal_natCast] using h

private theorem ballLogRate_sub_complexity_tendsto
    (mass K : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ᶠ r in atTop, K r / (r : ℝ) ≤ C)
    (hcomp : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in atTop,
        (2 : ℝ) ^ (-((1 + ε) * K r)) ≤ mass r ∧
          mass r ≤ (2 : ℝ) ^ (-((1 - ε) * K r))) :
    Tendsto
      (fun r => outerMeasureBallLogRate mass r - K r / (r : ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η : ℝ := δ / (C + 1)
  have hden : 0 < C + 1 := by linarith only [hC]
  have hη : 0 < η := div_pos hδ hden
  have hηC : η * C < δ := by
    have hmul : η * (C + 1) = δ := by
      dsimp [η]
      exact div_mul_cancel₀ δ hden.ne'
    nlinarith only [hmul, hη]
  filter_upwards [hbound, hcomp η hη] with r hBr hmr
  have hmpos : 0 < mass r :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hmr.1
  have hlo := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hmr.1
  have hhi := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) hmpos hmr.2
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)] at hlo hhi
  have hleft :
      (1 - η) * (K r / (r : ℝ)) ≤
        outerMeasureBallLogRate mass r := by
    have hd := div_le_div_of_nonneg_right
      (neg_le_neg hhi) (Nat.cast_nonneg r)
    simpa only [outerMeasureBallLogRate, neg_neg, mul_div_assoc] using hd
  have hright :
      outerMeasureBallLogRate mass r ≤
        (1 + η) * (K r / (r : ℝ)) := by
    have hd := div_le_div_of_nonneg_right
      (neg_le_neg hlo) (Nat.cast_nonneg r)
    simpa only [outerMeasureBallLogRate, neg_neg, mul_div_assoc] using hd
  have habs :
      |outerMeasureBallLogRate mass r - K r / (r : ℝ)| ≤
        η * (K r / (r : ℝ)) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [hleft]
    · nlinarith only [hright]
  have hsmall :
      |outerMeasureBallLogRate mass r - K r / (r : ℝ)| < δ :=
    habs.trans_lt
      ((mul_le_mul_of_nonneg_left hBr hη.le).trans_lt hηC)
  simpa only [Real.dist_eq, sub_zero] using hsmall

private theorem ballLogRate_limits_eq_complexity
    (mass K : ℕ → ℝ) (hK : ∀ r, 0 ≤ K r)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ᶠ r in atTop, K r / (r : ℝ) ≤ C)
    (hcomp : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in atTop,
        (2 : ℝ) ^ (-((1 + ε) * K r)) ≤ mass r ∧
          mass r ≤ (2 : ℝ) ^ (-((1 - ε) * K r))) :
    liminf (outerMeasureBallLogRate mass) atTop =
        liminf (fun r => K r / (r : ℝ)) atTop ∧
      limsup (outerMeasureBallLogRate mass) atTop =
        limsup (fun r => K r / (r : ℝ)) atTop := by
  let p : ℕ → ℝ := fun r => (2 : ℝ) ^ (-K r)
  let b : ℕ → ℝ := fun r => p r / mass r
  let c : ℕ → ℝ := fun r => mass r / p r
  have hp (r : ℕ) : 0 < p r :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hm : ∀ᶠ r in atTop, 0 < mass r := by
    filter_upwards [hcomp 1 one_pos] with r hr
    exact (Real.rpow_pos_of_pos
      (by norm_num : (0 : ℝ) < 2) _).trans_le hr.1
  have hgap :=
    ballLogRate_sub_complexity_tendsto mass K C hC hbound hcomp
  have hprate :
      outerMeasureBallLogRate p = fun r => K r / (r : ℝ) := by
    funext r
    dsimp [p, outerMeasureBallLogRate]
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1), neg_neg]
  have hbEq :
      outerMeasureBallLogRate b =ᶠ[atTop]
        (fun r => -(outerMeasureBallLogRate mass r - K r / (r : ℝ))) := by
    filter_upwards [hm] with r hr
    dsimp [b, p, outerMeasureBallLogRate]
    rw [Real.logb_div (hp r).ne' hr.ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hcEq :
      outerMeasureBallLogRate c =ᶠ[atTop]
        (fun r => outerMeasureBallLogRate mass r - K r / (r : ℝ)) := by
    filter_upwards [hm] with r hr
    dsimp [c, p, outerMeasureBallLogRate]
    rw [Real.logb_div hr.ne' (hp r).ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hbzero :
      Tendsto (outerMeasureBallLogRate b) atTop (𝓝 0) :=
    (tendsto_congr' hbEq).2 (by simpa only [neg_zero] using hgap.neg)
  have hczero :
      Tendsto (outerMeasureBallLogRate c) atTop (𝓝 0) :=
    (tendsto_congr' hcEq).2 hgap
  have hpLo :
      IsBoundedUnder (· ≥ ·) atTop (outerMeasureBallLogRate p) := by
    rw [hprate]
    refine ⟨0, ?_⟩
    change ∀ᶠ r : ℕ in atTop, 0 ≤ K r / (r : ℝ)
    exact Eventually.of_forall fun r =>
      div_nonneg (hK r) (Nat.cast_nonneg r)
  have hpHi :
      IsBoundedUnder (· ≤ ·) atTop (outerMeasureBallLogRate p) := by
    rw [hprate]
    exact ⟨C, hbound⟩
  have heq := outerMeasureBallLogRate_limits_eq p mass b c
    (Eventually.of_forall hp) hm
    (hm.mono fun r hr => div_pos (hp r) hr)
    (hm.mono fun r hr => div_pos hr (hp r))
    (hm.mono fun r hr => le_of_eq (div_mul_cancel₀ _ hr.ne'))
    (Eventually.of_forall fun r =>
      le_of_eq (div_mul_cancel₀ _ (hp r).ne'))
    hbzero hczero hpLo hpHi
  simp only [hprate] at heq
  exact ⟨heq.1.symm, heq.2.symm⟩

private theorem localDimensions_limits_eq_static {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassComparison μ A x) :
    liminf (outerMeasureBallLogRate (localBallMass μ x)) atTop =
        ((staticPointDimensions (euclideanPresentation n) A x).1).toReal ∧
      limsup (outerMeasureBallLogRate (localBallMass μ x)) atTop =
        ((staticPointDimensions (euclideanPresentation n) A x).2).toReal := by
  obtain ⟨hbound, hlow, hupp⟩ := dyadic_precision_real_limits n A x
  have heq := ballLogRate_limits_eq_complexity
    (localBallMass μ x)
    (fun r => (precisionComplexityNat (euclideanPresentation n) A x
      (dyadicRadius r) : ℝ))
    (fun r => Nat.cast_nonneg _)
    ((n : ℝ) + 1) (by positivity) hbound h
  exact ⟨heq.1.trans hlow, heq.2.trans hupp⟩

end Kolmogorov.PointToSet
