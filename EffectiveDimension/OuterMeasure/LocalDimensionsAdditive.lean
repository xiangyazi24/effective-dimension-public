/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalDimensions

/-!
# Additive ball information and local dimensions

Lutz–Lutz, Algorithmically Optimal Outer Measures, Theorem 4.10:
an additive sublinear error between dyadic ball information and precision
complexity gives equality of the lower and upper dimensions.

Observation 4.2 gives exact ball masses for κ under the matching complexity
convention. At such points, multiplication by a fixed positive finite
constant t changes ball information by the constant -log₂ t; hence t·κ
satisfies the additive comparison. Theorem 4.5 and Corollary 4.9 give mutual
subexponential ball domination between a locally optimal measure and κ,
which supplies the comparison used in Theorem 4.10. This module reproves
neither those paper results nor the identification of rational-vector
complexity with oracle-relative presentation complexity.

Positive real ball mass is included explicitly. Since localBallMass uses
ENNReal.toReal, this condition requires positive finite extended mass.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal

/-- Eventually positive dyadic ball mass with additive sublinear error
between ball information and oracle-relative precision complexity.
The positivity conjunct is explicit because the totalized real logarithm
does not infer it from the error estimate. An exact ball-weight identity
gives this predicate through localBallMassAdditiveComparison_of_eq.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Observation 4.2 and Theorem 4.10, equations (4.4)–(4.5). -/
def LocalBallMassAdditiveComparison {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ᶠ r : ℕ in atTop, 0 < localBallMass μ x r) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
    |(-Real.logb 2 (localBallMass μ x r)) -
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ)| ≤ ε * (r : ℝ)

/-- An exact dyadic ball-weight identity in the same oracle and coding
convention gives additive comparison.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Observation 4.2 and Theorem 4.10. -/
theorem localBallMassAdditiveComparison_of_eq {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (heq : ∀ᶠ r : ℕ in atTop,
      localBallMass μ x r = (2 : ℝ) ^
        (-(precisionComplexityNat (euclideanPresentation n) A x
          (dyadicRadius r) : ℝ))) :
    LocalBallMassAdditiveComparison μ A x := by
  constructor
  · filter_upwards [heq] with r hr
    rw [hr]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  · intro ε hε
    filter_upwards [heq] with r hr
    rw [hr, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
    simp only [neg_neg, sub_self, abs_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg r)

/-- The positivity guard in additive comparison gives eventually positive
finite extended ball masses, justifying the real logarithms.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5). -/
theorem localBallMassAdditiveComparison_eventually_pos_finite {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassAdditiveComparison μ A x) :
    ∀ᶠ r : ℕ in atTop,
      0 < μ (Metric.ball x (dyadicRadius r)) ∧
        μ (Metric.ball x (dyadicRadius r)) < ⊤ := by
  filter_upwards [h.1] with r hr
  exact ENNReal.toReal_pos_iff.mp hr

/-- Real dyadic complexity limits and their Euclidean upper bound,
as used in Lutz–Lutz, Theorem 4.10. -/
private theorem dyadicPrecisionComplexity_real_limits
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

/-- Additive sublinear ball-information error vanishes after division
by the precision, as used in Lutz–Lutz, Theorem 4.10. -/
private theorem ballLogRate_sub_complexity_tendsto_additive
    (mass K : ℕ → ℝ)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      |(-Real.logb 2 (mass r)) - K r| ≤ ε * (r : ℝ)) :
    Tendsto
      (fun r => outerMeasureBallLogRate mass r - K r / (r : ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hcomp (δ / 2) (by linarith only [hδ]),
    eventually_ge_atTop (1 : ℕ)] with r herr hge
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hge)
  have habs :
      |outerMeasureBallLogRate mass r - K r / (r : ℝ)| ≤ δ / 2 := by
    rw [outerMeasureBallLogRate, ← sub_div, abs_div, abs_of_pos hrpos]
    exact (div_le_iff₀ hrpos).2 herr
  have hsmall :
      |outerMeasureBallLogRate mass r - K r / (r : ℝ)| < δ :=
    habs.trans_lt (by linarith only [hδ])
  simpa only [Real.dist_eq, sub_zero] using hsmall

/-- Positive mass and additive sublinear information error identify both
complexity-rate limits, as used in Lutz–Lutz, Theorem 4.10. -/
private theorem ballLogRate_limits_eq_complexity_additive
    (mass K : ℕ → ℝ) (hK : ∀ r, 0 ≤ K r)
    (C : ℝ)
    (hbound : ∀ᶠ r in atTop, K r / (r : ℝ) ≤ C)
    (hm : ∀ᶠ r in atTop, 0 < mass r)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      |(-Real.logb 2 (mass r)) - K r| ≤ ε * (r : ℝ)) :
    liminf (outerMeasureBallLogRate mass) atTop =
        liminf (fun r => K r / (r : ℝ)) atTop ∧
      limsup (outerMeasureBallLogRate mass) atTop =
        limsup (fun r => K r / (r : ℝ)) atTop := by
  let p : ℕ → ℝ := fun r => (2 : ℝ) ^ (-K r)
  let b : ℕ → ℝ := fun r => p r / mass r
  let c : ℕ → ℝ := fun r => mass r / p r
  have hp (r : ℕ) : 0 < p r :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hgap :=
    ballLogRate_sub_complexity_tendsto_additive mass K hcomp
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

/-- Additive comparison identifies both real static dimensions with the
dyadic local dimensions in Lutz–Lutz, Theorem 4.10. -/
private theorem localDimensions_limits_eq_static_additive {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassAdditiveComparison μ A x) :
    liminf (outerMeasureBallLogRate (localBallMass μ x)) atTop =
        ((staticPointDimensions (euclideanPresentation n) A x).1).toReal ∧
      limsup (outerMeasureBallLogRate (localBallMass μ x)) atTop =
        ((staticPointDimensions (euclideanPresentation n) A x).2).toReal := by
  obtain ⟨hbound, hlow, hupp⟩ :=
    dyadicPrecisionComplexity_real_limits n A x
  have heq := ballLogRate_limits_eq_complexity_additive
    (localBallMass μ x)
    (fun r => (precisionComplexityNat (euclideanPresentation n) A x
      (dyadicRadius r) : ℝ))
    (fun r => Nat.cast_nonneg _)
    ((n : ℝ) + 1) hbound h.1 h.2
  exact ⟨heq.1.trans hlow, heq.2.trans hupp⟩

/-- Under additive ball-information comparison with positive finite masses,
the lower dyadic local dimension equals the real lower static dimension.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equation (4.4). -/
theorem localDimension_eq_static_additive {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassAdditiveComparison μ A x) :
    liminf (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) A x).1).toReal :=
  (localDimensions_limits_eq_static_additive h).1

/-- Under additive ball-information comparison with positive finite masses,
the upper dyadic local dimension equals the real upper static dimension.
Lutz–Lutz, Algorithmically Optimal Outer Measures,
Theorem 4.10, equation (4.5). -/
theorem upperLocalDimension_eq_static_additive {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : LocalBallMassAdditiveComparison μ A x) :
    limsup (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) A x).2).toReal :=
  (localDimensions_limits_eq_static_additive h).2

end Kolmogorov.PointToSet
