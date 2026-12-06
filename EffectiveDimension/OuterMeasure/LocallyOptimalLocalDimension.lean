/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.BallDominationEquivalence
import EffectiveDimension.OuterMeasure.PrefixComplexityPrecisionComparison
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Local dimensions of locally optimal outer measures

Lutz–Lutz 2018, Algorithmically Optimal Outer Measures,
Theorem 4.10, equations (4.4)–(4.5).
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal

private theorem ballDomination_dyadic_exponential_lower_bound {n : ℕ}
    {μ κ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (h : BallDominatesRat μ κ) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ r : ℕ in atTop, ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) *
          κ (Metric.ball x (dyadicRadius r)) ≤
        μ (Metric.ball x (dyadicRadius r)) := by
  obtain ⟨b, hb, hdom⟩ := h
  obtain ⟨N, hN⟩ := hb k hk
  filter_upwards [eventually_ge_atTop N] with r hr
  intro x
  exact (mul_le_mul_of_nonneg_right (hN r hr)
    (zero_le : (0 : ℝ≥0∞) ≤ κ (Metric.ball x (dyadicRadius r)))).trans
      (by simpa only [dyadicRadius, one_div, inv_pow] using hdom r x)

private theorem ballMass_pos_finite_of_two_scaled_bounds
    {q : ℝ} {u v : ℝ≥0∞} (hq : 0 < q)
    (hv : 0 < v ∧ v < ⊤)
    (huv : ENNReal.ofReal q * v ≤ u)
    (hvu : ENNReal.ofReal q * u ≤ v) :
    (0 < u ∧ u < ⊤) ∧
      q * v.toReal ≤ u.toReal ∧ q * u.toReal ≤ v.toReal := by
  have hq0 : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  have hu0 : 0 < u :=
    (ENNReal.mul_pos_iff.mpr ⟨hq0, hv.1⟩).trans_le huv
  have hut : u < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (lt_of_le_of_lt hvu hv.2).ne hq0.ne'
  refine ⟨⟨hu0, hut⟩, ?_, ?_⟩
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using
      ENNReal.toReal_mono hut.ne huv
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using
      ENNReal.toReal_mono hv.2.ne hvu

private theorem ballInformation_sub_bound_of_two_scaled_bounds
    {m t d : ℝ} (hm : 0 < m) (ht : 0 < t)
    (h₁ : (2 : ℝ) ^ (-d) * t ≤ m)
    (h₂ : (2 : ℝ) ^ (-d) * m ≤ t) :
    |(-Real.logb 2 m) - (-Real.logb 2 t)| ≤ d := by
  have hp : 0 < (2 : ℝ) ^ (-d) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hlog₁ := Real.log_le_log (mul_pos hp ht) h₁
  have hlog₂ := Real.log_le_log (mul_pos hp hm) h₂
  rw [Real.log_mul hp.ne' ht.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog₁
  rw [Real.log_mul hp.ne' hm.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog₂
  have hlogTwo : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have habs :
      |Real.log t - Real.log m| ≤ d * Real.log (2 : ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith only [hlog₂]
    · linarith only [hlog₁]
  calc
    |(-Real.logb 2 m) - (-Real.logb 2 t)| =
        |(Real.log t - Real.log m) / Real.log (2 : ℝ)| := by
      congr 1
      simp only [Real.logb]
      ring
    _ = |Real.log t - Real.log m| / Real.log (2 : ℝ) := by
      rw [abs_div, abs_of_pos hlogTwo]
    _ ≤ d := (div_le_iff₀ hlogTwo).2 habs

private theorem ballInformation_sub_bound_of_mutual_domination {n : ℕ}
    {μ κ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hμκ : BallDominatesRat μ κ) (hκμ : BallDominatesRat κ μ)
    (hκ : LocalBallMassAdditiveComparison κ A x)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ r : ℕ in atTop,
      0 < localBallMass μ x r ∧
        |(-Real.logb 2 (localBallMass μ x r)) -
          (-Real.logb 2 (localBallMass κ x r))| ≤
            (r : ℝ) / (k : ℝ) := by
  filter_upwards
    [localBallMassAdditiveComparison_eventually_pos_finite hκ,
      ballDomination_dyadic_exponential_lower_bound hμκ k hk,
      ballDomination_dyadic_exponential_lower_bound hκμ k hk]
    with r hκr hμκr hκμr
  have hq : 0 < (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  obtain ⟨hμr, hlo, hhi⟩ :=
    ballMass_pos_finite_of_two_scaled_bounds hq hκr (hμκr x) (hκμr x)
  have hμpos : 0 < localBallMass μ x r :=
    ENNReal.toReal_pos_iff.mpr hμr
  have hκpos : 0 < localBallMass κ x r :=
    ENNReal.toReal_pos_iff.mpr hκr
  refine ⟨hμpos, ?_⟩
  exact ballInformation_sub_bound_of_two_scaled_bounds hμpos hκpos hlo hhi

private theorem ballInformation_additiveComparison_of_mutual_domination {n : ℕ}
    {μ κ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {A : Set ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hμκ : BallDominatesRat μ κ) (hκμ : BallDominatesRat κ μ)
    (hκ : LocalBallMassAdditiveComparison κ A x) :
    LocalBallMassAdditiveComparison μ A x := by
  constructor
  · exact (ballInformation_sub_bound_of_mutual_domination
      hμκ hκμ hκ 1 Nat.zero_lt_one).mono fun _ hr => hr.1
  · intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hsmall : 1 / ((j + 1 : ℕ) : ℝ) < ε / 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hj
    filter_upwards
      [ballInformation_sub_bound_of_mutual_domination
        hμκ hκμ hκ (j + 1) (Nat.zero_lt_succ j),
        hκ.2 (ε / 2) (half_pos hε)] with r hr herr
    have hrate :
        (r : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (ε / 2) * (r : ℝ) := by
      calc
        (r : ℝ) / ((j + 1 : ℕ) : ℝ) =
            (1 / ((j + 1 : ℕ) : ℝ)) * (r : ℝ) := by ring
        _ ≤ (ε / 2) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg r)
    calc
      |(-Real.logb 2 (localBallMass μ x r)) -
          (precisionComplexityNat (euclideanPresentation n) A x
            (dyadicRadius r) : ℝ)| ≤
          |(-Real.logb 2 (localBallMass μ x r)) -
            (-Real.logb 2 (localBallMass κ x r))| +
          |(-Real.logb 2 (localBallMass κ x r)) -
            (precisionComplexityNat (euclideanPresentation n) A x
              (dyadicRadius r) : ℝ)| :=
        abs_sub_le _ _ _
      _ ≤ (r : ℝ) / ((j + 1 : ℕ) : ℝ) + (ε / 2) * (r : ℝ) :=
        add_le_add hr.2 herr
      _ ≤ (ε / 2) * (r : ℝ) + (ε / 2) * (r : ℝ) :=
        add_le_add hrate le_rfl
      _ = ε * (r : ℝ) := by ring

private theorem locallyOptimal_additiveComparison {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) (hμ : IsLocallyOptimalRat μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    LocalBallMassAdditiveComparison μ (∅ : Set ℕ) x := by
  have hκ := prefixComplexityOuterMeasure_locallyOptimal (n := n) U hU
  have hμκ := hμ.ballDominatesRat U hU (prefixComplexityOuterMeasure U) hκ.1 hκ.2.1
  have hκμ := hκ.ballDominatesRat U hU μ hμ.1 hμ.2.1
  exact ballInformation_additiveComparison_of_mutual_domination hμκ hκμ
    (prefixComplexityOuterMeasure_additiveComparison U hU x)

/-- The lower local dimension of a locally optimal outer measure equals
the lower static point dimension. Lutz–Lutz 2018, Theorem 4.10, equation (4.4). -/
theorem locallyOptimal_localDimension_eq {n : ℕ} (U : Map)
    (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) (hμ : IsLocallyOptimalRat μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    liminf (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).1).toReal :=
  localDimension_eq_static_additive (locallyOptimal_additiveComparison U hU μ hμ x)

/-- The upper local dimension of a locally optimal outer measure equals
the upper static point dimension. Lutz–Lutz 2018, Theorem 4.10, equation (4.5). -/
theorem locallyOptimal_upperLocalDimension_eq {n : ℕ} (U : Map)
    (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) (hμ : IsLocallyOptimalRat μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    limsup (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).2).toReal :=
  upperLocalDimension_eq_static_additive (locallyOptimal_additiveComparison U hU μ hμ x)

end Kolmogorov.PointToSet
