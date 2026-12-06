/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.RelativePointOracle
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Line.PointsOnLines
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Conditional Euclidean point dimensions and the point chain rule

The two-scale conditional precision cost is normalized on the
diagonal. Its cost bounds, and the ordinary dimension of an
oracle-joined point, use the original Euclidean rational
presentation. The finite point-chain comparison retains the
logarithmic condition-code term before any limit is taken.

Neil Lutz (2017), Section 3, Theorem 4;
Lutz–Stull (2020), Lemma 2.7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- The lower diagonal conditional Euclidean point dimension,
where the first argument of conditional precision complexity is
the output and the second is the condition.
Lutz (2017), Section 3, lower conditional dimension. -/
noncomputable def euclideanConditionalLowerDimension
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  liminf (fun k : ℕ =>
    (conditionalPrecisionComplexityNat n m hn hm A y x
      (k + 1) (k + 1) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)) atTop

/-- The upper diagonal conditional Euclidean point dimension.
Lutz (2017), Section 3, strong conditional dimension. -/
noncomputable def euclideanConditionalUpperDimension
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  limsup (fun k : ℕ =>
    (conditionalPrecisionComplexityNat n m hn hm A y x
      (k + 1) (k + 1) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)) atTop

/-- The point chain rule with the original, explicit
condition-code logarithm before bounding it by a uniform
logarithm in the precision.
Lutz (2017), Section 3, Theorem 4; Lutz–Lutz (2018),
Theorem 3. -/
theorem euclideanProduct_pointwise_chain_code
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation n) A y
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
      16 * Real.logb 2 ((r : ℝ) + 2) +
      2 * Real.logb 2
        ((oracleComplexity A
          (rationalEuclideanVectorCode n
            (realDyadicGrid y r)) : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ :=
    euclideanPointChain_with_conditionCode m n hm hn A
  exact ⟨c, fun x y r => (hc x y r).2⟩

/-- The finite-precision chain inequality holds for arbitrary
points after the condition-grid logarithm has been absorbed
by a fixed point-dependent overhead.
Lutz (2017), Section 3, Theorem 4; Lutz–Lutz (2018),
Theorem 3. -/
theorem euclideanProduct_pointwise_chain_cost
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A y
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
      18 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := euclideanPointChain m n hm hn A x y
  exact ⟨c, fun r => (hc r).2⟩

/-- The point oracle selected after the condition point gives
a logarithmic-cost upper bound on output information.
Lutz–Stull (2020), Lemma 2.7, two-precision oracle comparison. -/
theorem euclideanPointOracle_le_conditionalPrecision
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ (y : EuclideanSpace ℝ (Fin n))
        (q r : ℕ), q ≤ r →
        (precisionComplexityNat (euclideanPresentation n)
          (oracleJoin A (euclideanPointOracle m x)) y
          (dyadicRadius q) : ℝ) ≤
        (conditionalPrecisionComplexityNat n m hn hm A y x q r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  simpa only [euclideanPointOracle] using
    (conditionalPrecisionComplexityNat_pointOracle_two_scales
      n m hn hm A x)

private theorem euclideanProduct_logarithm_over_precision :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (nhds 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtwo : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem euclideanProduct_logarithmic_overhead
    (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (nhds 0) := by
  have h :=
    (euclideanProduct_logarithm_over_precision.const_mul
      (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem euclideanProduct_overhead_succ_tendsto
    (C c : ℝ) :
    Tendsto (fun k : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
          ((k + 1 : ℕ) : ℝ))) atTop (nhds (0 : ℝ≥0∞)) := by
  have hnext :
      Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hreal :
      Tendsto (fun k : ℕ =>
        (C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
          ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def] using
      (euclideanProduct_logarithmic_overhead C c).comp hnext
  simpa using ENNReal.tendsto_ofReal hreal

private theorem euclideanProduct_nat_cost_div
    (M N r : ℕ) (C c : ℝ) (hr : 0 < r)
    (hcost : (M : ℝ) ≤ (N : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + c) :
    ENNReal.ofReal ((M : ℝ) / (r : ℝ)) ≤
      (N : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiv :
      (M : ℝ) / (r : ℝ) ≤
        (N : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
    calc
      (M : ℝ) / (r : ℝ) ≤
          ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + c) /
            (r : ℝ) :=
        div_le_div_of_nonneg_right hcost hrpos.le
      _ = (N : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by ring
  calc
    ENNReal.ofReal ((M : ℝ) / (r : ℝ)) ≤
        ENNReal.ofReal
          ((N : ℝ) / (r : ℝ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((N : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = (N : ℝ≥0∞) / (r : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
      have hrCast : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      rw [ENNReal.ofReal_div_of_pos hrCast]
      simp only [ENNReal.ofReal_natCast]

private theorem euclideanProduct_lowerDimension_dyadic_succ
    (n : ℕ) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 =
      liminf (fun k : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n)
          A y (dyadicRadius (k + 1))) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation n) A y).1 =
        liminf (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n)
            A y (dyadicRadius r)) atTop :=
    dimension_along_scales (euclideanPresentation n) A y dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  rw [hscales]
  exact (liminf_nat_add
    (fun r : ℕ =>
      normalizedPrecisionComplexity (euclideanPresentation n)
        A y (dyadicRadius r)) 1).symm

/-- Oracle-relative lower point dimension is no greater than
the diagonal conditional dimension given the selected point.
The point oracle is chosen after that condition point.
Lutz (2017), Section 3, Lemma 5; Lutz–Stull (2020),
Lemma 2.7. -/
theorem euclideanPointOracle_le_conditionalDimension
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n)
      (oracleJoin A (euclideanPointOracle m x)) y).1 ≤
    euclideanConditionalLowerDimension m n hm hn A y x := by
  let B : Set ℕ := oracleJoin A (euclideanPointOracle m x)
  obtain ⟨C, c, hC, hc, htransfer⟩ :=
    euclideanPointOracle_le_conditionalPrecision m n hm hn A x
  have hcost (k : ℕ) :
      normalizedPrecisionComplexity (euclideanPresentation n)
        B y (dyadicRadius (k + 1)) ≤
      (conditionalPrecisionComplexityNat n m hn hm A y x
        (k + 1) (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
            ((k + 1 : ℕ) : ℝ)) := by
    have hreal :
        (precisionComplexityNat (euclideanPresentation n)
          B y (dyadicRadius (k + 1)) : ℝ) ≤
        (conditionalPrecisionComplexityNat n m hn hm A y x
          (k + 1) (k + 1) : ℝ) +
          C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c := by
      simpa only [B] using htransfer y (k + 1) (k + 1) le_rfl
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation n) B y (k + 1) (by omega)]
    exact euclideanProduct_nat_cost_div _ _ (k + 1) C c
      (by omega) hreal
  calc
    (staticPointDimensions (euclideanPresentation n) B y).1 =
        liminf (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n)
            B y (dyadicRadius (k + 1))) atTop :=
      euclideanProduct_lowerDimension_dyadic_succ n B y
    _ ≤ liminf (fun k : ℕ =>
          (conditionalPrecisionComplexityNat n m hn hm A y x
            (k + 1) (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
              ((k + 1 : ℕ) : ℝ))) atTop := by
      exact liminf_le_liminf (Eventually.of_forall hcost)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun k : ℕ =>
          (conditionalPrecisionComplexityNat n m hn hm A y x
            (k + 1) (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
      exact ENNReal.liminf_add_of_right_tendsto_zero
        (euclideanProduct_overhead_succ_tendsto C c) _
    _ = euclideanConditionalLowerDimension m n hm hn A y x := rfl

private theorem euclideanProduct_liminf_add_lower
    (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤
      liminf (fun k : ℕ => u k + v k) atTop := by
  let U : Set ℝ≥0∞ :=
    {a | ∀ᶠ k : ℕ in atTop, a ≤ u k}
  let V : Set ℝ≥0∞ :=
    {b | ∀ᶠ k : ℕ in atTop, b ≤ v k}
  have hU : liminf u atTop = ⨆ a : U, a.1 := by
    rw [Filter.liminf_eq]
    apply le_antisymm
    · apply sSup_le
      intro a ha
      exact le_iSup_of_le ⟨a, ha⟩ le_rfl
    · apply iSup_le
      intro a
      exact le_sSup a.2
  have hV : liminf v atTop = ⨆ b : V, b.1 := by
    rw [Filter.liminf_eq]
    apply le_antisymm
    · apply sSup_le
      intro b hb
      exact le_iSup_of_le ⟨b, hb⟩ le_rfl
    · apply iSup_le
      intro b
      exact le_sSup b.2
  have hSum (a : U) (b : V) :
      (a.1 + b.1) ≤
        liminf (fun k : ℕ => u k + v k) atTop := by
    apply Filter.le_liminf_of_le (by isBoundedDefault)
    filter_upwards [a.2, b.2] with k hak hbk
    exact add_le_add hak hbk
  have : Nonempty U :=
    ⟨⟨0, Eventually.of_forall (fun _ => bot_le)⟩⟩
  have : Nonempty V :=
    ⟨⟨0, Eventually.of_forall (fun _ => bot_le)⟩⟩
  calc
    liminf u atTop + liminf v atTop =
        (⨆ a : U, a.1) + (⨆ b : V, b.1) := by rw [hU, hV]
    _ = ⨆ a : U, ⨆ b : V, a.1 + b.1 := by
      rw [ENNReal.iSup_add]
      simp_rw [ENNReal.add_iSup]
    _ ≤ _ := by
      apply iSup_le
      intro a
      apply iSup_le
      intro b
      exact hSum a b

private theorem euclideanProduct_chain_normalized_cost
    (a b d r : ℕ) (c : ℝ) (hr : 0 < r)
    (hchain :
      (a : ℝ) + (b : ℝ) ≤
        (d : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + c) :
    (a : ℝ≥0∞) / (r : ℝ≥0∞) +
        (b : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (d : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
            (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast hr
  have ha : 0 ≤ (a : ℝ) / (r : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hb : 0 ≤ (b : ℝ) / (r : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hdiv :
      (a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ) ≤
        (d : ℝ) / (r : ℝ) +
          (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
            (r : ℝ) := by
    have hbound :
        (a : ℝ) + (b : ℝ) ≤
          (d : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + |c| := by
      linarith only [hchain, le_abs_self c]
    calc
      (a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ) =
          ((a : ℝ) + (b : ℝ)) / (r : ℝ) := by ring
      _ ≤ ((d : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
          (r : ℝ) :=
        div_le_div_of_nonneg_right hbound hrpos.le
      _ = (d : ℝ) / (r : ℝ) +
          (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
            (r : ℝ) := by ring
  calc
    (a : ℝ≥0∞) / (r : ℝ≥0∞) +
        (b : ℝ≥0∞) / (r : ℝ≥0∞) =
      ENNReal.ofReal
        ((a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ)) := by
          rw [ENNReal.ofReal_add ha hb,
            ENNReal.ofReal_div_of_pos hrpos,
            ENNReal.ofReal_div_of_pos hrpos]
          simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
        ((d : ℝ) / (r : ℝ) +
          (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
            (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((d : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((18 * Real.logb 2 ((r : ℝ) + 2) + |c|) /
              (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]

/-- The ordinary lower dimension of the condition plus the
conditional lower dimension of the output is bounded by the
dimension of their concatenation. The point-chain rule is used
in its native output-first orientation, with logarithmic error.
Lutz (2017), Section 3, Theorem 4, first chain inequality. -/
theorem euclideanProduct_pointwise_chain_lower_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 +
      euclideanConditionalLowerDimension n m hn hm A x y ≤
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).1 := by
  obtain ⟨c, hcost⟩ :=
    euclideanProduct_pointwise_chain_cost m n hm hn A x y
  let F : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n) A y
      (dyadicRadius (k + 1)) : ℝ≥0∞) /
        ((k + 1 : ℕ) : ℝ≥0∞)
  let G : ℕ → ℝ≥0∞ := fun k =>
    (conditionalPrecisionComplexityNat m n hm hn A x y
      (k + 1) (k + 1) : ℝ≥0∞) /
        ((k + 1 : ℕ) : ℝ≥0∞)
  let J : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (dyadicRadius (k + 1)) : ℝ≥0∞) /
        ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((18 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + |c|) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) :
      F k + G k ≤ J k + D k := by
    dsimp only [F, G, J, D]
    exact euclideanProduct_chain_normalized_cost
      (precisionComplexityNat (euclideanPresentation n) A y
        (dyadicRadius (k + 1)))
      (conditionalPrecisionComplexityNat m n hm hn A x y
        (k + 1) (k + 1))
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius (k + 1)))
      (k + 1) c (by omega) (hcost (k + 1))
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanProduct_overhead_succ_tendsto 18 |c|
  calc
    (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalLowerDimension n m hn hm A x y =
      liminf F atTop + liminf G atTop := by
        rw [staticPointDimension_dyadic_succ_liminf]
        rfl
    _ ≤ liminf (fun k => F k + G k) atTop :=
      euclideanProduct_liminf_add_lower F G
    _ ≤ liminf (fun k => J k + D k) atTop :=
      liminf_le_liminf (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf J atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero hZero _
    _ = (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 := by
      rw [staticPointDimension_dyadic_succ_liminf]

/-- A point selected from the first coordinate factor relative
to an oracle chosen after the second factor has been fixed gives
the additive pointwise product lower bound in the native
coordinate order. Lutz (2017), Section 3, Theorem 4, oracle
chain inequality. -/
theorem euclideanProduct_pointwise_oracle_chain_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 +
      (staticPointDimensions (euclideanPresentation m)
        (oracleJoin A (euclideanPointOracle n y)) x).1 ≤
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).1 := by
  have hOracle :=
    euclideanPointOracle_le_conditionalDimension
      n m hn hm A y x
  exact (add_le_add le_rfl hOracle).trans
    (euclideanProduct_pointwise_chain_lower_right
      m n hm hn A x y)

end Kolmogorov.PointToSet
