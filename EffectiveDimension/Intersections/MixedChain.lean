/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ProductPacking
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong conditional dimensions and the mixed point chain

The upper oracle-relative dimension is bounded by the upper diagonal
conditional dimension. A limsup/liminf chain estimate then bounds the
sum of the lower dimension of the condition and the upper conditional
dimension of the output by the upper dimension of their concatenation.

Neil Lutz, MFCS 2017, Theorem 4 and the packing intersection argument;
Lutz–Stull (2020), Lemma 2.7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem euclideanMixedChain_logarithm_over_precision :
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

private theorem euclideanMixedChain_logarithmic_overhead
    (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (nhds 0) := by
  have h :=
    (euclideanMixedChain_logarithm_over_precision.const_mul
      (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem euclideanMixedChain_overhead_succ_tendsto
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
      (euclideanMixedChain_logarithmic_overhead C c).comp hnext
  simpa using ENNReal.tendsto_ofReal hreal

private theorem euclideanMixedChain_nat_cost_div
    (a b r : ℕ) (C c : ℝ) (hr : 0 < r)
    (hcost : (a : ℝ) ≤ (b : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + c) :
    (a : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (b : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv :
      (a : ℝ) / (r : ℝ) ≤
        (b : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
    calc
      (a : ℝ) / (r : ℝ) ≤
          ((b : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) :=
        div_le_div_of_nonneg_right hcost hrpos.le
      _ = (b : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
        ring
  calc
    (a : ℝ≥0∞) / (r : ℝ≥0∞) =
        ENNReal.ofReal ((a : ℝ) / (r : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos hrpos]
          simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          ((b : ℝ) / (r : ℝ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((b : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]

private theorem euclideanMixedChain_nat_chain_div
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

private theorem euclideanMixedChain_upper_dyadic
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).2 =
      limsup (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n)
          A z (dyadicRadius (k + 1)) : ℝ≥0∞) /
          ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation n) A z).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity
            (euclideanPresentation n) A z (dyadicRadius r))
          atTop :=
    dimension_along_scales_upper
      (euclideanPresentation n) A z dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  rw [hscales]
  calc
    limsup (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n)
          A z (dyadicRadius r)) atTop =
      limsup (fun k : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n)
          A z (dyadicRadius (k + 1))) atTop :=
      (limsup_nat_add _ 1).symm
    _ = _ := by
      congr 1
      funext k
      rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation n) A z (k + 1) (by omega)]
      have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      simp only [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast]

private theorem euclideanMixedChain_limsup_add_lower
    (u v : ℕ → ℝ≥0∞) :
    limsup u atTop + liminf v atTop ≤
      limsup (fun k => u k + v k) atTop := by
  let V : Set ℝ≥0∞ :=
    {b | ∀ᶠ k : ℕ in atTop, b ≤ v k}
  have hV : liminf v atTop = ⨆ b : V, b.1 := by
    rw [Filter.liminf_eq]
    apply le_antisymm
    · apply sSup_le
      intro b hb
      exact le_iSup_of_le ⟨b, hb⟩ le_rfl
    · apply iSup_le
      intro b
      exact le_sSup b.2
  have : Nonempty V :=
    ⟨⟨0, Eventually.of_forall (fun _ => bot_le)⟩⟩
  calc
    limsup u atTop + liminf v atTop =
        limsup u atTop + ⨆ b : V, b.1 := by rw [hV]
    _ = ⨆ b : V, limsup u atTop + b.1 := by
      rw [ENNReal.add_iSup]
    _ ≤ limsup (fun k => u k + v k) atTop := by
      apply iSup_le
      intro b
      have hmono :
          limsup (fun k => u k + b.1) atTop ≤
            limsup (fun k => u k + v k) atTop :=
        limsup_le_limsup
          (b.2.mono fun k hk => add_le_add le_rfl hk)
          (by isBoundedDefault) (by isBoundedDefault)
      have hconst :
          limsup (fun k => u k + b.1) atTop =
            limsup u atTop + b.1 :=
        limsup_add_const atTop u b.1
          (by isBoundedDefault) (by isBoundedDefault)
      exact hconst ▸ hmono

/-- The oracle-relative upper point dimension is bounded by the
upper diagonal conditional dimension, with the oracle fixed
after the condition point.
Lutz (2017), Section 3, Lemma 5; Lutz–Stull (2020),
Lemma 2.7, upper-dimension consequence. -/
theorem euclideanPointOracle_le_conditionalUpperDimension
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (condition : EuclideanSpace ℝ (Fin m))
    (output : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n)
      (oracleJoin A (euclideanPointOracle m condition))
      output).2 ≤
    euclideanConditionalUpperDimension
      m n hm hn A output condition := by
  let B : Set ℕ := oracleJoin A (euclideanPointOracle m condition)
  obtain ⟨C, c, hC, hc, htransfer⟩ :=
    euclideanPointOracle_le_conditionalPrecision
      m n hm hn A condition
  let X : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n)
      B output (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let Y : ℕ → ℝ≥0∞ := fun k =>
    (conditionalPrecisionComplexityNat n m hn hm A
      output condition (k + 1) (k + 1) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) : X k ≤ Y k + D k := by
    dsimp only [X, Y, D]
    have hcost :
        (precisionComplexityNat (euclideanPresentation n)
          B output (dyadicRadius (k + 1)) : ℝ) ≤
        (conditionalPrecisionComplexityNat n m hn hm A
          output condition (k + 1) (k + 1) : ℝ) +
          C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c := by
      simpa only [B] using
        htransfer output (k + 1) (k + 1) le_rfl
    exact euclideanMixedChain_nat_cost_div
      _ _ (k + 1) C c (by omega) hcost
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanMixedChain_overhead_succ_tendsto C c
  calc
    (staticPointDimensions (euclideanPresentation n) B output).2 =
        limsup X atTop :=
      euclideanMixedChain_upper_dyadic n B output
    _ ≤ limsup (fun k => Y k + D k) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup Y atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hZero Y
    _ = euclideanConditionalUpperDimension
        m n hm hn A output condition := rfl

/-- The lower dimension of the condition plus the upper
conditional dimension of the output is at most the upper
dimension of their concatenation. The condition occupies
the second coordinate block.
Lutz (2017), Theorem 4, mixed chain inequality. -/
theorem euclideanProduct_pointwise_chain_mixed_lower_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 +
      euclideanConditionalUpperDimension n m hn hm A x y ≤
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 := by
  obtain ⟨c, hcost⟩ :=
    euclideanProduct_pointwise_chain_cost m n hm hn A x y
  let F : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n) A
      y (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let G : ℕ → ℝ≥0∞ := fun k =>
    (conditionalPrecisionComplexityNat m n hm hn A
      x y (k + 1) (k + 1) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let J : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((18 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + |c|) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) : F k + G k ≤ J k + D k := by
    dsimp only [F, G, J, D]
    exact euclideanMixedChain_nat_chain_div
      (precisionComplexityNat (euclideanPresentation n) A
        y (dyadicRadius (k + 1)))
      (conditionalPrecisionComplexityNat m n hm hn A x y
        (k + 1) (k + 1))
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius (k + 1)))
      (k + 1) c (by omega) (hcost (k + 1))
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanMixedChain_overhead_succ_tendsto 18 |c|
  calc
    (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalUpperDimension n m hn hm A x y =
        liminf F atTop + limsup G atTop := by
          rw [staticPointDimension_dyadic_succ_liminf]
          rfl
    _ = limsup G atTop + liminf F atTop := add_comm _ _
    _ ≤ limsup (fun k => G k + F k) atTop :=
      euclideanMixedChain_limsup_add_lower G F
    _ = limsup (fun k => F k + G k) atTop := by
      congr 1
      funext k
      exact add_comm _ _
    _ ≤ limsup (fun k => J k + D k) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup J atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hZero J
    _ = (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).2 :=
      (euclideanMixedChain_upper_dyadic (m + n) A
        (euclideanAppend x y)).symm

/-- The oracle-relative upper dimension of the output added to
the lower dimension of the condition is bounded by the upper
dimension of their concatenation.
Lutz (2017), Theorem 4, mixed oracle chain inequality. -/
theorem euclideanProduct_pointwise_oracle_chain_mixed_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 +
      (staticPointDimensions (euclideanPresentation m)
        (oracleJoin A (euclideanPointOracle n y)) x).2 ≤
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 := by
  have hOracle :=
    euclideanPointOracle_le_conditionalUpperDimension
      n m hn hm A y x
  exact (add_le_add le_rfl hOracle).trans
    (euclideanProduct_pointwise_chain_mixed_lower_right
      m n hm hn A x y)

end Kolmogorov.PointToSet
