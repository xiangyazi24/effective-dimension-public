/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Intersections.MixedChain

/-!
# The conditional upper links of the point-dimension chain rule

Lutz–Lutz (2018), Theorem 10, and N. Lutz (2017), Theorem 5, state the
four-term chain

`dim(y) + dim(x | y) ≤ dim(x, y) ≤ dim(y) + Dim(x | y)
  ≤ Dim(x, y) ≤ Dim(y) + Dim(x | y)`.

The first and third links are `euclideanProduct_pointwise_chain_lower_right`
and `euclideanProduct_pointwise_chain_mixed_lower_right`. This file proves
the second and fourth links, which bound a joint dimension *above* by a
conditional dimension. Both follow from the upper half of the finite
chain rule `euclideanPointChain`,

`K_r(x, y) ≤ K_r(y) + K_r(x | y) + 18 log₂(r + 2) + c`,

after normalizing by the precision and passing to lower and upper limits.
The repository's coordinate order is kept: the output `x` comes first in
`euclideanAppend x y` and the condition `y` second.

The four links are packaged together in `euclideanProduct_pointwise_chain`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

namespace ConditionalUpperChain

/-- In `ℝ≥0∞`, the lower limit of a sum is at most the lower limit of the
first summand plus the upper limit of the second. -/
theorem liminf_add_le_liminf_add_limsup (u v : ℕ → ℝ≥0∞) :
    liminf (fun k => u k + v k) atTop ≤
      liminf u atTop + limsup v atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hL : limsup v atTop ≠ ⊤ := by
    intro h
    rw [h] at hfin
    simp at hfin
  have hlt : limsup v atTop < limsup v atTop + ε :=
    ENNReal.lt_add_right hL (by exact_mod_cast hε.ne')
  have hev : ∀ᶠ k in atTop, v k < limsup v atTop + ε :=
    eventually_lt_of_limsup_lt hlt
  calc
    liminf (fun k => u k + v k) atTop ≤
        liminf (fun k => u k + (limsup v atTop + ε)) atTop :=
      liminf_le_liminf (hev.mono fun k hk => add_le_add le_rfl hk.le)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf u atTop + (limsup v atTop + ε) :=
      liminf_add_const atTop u _ (by isBoundedDefault)
        (by isBoundedDefault)
    _ = liminf u atTop + limsup v atTop + ε := by rw [add_assoc]

/-- In `ℝ≥0∞`, the upper limit of a sum is at most the sum of the upper
limits (no countable-intersection hypothesis on the filter is needed for
`atTop` on `ℕ` when the bound is proved by an `ε` argument). -/
theorem limsup_add_le_limsup_add_limsup (u v : ℕ → ℝ≥0∞) :
    limsup (fun k => u k + v k) atTop ≤
      limsup u atTop + limsup v atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hL : limsup v atTop ≠ ⊤ := by
    intro h
    rw [h] at hfin
    simp at hfin
  have hlt : limsup v atTop < limsup v atTop + ε :=
    ENNReal.lt_add_right hL (by exact_mod_cast hε.ne')
  have hev : ∀ᶠ k in atTop, v k < limsup v atTop + ε :=
    eventually_lt_of_limsup_lt hlt
  calc
    limsup (fun k => u k + v k) atTop ≤
        limsup (fun k => u k + (limsup v atTop + ε)) atTop :=
      limsup_le_limsup (hev.mono fun k hk => add_le_add le_rfl hk.le)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup u atTop + (limsup v atTop + ε) :=
      limsup_add_const atTop u _ (by isBoundedDefault)
        (by isBoundedDefault)
    _ = limsup u atTop + limsup v atTop + ε := by rw [add_assoc]

theorem logarithm_over_precision :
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

theorem logarithmic_overhead (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (nhds 0) := by
  have h :=
    (logarithm_over_precision.const_mul (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

theorem overhead_succ_tendsto (C c : ℝ) :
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
      (logarithmic_overhead C c).comp hnext
  simpa using ENNReal.tendsto_ofReal hreal

/-- Normalized form of the upper finite chain: if `d ≤ a + b + 18 log₂(r+2) + c`
then `d/r ≤ a/r + b/r + (18 log₂(r+2) + |c|)/r` in `ℝ≥0∞`. -/
theorem chain_upper_normalized_cost
    (a b d r : ℕ) (c : ℝ) (hr : 0 < r)
    (hchain :
      (d : ℝ) ≤
        (a : ℝ) + (b : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + c) :
    (d : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      ((a : ℝ≥0∞) / (r : ℝ≥0∞) + (b : ℝ≥0∞) / (r : ℝ≥0∞)) +
        ENNReal.ofReal
          ((18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv :
      (d : ℝ) / (r : ℝ) ≤
        ((a : ℝ) + (b : ℝ)) / (r : ℝ) +
          (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ) := by
    have hbound :
        (d : ℝ) ≤
          (a : ℝ) + (b : ℝ) +
            (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) := by
      linarith only [hchain, le_abs_self c]
    calc
      (d : ℝ) / (r : ℝ) ≤
          ((a : ℝ) + (b : ℝ) +
            (18 * Real.logb 2 ((r : ℝ) + 2) + |c|)) / (r : ℝ) :=
        div_le_div_of_nonneg_right hbound hrpos.le
      _ = ((a : ℝ) + (b : ℝ)) / (r : ℝ) +
          (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ) := by
        ring
  have hsum : ((a : ℝ) + (b : ℝ)) = ((a + b : ℕ) : ℝ) := by
    push_cast; ring
  calc
    (d : ℝ≥0∞) / (r : ℝ≥0∞) =
        ENNReal.ofReal ((d : ℝ) / (r : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos hrpos]
          simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          (((a : ℝ) + (b : ℝ)) / (r : ℝ) +
            (18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal (((a : ℝ) + (b : ℝ)) / (r : ℝ)) +
          ENNReal.ofReal
            ((18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = ((a : ℝ≥0∞) / (r : ℝ≥0∞) + (b : ℝ≥0∞) / (r : ℝ≥0∞)) +
          ENNReal.ofReal
            ((18 * Real.logb 2 ((r : ℝ) + 2) + |c|) / (r : ℝ)) := by
      congr 1
      rw [hsum, ENNReal.ofReal_div_of_pos hrpos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, Nat.cast_add, ENNReal.add_div]

/-- Upper limits of the normalized precision costs give the strong
point dimension. -/
theorem upper_dyadic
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

end ConditionalUpperChain

open ConditionalUpperChain in
/-- **Second link of the chain rule.** The lower dimension of the pair is
at most the lower dimension of the condition plus the *upper* conditional
dimension of the output.
Lutz–Lutz (2018), Theorem 10, second inequality;
N. Lutz (2017), Theorem 5, second inequality. -/
theorem euclideanProduct_pointwise_chain_upper_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).1 ≤
    (staticPointDimensions (euclideanPresentation n) A y).1 +
      euclideanConditionalUpperDimension n m hn hm A x y := by
  obtain ⟨c, hc⟩ := euclideanPointChain m n hm hn A x y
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
  have hAt (k : ℕ) : J k ≤ (F k + G k) + D k := by
    dsimp only [F, G, J, D]
    exact chain_upper_normalized_cost _ _ _ (k + 1) c (by omega)
      (hc (k + 1)).1
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    overhead_succ_tendsto 18 |c|
  calc
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 = liminf J atTop := by
      rw [staticPointDimension_dyadic_succ_liminf]
    _ ≤ liminf (fun k => (F k + G k) + D k) atTop :=
      liminf_le_liminf (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun k => F k + G k) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero hZero _
    _ ≤ liminf F atTop + limsup G atTop :=
      liminf_add_le_liminf_add_limsup F G
    _ = (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalUpperDimension n m hn hm A x y := by
      rw [staticPointDimension_dyadic_succ_liminf]
      rfl

open ConditionalUpperChain in
/-- **Fourth link of the chain rule.** The strong dimension of the pair is
at most the strong dimension of the condition plus the upper conditional
dimension of the output.
Lutz–Lutz (2018), Theorem 10, fourth inequality;
N. Lutz (2017), Theorem 5, fourth inequality. -/
theorem euclideanProduct_pointwise_chain_strong_upper_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 ≤
    (staticPointDimensions (euclideanPresentation n) A y).2 +
      euclideanConditionalUpperDimension n m hn hm A x y := by
  obtain ⟨c, hc⟩ := euclideanPointChain m n hm hn A x y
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
  have hAt (k : ℕ) : J k ≤ (F k + G k) + D k := by
    dsimp only [F, G, J, D]
    exact chain_upper_normalized_cost _ _ _ (k + 1) c (by omega)
      (hc (k + 1)).1
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    overhead_succ_tendsto 18 |c|
  calc
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).2 = limsup J atTop := by
      rw [upper_dyadic]
    _ ≤ limsup (fun k => (F k + G k) + D k) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup (fun k => F k + G k) atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hZero _
    _ ≤ limsup F atTop + limsup G atTop :=
      limsup_add_le_limsup_add_limsup F G
    _ = (staticPointDimensions (euclideanPresentation n) A y).2 +
        euclideanConditionalUpperDimension n m hn hm A x y := by
      rw [upper_dyadic]
      rfl

/-- **The full four-term chain rule for conditional point dimensions.**
For every oracle `A`, output `x ∈ ℝᵐ` and condition `y ∈ ℝⁿ`,

`dim^A(y) + dim^A(x | y) ≤ dim^A(x, y) ≤ dim^A(y) + Dim^A(x | y)
  ≤ Dim^A(x, y) ≤ Dim^A(y) + Dim^A(x | y)`.

Lutz–Lutz (2018), Theorem 10; N. Lutz (2017), Theorem 5. -/
theorem euclideanProduct_pointwise_chain
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalLowerDimension n m hn hm A x y ≤
      (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 ∧
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 ≤
      (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalUpperDimension n m hn hm A x y ∧
    (staticPointDimensions (euclideanPresentation n) A y).1 +
        euclideanConditionalUpperDimension n m hn hm A x y ≤
      (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).2 ∧
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).2 ≤
      (staticPointDimensions (euclideanPresentation n) A y).2 +
        euclideanConditionalUpperDimension n m hn hm A x y :=
  ⟨euclideanProduct_pointwise_chain_lower_right m n hm hn A x y,
    euclideanProduct_pointwise_chain_upper_right m n hm hn A x y,
    euclideanProduct_pointwise_chain_mixed_lower_right m n hm hn A x y,
    euclideanProduct_pointwise_chain_strong_upper_right m n hm hn A x y⟩

end Kolmogorov.PointToSet
