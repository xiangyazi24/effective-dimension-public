/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalDimensionRobustness
import EffectiveDimension.Line.ConditionalOracleScale

/-!
# Relative and conditional Euclidean dimensions

The dimension conclusion of Lemma 5 of Lutz–Stull, arXiv:1612.00143: the lower dimension
of a point relative to the oracle of the condition is bounded by its lower conditional
dimension. The finite-precision comparison needed for this conclusion holds with a constant
depending on the condition point, which is fixed when taking the lower limit.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- The dimension assertion of Lutz–Stull, arXiv:1612.00143, Lemma 5,
in arbitrary positive Euclidean dimensions and relative to a base oracle. -/
theorem lutzStull_lemma5_dimension
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation m) (oracleJoin A (pointOracle y)) x).1 ≤
      (conditionalPrecisionDiagonalDimensions m n A x y).1 := by
  obtain ⟨C, c, _, _, htransfer⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales m n hm hn A y
  let B := oracleJoin A (pointOracle y)
  let u : ℕ → ℝ≥0∞ := fun k =>
    normalizedPrecisionComplexity (euclideanPresentation m) B x (dyadicRadius (k + 1))
  let v : ℕ → ℝ≥0∞ := fun k =>
    (conditionalPrecisionComplexityNat m n hm hn A x y (k + 1) (k + 1) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let e : ℕ → ℝ := fun k =>
    (C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) / ((k + 1 : ℕ) : ℝ)
  have hscale : (staticPointDimensions (euclideanPresentation m) B x).1 =
      liminf u atTop := by
    have h := dimension_along_scales (euclideanPresentation m) B x dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
    exact h.trans (liminf_nat_add
      (fun r : ℕ => normalizedPrecisionComplexity (euclideanPresentation m) B x
        (dyadicRadius r)) 1).symm
  have hbound (k : ℕ) : u k ≤ v k + ENNReal.ofReal (e k) := by
    let r := k + 1
    have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le k)
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h :
        (precisionComplexityNat (euclideanPresentation m) B x (dyadicRadius r) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + c) := by
      have hdiag := htransfer x r r le_rfl
      change (precisionComplexityNat (euclideanPresentation m) B x (dyadicRadius r) : ℝ)
        ≤ _ at hdiag
      linarith only [hdiag]
    have hdiv := div_le_div_of_nonneg_right h hr'.le
    rw [add_div] at hdiv
    have hd :=
      ENNReal.ofReal_le_ofReal hdiv
    change normalizedPrecisionComplexity (euclideanPresentation m) B x (dyadicRadius r) ≤ _
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div (euclideanPresentation m)
      B x r hr]
    refine hd.trans (ENNReal.ofReal_add_le.trans_eq ?_)
    change ENNReal.ofReal ((conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) /
          (r : ℝ)) + ENNReal.ofReal (e k) = v k + ENNReal.ofReal (e k)
    simp only [ENNReal.ofReal_div_of_pos hr', ENNReal.ofReal_natCast, v, r]
  have hlog : Tendsto (fun k : ℕ => Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) /
      ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) + 2) atTop atTop := by
      convert (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3) using 1
      funext k
      simp only [Function.comp_def]
      push_cast
      ring
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2)
      1 (-2) 1 one_ne_zero).comp hr
    convert h using 1
    funext k
    simp
  have he : Tendsto (fun k => ENNReal.ofReal (e k)) atTop (𝓝 0) := by
    have hconst := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    have h := (hlog.const_mul C).add hconst
    rw [mul_zero, zero_add] at h
    have h' : Tendsto e atTop (𝓝 0) := by
      refine h.congr (fun k => ?_)
      simp only [Function.comp_def, e, add_div, mul_div_assoc]
    simpa using ENNReal.tendsto_ofReal h'
  calc
    (staticPointDimensions (euclideanPresentation m) B x).1 = liminf u atTop := hscale
    _ ≤ liminf (fun k => v k + ENNReal.ofReal (e k)) atTop :=
      liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf v atTop := ENNReal.liminf_add_of_right_tendsto_zero he v
    _ = (conditionalPrecisionDiagonalDimensions m n A x y).1 := rfl

end Kolmogorov.PointToSet
