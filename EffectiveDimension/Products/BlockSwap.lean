/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.Geometry
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Euclidean.RationalTranslation
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational block transpositions and Euclidean point dimensions

A transposition of the two blocks of a finite rational vector is
computed by splitting its code, interchanging the two code components,
and joining the two reversed components. The corresponding Euclidean
metric map is an isometry. Combining the existing coarse-grid coding
comparison with the computable-code transformation gives a logarithmic
precision error, which disappears in both point-dimension limits.

Neil Lutz, Fractal Intersections and Products via Algorithmic
Dimension, MFCS 2017, Section 5, Theorem 9;
Lutz–Lutz (2018), Theorem 3, rational-center point chain rule.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- A computable transposition of the components of a paired
finite rational-vector description. Lutz (2017), Section 5,
coordinate permutations. -/
def euclideanBlockPairSwapCode (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

/-- Swapping a pair of coded blocks is a computable operation.
Lutz (2017), Section 5, finite-block coding. -/
theorem euclideanBlockPairSwapCode_computable :
    Computable euclideanBlockPairSwapCode := by
  have h : Computable (fun s : BitString =>
      pairCode (decodeSecond s) (decodeFirst s)) := by
    have h := pairCode_computable.comp
      (decodeSecond_computable.pair decodeFirst_computable)
    exact h
  exact h

/-- Transposing the components of an actual pair reverses them
exactly. Lutz (2017), Section 5, rational coding. -/
@[simp] theorem euclideanBlockPairSwapCode_pair
    (u v : BitString) :
    euclideanBlockPairSwapCode (pairCode u v) = pairCode v u := by
  simp only [euclideanBlockPairSwapCode,
    decodeSecond_pairCode, decodeFirst_pairCode]

/-- The computable block permutation on the canonical rational
ideal-center codes of dimensions m+n and n+m.
Lutz (2017), Section 5, Euclidean coordinate permutation. -/
def euclideanBlockSwapCode (m n : ℕ) (s : BitString) : BitString :=
  rationalEuclideanJoinCode n m
    (euclideanBlockPairSwapCode (rationalEuclideanSplitCode m n s))

/-- The rational ideal-center block transposition is computable
uniformly in its input string. Lutz (2017), Section 5,
computable coordinate permutation. -/
theorem euclideanBlockSwapCode_computable (m n : ℕ) :
    Computable (euclideanBlockSwapCode m n) := by
  have hsplit : Computable (rationalEuclideanSplitCode m n) :=
    rationalEuclideanSplitCode_computable m n
  have hswap : Computable (fun s : BitString =>
      euclideanBlockPairSwapCode
        (rationalEuclideanSplitCode m n s)) := by
    have h := euclideanBlockPairSwapCode_computable.comp hsplit
    exact h
  have hjoin : Computable (fun s : BitString =>
      rationalEuclideanJoinCode n m
        (euclideanBlockPairSwapCode
          (rationalEuclideanSplitCode m n s))) := by
    have h := (rationalEuclideanJoinCode_computable n m).comp hswap
    exact h
  exact hjoin

/-- On a rational concatenation, the block-swap decoder exactly
interchanges the two rational coordinate vectors. Lutz (2017),
Section 5, coordinate permutation on ideal centers. -/
@[simp] theorem euclideanBlockSwapCode_append
    (m n : ℕ) (p : Fin m → ℚ) (q : Fin n → ℚ) :
    euclideanBlockSwapCode m n
      (rationalEuclideanVectorCode (m + n) (Fin.append p q)) =
    rationalEuclideanVectorCode (n + m) (Fin.append q p) := by
  simp only [euclideanBlockSwapCode,
    rationalEuclideanSplitCode_vector,
    euclideanBlockPairSwapCode_pair,
    rationalEuclideanJoinCode_pair]

/-- Two successive transpositions recover an encoded rational
concatenation. Lutz (2017), Section 5, block-swap involution. -/
theorem euclideanBlockSwapCode_involutive_on_append
    (m n : ℕ) (p : Fin m → ℚ) (q : Fin n → ℚ) :
    euclideanBlockSwapCode n m
      (euclideanBlockSwapCode m n
        (rationalEuclideanVectorCode (m + n) (Fin.append p q))) =
    rationalEuclideanVectorCode (m + n) (Fin.append p q) := by
  simp only [euclideanBlockSwapCode_append]

/-- Swapping an encoded rational ideal center preserves its
distance from the corresponding swapped real point. The center
index is the original Primcodable rational-vector index, without
an auxiliary presentation. Lutz (2017), Section 5, Euclidean
product isometry. -/
theorem euclideanBlockSwapCode_center_dist
    (m n : ℕ) (p : Fin m → ℚ) (q : Fin n → ℚ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    dist
      ((euclideanPresentation (n + m)).ι
        (decodeBits
          (euclideanBlockSwapCode m n
            (rationalEuclideanVectorCode (m + n) (Fin.append p q)))))
      (euclideanAppend y x) =
    dist
      ((euclideanPresentation (m + n)).ι
        (decodeBits
          (rationalEuclideanVectorCode (m + n) (Fin.append p q))))
      (euclideanAppend x y) := by
  simp only [euclideanBlockSwapCode_append,
    euclideanPresentation_rationalVectorCode_center]
  simpa only [← euclideanAppend_rationalEuclideanPoint] using
    (euclideanAppend_swap_dist
      (rationalEuclideanPoint p) x
      (rationalEuclideanPoint q) y).symm

/-- A fixed computable swap of two string components changes
relative prefix complexity by at most one uniform constant in
either direction. Lutz (2017), Section 5, oracle-relative
coding of coordinate permutations. -/
theorem oracle_euclideanBlockPairSwapCode_equiv (A : Set ℕ) :
    ∃ c : ℕ, ∀ u v : BitString,
      (oracleComplexity A (pairCode u v) ≤
        oracleComplexity A (pairCode v u) + c) ∧
      (oracleComplexity A (pairCode v u) ≤
        oracleComplexity A (pairCode u v) + c) := by
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le A euclideanBlockPairSwapCode
      euclideanBlockPairSwapCode_computable
  refine ⟨c, ?_⟩
  intro u v
  constructor
  · simpa only [oracleComplexity, euclideanBlockPairSwapCode_pair] using
      hc (pairCode v u) []
  · simpa only [oracleComplexity, euclideanBlockPairSwapCode_pair] using
      hc (pairCode u v) []

/-- Computing the transposed rational ideal-center code changes
relative prefix complexity by at most a single constant depending
on the two fixed block dimensions and the base oracle.
Lutz (2017), Section 5, oracle-relative coordinate permutations. -/
theorem oracle_euclideanBlockSwapCode_cost
    (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (p : Fin m → ℚ) (q : Fin n → ℚ),
      oracleComplexity A
        (rationalEuclideanVectorCode (n + m) (Fin.append q p)) ≤
      oracleComplexity A
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) +
        c := by
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le A
      (euclideanBlockSwapCode m n)
      (euclideanBlockSwapCode_computable m n)
  refine ⟨c, ?_⟩
  intro p q
  simpa only [oracleComplexity, euclideanBlockSwapCode_append] using
    hc (rationalEuclideanVectorCode (m + n) (Fin.append p q)) []

/-- Swapping two appended Euclidean coordinate blocks preserves
their oracle-relative dyadic precision complexity up to a two-sided
logarithmic overhead, uniform in the points and precision.
The comparison uses the computable transposition of actual
rational ideal-center codes.
Lutz (2017), Section 5; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_swap_precision_log
    (m n : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin m))
        (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
        ((precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation (n + m)) A
            (euclideanAppend y x) (dyadicRadius r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((precisionComplexityNat (euclideanPresentation (n + m)) A
          (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation (m + n)) A
            (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨cXY, hXY⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A (m + n)
  obtain ⟨cYX, hYX⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A (n + m)
  obtain ⟨cSwapXY, hSwapXY⟩ :=
    oracle_euclideanBlockSwapCode_cost A m n
  obtain ⟨cSwapYX, hSwapYX⟩ :=
    oracle_euclideanBlockSwapCode_cost A n m
  let C : ℝ :=
    |cXY| + |cYX| + (cSwapXY : ℝ) + (cSwapYX : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCforward :
      cXY + cYX + (cSwapYX : ℝ) ≤ C := by
    dsimp only [C]
    have hs : (0 : ℝ) ≤ (cSwapXY : ℝ) := Nat.cast_nonneg _
    linarith only [le_abs_self cXY, le_abs_self cYX, hs]
  have hCbackward :
      cXY + cYX + (cSwapXY : ℝ) ≤ C := by
    dsimp only [C]
    have hs : (0 : ℝ) ≤ (cSwapYX : ℝ) := Nat.cast_nonneg _
    linarith only [le_abs_self cXY, le_abs_self cYX, hs]
  refine ⟨C, hC, ?_⟩
  intro x y r
  let p : Fin m → ℚ := realDyadicGrid x r
  let q : Fin n → ℚ := realDyadicGrid y r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hXYup :
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) : ℝ) +
          4 * L + cXY := by
    simpa only [realDyadicGrid_append, p, q, L] using
      (hXY (euclideanAppend x y) r).1
  have hXYdown :
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          4 * L + cXY := by
    simpa only [realDyadicGrid_append, p, q, L] using
      (hXY (euclideanAppend x y) r).2
  have hYXup :
      (precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + m) (Fin.append q p)) : ℝ) +
          4 * L + cYX := by
    simpa only [realDyadicGrid_append, p, q, L] using
      (hYX (euclideanAppend y x) r).1
  have hYXdown :
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + m) (Fin.append q p)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) +
          4 * L + cYX := by
    simpa only [realDyadicGrid_append, p, q, L] using
      (hYX (euclideanAppend y x) r).2
  have hEncodedXY :
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + m) (Fin.append q p)) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) : ℝ) +
        (cSwapXY : ℝ) := by
    exact_mod_cast hSwapXY p q
  have hEncodedYX :
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + m) (Fin.append q p)) : ℝ) +
        (cSwapYX : ℝ) := by
    exact_mod_cast hSwapYX q p
  constructor
  · change
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) +
        8 * L + C
    linarith only [hXYup, hEncodedYX, hYXdown, hCforward]
  · change
      (precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        8 * L + C
    linarith only [hYXup, hEncodedXY, hXYdown, hCbackward]

private theorem euclideanBlockSwap_logarithm_div_tendsto_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (nhds 0) := by
  have hshift :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hquot :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hshift).tendsto_div_nhds_zero
  have hmult :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have h := hquot.mul hmult
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by
    exact_mod_cast hr.ne'
  have hshiftzero : (r : ℝ) + 2 ≠ 0 := by
    positivity
  field_simp

private theorem euclideanBlockSwap_logarithmic_error_tendsto_zero
    (C : ℝ) :
    Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)))
        atTop (nhds (0 : ℝ≥0∞)) := by
  have hreal :
      Tendsto (fun r : ℕ =>
        (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ))
        atTop (nhds (0 : ℝ)) := by
    have h :=
      (euclideanBlockSwap_logarithm_div_tendsto_zero.const_mul
        (C / Real.log 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat C)
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun r => ?_)
    simp only [Real.logb]
    ring
  simpa using ENNReal.tendsto_ofReal hreal

private theorem euclideanBlockSwap_normalized_cost_le
    (p q r : ℕ) (C : ℝ)
    (hr : 0 < r)
    (h :
      (p : ℝ) ≤ (q : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (p : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (q : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast hr
  have hdiv :
      (p : ℝ) / (r : ℝ) ≤
        (q : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
    calc
      (p : ℝ) / (r : ℝ) ≤
          ((q : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) :=
        div_le_div_of_nonneg_right h hrpos.le
      _ = (q : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
        ring
  calc
    (p : ℝ≥0∞) / (r : ℝ≥0∞) =
        ENNReal.ofReal ((p : ℝ) / (r : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          ((q : ℝ) / (r : ℝ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((q : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) :=
        ENNReal.ofReal_add_le
    _ = (q : ℝ≥0∞) / (r : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]

/-- A uniform logarithmic comparison of dyadic precision costs
between two finite-dimensional Euclidean spaces transfers both
lower and upper effective point dimensions. This applies across
different ambient dimensions and presentations, rather than only
to translations inside one Euclidean space.
Lutz (2017), Section 3; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanPointDimensions_le_of_logarithmic_precision
    (d e : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin e))
    (C : ℝ)
    (h : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation d) A
        z (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation e) A
        w (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation d) A z).1 ≤
      (staticPointDimensions (euclideanPresentation e) A w).1 ∧
    (staticPointDimensions (euclideanPresentation d) A z).2 ≤
      (staticPointDimensions (euclideanPresentation e) A w).2 := by
  have hpos : ∀ r : ℕ, 0 < dyadicRadius r := dyadicRadius_pos
  have hzero : Tendsto dyadicRadius atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hratio := tendsto_log_dyadicRadius_succ_div
  have hlowZ :=
    dimension_along_scales
      (euclideanPresentation d) A z dyadicRadius hpos hzero hratio
  have hlowW :=
    dimension_along_scales
      (euclideanPresentation e) A w dyadicRadius hpos hzero hratio
  have huppZ :=
    dimension_along_scales_upper
      (euclideanPresentation d) A z dyadicRadius hpos hzero hratio
  have huppW :=
    dimension_along_scales_upper
      (euclideanPresentation e) A w dyadicRadius hpos hzero hratio
  have herror :=
    euclideanBlockSwap_logarithmic_error_tendsto_zero C
  have hbound : ∀ᶠ r : ℕ in atTop,
      normalizedPrecisionComplexity (euclideanPresentation d)
        A z (dyadicRadius r) ≤
      normalizedPrecisionComplexity (euclideanPresentation e)
        A w (dyadicRadius r) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation d) A z r hr,
      normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation e) A w r hr]
    have hcost :=
      euclideanBlockSwap_normalized_cost_le
        (precisionComplexityNat (euclideanPresentation d)
          A z (dyadicRadius r))
        (precisionComplexityNat (euclideanPresentation e)
          A w (dyadicRadius r))
        r C hr (h r)
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast hr
    simpa only [ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_natCast] using hcost
  constructor
  · rw [hlowZ, hlowW]
    calc
      liminf (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation d)
            A z (dyadicRadius r)) atTop ≤
        liminf (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation e)
            A w (dyadicRadius r) +
            ENNReal.ofReal
              ((C * Real.logb 2 ((r : ℝ) + 2) + C) /
                (r : ℝ))) atTop :=
        liminf_le_liminf hbound
          (by isBoundedDefault) (by isBoundedDefault)
      _ = liminf (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation e)
            A w (dyadicRadius r)) atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero herror _
  · rw [huppZ, huppW]
    calc
      limsup (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation d)
            A z (dyadicRadius r)) atTop ≤
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation e)
            A w (dyadicRadius r) +
            ENNReal.ofReal
              ((C * Real.logb 2 ((r : ℝ) + 2) + C) /
                (r : ℝ))) atTop :=
        limsup_le_limsup hbound
          (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation e)
            A w (dyadicRadius r)) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero herror _

/-- Interchanging the two appended Euclidean coordinate blocks
preserves both lower and upper oracle-relative effective point
dimensions. This holds for every oracle and every pair of
positive block dimensions. Lutz (2017), Section 5, product
coordinate symmetry; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_dimensions_swap
    (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y) =
    staticPointDimensions (euclideanPresentation (n + m)) A
      (euclideanAppend y x) := by
  obtain ⟨C₀, hC₀, hcost₀⟩ :=
    euclideanAppend_swap_precision_log m n A
  let C : ℝ := C₀ + 8
  have hcost : ∀ (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + m)) A
          (euclideanAppend y x) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    intro x y r
    obtain ⟨h1, h2⟩ := hcost₀ x y r
    have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hm := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀ : (8 : ℝ) ≤ C₀ + 8) hl
    dsimp only [C]
    constructor
    · linarith only [h1, hm]
    · linarith only [h2, hm]
  obtain ⟨hloXY, hupXY⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (m + n) (n + m) A
      (euclideanAppend x y) (euclideanAppend y x) C
      (fun r => (hcost x y r).1)
  obtain ⟨hloYX, hupYX⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (n + m) (m + n) A
      (euclideanAppend y x) (euclideanAppend x y) C
      (fun r => (hcost x y r).2)
  apply Prod.ext
  · exact le_antisymm hloXY hloYX
  · exact le_antisymm hupXY hupYX

/-- The lower-dimension component of the Euclidean block-swap
invariance theorem. Lutz (2017), Section 5, product dimensions. -/
theorem euclideanAppend_dimension_swap
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).1 =
    (staticPointDimensions (euclideanPresentation (n + m)) A
      (euclideanAppend y x)).1 := by
  obtain ⟨C₀, hC₀, hcost₀⟩ :=
    euclideanAppend_swap_precision_log m n A
  let C : ℝ := C₀ + 8
  have hcost : ∀ (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + m)) A
          (euclideanAppend y x) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    intro x y r
    obtain ⟨h1, h2⟩ := hcost₀ x y r
    have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hm := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀ : (8 : ℝ) ≤ C₀ + 8) hl
    dsimp only [C]
    constructor
    · linarith only [h1, hm]
    · linarith only [h2, hm]
  obtain ⟨hxy, _⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (m + n) (n + m) A
      (euclideanAppend x y) (euclideanAppend y x) C
      (fun r => (hcost x y r).1)
  obtain ⟨hyx, _⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (n + m) (m + n) A
      (euclideanAppend y x) (euclideanAppend x y) C
      (fun r => (hcost x y r).2)
  exact le_antisymm hxy hyx

/-- The upper-dimension component of the Euclidean block-swap
invariance theorem, including zero-dimensional blocks.
Lutz (2017), Section 5, product dimensions. -/
theorem euclideanAppend_strongDimension_swap
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 =
    (staticPointDimensions (euclideanPresentation (n + m)) A
      (euclideanAppend y x)).2 := by
  obtain ⟨C₀, hC₀, hcost₀⟩ :=
    euclideanAppend_swap_precision_log m n A
  let C : ℝ := C₀ + 8
  have hcost : ∀ (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + m)) A
          (euclideanAppend y x) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation (n + m)) A
        (euclideanAppend y x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    intro x y r
    obtain ⟨h1, h2⟩ := hcost₀ x y r
    have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hm := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀ : (8 : ℝ) ≤ C₀ + 8) hl
    dsimp only [C]
    constructor
    · linarith only [h1, hm]
    · linarith only [h2, hm]
  obtain ⟨_, hxy⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (m + n) (n + m) A
      (euclideanAppend x y) (euclideanAppend y x) C
      (fun r => (hcost x y r).1)
  obtain ⟨_, hyx⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (n + m) (m + n) A
      (euclideanAppend y x) (euclideanAppend x y) C
      (fun r => (hcost x y r).2)
  exact le_antisymm hxy hyx

end Kolmogorov.PointToSet

