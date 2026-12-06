/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.RationalTranslation
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Oracle.LiteralLength
import KolmogorovMathlib.Oracle.Joins
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full relative effective dimension almost everywhere in Euclidean space

For each fixed oracle, Hausdorff sublevels of lower constructive
point dimension below the ambient dimension have zero Euclidean volume.
An arbitrary finite-dimensional dyadic grid description gives the
complementary upper point-dimension bound, also in dimension zero.

References: Lutz–Lutz (2018), Theorems 3 and 5;
Stull (2022), Section 5, point-to-set and relative dimension.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal Computability BigOperators

/-- Any Euclidean set of Hausdorff dimension strictly smaller than
the ambient finite dimension has zero volume.
Lutz–Lutz (2018), Theorem 5, Hausdorff-measure comparison. -/
theorem euclidean_volume_eq_zero_of_dimH_lt_ambient
    (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : dimH S < (n : ℝ≥0∞)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) S = 0 := by
  have hHausdorff :
      (μH[(n : NNReal)] : Measure (EuclideanSpace ℝ (Fin n))) S = 0 := by
    exact hausdorffMeasure_of_dimH_lt
      (s := S) (d := (n : NNReal)) (by exact_mod_cast hS)
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin n))) S =
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) S := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    _ = 0 := by
      rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def
        (X := EuclideanSpace ℝ (Fin n)) n]
      have hReal :
          (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) S = 0 := by
        simpa only [NNReal.coe_natCast] using hHausdorff
      rw [Measure.smul_apply, hReal, smul_zero]

/-- A strict sublevel of the lower relative effective point dimension
below the Euclidean ambient dimension is volume-null for each
previously fixed oracle. Lutz–Lutz (2018), Theorem 5,
Hausdorff point-to-set inequality. -/
theorem euclidean_lower_relative_dimension_sublevel_null
    (n : ℕ) (A : Set ℕ) {s : ℝ≥0∞}
    (hs : s < (n : ℝ≥0∞)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {z | (staticPointDimensions
        (euclideanPresentation n) A z).1 ≤ s} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | (staticPointDimensions
      (euclideanPresentation n) A z).1 ≤ s}
  have hS :
      dimH S ≤ s := by
    calc
      dimH S ≤
        ⨆ z ∈ S,
          (staticPointDimensions (euclideanPresentation n) A z).1 :=
        hausdorffLeSupPointDimension
          (euclideanPresentation n) S A
      _ ≤ s := by
        refine iSup_le fun z => iSup_le fun hz => ?_
        exact hz
  change (volume : Measure (EuclideanSpace ℝ (Fin n))) S = 0
  exact euclidean_volume_eq_zero_of_dimH_lt_ambient
    n S (hS.trans_lt hs)

/-- Relative to any fixed oracle, almost every point in Euclidean
space has lower effective point dimension at least the ambient
dimension; this includes the zero-dimensional space.
Lutz–Lutz (2018), Theorem 5, Hausdorff sublevel argument. -/
theorem euclidean_ae_lower_relative_dimension_ge
    (n : ℕ) (A : Set ℕ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (n : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation n) A z).1 := by
  cases n with
  | zero =>
      simpa only [Nat.cast_zero] using
        (Filter.Eventually.of_forall
          (fun z : EuclideanSpace ℝ (Fin 0) =>
            (zero_le : (0 : ℝ≥0∞) ≤
              (staticPointDimensions (euclideanPresentation 0) A z).1)))
  | succ n =>
      let a : ℕ → ℝ≥0∞ := fun k =>
        ENNReal.ofReal
          ((↑(n + 1) : ℝ) - 1 / ((k : ℝ) + 1))
      have ha : ∀ k, a k < ((n + 1 : ℕ) : ℝ≥0∞) := by
        intro k
        change ENNReal.ofReal
          ((↑(n + 1) : ℝ) - 1 / ((k : ℝ) + 1)) <
          ((n + 1 : ℕ) : ℝ≥0∞)
        rw [← ENNReal.ofReal_natCast]
        apply (ENNReal.ofReal_lt_ofReal_iff
          (by exact_mod_cast (Nat.succ_pos n :
            0 < n + 1))).2
        have hd : 0 < (k : ℝ) + 1 := by positivity
        have hf : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hd
        linarith only [hf]
      have hreal : Tendsto (fun k : ℕ =>
          ((n + 1 : ℕ) : ℝ) - 1 / ((k : ℝ) + 1))
          atTop (nhds ((n + 1 : ℕ) : ℝ)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := ((n + 1 : ℕ) : ℝ))).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim :
          Tendsto a atTop (nhds ((n + 1 : ℕ) : ℝ≥0∞)) := by
        simpa only [a, ENNReal.ofReal_natCast] using
          ENNReal.tendsto_ofReal hreal
      have hAE : ∀ k : ℕ,
          ∀ᵐ z ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (n + 1)))),
            a k < (staticPointDimensions
              (euclideanPresentation (n + 1)) A z).1 := by
        intro k
        rw [ae_iff]
        simpa only [not_lt] using
          euclidean_lower_relative_dimension_sublevel_null
            (n + 1) A (ha k)
      filter_upwards [ae_all_iff.mpr hAE] with z hz
      exact le_of_tendsto' hlim (fun k => (hz k).le)

private theorem euclideanNat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hpow : 0 < 2 ^ n := by positivity
    omega

private theorem euclideanLogb_two_pow (n : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private theorem euclideanNat_le_two_pow_succ (n : ℕ) :
    n ≤ 2 ^ (n + 1) := by
  have h := euclideanNat_lt_two_pow n
  have hp : 0 < 2 ^ n := by positivity
  rw [pow_succ]
  omega

private theorem euclideanLogb_bounded_binary (r k : ℕ)
    (hk : k ≤ 2 ^ (r + 1)) :
    Real.logb 2 ((k : ℝ) + 1) ≤ (r : ℝ) + 2 := by
  have hpow : 0 < 2 ^ (r + 1) := by positivity
  have hbound : k + 1 ≤ 2 ^ (r + 2) := by
    calc
      k + 1 ≤ 2 ^ (r + 1) + 1 := Nat.add_le_add_right hk 1
      _ ≤ 2 ^ (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
        omega
  have hboundReal : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hbound
  calc
    Real.logb 2 ((k : ℝ) + 1) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hboundReal
    _ = (r : ℝ) + 2 := by
      rw [euclideanLogb_two_pow]
      push_cast
      ring

private theorem euclideanSignedNumerator_bounds
    (t : ℝ) (r : ℕ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ∧
    ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ≤ (2 : ℤ) ^ (r + 1) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hlo : -(2 : ℝ) ^ r ≤ t * (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.1 hp.le
    nlinarith
  have hhi : t * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.2 hp.le
    nlinarith
  have hcast : (((2 : ℤ) ^ r : ℤ) : ℝ) = (2 : ℝ) ^ r := by
    norm_cast
  have hfloorLo : -((2 : ℤ) ^ r) ≤ ⌊t * (2 : ℝ) ^ r⌋ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, hcast] using hlo
  have hfloorHi : ⌊t * (2 : ℝ) ^ r⌋ ≤ (2 : ℤ) ^ r := by
    have hlt : ⌊t * (2 : ℝ) ^ r⌋ < (2 : ℤ) ^ r + 1 :=
      (Int.floor_lt).mpr (by push_cast; linarith)
    omega
  have hpow : (2 : ℤ) ^ (r + 1) =
      (2 : ℤ) ^ r + (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  constructor
  · omega
  · rw [hpow]
    omega

/-- The framed decoder of a dyadic grid word: a precision word followed by
one numerator word for each coordinate, with offset `2^precision`.
Lutz–Lutz (2018), Theorem 3, rational dyadic coding. -/
def euclideanGridWordDecoder
    (d : ℕ) (xs : List BitString) : BitString :=
  let r := decodeBits (xs.getD 0 [])
  rationalEuclideanVectorCode d
    (fun j =>
      ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
        (((2 : ℕ) ^ r : ℕ) : ℚ)) * ((2 : ℚ) ^ r)⁻¹)

/-- The framed grid-word decoder is computable. -/
theorem euclideanGridWordDecoder_computable (d : ℕ) :
    Computable (euclideanGridWordDecoder d) := by
  have hread (k : ℕ) :
      Computable (fun xs : List BitString =>
        decodeBits (xs.getD k [])) :=
    decodeBits_computable.comp
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const k)).to_comp
  have hpow :
      Computable (fun xs : List BitString =>
        (2 : ℕ) ^ decodeBits (xs.getD 0 [])) :=
    comp_pow.comp (hread 0)
  have hpowRat :
      Computable (fun xs : List BitString =>
        (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp hpow
  have hinv :
      Computable (fun xs : List BitString =>
        ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable_rational_dyadic_unit.comp (hread 0)
  have hcoord (j : Fin d) :
      Computable (fun xs : List BitString =>
        ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
          (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) := by
    have hnum := computable_nat_to_rat.comp (hread (j.val + 1))
    have hsub := computable₂_ratSub.comp hnum hpowRat
    have h := computable₂_ratMul.comp hsub hinv
    exact h
  have hvec :
      Computable (fun xs : List BitString =>
        fun j : Fin d =>
          ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
            (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
            ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) := by
    have h := computable_rational_coordinates _ hcoord
    exact h
  have h := (rationalEuclideanVectorCode_computable d).comp hvec
  exact h

private theorem euclideanLogb_shift (t : ℕ) :
    Real.logb 2 ((t : ℝ) + 2) ≤ (t : ℝ) + 2 := by
  have hn : t + 2 ≤ 2 ^ (t + 2) :=
    (euclideanNat_lt_two_pow (t + 2)).le
  have hr : (t : ℝ) + 2 ≤ (2 : ℝ) ^ (t + 2) := by
    exact_mod_cast hn
  have hh := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (t : ℝ) + 2) hr
  rw [euclideanLogb_two_pow] at hh
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hh

/-- The framed finite-coordinate decoder gives a uniform
d-dimensional precision-cost upper bound inside the
closed unit coordinate box. The coefficient of precision
is exactly d, while the remaining logarithmic coefficient
may depend on d and the fixed oracle.
Lutz–Lutz (2018), Theorem 3, rational dyadic coding. -/
theorem euclidean_box_precision_upper
    (d : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, z j ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ r : ℕ,
          (precisionComplexityNat (euclideanPresentation d) A z
            (dyadicRadius r) : ℝ) ≤
          (d : ℝ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  obtain ⟨cFrame, hFrame⟩ :=
    oracleComplexity_framed_le_length_add_log A (d + 1)
      (euclideanGridWordDecoder d)
      (euclideanGridWordDecoder_computable d)
  let h : ℕ := dyadicGridShift d
  let B : ℝ := 2 * (d : ℝ) + 3
  let D : ℝ := 3 * (d : ℝ) + 1 +
    2 * ((d : ℝ) + 1) * ((d : ℝ) + 3) + |cFrame|
  let C : ℝ := B + (d : ℝ) * (h : ℝ) +
    B * ((h : ℝ) + 2) + D + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hNh : 0 ≤ (d : ℝ) * (h : ℝ) := by positivity
  have hBh : 0 ≤ B * ((h : ℝ) + 2) := by positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hB, hD, hNh, hBh]
  refine ⟨C, hC, ?_⟩
  intro z hz r
  let t : ℕ := r + h
  let e : Fin d → ℕ := fun j =>
    (⌊z j * (2 : ℝ) ^ t⌋ + (2 : ℤ) ^ t).toNat
  have heq (j : Fin d) :
      ((e j : ℕ) : ℤ) =
        ⌊z j * (2 : ℝ) ^ t⌋ + (2 : ℤ) ^ t :=
    Int.toNat_of_nonneg (euclideanSignedNumerator_bounds
      (z j) t (hz j)).1
  have heBound (j : Fin d) : e j ≤ 2 ^ (t + 1) := by
    have hh := (euclideanSignedNumerator_bounds (z j) t (hz j)).2
    rw [← heq j] at hh
    exact_mod_cast hh
  let xs : List BitString :=
    natBits t :: List.ofFn (fun j : Fin d => natBits (e j))
  have hread0 : decodeBits (xs.getD 0 []) = t := by
    simp [xs, natBits, decodeBits_natBits]
  have hread (j : Fin d) :
      decodeBits (xs.getD (j.val + 1) []) = e j := by
    dsimp only [xs]
    rw [List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [j.isLt, natBits, decodeBits_natBits]
  have hdecoder :
      euclideanGridWordDecoder d xs =
        rationalEuclideanVectorCode d (realDyadicGrid z t) := by
    unfold euclideanGridWordDecoder
    dsimp only
    congr 1
    funext j
    rw [hread0, hread j]
    have hcast :
        (e j : ℚ) =
          (⌊z j * (2 : ℝ) ^ t⌋ : ℚ) + (2 : ℚ) ^ t := by
      exact_mod_cast heq j
    change
      ((e j : ℚ) - (((2 : ℕ) ^ t : ℕ) : ℚ)) *
        ((2 : ℚ) ^ t)⁻¹ =
        (⌊z j * (2 : ℝ) ^ t⌋ : ℚ) / (2 : ℚ) ^ t
    rw [hcast]
    push_cast
    ring
  have hlen : xs.length = d + 1 := by simp [xs]
  have hframe :
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z t)) : ℝ) ≤
        ((xs.map List.length).sum : ℝ) +
          2 * ((d + 1 : ℕ) : ℝ) *
            Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) +
          cFrame := by
    have hh := hFrame xs hlen
    rw [hdecoder] at hh
    linarith only [hh]
  have hlog : 0 ≤ Real.logb 2 ((t : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith only [ht]
  have hbits (j : Fin d) :
      ((Nat.bits (e j)).length : ℝ) ≤ (t : ℝ) + 3 := by
    have hlen := length_bits_le_logb_add_one (e j)
    have hlogBound :=
      euclideanLogb_bounded_binary t (e j) (heBound j)
    linarith only [hlen, hlogBound]
  have hbitsT :
      ((Nat.bits t).length : ℝ) ≤
        Real.logb 2 ((t : ℝ) + 2) + 1 := by
    have hh := length_bits_le_logb_add_one t
    have hle := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      (show (t : ℝ) + 1 ≤ (t : ℝ) + 2 by linarith)
    linarith only [hh, hle]
  have hsumLen :
      ((xs.map List.length).sum : ℝ) =
        ((Nat.bits t).length : ℝ) +
          ∑ j : Fin d, ((Nat.bits (e j)).length : ℝ) := by
    simp [xs, natBits, List.map_ofFn, List.sum_ofFn]
  have hsumBits :
      (∑ j : Fin d, ((Nat.bits (e j)).length : ℝ)) ≤
        (d : ℝ) * ((t : ℝ) + 3) := by
    calc
      (∑ j : Fin d, ((Nat.bits (e j)).length : ℝ)) ≤
          ∑ _j : Fin d, ((t : ℝ) + 3) :=
        Finset.sum_le_sum (by intro j hj; exact hbits j)
      _ = (d : ℝ) * ((t : ℝ) + 3) := by
        rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hsum :
      ((xs.map List.length).sum : ℝ) ≤
        (d : ℝ) * ((t : ℝ) + 3) +
        Real.logb 2 ((t : ℝ) + 2) + 1 := by
    linarith only [hsumLen, hsumBits, hbitsT]
  have hlogLinear := euclideanLogb_shift t
  have hlenLinear :
      ((xs.map List.length).sum : ℝ) + 2 ≤
        (2 : ℝ) * ((d : ℝ) + 2) * ((t : ℝ) + 2) := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hdt := mul_nonneg hd ht
    nlinarith only [hsum, hlogLinear, hd, ht, hdt]
  have hfactorNat : 2 * (d + 2) ≤ 2 ^ (d + 3) := by
    have hp := (euclideanNat_lt_two_pow (d + 2)).le
    rw [show d + 3 = (d + 2) + 1 by omega, pow_succ]
    omega
  have hfactor :
      (2 : ℝ) * ((d : ℝ) + 2) ≤ (2 : ℝ) ^ (d + 3) := by
    exact_mod_cast hfactorNat
  have hlenPow :
      ((xs.map List.length).sum : ℝ) + 2 ≤
        (2 : ℝ) ^ (d + 3) * ((t : ℝ) + 2) :=
    hlenLinear.trans
      (mul_le_mul_of_nonneg_right hfactor (by positivity))
  have hlogSum :
      Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) ≤
        Real.logb 2 ((t : ℝ) + 2) + ((d : ℝ) + 3) := by
    have hh := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) <
        ((xs.map List.length).sum : ℝ) + 2)
      hlenPow
    have hrewrite :
        Real.logb 2 ((2 : ℝ) ^ (d + 3) * ((t : ℝ) + 2)) =
          Real.logb 2 ((t : ℝ) + 2) + ((d : ℝ) + 3) := by
      rw [Real.logb_mul (by positivity : (2 : ℝ) ^ (d + 3) ≠ 0)
        (by positivity : ((t : ℝ) + 2) ≠ 0)]
      rw [euclideanLogb_two_pow]
      push_cast
      ring
    linarith only [hh, hrewrite]
  have hFrameScaled :
      2 * ((d : ℝ) + 1) *
          Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) ≤
        2 * ((d : ℝ) + 1) *
          (Real.logb 2 ((t : ℝ) + 2) + ((d : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_left hlogSum (by positivity)
  have hframeCast :
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z t)) : ℝ) ≤
      ((xs.map List.length).sum : ℝ) +
        2 * ((d : ℝ) + 1) *
          Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) +
        cFrame := by
    simpa only [Nat.cast_add, Nat.cast_one] using hframe
  have hgrid :
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z t)) : ℝ) ≤
        (d : ℝ) * (t : ℝ) +
        B * Real.logb 2 ((t : ℝ) + 2) + D := by
    dsimp only [B, D]
    nlinarith only [hframeCast, hsum, hFrameScaled,
      le_abs_self cFrame]
  have hprecision :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z t)) : ℝ) := by
    have hh := euclideanPrecisionComplexity_le_fineGridCode A z r
    simpa only [t, h] using (show
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode d
          (realDyadicGrid z (r + dyadicGridShift d))) : ℝ) by
        exact_mod_cast hh)
  have htreal : (t : ℝ) = (r : ℝ) + (h : ℝ) := by
    dsimp only [t]
    push_cast
    ring
  have hlogShift :
      Real.logb 2 ((t : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) + ((h : ℝ) + 2) := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hbound : (t : ℝ) + 2 ≤
        ((h : ℝ) + 1) * ((r : ℝ) + 2) := by
      nlinarith only [htreal, hr, hh, mul_nonneg hh hr]
    have hlogB := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (t : ℝ) + 2)
      hbound
    have hlogProduct :
        Real.logb 2 (((h : ℝ) + 1) * ((r : ℝ) + 2)) =
          Real.logb 2 ((r : ℝ) + 2) +
            Real.logb 2 ((h : ℝ) + 1) := by
      rw [Real.logb_mul
        (by positivity : ((h : ℝ) + 1) ≠ 0)
        (by positivity : ((r : ℝ) + 2) ≠ 0)]
      ring
    have hlogH :
        Real.logb 2 ((h : ℝ) + 1) ≤ (h : ℝ) + 2 := by
      have hmono := Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < (h : ℝ) + 1)
        (show (h : ℝ) + 1 ≤ (h : ℝ) + 2 by linarith)
      exact hmono.trans (euclideanLogb_shift h)
    linarith only [hlogB, hlogProduct, hlogH]
  have hlogScaled :
      B * Real.logb 2 ((t : ℝ) + 2) ≤
        B * Real.logb 2 ((r : ℝ) + 2) +
          B * ((h : ℝ) + 2) := by
    have hh := mul_le_mul_of_nonneg_left hlogShift hB
    nlinarith only [hh]
  have hCcoeff : B ≤ C := by
    dsimp only [C]
    linarith only [hNh, hBh, hD]
  have hCconst :
      (d : ℝ) * (h : ℝ) +
        B * ((h : ℝ) + 2) + D ≤ C := by
    dsimp only [C]
    linarith only [hB]
  have hlogR : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCscaled :=
    mul_le_mul_of_nonneg_right hCcoeff hlogR
  have htrealMul :
      (d : ℝ) * (t : ℝ) =
        (d : ℝ) * (r : ℝ) + (d : ℝ) * (h : ℝ) := by
    rw [htreal]
    ring
  change
    (precisionComplexityNat (euclideanPresentation d) A z
      (dyadicRadius r) : ℝ) ≤
    (d : ℝ) * (r : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C
  linarith only [hprecision, hgrid, hlogScaled,
    hCscaled, hCconst, htrealMul]


private theorem euclidean_log_over_precision_zero :
    Tendsto (fun r : ℕ =>
      Real.logb 2 ((r : ℝ) + 2) / (r : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have H := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right Filter.atTop 2
        tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul,
    add_neg_cancel_right] using H

/-- A linear-precision Euclidean complexity upper bound with
leading coefficient the ambient dimension forces upper
oracle-relative dimension at most that dimension.
Lutz–Lutz (2018), Theorem 3, normalized dyadic complexity. -/
theorem euclidean_upper_relative_dimension_le_ambient_of_cost
    (d : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (C : ℝ)
    (hCost : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
          (d : ℝ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation d) A z).2 ≤
      (d : ℝ≥0∞) := by
  let f : ℕ → ℝ≥0∞ := fun r =>
    (precisionComplexityNat (euclideanPresentation d) A z
      (dyadicRadius (r + 1)) : ℝ≥0∞) /
      ((r + 1 : ℕ) : ℝ≥0∞)
  let g : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal
      (((d : ℝ) * ((r + 1 : ℕ) : ℝ) +
        C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
        ((r + 1 : ℕ) : ℝ))
  have hf (r : ℕ) : f r ≤ g r := by
    have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hh := hCost (r + 1)
    have hdiv :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (r + 1)) : ℝ) /
          ((r + 1 : ℕ) : ℝ) ≤
      ((d : ℝ) * ((r + 1 : ℕ) : ℝ) +
        C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
          ((r + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hh hrpos.le
    have hENN := ENNReal.ofReal_le_ofReal hdiv
    simpa only [f, g, ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_natCast] using hENN
  have hsucc : Tendsto (fun r : ℕ => r + 1)
      atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hLog :
      Tendsto
        (fun r : ℕ =>
          Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) /
            ((r + 1 : ℕ) : ℝ))
        atTop (nhds (0 : ℝ)) :=
    euclidean_log_over_precision_zero.comp hsucc
  have hConst :
      Tendsto (fun r : ℕ =>
        C / ((r + 1 : ℕ) : ℝ))
        atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def] using
      (Tendsto.const_div_atTop tendsto_natCast_atTop_atTop C).comp hsucc
  have hReal :
      Tendsto
        (fun r : ℕ =>
          ((d : ℝ) * ((r + 1 : ℕ) : ℝ) +
            C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
              ((r + 1 : ℕ) : ℝ))
        atTop (nhds (d : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (d : ℝ))).add
      (hLog.const_mul C)).add hConst
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun r => ?_)
    have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr]
  have hG : Tendsto g atTop (nhds (d : ℝ≥0∞)) := by
    simpa only [g, ENNReal.ofReal_natCast] using
      ENNReal.tendsto_ofReal hReal
  have hscales :
      (staticPointDimensions (euclideanPresentation d) A z).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity
            (euclideanPresentation d) A z (dyadicRadius r)) atTop :=
    dimension_along_scales_upper (euclideanPresentation d) A z dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hsuccScales :
      (staticPointDimensions (euclideanPresentation d) A z).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity
            (euclideanPresentation d) A z (dyadicRadius (r + 1))) atTop := by
    rw [hscales]
    exact (limsup_nat_add
      (fun r : ℕ =>
        normalizedPrecisionComplexity
          (euclideanPresentation d) A z (dyadicRadius r)) 1).symm
  have hfScales :
      (staticPointDimensions (euclideanPresentation d) A z).2 =
        limsup f atTop := by
    rw [hsuccScales]
    congr 1
    funext r
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation d) A z (r + 1) (by omega)]
    have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    simp only [f, ENNReal.ofReal_div_of_pos hr,
      ENNReal.ofReal_natCast]
  calc
    (staticPointDimensions (euclideanPresentation d) A z).2 =
        limsup f atTop := hfScales
    _ ≤ limsup g atTop :=
      limsup_le_limsup (Eventually.of_forall hf)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = (d : ℝ≥0∞) := hG.limsup_eq

/-- The upper relative effective dimension of every finite
Euclidean vector is at most its ambient dimension.
The proof moves each coordinate into a bounded box using an
integer translation and applies the exact linear grid bound.
Lutz–Lutz (2018), Theorems 3 and 5. -/
theorem euclidean_upper_relative_dimension_le_ambient
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).2 ≤
      (n : ℝ≥0∞) := by
  let q : Fin n → ℚ := fun j => (⌊z j⌋ : ℚ)
  let y : EuclideanSpace ℝ (Fin n) :=
    z - rationalTranslationVector q
  have hcoord (j : Fin n) : y j = z j - (⌊z j⌋ : ℝ) := by
    simp [y, q, rationalTranslationVector]
  have hy : ∀ j : Fin n, y j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    rw [Set.mem_Icc, hcoord]
    constructor
    · linarith [Int.floor_le (z j)]
    · linarith [Int.lt_floor_add_one (z j)]
  obtain ⟨C, -, hcost⟩ := euclidean_box_precision_upper n A
  have hsmall :=
    euclidean_upper_relative_dimension_le_ambient_of_cost
      n A y C (hcost y hy)
  have htranslate : y + rationalTranslationVector q = z := by
    dsimp only [y]
    exact sub_add_cancel _ _
  have hdim := staticPointDimensions_rationalTranslation n A q y
  rw [htranslate] at hdim
  rw [hdim]
  exact hsmall

/-- The lower oracle-relative point dimension does not exceed
the upper one, for arbitrary Euclidean dimensions.
Lutz–Lutz (2018), pointwise dimension definitions. -/
theorem euclidean_lower_relative_dimension_le_upper
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).1 ≤
      (staticPointDimensions (euclideanPresentation n) A z).2 := by
  change liminf
      (normalizedPrecisionComplexity (euclideanPresentation n) A z)
      (𝓝[>] (0 : ℝ)) ≤
    limsup
      (normalizedPrecisionComplexity (euclideanPresentation n) A z)
      (𝓝[>] (0 : ℝ))
  exact Filter.liminf_le_limsup
    (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (Filter.isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)

/-- In zero Euclidean dimensions every point has both lower
and upper effective dimensions equal to zero, relative to
every oracle. This includes the unique point of Fin 0.
Lutz–Lutz (2018), finite-dimensional point coding. -/
theorem euclidean_zero_point_dimensions
    (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 0)) :
    staticPointDimensions (euclideanPresentation 0) A z =
      ((0 : ℝ≥0∞), (0 : ℝ≥0∞)) := by
  have hu := euclidean_upper_relative_dimension_le_ambient 0 A z
  have hl := euclidean_lower_relative_dimension_le_upper 0 A z
  have huBound :
      (staticPointDimensions (euclideanPresentation 0) A z).2 ≤
        (0 : ℝ≥0∞) := by
    simpa only [Nat.cast_zero] using hu
  have hu0 :
      (staticPointDimensions (euclideanPresentation 0) A z).2 = 0 :=
    le_antisymm huBound bot_le
  have hl0 :
      (staticPointDimensions (euclideanPresentation 0) A z).1 = 0 :=
    le_antisymm (hl.trans huBound) bot_le
  exact Prod.ext hl0 hu0

/-- For each fixed oracle, almost every point of Euclidean
n-space has lower effective dimension exactly n.
The oracle is fixed before the almost-everywhere quantifier.
Lutz–Lutz (2018), Theorem 5, full-dimensional typical points. -/
theorem euclidean_ae_full_relative_dimension
    (n : ℕ) (A : Set ℕ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (staticPointDimensions (euclideanPresentation n) A z).1 =
        (n : ℝ≥0∞) := by
  filter_upwards [euclidean_ae_lower_relative_dimension_ge n A]
    with z hz
  exact le_antisymm
    ((euclidean_lower_relative_dimension_le_upper n A z).trans
      (euclidean_upper_relative_dimension_le_ambient n A z)) hz

/-- Almost every finite Euclidean vector has both relative
effective dimensions equal to the ambient dimension, for a
previously fixed oracle. Lutz–Lutz (2018), Theorem 5. -/
theorem euclidean_ae_full_relative_dimensions
    (n : ℕ) (A : Set ℕ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      staticPointDimensions (euclideanPresentation n) A z =
        ((n : ℝ≥0∞), (n : ℝ≥0∞)) := by
  filter_upwards [euclidean_ae_full_relative_dimension n A]
    with z hz
  have hupper := euclidean_upper_relative_dimension_le_ambient n A z
  have hlower := euclidean_lower_relative_dimension_le_upper n A z
  have hsecond :
      (staticPointDimensions (euclideanPresentation n) A z).2 =
        (n : ℝ≥0∞) := le_antisymm hupper (hz ▸ hlower)
  exact Prod.ext hz hsecond

/-- Joining a base oracle with any other fixed oracle preserves
the full relative dimension of almost every Euclidean point.
Lutz–Lutz (2018), Theorem 5, relative oracle extension. -/
theorem euclidean_ae_full_relative_dimension_oracleJoin
    (n : ℕ) (A B : Set ℕ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (staticPointDimensions (euclideanPresentation n)
        (oracleJoin A B) z).1 = (n : ℝ≥0∞) :=
  euclidean_ae_full_relative_dimension n (oracleJoin A B)

/-- If a point oracle is chosen before the Euclidean point being
measured, almost every point retains full relative dimension.
Lutz–Lutz (2018), Theorem 5, point-oracle relativization. -/
theorem euclidean_ae_full_relative_dimension_pointOracle
    (n m : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (staticPointDimensions (euclideanPresentation n)
        (oracleJoin A (pointOracle x)) z).1 = (n : ℝ≥0∞) :=
  euclidean_ae_full_relative_dimension n
    (oracleJoin A (pointOracle x))

/-- On the real unit interval, the one-dimensional Euclidean
full relative dimension assertion agrees with the established
one-coordinate measure-theoretic theorem.
Lutz–Lutz (2018), Theorem 5, real-line specialization. -/
theorem euclidean_one_full_dimension_interval
    (A : Set ℕ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      (staticPointDimensions (euclideanPresentation 1)
        A (euclideanOne x)).1 = (1 : ℝ≥0∞) := by
  filter_upwards [euclideanOne_point_dimensions_ae A] with x hx
  exact congrArg Prod.fst hx

end Kolmogorov.PointToSet
