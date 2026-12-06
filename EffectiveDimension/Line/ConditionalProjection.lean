/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Euclidean.PointChainGrid

/-!
# Conditional dimension under projection onto the abscissa

The first coordinate of a rational point in the plane determines a
rational approximation to its abscissa without losing precision.
A prefix program for the planar center consequently gives a conditional
program for its first coordinate with constant overhead.

This is the projection estimate used in Lutz–Stull (2020), Section 3,
proof of Theorem 1.1.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal Computability

/-- The first rational coordinate of a slope-independent planar point.
Lutz–Stull (2020), Section 3, proof of Theorem 1.1. -/
private def lineRationalFirstCoordinate (q : Fin 2 → ℚ) : Fin 1 → ℚ :=
  fun _ => q 0

private theorem lineRationalFirstCoordinate_computable :
    Computable lineRationalFirstCoordinate := by
  have hread : Computable (fun q : Fin 2 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 2))
  have hcoord : ∀ j : Fin 1,
      Computable (fun q : Fin 2 → ℚ => lineRationalFirstCoordinate q j) := by
    intro j
    exact hread
  exact computable_rational_coordinates lineRationalFirstCoordinate hcoord

/-- The canonical index of the first coordinate of a rational planar
center. Lutz–Stull (2020), Section 3, proof of Theorem 1.1. -/
private def lineFirstCoordinateIndex (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _)
    (lineRationalFirstCoordinate
      ((@Encodable.decode (Fin 2 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0))

private theorem lineFirstCoordinateIndex_computable :
    Computable lineFirstCoordinateIndex := by
  exact euclideanPresentation_ratVectorIndex_computable
    lineRationalFirstCoordinate lineRationalFirstCoordinate_computable

private theorem lineFirstCoordinateIndex_canonical (i : ℕ) :
    euclideanCanonicalIndex 1 (lineFirstCoordinateIndex i) =
      lineFirstCoordinateIndex i := by
  simp [euclideanCanonicalIndex, lineFirstCoordinateIndex]

private theorem lineFirstCoordinateIndex_center (i : ℕ) :
    (euclideanPresentation 1).ι (lineFirstCoordinateIndex i) =
      euclideanOne (((euclideanPresentation 2).ι i) 0) := by
  have hcenter :
      (euclideanPresentation 1).ι (lineFirstCoordinateIndex i) =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun j : Fin 1 =>
            ((lineRationalFirstCoordinate
              ((@Encodable.decode (Fin 2 → ℚ)
                (@Primcodable.toEncodable _ _) i).getD 0) j : ℚ) : ℝ)) := by
    exact euclideanPresentation_ratVectorIndex_center
      lineRationalFirstCoordinate i
  rw [hcenter]
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change
    ((((@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) (0 : Fin 2) : ℚ) : ℝ) =
    ((((@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) (0 : Fin 2) : ℚ) : ℝ)
  rfl

private theorem lineFirstCoordinate_dist (s t : ℝ) :
    dist (euclideanOne s) (euclideanOne t) = dist s t := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

private theorem lineFirstCoordinateIndex_approximation
    (a b x : ℝ) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i)
      (linePoint a b x) < dyadicRadius r) :
    dist ((euclideanPresentation 1).ι (lineFirstCoordinateIndex i))
      (euclideanOne x) < dyadicRadius r := by
  have hcoord :=
    euclidean_coordinate_dist_le
      ((euclideanPresentation 2).ι i) (linePoint a b x) (0 : Fin 2)
  rw [linePoint_zero] at hcoord
  rw [lineFirstCoordinateIndex_center, lineFirstCoordinate_dist]
  exact hcoord.trans_lt hi

/-- Encode the first rational coordinate of a planar center as a
one-dimensional canonical center code. Lutz–Stull (2020), Section 3,
proof of Theorem 1.1. -/
private def lineFirstCoordinateCode (w : BitString) : BitString :=
  natBits (lineFirstCoordinateIndex (decodeBits w))

private theorem lineFirstCoordinateCode_computable :
    Computable lineFirstCoordinateCode := by
  unfold lineFirstCoordinateCode
  exact natBits_computable.comp
    (lineFirstCoordinateIndex_computable.comp decodeBits_computable)

private theorem lineFirstCoordinateCode_natBits (i : ℕ) :
    lineFirstCoordinateCode (natBits i) =
      natBits (lineFirstCoordinateIndex i) := by
  unfold lineFirstCoordinateCode
  rw [show decodeBits (natBits i) = i from decodeBits_natBits i]

/-- The conditional precision complexity of the abscissa of a line
point is bounded by the unconditioned precision complexity of that
point, with a constant uniform in the line, point, precision, and
condition center. Lutz–Stull (2020), Section 3, proof of Theorem 1.1. -/
theorem conditionalPrecisionComplexityNat_le_linePoint (A : Set ℕ) :
    ∃ c : ℕ, ∀ (a b x : ℝ) (r : ℕ),
      conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) r r ≤
        precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius r) + c := by
  obtain ⟨cMap, hmap⟩ :=
    oracle_output_map_le A lineFirstCoordinateCode
      lineFirstCoordinateCode_computable
  obtain ⟨cIgnore, hignore⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨cIgnore + cMap, ?_⟩
  intro a b x r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation 2) A (linePoint a b x)
      (dyadicRadius r) (dyadicRadius_pos r)
  have hcost (j : ℕ) :
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex 1 (lineFirstCoordinateIndex i))
          (euclideanCanonicalIndex 2 j) ≤
        oracleNatComplexity A i + (cIgnore + cMap) := by
    have hm := hmap (natBits i) (natBits (euclideanCanonicalIndex 2 j))
    rw [lineFirstCoordinateCode_natBits] at hm
    have hiIgnore :=
      hignore (natBits i) (natBits (euclideanCanonicalIndex 2 j))
    have hcMap :
        oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex 1 (lineFirstCoordinateIndex i))
            (euclideanCanonicalIndex 2 j) ≤
          oraclePrefixComplexityNat A
            (natBits i) (natBits (euclideanCanonicalIndex 2 j)) + cMap := by
      simpa only [oracleConditionalIndexComplexity,
        lineFirstCoordinateIndex_canonical] using hm
    have hcIgnore :
        oraclePrefixComplexityNat A
            (natBits i) (natBits (euclideanCanonicalIndex 2 j)) ≤
          oracleNatComplexity A i + cIgnore := by
      simpa only [oracleNatComplexity, oracleComplexity] using hiIgnore
    omega
  have hbound :
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) r r ≤
        oracleNatComplexity A i + (cIgnore + cMap) :=
    conditionalPrecisionComplexityNat_le_of_approximants
      1 2 (by decide) (by decide) A
      (euclideanOne x) (lineParameters a b)
      r r (oracleNatComplexity A i + (cIgnore + cMap))
      (by
        intro j hj
        exact ⟨lineFirstCoordinateIndex i,
          lineFirstCoordinateIndex_approximation a b x r i hi,
          hcost j⟩)
  have hprec :
      precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius r) =
        oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  simpa only [hprec] using hbound

private theorem lineFirstCoordinate_constant_overhead_tendsto_zero (c : ℕ) :
    Tendsto (fun n : ℕ =>
      (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hreal :
      Tendsto (fun n : ℕ =>
        (c : ℝ) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp hsucc
  have hENN :
      Tendsto (fun n : ℕ =>
        ENNReal.ofReal ((c : ℝ) / (((n + 1 : ℕ) : ℝ))))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have heq (n : ℕ) :
      ENNReal.ofReal ((c : ℝ) / (((n + 1 : ℕ) : ℝ))) =
        (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast]
  simpa only [heq] using hENN

/-- The lower conditional dimension of the abscissa given the line
parameters is at most the lower dimension of the point on the line.
This is the projection inequality for the zero-minimum case of
Lutz–Stull (2020), Theorem 1.1, Section 3. -/
theorem conditionalPointDimension_le_linePoint (A : Set ℕ) (a b x : ℝ) :
    conditionalPointDimension A (euclideanOne x) (lineParameters a b) ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 := by
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_linePoint A
  have hbound (n : ℕ) :
      (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A (euclideanOne x)
          (lineParameters a b) (n + 1) (n + 1) : ℝ≥0∞) /
            (((n + 1 : ℕ) : ℝ≥0∞)) ≤
        normalizedPrecisionComplexity (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) +
          (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞)) := by
    have hNat := hc a b x (n + 1)
    have hENN :
        (conditionalPrecisionComplexityNat 1 2
            (by decide) (by decide) A (euclideanOne x)
            (lineParameters a b) (n + 1) (n + 1) : ℝ≥0∞) ≤
          (precisionComplexityNat (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius (n + 1)) : ℝ≥0∞) +
            (c : ℝ≥0∞) := by
      exact_mod_cast hNat
    calc
      (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A (euclideanOne x)
          (lineParameters a b) (n + 1) (n + 1) : ℝ≥0∞) /
            (((n + 1 : ℕ) : ℝ≥0∞)) ≤
        ((precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) : ℝ≥0∞) +
          (c : ℝ≥0∞)) / (((n + 1 : ℕ) : ℝ≥0∞)) :=
        ENNReal.div_le_div hENN le_rfl
      _ = normalizedPrecisionComplexity (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) +
          (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞)) := by
        simp only [normalizedPrecisionComplexity, neg_logb_dyadicRadius,
          ENNReal.ofReal_natCast, ENNReal.div_add_div_same]
  have hscales :
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 =
        liminf (fun n : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius (n + 1))) atTop := by
    have hdyadic :
        (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b x)).1 =
          liminf (fun r : ℕ =>
            normalizedPrecisionComplexity (euclideanPresentation 2) A
              (linePoint a b x) (dyadicRadius r)) atTop :=
      dimension_along_scales
        (euclideanPresentation 2) A (linePoint a b x) dyadicRadius
        (fun r => by unfold dyadicRadius; positivity)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        tendsto_log_dyadicRadius_succ_div
    rw [hdyadic]
    exact (liminf_nat_add
      (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius r)) 1).symm
  calc
    conditionalPointDimension A (euclideanOne x) (lineParameters a b) =
        liminf (fun n : ℕ =>
          (conditionalPrecisionComplexityNat 1 2
              (by decide) (by decide) A (euclideanOne x)
              (lineParameters a b) (n + 1) (n + 1) : ℝ≥0∞) /
                (n + 1 : ℝ≥0∞)) atTop := rfl
    _ ≤ liminf (fun n : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1)) +
        (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞))) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      simpa only [Nat.cast_add, Nat.cast_one] using hbound n
    _ = liminf (fun n : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius (n + 1))) atTop := by
      exact ENNReal.liminf_add_of_right_tendsto_zero
        (lineFirstCoordinate_constant_overhead_tendsto_zero c)
        (fun n : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation 2) A
            (linePoint a b x) (dyadicRadius (n + 1)))
    _ = (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 := hscales.symm

end Kolmogorov.PointToSet
