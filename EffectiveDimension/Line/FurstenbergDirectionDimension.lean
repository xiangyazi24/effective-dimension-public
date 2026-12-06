/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Line.PointsOnLines
import EffectiveDimension.Line.ConditionalProjection
import EffectiveDimension.Kakeya.SegmentGeometry

/-!
# Dimension of planar directions and their slopes

Unit directions and slope/intercept parameter points are represented in the
Euclidean rational presentation. Projection to the first coordinate has
constant oracle-relative description overhead. The normalized direction of
a given slope requires an effective rational approximation of the
normalizing square root.

Lutz–Stull (2020), Section 4, Theorem 4.3.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal Computability

/-- A constant description cost divided by an increasing positive
dyadic precision tends to zero. Lutz–Stull (2020), Section 4,
the precision normalization used in Theorem 4.3. -/
private theorem directionConstantCost_tendsto_zero (c : ℕ) :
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

/-- A bound by a single natural description cost at every dyadic
precision forces zero lower point dimension.
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
private theorem directionDimension_zero_of_bounded_cost
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (c : ℕ)
    (hcost : ∀ r : ℕ,
      precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) ≤ c) :
    (staticPointDimensions (euclideanPresentation d) A z).1 = 0 := by
  rw [staticPointDimension_dyadic_succ_liminf d A z]
  apply le_antisymm
  · calc
      liminf (fun n : ℕ =>
          (precisionComplexityNat (euclideanPresentation d) A z
            (dyadicRadius (n + 1)) : ℝ≥0∞) /
            (((n + 1 : ℕ) : ℝ≥0∞))) atTop
          ≤ liminf (fun n : ℕ =>
            (c : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞))) atTop := by
              apply liminf_le_liminf
              · exact Eventually.of_forall (fun n =>
                  ENNReal.div_le_div
                    (by exact_mod_cast hcost (n + 1)) le_rfl)
              · isBoundedDefault
              · isBoundedDefault
      _ = 0 := (directionConstantCost_tendsto_zero c).liminf_eq
  · exact bot_le

/-- A rational Euclidean point has lower oracle-relative dimension
zero, uniformly in its precision. Lutz–Stull (2020),
Section 4, the vertical-direction case of Theorem 4.3. -/
theorem rationalEuclideanPoint_lowerDimension_zero
    (d : ℕ) (A : Set ℕ) (q : Fin d → ℚ) :
    (staticPointDimensions (euclideanPresentation d) A
      (rationalEuclideanPoint q)).1 = 0 := by
  apply directionDimension_zero_of_bounded_cost d A
    (rationalEuclideanPoint q)
    (oracleComplexity A (rationalEuclideanVectorCode d q))
  intro r
  apply euclideanPrecisionComplexity_le_rationalVectorCode
    A d (rationalEuclideanPoint q) r q
  simpa only [dist_self] using (dyadicRadius_pos r)

/-- A unit vector with zero horizontal coordinate is one of the two
rational vertical unit directions, so its lower dimension relative
to any oracle is zero. Lutz–Stull (2020), Section 4, Theorem 4.3. -/
theorem vertical_unit_direction_lowerDimension_zero (A : Set ℕ) (e : PlanePoint)
    (hunit : ‖e‖ = 1) (hvert : e 0 = 0) :
    (staticPointDimensions (euclideanPresentation 2) A e).1 = 0 := by
  have hcoordinates :
      e = kakeyaPlanePoint (e 0) (e 1) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp
  have hsq : (e 1) ^ 2 = 1 := by
    have h := kakeyaPlanePoint_norm_sq (e 0) (e 1)
    rw [← hcoordinates, hunit, hvert] at h
    norm_num at h
    nlinarith [h]
  have hfactor : (e 1 - 1) * (e 1 + 1) = 0 := by
    nlinarith [hsq]
  rcases mul_eq_zero.mp hfactor with hpos | hneg
  · have he1 : e 1 = 1 := by linarith
    let q : Fin 2 → ℚ := fun j => if j = 0 then 0 else 1
    have heq : e = rationalEuclideanPoint q := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [q, hvert, he1]
    rw [heq]
    exact rationalEuclideanPoint_lowerDimension_zero 2 A q
  · have he1 : e 1 = -1 := by linarith
    let q : Fin 2 → ℚ := fun j => if j = 0 then 0 else -1
    have heq : e = rationalEuclideanPoint q := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [q, hvert, he1]
    rw [heq]
    exact rationalEuclideanPoint_lowerDimension_zero 2 A q

/-- A constant additive bound on finite dyadic precision complexities
passes to an inequality of lower oracle-relative point dimensions.
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
private theorem directionDimension_le_of_precision
    (m n : ℕ) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (c : ℕ)
    (hcost : ∀ r : ℕ,
      precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius r) ≤
      precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius r) + c) :
    (staticPointDimensions (euclideanPresentation m) A y).1 ≤
      (staticPointDimensions (euclideanPresentation n) A z).1 := by
  have hbound (k : ℕ) :
      (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
          (((k + 1 : ℕ) : ℝ≥0∞)) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
            (((k + 1 : ℕ) : ℝ≥0∞)) +
        (c : ℝ≥0∞) / (((k + 1 : ℕ) : ℝ≥0∞)) := by
    have hcast :
        (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (k + 1)) : ℝ≥0∞) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) + (c : ℝ≥0∞) := by
      exact_mod_cast hcost (k + 1)
    calc
      (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
          (((k + 1 : ℕ) : ℝ≥0∞)) ≤
        ((precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) + (c : ℝ≥0∞)) /
            (((k + 1 : ℕ) : ℝ≥0∞)) :=
          ENNReal.div_le_div hcast le_rfl
      _ = (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
            (((k + 1 : ℕ) : ℝ≥0∞)) +
          (c : ℝ≥0∞) / (((k + 1 : ℕ) : ℝ≥0∞)) := by
            rw [ENNReal.div_add_div_same]
  calc
    (staticPointDimensions (euclideanPresentation m) A y).1 =
        liminf (fun k : ℕ =>
          (precisionComplexityNat (euclideanPresentation m) A y
            (dyadicRadius (k + 1)) : ℝ≥0∞) /
              (((k + 1 : ℕ) : ℝ≥0∞))) atTop :=
      staticPointDimension_dyadic_succ_liminf m A y
    _ ≤ liminf (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
            (((k + 1 : ℕ) : ℝ≥0∞)) +
        (c : ℝ≥0∞) / (((k + 1 : ℕ) : ℝ≥0∞))) atTop := by
      exact liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (k + 1)) : ℝ≥0∞) /
            (((k + 1 : ℕ) : ℝ≥0∞))) atTop := by
      exact ENNReal.liminf_add_of_right_tendsto_zero
        (directionConstantCost_tendsto_zero c)
        (fun k : ℕ =>
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (k + 1)) : ℝ≥0∞) /
              (((k + 1 : ℕ) : ℝ≥0∞)))
    _ = (staticPointDimensions (euclideanPresentation n) A z).1 :=
      (staticPointDimension_dyadic_succ_liminf n A z).symm

/-- Extract the slope coordinate from a rational planar vector.
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
private def directionFirstRational (q : Fin 2 → ℚ) : Fin 1 → ℚ :=
  fun _ => q 0

private theorem directionFirstRational_computable :
    Computable directionFirstRational := by
  have hread : Computable (fun q : Fin 2 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 2))
  have hcoord : ∀ j : Fin 1,
      Computable (fun q : Fin 2 → ℚ => directionFirstRational q j) := by
    intro j
    exact hread
  exact computable_rational_coordinates directionFirstRational hcoord

/-- The canonical one-dimensional index of a planar center's first
rational coordinate. Lutz–Stull (2020), Section 4, Theorem 4.3. -/
private def directionFirstIndex (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _)
    (directionFirstRational
      ((@Encodable.decode (Fin 2 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0))

private theorem directionFirstIndex_computable :
    Computable directionFirstIndex := by
  exact euclideanPresentation_ratVectorIndex_computable
    directionFirstRational directionFirstRational_computable

private theorem directionFirstIndex_canonical (i : ℕ) :
    euclideanCanonicalIndex 1 (directionFirstIndex i) =
      directionFirstIndex i := by
  simp [euclideanCanonicalIndex, directionFirstIndex]

private theorem directionFirstIndex_center (i : ℕ) :
    (euclideanPresentation 1).ι (directionFirstIndex i) =
      euclideanOne (((euclideanPresentation 2).ι i) 0) := by
  have hcenter :
      (euclideanPresentation 1).ι (directionFirstIndex i) =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun j : Fin 1 =>
            ((directionFirstRational
              ((@Encodable.decode (Fin 2 → ℚ)
                (@Primcodable.toEncodable _ _) i).getD 0) j : ℚ) : ℝ)) := by
    exact euclideanPresentation_ratVectorIndex_center
      directionFirstRational i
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

private theorem directionOne_dist (s t : ℝ) :
    dist (euclideanOne s) (euclideanOne t) = dist s t := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

private theorem directionFirstIndex_approximation
    (a b : ℝ) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i)
      (lineParameters a b) < dyadicRadius r) :
    dist ((euclideanPresentation 1).ι (directionFirstIndex i))
      (euclideanOne a) < dyadicRadius r := by
  have hcoord :=
    euclidean_coordinate_dist_le
      ((euclideanPresentation 2).ι i) (lineParameters a b) (0 : Fin 2)
  rw [lineParameters_zero] at hcoord
  rw [directionFirstIndex_center, directionOne_dist]
  exact hcoord.trans_lt hi

private def directionFirstCode (w : BitString) : BitString :=
  natBits (directionFirstIndex (decodeBits w))

private theorem directionFirstCode_computable :
    Computable directionFirstCode := by
  unfold directionFirstCode
  exact natBits_computable.comp
    (directionFirstIndex_computable.comp decodeBits_computable)

private theorem directionFirstCode_natBits (i : ℕ) :
    directionFirstCode (natBits i) =
      natBits (directionFirstIndex i) := by
  unfold directionFirstCode
  rw [show decodeBits (natBits i) = i from decodeBits_natBits i]

/-- At every dyadic precision, the prefix complexity of the slope
is at most that of its slope/intercept pair plus a fixed
oracle-dependent constant. Lutz–Stull (2020), Section 4,
Theorem 4.3. -/
theorem slope_precision_le_lineParameters (A : Set ℕ) :
    ∃ c : ℕ, ∀ (a b : ℝ) (r : ℕ),
      precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne a) (dyadicRadius r) ≤
      precisionComplexityNat (euclideanPresentation 2) A
        (lineParameters a b) (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le A directionFirstCode directionFirstCode_computable
  refine ⟨c, ?_⟩
  intro a b r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation 2) A (lineParameters a b)
      (dyadicRadius r) (dyadicRadius_pos r)
  have hmap := hc (natBits i) []
  rw [directionFirstCode_natBits] at hmap
  have hcode :
      oracleNatComplexity A (directionFirstIndex i) ≤
        oracleNatComplexity A i + c := by
    simpa only [oracleNatComplexity, oracleComplexity] using hmap
  have hproj :
      precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne a) (dyadicRadius r) ≤
        oracleNatComplexity A (directionFirstIndex i) := by
    simpa only [directionFirstIndex_canonical] using
      (euclideanPrecisionComplexity_le_canonical A 1
        (euclideanOne a) r (directionFirstIndex i)
        (directionFirstIndex_approximation a b r i hi))
  have hsource :
      precisionComplexityNat (euclideanPresentation 2) A
        (lineParameters a b) (dyadicRadius r) =
      oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  calc
    precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne a) (dyadicRadius r) ≤
      oracleNatComplexity A (directionFirstIndex i) := hproj
    _ ≤ oracleNatComplexity A i + c := hcode
    _ = precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) + c := by
            rw [hsource]

/-- Projection from the slope/intercept parameter point to its
slope does not increase oracle-relative lower point dimension.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem slope_dimension_le_lineParameters (A : Set ℕ) (a b : ℝ) :
    (staticPointDimensions (euclideanPresentation 1) A (euclideanOne a)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (lineParameters a b)).1 := by
  obtain ⟨c, hc⟩ := slope_precision_le_lineParameters A
  exact directionDimension_le_of_precision 1 2 A
    (euclideanOne a) (lineParameters a b) c (hc a b)

/-- A nonvertical vector is its horizontal coordinate times the
planar vector of slope \`e 1 / e 0\`; unit length is only needed
to normalize this identity. Lutz–Stull (2020), Section 4,
Theorem 4.3. -/
theorem unit_direction_slope_reconstruction (e : PlanePoint)
    (hnonvert : e 0 ≠ 0) :
    e = (e 0) • kakeyaPlanePoint 1 (e 1 / e 0) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.smul_apply, kakeyaPlanePoint_zero,
      smul_eq_mul, mul_one]
  · have hdiv : e 0 * (e 1 / e 0) = e 1 := by
      field_simp [hnonvert]
    simpa only [Fin.mk_one, PiLp.smul_apply, kakeyaPlanePoint_one,
      smul_eq_mul] using hdiv.symm

/-- If a total computable decoder sends every canonical rational
approximation of a slope at precision \`r+2\` to a rational plane
center within \`2⁻ʳ\` of its chosen unit direction, the latter's
finite-precision complexity is bounded by the former's plus the
description of \`r\`. This is the effective-normalization step in
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
theorem unit_direction_precision_le_slope_of_decoder
    (A : Set ℕ) (e : PlanePoint)
    (_hunit : ‖e‖ = 1) (_hnonvert : e 0 ≠ 0)
    (f : BitString × ℕ → BitString) (hf : Computable f)
    (happrox : ∀ (i r : ℕ),
      dist ((euclideanPresentation 1).ι i)
        (euclideanOne (e 1 / e 0)) < dyadicRadius (r + 2) →
      dist (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (f (natBits (euclideanCanonicalIndex 1 i), r)))) e <
        dyadicRadius r) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) A e
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (e 1 / e 0)) (dyadicRadius (r + 2)) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let g : BitString × ℕ → BitString := fun z =>
    rationalEuclideanVectorCode 2
      (rationalEuclideanVectorDecode 2 (f z))
  have hg : Computable g :=
    (rationalEuclideanVectorCode_computable 2).comp
      ((rationalEuclideanVectorDecode_computable 2).comp hf)
  obtain ⟨cMap, hmap⟩ := oracle_precision_parameter_cost A g hg
  obtain ⟨cCanonical, hcanonical⟩ :=
    euclideanPrecisionComplexity_canonical_attained A 1
  refine ⟨cMap + (cCanonical : ℝ), ?_⟩
  intro r
  obtain ⟨i, hi, hindex⟩ :=
    hcanonical (euclideanOne (e 1 / e 0)) (r + 2)
  have htargetNat :
      precisionComplexityNat (euclideanPresentation 2) A e
        (dyadicRadius r) ≤
      oracleComplexity A
        (g (natBits (euclideanCanonicalIndex 1 i), r)) := by
    have hclose := happrox i r hi
    have hprec :=
      euclideanPrecisionComplexity_le_rationalVectorCode A 2 e r
        (rationalEuclideanVectorDecode 2
          (f (natBits (euclideanCanonicalIndex 1 i), r))) hclose
    simpa only [g] using hprec
  have htargetReal :
      (precisionComplexityNat (euclideanPresentation 2) A e
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (g (natBits (euclideanCanonicalIndex 1 i), r)) : ℝ) := by
    exact_mod_cast htargetNat
  have hsourceNat :
      oracleComplexity A (natBits (euclideanCanonicalIndex 1 i)) ≤
        precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (e 1 / e 0)) (dyadicRadius (r + 2)) +
          cCanonical := by
    simpa only [oracleNatComplexity] using hindex
  have hsourceReal :
      (oracleComplexity A (natBits (euclideanCanonicalIndex 1 i)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (e 1 / e 0)) (dyadicRadius (r + 2)) : ℝ) +
          (cCanonical : ℝ) := by
    exact_mod_cast hsourceNat
  have hmapReal :=
    hmap (natBits (euclideanCanonicalIndex 1 i)) r
  linarith only [htargetReal, hsourceReal, hmapReal]

end Kolmogorov.PointToSet
