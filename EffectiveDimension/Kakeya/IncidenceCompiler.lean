/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import EffectiveDimension.Kakeya.CandidateEnvelope
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Oracle.LiteralLength

/-!
# The finite-precision incidence compiler for Kakeya sets

This module carries the information-theoretic half of the incidence argument in the proof of
Theorem 5 of N. Lutz and J. H. Lutz, "Algorithmic information, plane Kakeya sets, and
conditional dimension" (2018), Claims 2–4.

Fix an oracle `A`, a slope `m` and an intercept `b` in the unit interval.  For each precision `r`
and each dyadic slope `i / 2ʳ` with `0 ≤ i ≤ 2ʳ`, a single conditional program is run on the
canonical code of the slope.  When it halts with a rational output `q`, the pair (slope, `q`)
is a candidate line `y = (i / 2ʳ) x + q`.  The set of `x` in the unit interval with
`|(i / 2ʳ − m) x + (q − b)| < 8 * 2⁻ʳ` is the envelope of that candidate, and
`incidenceMultiplicity` counts the envelopes containing `x`.

The distinguished program is a shortest program for a rational approximation of the intercept
given the nearest grid slope.  The records `(index, program, output)` that pass the arithmetic
test form a uniformly relatively enumerable family with at most one record for each slope index,
so the one-based position of the distinguished record in the enumeration is bounded both by the
number of slopes and by the multiplicity.  Rank coding then bounds the complexity of the record
given the parameter, and the chain rule, the join of the coordinate codes and the passage to the
coarse dyadic grid bound the precision complexity of the triple `(x, b, m)` by the precision
complexity of the plane point `(x, m x + b)`, plus the conditional complexity of the intercept
given the slope, plus the complexity of the rank, plus a logarithmic error term.

* `KakeyaIncidenceCompiler` is the packaged output of the construction.
* `exists_kakeyaIncidenceCompiler` states that it exists for every oracle and every slope and
  intercept in the unit interval.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Kolmogorov
open scoped Topology ENNReal Computability BigOperators

noncomputable section

/-- The finite-precision incidence compiler in Lutz–Lutz (2018), Claims 2–4.

For every precision, `value` is the rational intercept obtained by running one
conditional program on each dyadic slope.  The one-based `rank` is the position
of the distinguished output in the injective relative enumeration.  The
multiplicity field identifies that enumeration with the measurable family in
`incidenceMultiplicity`.  The complexity field uses the coordinate order
`(x,b,m)`, the strict `4 * 2⁻ʳ` arithmetic test, the `8 * 2⁻ʳ` measurable
envelope, and length framing for the plane and conditional program fields. -/
structure KakeyaIncidenceCompiler
    (A : Set ℕ) (m b : ℝ) where
  value : ℕ → ℕ → Option ℚ
  rank : ℕ → ℝ → ℕ
  rank_pos :
    ∀ r x, x ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ rank r x
  rank_le_range :
    ∀ r x, x ∈ Set.Icc (0 : ℝ) 1 → rank r x ≤ 2 ^ r + 1
  rank_le_multiplicity :
    ∀ r x, x ∈ Set.Icc (0 : ℝ) 1 →
      rank r x ≤ incidenceMultiplicity m b value r x
  logCoefficient : ℝ
  additiveConstant : ℝ
  logCoefficient_nonneg : 0 ≤ logCoefficient
  additiveConstant_nonneg : 0 ≤ additiveConstant
  upper :
    ∀ r x, x ∈ Set.Icc (0 : ℝ) 1 →
      (precisionComplexityNat (euclideanPresentation 3) A
          (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r : ℝ) +
      (oracleNatComplexity A (rank r x) : ℝ) +
        logCoefficient * Real.logb 2 ((r : ℝ) + 2) +
        additiveConstant

private def incidenceScalarVector (q : ℚ) : Fin 1 → ℚ :=
  fun _ => q

private def incidenceScalarCode (q : ℚ) : BitString :=
  rationalEuclideanVectorCode 1 (incidenceScalarVector q)

private def incidenceScalarDecode (s : BitString) : ℚ :=
  rationalEuclideanVectorDecode 1 s (0 : Fin 1)

private def incidenceSlopeRat (r i : ℕ) : ℚ :=
  (i : ℚ) / (2 : ℚ) ^ r

private def incidenceSlopeVector (r i : ℕ) : Fin 1 → ℚ :=
  incidenceScalarVector (incidenceSlopeRat r i)

private def incidenceSlopeCode (r i : ℕ) : BitString :=
  rationalEuclideanVectorCode 1 (incidenceSlopeVector r i)

private def incidencePointCode (p q : ℚ) : BitString :=
  rationalEuclideanJoinCode 1 1
    (pairCode (incidenceScalarCode p) (incidenceScalarCode q))

private def incidenceTripleCode (p q u : ℚ) : BitString :=
  rationalEuclideanJoinCode 1 2
    (pairCode (incidenceScalarCode p) (incidencePointCode q u))

private theorem incidenceScalarCode_computable :
    Computable incidenceScalarCode := by
  have hvec : Computable (fun q : ℚ => incidenceScalarVector q) := by
    apply computable_rational_coordinates
    intro j
    fin_cases j
    exact Computable.id
  exact (rationalEuclideanVectorCode_computable 1).comp hvec

private theorem incidenceScalarDecode_computable :
    Computable incidenceScalarDecode := by
  exact Computable.fin_app.comp
    (rationalEuclideanVectorDecode_computable 1)
    (Computable.const (0 : Fin 1))

private theorem incidenceSlopeVector_computable :
    Computable (fun z : ℕ × ℕ => incidenceSlopeVector z.1 z.2) := by
  apply computable_rational_coordinates
  intro j
  fin_cases j
  have hi : Computable (fun z : ℕ × ℕ => (z.2 : ℚ)) := by
    exact ComputableReals.computable_natCastRat.comp Computable.snd
  have hu : Computable (fun z : ℕ × ℕ => ((2 : ℚ) ^ z.1)⁻¹) := by
    exact computable_rational_dyadic_unit.comp Computable.fst
  have hmul : Computable (fun z : ℕ × ℕ =>
      (z.2 : ℚ) * ((2 : ℚ) ^ z.1)⁻¹) := by
    exact computable₂_ratMul.comp hi hu
  exact hmul.of_eq fun z => by
    simp only [incidenceSlopeVector, incidenceScalarVector,
      incidenceSlopeRat, div_eq_mul_inv]

private theorem incidenceSlopeCode_computable :
    Computable (fun z : ℕ × ℕ => incidenceSlopeCode z.1 z.2) := by
  have h := (rationalEuclideanVectorCode_computable 1).comp
    incidenceSlopeVector_computable
  exact h

private theorem computable_slopeRat_of {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => incidenceSlopeRat (f a) (g a)) := by
  have hvec : Computable (fun a => incidenceSlopeVector (f a) (g a)) := by
    have h := incidenceSlopeVector_computable.comp (hf.pair hg)
    exact h
  have h := Computable.fin_app.comp hvec (Computable.const (0 : Fin 1))
  exact h

private theorem computable_pairCode_of {α : Type*} [Primcodable α]
    {f g : α → BitString} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => pairCode (f a) (g a)) := by
  have h := pairCode_computable.comp (hf.pair hg)
  exact h

private theorem computable_joinCode_of {α : Type*} [Primcodable α]
    (m n : ℕ) {f g : α → BitString}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => rationalEuclideanJoinCode m n (pairCode (f a) (g a))) := by
  have h := (rationalEuclideanJoinCode_computable m n).comp
    (computable_pairCode_of hf hg)
  exact h

private theorem computable_scalarCode_of {α : Type*} [Primcodable α]
    {f : α → ℚ} (hf : Computable f) :
    Computable (fun a => incidenceScalarCode (f a)) := by
  have h := incidenceScalarCode_computable.comp hf
  exact h

private theorem computable_pointCode_of {α : Type*} [Primcodable α]
    {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => incidencePointCode (f a) (g a)) := by
  have h := computable_joinCode_of 1 1
    (computable_scalarCode_of hf) (computable_scalarCode_of hg)
  exact h

private theorem computable_tripleCode_of {α : Type*} [Primcodable α]
    {f g h : α → ℚ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => incidenceTripleCode (f a) (g a) (h a)) := by
  have h' := computable_joinCode_of 1 2
    (computable_scalarCode_of hf) (computable_pointCode_of hg hh)
  exact h'

private theorem incidencePointCode_vector (p q : ℚ) :
    incidencePointCode p q =
      rationalEuclideanVectorCode 2
        (fun j => if j = 0 then p else q) := by
  rw [incidencePointCode, incidenceScalarCode, incidenceScalarCode,
    rationalEuclideanJoinCode_pair]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem incidenceTripleCode_vector (p q u : ℚ) :
    incidenceTripleCode p q u =
      rationalEuclideanVectorCode 3
        (fun j => if j = 0 then p else if j = 1 then q else u) := by
  rw [incidenceTripleCode, incidencePointCode_vector, incidenceScalarCode,
    rationalEuclideanJoinCode_pair]
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] private theorem incidenceScalarDecode_code (q : ℚ) :
    incidenceScalarDecode (incidenceScalarCode q) = q := by
  simp [incidenceScalarDecode, incidenceScalarCode, incidenceScalarVector]

@[simp] private theorem incidenceSlopeVector_code (r i : ℕ) :
    rationalEuclideanVectorDecode 1 (incidenceSlopeCode r i) =
      incidenceSlopeVector r i := by
  exact rationalEuclideanVectorDecode_code 1 (incidenceSlopeVector r i)

@[simp] private theorem incidencePointCode_zero (p q : ℚ) :
    rationalEuclideanVectorDecode 2 (incidencePointCode p q) (0 : Fin 2) = p := by
  rw [incidencePointCode_vector]
  simp

@[simp] private theorem incidencePointCode_one (p q : ℚ) :
    rationalEuclideanVectorDecode 2 (incidencePointCode p q) (1 : Fin 2) = q := by
  rw [incidencePointCode_vector]
  simp

@[simp] private theorem incidenceTripleCode_zero (p q u : ℚ) :
    rationalEuclideanVectorDecode 3 (incidenceTripleCode p q u) (0 : Fin 3) = p := by
  rw [incidenceTripleCode_vector]
  simp

@[simp] private theorem incidenceTripleCode_one (p q u : ℚ) :
    rationalEuclideanVectorDecode 3 (incidenceTripleCode p q u) (1 : Fin 3) = q := by
  rw [incidenceTripleCode_vector]
  simp

@[simp] private theorem incidenceTripleCode_two (p q u : ℚ) :
    rationalEuclideanVectorDecode 3 (incidenceTripleCode p q u) (2 : Fin 3) = u := by
  rw [incidenceTripleCode_vector]
  simp

@[simp] private theorem incidenceSlope_real (r i : ℕ) :
    (incidenceSlopeRat r i : ℝ) = incidenceSlope r i := by
  simp [incidenceSlopeRat, incidenceSlope, div_eq_mul_inv]

private def incidenceRadiusRat (r : ℕ) : ℚ :=
  ((2 : ℚ) ^ r)⁻¹

private theorem incidenceRadiusRat_computable :
    Computable incidenceRadiusRat := by
  exact computable_rational_dyadic_unit

@[simp] private theorem incidenceRadiusRat_real (r : ℕ) :
    (incidenceRadiusRat r : ℝ) = incidenceRadius r := by
  simp [incidenceRadiusRat, incidenceRadius, inv_pow]

private theorem incidenceRadius_eq_dyadicRadius (r : ℕ) :
    incidenceRadius r = dyadicRadius r := rfl

private theorem incidenceRadius_pos (r : ℕ) : 0 < incidenceRadius r := by
  unfold incidenceRadius
  positivity

private theorem incidenceSlopeCode_center (r i : ℕ) :
    (euclideanPresentation 1).ι
        (decodeBits (incidenceSlopeCode r i)) =
      euclideanOne (incidenceSlope r i) := by
  rw [incidenceSlopeCode, euclideanPresentation_rationalVectorCode_center]
  ext j
  fin_cases j
  simp [incidenceSlopeVector, incidenceScalarVector, euclideanOne]

private theorem incidenceFloorIndex_exists
    (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    ∃ j : ℕ,
      j < 2 ^ r + 1 ∧
      incidenceSlope r j = realDyadicFloor m r ∧
      dist ((euclideanPresentation 1).ι
        (decodeBits (incidenceSlopeCode r j))) (euclideanOne m) <
          dyadicRadius r := by
  let j : ℕ := Int.natAbs ⌊m * (2 : ℝ) ^ r⌋
  have hscaled_nonneg : 0 ≤ m * (2 : ℝ) ^ r := by
    exact mul_nonneg hm.1 (pow_nonneg (by norm_num) r)
  have hfloor_nonneg : 0 ≤ ⌊m * (2 : ℝ) ^ r⌋ := by
    exact Int.floor_nonneg.mpr hscaled_nonneg
  have hjcast : (j : ℤ) = ⌊m * (2 : ℝ) ^ r⌋ := by
    simp [j, Int.natAbs_of_nonneg hfloor_nonneg]
  have hpow_pos : 0 < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have hfloor_le :
      (⌊m * (2 : ℝ) ^ r⌋ : ℝ) ≤ (2 : ℝ) ^ r := by
    calc
      (⌊m * (2 : ℝ) ^ r⌋ : ℝ) ≤ m * (2 : ℝ) ^ r := Int.floor_le _
      _ ≤ 1 * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hm.2 (le_of_lt hpow_pos)
      _ = (2 : ℝ) ^ r := one_mul _
  have hjle : j ≤ 2 ^ r := by
    have hz : (j : ℤ) ≤ (2 : ℤ) ^ r := by
      rw [hjcast]
      exact_mod_cast hfloor_le
    exact_mod_cast hz
  have hslope : incidenceSlope r j = realDyadicFloor m r := by
    have hjR : (j : ℝ) = ((⌊m * (2 : ℝ) ^ r⌋ : ℤ) : ℝ) := by
      exact_mod_cast hjcast
    rw [incidenceSlope, realDyadicFloor, hjR]
    simp
  refine ⟨j, Nat.lt_succ_of_le hjle, hslope, ?_⟩
  rw [incidenceSlopeCode_center, euclideanOne_dist, Real.dist_eq, hslope]
  have herror := (realDyadicFloor_error m r).2
  have hnonneg := (realDyadicFloor_error m r).1
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  exact herror

private theorem incidenceSlope_bounds
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    {r j : ℕ}
    (hj : incidenceSlope r j = realDyadicFloor m r) :
    incidenceSlope r j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hj]
  have hnonneg := (realDyadicFloor_error m r).1
  constructor
  · have hfloor : 0 ≤ ⌊m * (2 : ℝ) ^ r⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hm.1 (pow_nonneg (by norm_num) r))
    have hfloorR : (0 : ℝ) ≤ ((⌊m * (2 : ℝ) ^ r⌋ : ℤ) : ℝ) := by
      exact_mod_cast hfloor
    unfold realDyadicFloor
    push_cast
    exact div_nonneg hfloorR (pow_nonneg (by norm_num) r)
  · linarith [hm.2]

private theorem incidenceSlope_mem_of_lt
    {r i : ℕ} (hi : i < 2 ^ r + 1) :
    incidenceSlope r i ∈ Set.Icc (0 : ℝ) 1 := by
  have hile : i ≤ 2 ^ r := by omega
  constructor
  · unfold incidenceSlope
    positivity
  · rw [incidenceSlope, div_le_one (by positivity)]
    exact_mod_cast hile

private theorem incidencePlanePoint_zero (x y : ℝ) :
    kakeyaPlanePoint x y (0 : Fin 2) = x := by
  change euclideanAppend (euclideanOne x) (euclideanOne y)
    (Fin.castAdd 1 (0 : Fin 1)) = x
  rw [euclideanAppend_castAdd]
  rfl

private theorem incidencePlanePoint_one (x y : ℝ) :
    kakeyaPlanePoint x y (1 : Fin 2) = y := by
  change euclideanAppend (euclideanOne x) (euclideanOne y)
    (Fin.natAdd 1 (0 : Fin 1)) = y
  rw [euclideanAppend_natAdd]
  rfl

private theorem incidenceTriplePoint_zero (m b x : ℝ) :
    kakeyaTriplePoint m b x (0 : Fin 3) = x := by
  change euclideanAppend (euclideanOne x) (kakeyaParameterPoint m b)
    (Fin.castAdd 2 (0 : Fin 1)) = x
  rw [euclideanAppend_castAdd]
  rfl

private theorem incidenceTriplePoint_one (m b x : ℝ) :
    kakeyaTriplePoint m b x (1 : Fin 3) = b := by
  change euclideanAppend (euclideanOne x) (kakeyaParameterPoint m b)
    (Fin.natAdd 1 (0 : Fin 2)) = b
  rw [euclideanAppend_natAdd]
  change euclideanAppend (euclideanOne b) (euclideanOne m)
    (Fin.castAdd 1 (0 : Fin 1)) = b
  rw [euclideanAppend_castAdd]
  rfl

private theorem incidenceTriplePoint_two (m b x : ℝ) :
    kakeyaTriplePoint m b x (2 : Fin 3) = m := by
  change euclideanAppend (euclideanOne x) (kakeyaParameterPoint m b)
    (Fin.natAdd 1 (1 : Fin 2)) = m
  rw [euclideanAppend_natAdd]
  change euclideanAppend (euclideanOne b) (euclideanOne m)
    (Fin.natAdd 1 (0 : Fin 1)) = m
  rw [euclideanAppend_natAdd]
  rfl

private theorem incidencePassing_estimate
    (m b x u p q w ε : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (_hε : 0 < ε)
    (hup : |u - m| < ε)
    (hpp : |p - x| < ε)
    (hqq : |q - b| < ε)
    (hww : |w - (m * x + b)| < ε) :
    |u * p + q - w| < 4 * ε := by
  have hux : |u * (p - x)| < ε := by
    rw [abs_mul]
    have huabs : |u| ≤ 1 := by
      rw [abs_of_nonneg hu.1]
      exact hu.2
    nlinarith [abs_nonneg u, abs_nonneg (p - x)]
  have hmx : |(u - m) * x| < ε := by
    rw [abs_mul, abs_of_nonneg hx.1]
    calc
      |u - m| * x ≤ |u - m| * 1 :=
        mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      _ = |u - m| := mul_one _
      _ < ε := hup
  have hline : |m * x + b - w| < ε := by
    simpa [abs_sub_comm] using hww
  calc
    |u * p + q - w| =
        |u * (p - x) + (u - m) * x + (q - b) +
          (m * x + b - w)| := by ring_nf
    _ ≤ |u * (p - x)| + |(u - m) * x| + |q - b| +
          |m * x + b - w| := by
      calc
        |u * (p - x) + (u - m) * x + (q - b) +
            (m * x + b - w)|
            ≤ |u * (p - x) + (u - m) * x + (q - b)| +
                |m * x + b - w| := abs_add_le _ _
        _ ≤ (|u * (p - x) + (u - m) * x| + |q - b|) +
                |m * x + b - w| := by
              gcongr
              exact abs_add_le _ _
        _ ≤ ((|u * (p - x)| + |(u - m) * x|) + |q - b|) +
                |m * x + b - w| := by
              gcongr
              exact abs_add_le _ _
        _ = |u * (p - x)| + |(u - m) * x| + |q - b| +
              |m * x + b - w| := by ring
    _ < 4 * ε := by linarith

private theorem incidenceEnvelope_estimate
    (m b x u p q w ε : ℝ)
    (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε)
    (hpass : |u * p + q - w| < 4 * ε)
    (hpp : |p - x| < ε)
    (hww : |w - (m * x + b)| < ε) :
    |(u - m) * x + (q - b)| < 8 * ε := by
  have hup : |u * (x - p)| < ε := by
    rw [abs_mul, abs_sub_comm]
    have huabs : |u| ≤ 1 := by
      rw [abs_of_nonneg hu.1]
      exact hu.2
    nlinarith [abs_nonneg u, abs_nonneg (p - x)]
  calc
    |(u - m) * x + (q - b)| =
        |(u * p + q - w) + u * (x - p) +
          (w - (m * x + b))| := by ring_nf
    _ ≤ |u * p + q - w| + |u * (x - p)| +
          |w - (m * x + b)| := by
      calc
        |(u * p + q - w) + u * (x - p) +
            (w - (m * x + b))|
            ≤ |(u * p + q - w) + u * (x - p)| +
                |w - (m * x + b)| := abs_add_le _ _
        _ ≤ (|u * p + q - w| + |u * (x - p)|) +
                |w - (m * x + b)| := by
              gcongr
              exact abs_add_le _ _
        _ = |u * p + q - w| + |u * (x - p)| +
              |w - (m * x + b)| := by ring
    _ < 8 * ε := by linarith

private def incidenceTwoFieldCode (fs : List BitString) : BitString :=
  pairCode (fs.getD 0 []) (fs.getD 1 [])

private theorem incidenceTwoFieldCode_computable :
    Computable incidenceTwoFieldCode := by
  have hzero : Primrec (fun fs : List BitString => fs.getD 0 []) :=
    (Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const 0)
  have hone : Primrec (fun fs : List BitString => fs.getD 1 []) :=
    (Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const 1)
  have h := computable_pairCode_of hzero.to_comp hone.to_comp
  exact h

private def incidenceParameterCode
    (plane program : BitString) (r : ℕ) : BitString :=
  pairCode plane (incidenceTwoFieldCode [program, natBits r])

private def incidenceParameterPlane (a : BitString) : BitString :=
  decodeFirst a

private def incidenceParameterProgram (a : BitString) : BitString :=
  decodeFirst (decodeSecond a)

private def incidenceParameterPrecision (a : BitString) : ℕ :=
  decodeBits (decodeSecond (decodeSecond a))

private def incidenceRecordIndex (w : BitString) : ℕ :=
  decodeBits (decodeFirst w)

private def incidenceRecordRun (w : BitString) : BitString :=
  decodeSecond w

private def incidenceRecordOutput (w : BitString) : BitString :=
  decodeSecond (incidenceRecordRun w)

private def incidenceRecordCode
    (i : ℕ) (program output : BitString) : BitString :=
  pairCode (natBits i) (pairCode program output)

@[simp] private theorem incidenceParameterPlane_code
    (plane program : BitString) (r : ℕ) :
    incidenceParameterPlane (incidenceParameterCode plane program r) = plane := by
  simp [incidenceParameterPlane, incidenceParameterCode, decodeFirst_pairCode]

@[simp] private theorem incidenceParameterProgram_code
    (plane program : BitString) (r : ℕ) :
    incidenceParameterProgram (incidenceParameterCode plane program r) = program := by
  simp [incidenceParameterProgram, incidenceParameterCode,
    incidenceTwoFieldCode, decodeFirst_pairCode, decodeSecond_pairCode]

@[simp] private theorem incidenceParameterPrecision_code
    (plane program : BitString) (r : ℕ) :
    incidenceParameterPrecision (incidenceParameterCode plane program r) = r := by
  simp [incidenceParameterPrecision, incidenceParameterCode,
    incidenceTwoFieldCode, natBits, decodeSecond_pairCode]

@[simp] private theorem incidenceRecordIndex_code
    (i : ℕ) (program output : BitString) :
    incidenceRecordIndex (incidenceRecordCode i program output) = i := by
  simp [incidenceRecordIndex, incidenceRecordCode, natBits, decodeFirst_pairCode]

@[simp] private theorem incidenceRecordRun_code
    (i : ℕ) (program output : BitString) :
    incidenceRecordRun (incidenceRecordCode i program output) =
      pairCode program output := by
  simp [incidenceRecordRun, incidenceRecordCode, decodeSecond_pairCode]

@[simp] private theorem incidenceRecordOutput_code
    (i : ℕ) (program output : BitString) :
    incidenceRecordOutput (incidenceRecordCode i program output) = output := by
  simp [incidenceRecordOutput, incidenceRecordRun, incidenceRecordCode,
    decodeSecond_pairCode]

private theorem incidenceParameterPlane_computable :
    Computable incidenceParameterPlane := decodeFirst_computable

private theorem incidenceParameterProgram_computable :
    Computable incidenceParameterProgram :=
  decodeFirst_computable.comp decodeSecond_computable

private theorem incidenceParameterPrecision_computable :
    Computable incidenceParameterPrecision :=
  decodeBits_computable.comp
    (decodeSecond_computable.comp decodeSecond_computable)

private theorem incidenceRecordIndex_computable :
    Computable incidenceRecordIndex :=
  decodeBits_computable.comp decodeFirst_computable

private theorem incidenceRecordRun_computable :
    Computable incidenceRecordRun := decodeSecond_computable

private theorem incidenceRecordOutput_computable :
    Computable incidenceRecordOutput :=
  decodeSecond_computable.comp decodeSecond_computable

private theorem computable_recordCode_of {α : Type*} [Primcodable α]
    {f : α → ℕ} {g h : α → BitString}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => incidenceRecordCode (f a) (g a) (h a)) := by
  have hi : Computable (fun a => natBits (f a)) := by
    have h' := natBits_computable.comp hf
    exact h'
  have h' := computable_pairCode_of hi (computable_pairCode_of hg hh)
  exact h'

private def incidencePlaneX (a : BitString) : ℚ :=
  rationalEuclideanVectorDecode 2 (incidenceParameterPlane a) (0 : Fin 2)

private def incidencePlaneY (a : BitString) : ℚ :=
  rationalEuclideanVectorDecode 2 (incidenceParameterPlane a) (1 : Fin 2)

private def incidenceRecordIntercept (w : BitString) : ℚ :=
  incidenceScalarDecode (incidenceRecordOutput w)

@[simp] private theorem incidencePlaneX_code
    (plane program : BitString) (r : ℕ) :
    incidencePlaneX (incidenceParameterCode plane program r) =
      rationalEuclideanVectorDecode 2 plane (0 : Fin 2) := by
  simp [incidencePlaneX]

@[simp] private theorem incidencePlaneY_code
    (plane program : BitString) (r : ℕ) :
    incidencePlaneY (incidenceParameterCode plane program r) =
      rationalEuclideanVectorDecode 2 plane (1 : Fin 2) := by
  simp [incidencePlaneY]

@[simp] private theorem incidenceRecordIntercept_code
    (i : ℕ) (program output : BitString) :
    incidenceRecordIntercept (incidenceRecordCode i program output) =
      incidenceScalarDecode output := by
  simp [incidenceRecordIntercept]

private theorem incidencePlaneX_computable :
    Computable incidencePlaneX := by
  exact Computable.fin_app.comp
    ((rationalEuclideanVectorDecode_computable 2).comp
      incidenceParameterPlane_computable)
    (Computable.const (0 : Fin 2))

private theorem incidencePlaneY_computable :
    Computable incidencePlaneY := by
  exact Computable.fin_app.comp
    ((rationalEuclideanVectorDecode_computable 2).comp
      incidenceParameterPlane_computable)
    (Computable.const (1 : Fin 2))

private theorem incidenceRecordIntercept_computable :
    Computable incidenceRecordIntercept :=
  incidenceScalarDecode_computable.comp incidenceRecordOutput_computable

private def incidencePassExpression (a w : BitString) : ℚ :=
  incidenceSlopeRat (incidenceParameterPrecision a) (incidenceRecordIndex w) *
      incidencePlaneX a +
    incidenceRecordIntercept w - incidencePlaneY a

private def incidencePassBound (a : BitString) : ℚ :=
  4 * incidenceRadiusRat (incidenceParameterPrecision a)

private theorem incidencePassExpression_computable :
    Computable (fun z : BitString × BitString =>
      incidencePassExpression z.1 z.2) := by
  have hslope : Computable (fun z : BitString × BitString =>
      incidenceSlopeRat (incidenceParameterPrecision z.1)
        (incidenceRecordIndex z.2)) :=
    by
      have hvec := incidenceSlopeVector_computable.comp
        ((incidenceParameterPrecision_computable.comp Computable.fst).pair
          (incidenceRecordIndex_computable.comp Computable.snd))
      have h := Computable.fin_app.comp hvec (Computable.const (0 : Fin 1))
      exact h
  have hmul : Computable (fun z : BitString × BitString =>
      incidenceSlopeRat (incidenceParameterPrecision z.1)
          (incidenceRecordIndex z.2) * incidencePlaneX z.1) :=
    computable₂_ratMul.comp hslope
      (incidencePlaneX_computable.comp Computable.fst)
  have hadd : Computable (fun z : BitString × BitString =>
      incidenceSlopeRat (incidenceParameterPrecision z.1)
          (incidenceRecordIndex z.2) * incidencePlaneX z.1 +
        incidenceRecordIntercept z.2) :=
    computable₂_ratAdd.comp hmul
      (incidenceRecordIntercept_computable.comp Computable.snd)
  exact computable₂_ratSub.comp hadd
    (incidencePlaneY_computable.comp Computable.fst)

private theorem incidencePassBound_computable :
    Computable incidencePassBound := by
  exact computable₂_ratMul.comp (Computable.const 4)
    (incidenceRadiusRat_computable.comp incidenceParameterPrecision_computable)

private def incidenceRecordCheck (a w : BitString) : Bool :=
  decide (w = incidenceRecordCode (incidenceRecordIndex w)
    (incidenceParameterProgram a) (incidenceRecordOutput w)) &&
  decide (incidenceRecordIndex w < 2 ^ incidenceParameterPrecision a + 1) &&
  decide (-incidencePassBound a < incidencePassExpression a w) &&
  decide (incidencePassExpression a w < incidencePassBound a)

private theorem incidenceRecordCheck_computable :
    Computable (fun z : BitString × BitString =>
      incidenceRecordCheck z.1 z.2) := by
  have hF : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hS : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hIndex : Computable (fun z : BitString × BitString =>
      incidenceRecordIndex z.2) := by
    have h := incidenceRecordIndex_computable.comp hS
    exact h
  have hProgram : Computable (fun z : BitString × BitString =>
      incidenceParameterProgram z.1) := by
    have h := incidenceParameterProgram_computable.comp hF
    exact h
  have hOutput : Computable (fun z : BitString × BitString =>
      incidenceRecordOutput z.2) := by
    have h := incidenceRecordOutput_computable.comp hS
    exact h
  have hPrecision : Computable (fun z : BitString × BitString =>
      incidenceParameterPrecision z.1) := by
    have h := incidenceParameterPrecision_computable.comp hF
    exact h
  have hexpected : Computable (fun z : BitString × BitString =>
      incidenceRecordCode (incidenceRecordIndex z.2)
        (incidenceParameterProgram z.1) (incidenceRecordOutput z.2)) := by
    have h := computable_recordCode_of hIndex hProgram hOutput
    exact h
  have heq : Computable (fun z : BitString × BitString => decide (z.1 = z.2)) :=
    Primrec.beq.to_comp
  have hcanon : Computable (fun z : BitString × BitString =>
      decide (z.2 = incidenceRecordCode (incidenceRecordIndex z.2)
        (incidenceParameterProgram z.1) (incidenceRecordOutput z.2))) := by
    have h := heq.comp (hS.pair hexpected)
    exact h
  have hpow : Computable (fun z : BitString × BitString =>
      2 ^ incidenceParameterPrecision z.1) := by
    have h := primrec_two_pow_aux.to_comp.comp hPrecision
    exact h
  have hbound : Computable (fun z : BitString × BitString =>
      2 ^ incidenceParameterPrecision z.1 + 1) := by
    have h := Primrec.succ.to_comp.comp hpow
    exact h
  have hltNat : Computable₂ (fun a b : ℕ => decide (a < b)) :=
    (PrimrecRel.decide Primrec.nat_lt).to_comp
  have hrange : Computable (fun z : BitString × BitString =>
      decide (incidenceRecordIndex z.2 <
        2 ^ incidenceParameterPrecision z.1 + 1)) := by
    have h := Computable₂.comp hltNat hIndex hbound
    exact h
  have hpass : Computable (fun z : BitString × BitString =>
      incidencePassExpression z.1 z.2) := incidencePassExpression_computable
  have hpassBound : Computable (fun z : BitString × BitString =>
      incidencePassBound z.1) := by
    have h := incidencePassBound_computable.comp hF
    exact h
  have hnegBound : Computable (fun z : BitString × BitString =>
      -incidencePassBound z.1) := by
    have h := ComputableReals.computable_ratNeg.comp hpassBound
    exact h
  have hltRat : Computable₂ (fun a b : ℚ => decide (a < b)) :=
    (PrimrecRel.decide ComputableReals.primrec_ratLt).to_comp
  have hlower : Computable (fun z : BitString × BitString =>
      decide (-incidencePassBound z.1 < incidencePassExpression z.1 z.2)) := by
    have h := Computable₂.comp hltRat hnegBound hpass
    exact h
  have hupper : Computable (fun z : BitString × BitString =>
      decide (incidencePassExpression z.1 z.2 < incidencePassBound z.1)) := by
    have h := Computable₂.comp hltRat hpass hpassBound
    exact h
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  have h12 : Computable (fun z : BitString × BitString =>
      decide (-incidencePassBound z.1 < incidencePassExpression z.1 z.2) &&
        decide (incidencePassExpression z.1 z.2 < incidencePassBound z.1)) := by
    have h := Computable₂.comp hand hlower hupper
    exact h
  have h3 : Computable (fun z : BitString × BitString =>
      decide (incidenceRecordIndex z.2 <
          2 ^ incidenceParameterPrecision z.1 + 1) &&
        (decide (-incidencePassBound z.1 < incidencePassExpression z.1 z.2) &&
          decide (incidencePassExpression z.1 z.2 < incidencePassBound z.1))) := by
    have h := Computable₂.comp hand hrange h12
    exact h
  have h4 : Computable (fun z : BitString × BitString =>
      decide (z.2 = incidenceRecordCode (incidenceRecordIndex z.2)
          (incidenceParameterProgram z.1) (incidenceRecordOutput z.2)) &&
        (decide (incidenceRecordIndex z.2 <
            2 ^ incidenceParameterPrecision z.1 + 1) &&
          (decide (-incidencePassBound z.1 < incidencePassExpression z.1 z.2) &&
            decide (incidencePassExpression z.1 z.2 < incidencePassBound z.1)))) := by
    have h := Computable₂.comp hand hcanon h3
    exact h
  refine h4.of_eq fun z => ?_
  simp only [incidenceRecordCheck, Bool.and_assoc]

private theorem incidenceRecordCheck_spec (a w : BitString) :
    incidenceRecordCheck a w = true ↔
      w = incidenceRecordCode (incidenceRecordIndex w)
        (incidenceParameterProgram a) (incidenceRecordOutput w) ∧
      incidenceRecordIndex w < 2 ^ incidenceParameterPrecision a + 1 ∧
      -incidencePassBound a < incidencePassExpression a w ∧
      incidencePassExpression a w < incidencePassBound a := by
  simp only [incidenceRecordCheck, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

private def incidenceRecordRelation
    (A : Set ℕ) (a w : BitString) : Prop :=
  oracleOutputRecord A
      (incidenceSlopeCode (incidenceParameterPrecision a)
        (incidenceRecordIndex w))
      (incidenceRecordRun w) ∧
    incidenceRecordCheck a w = true

private theorem incidenceOracleRecordInput_computable :
    Computable (fun z : BitString × BitString =>
      (incidenceSlopeCode (incidenceParameterPrecision z.1)
          (incidenceRecordIndex z.2), incidenceRecordRun z.2)) := by
  have hF : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hS : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hPrecision : Computable (fun z : BitString × BitString =>
      incidenceParameterPrecision z.1) := by
    have h := incidenceParameterPrecision_computable.comp hF
    exact h
  have hIndex : Computable (fun z : BitString × BitString =>
      incidenceRecordIndex z.2) := by
    have h := incidenceRecordIndex_computable.comp hS
    exact h
  have hRun : Computable (fun z : BitString × BitString =>
      incidenceRecordRun z.2) := by
    have h := incidenceRecordRun_computable.comp hS
    exact h
  have hPair : Computable (fun z : BitString × BitString =>
      (incidenceParameterPrecision z.1, incidenceRecordIndex z.2)) := by
    have h := hPrecision.pair hIndex
    exact h
  have hslope : Computable (fun z : BitString × BitString =>
      incidenceSlopeCode (incidenceParameterPrecision z.1)
        (incidenceRecordIndex z.2)) := by
    have h := incidenceSlopeCode_computable.comp hPair
    exact h
  have h := hslope.pair hRun
  exact h

private theorem incidenceRecordRelation_uniformlyREIn (A : Set ℕ) :
    UniformlyREIn A (incidenceRecordRelation A) := by
  unfold UniformlyREIn incidenceRecordRelation
  have hout := oracleOutputRecord_uniformlyREIn A
  unfold UniformlyREIn at hout
  have hout' : IsREIn A (fun z : BitString × BitString =>
      oracleOutputRecord A
        (incidenceSlopeCode (incidenceParameterPrecision z.1)
          (incidenceRecordIndex z.2))
        (incidenceRecordRun z.2)) :=
    hout.comp incidenceOracleRecordInput_computable.computableIn
  have hcheckComp : Computable (fun z : BitString × BitString =>
      decide (incidenceRecordCheck z.1 z.2 = true)) :=
    Primrec.eq.decide.to_comp.comp incidenceRecordCheck_computable
      (Computable.const true)
  exact hout'.and (isREIn_of_computable_decide (A := A) hcheckComp)

open Classical in
private noncomputable def incidenceProgramValue
    (A : Set ℕ) (program : BitString) (r i : ℕ) : Option ℚ :=
  if h : (optimalOraclePrefix A (program, incidenceSlopeCode r i)).Dom then
    some (incidenceScalarDecode
      ((optimalOraclePrefix A (program, incidenceSlopeCode r i)).get h))
  else none

private theorem incidenceProgramValue_eq_some_of_produces
    (A : Set ℕ) (program output : BitString) (r i : ℕ)
    (hprod : produces (optimalOraclePrefix A) program
      (incidenceSlopeCode r i) output) :
    incidenceProgramValue A program r i =
      some (incidenceScalarDecode output) := by
  have hmem : output ∈ optimalOraclePrefix A (program, incidenceSlopeCode r i) :=
    hprod
  have hdom : (optimalOraclePrefix A (program, incidenceSlopeCode r i)).Dom :=
    Part.dom_iff_mem.mpr ⟨output, hmem⟩
  have hget : (optimalOraclePrefix A (program, incidenceSlopeCode r i)).get hdom
      = output := Part.get_eq_of_mem hmem hdom
  unfold incidenceProgramValue
  simp [hdom, hget]

private theorem incidenceCanonicalCode_center (d i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι (euclideanCanonicalIndex d i) := by
        rw [euclideanPresentation_center_rationalVector]
        simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits]
        rfl
    _ = (euclideanPresentation d).ι i :=
      euclideanCanonicalIndex_center d i

private theorem incidenceSlopeCode_canonical (r i : ℕ) :
    natBits (euclideanCanonicalIndex 1
      (decodeBits (incidenceSlopeCode r i))) = incidenceSlopeCode r i := by
  have h := euclideanCanonicalIndex_rationalVectorCode 1
    (incidenceSlopeVector r i)
  have hcode : incidenceSlopeCode r i =
      rationalEuclideanVectorCode 1 (incidenceSlopeVector r i) := rfl
  rw [hcode, h]
  simp [rationalEuclideanVectorCode, natBits]

private structure IncidenceConditionWitness
    (A : Set ℕ) (m b : ℝ) (r : ℕ) where
  index : ℕ
  index_lt : index < 2 ^ r + 1
  slope_eq : incidenceSlope r index = realDyadicFloor m r
  slope_mem : incidenceSlope r index ∈ Set.Icc (0 : ℝ) 1
  slope_near : |incidenceSlope r index - m| < incidenceRadius r
  program : BitString
  output : BitString
  output_near : |(incidenceScalarDecode output : ℝ) - b| < incidenceRadius r
  produces_output :
    produces (optimalOraclePrefix A) program
      (incidenceSlopeCode r index) output
  program_length_le :
    program.length ≤
      conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        A (euclideanOne b) (euclideanOne m) r r

private theorem exists_incidenceConditionWitness
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    Nonempty (IncidenceConditionWitness A m b r) := by
  classical
  obtain ⟨j, hjrange, hjslope, hjnear⟩ :=
    incidenceFloorIndex_exists m hm r
  obtain ⟨k, hknear, hkcomplexity⟩ :=
    conditionalPrecisionComplexityNat_output_for_condition
      1 1 (by decide) (by decide) A
      (euclideanOne b) (euclideanOne m) r r
      (decodeBits (incidenceSlopeCode r j)) hjnear
  let output := natBits (euclideanCanonicalIndex 1 k)
  have houtputCenter :
      euclideanOne (incidenceScalarDecode output : ℝ) =
        (euclideanPresentation 1).ι k := by
    have hcenter := incidenceCanonicalCode_center 1 k
    rw [← hcenter]
    ext t
    fin_cases t
    simp [output, incidenceScalarDecode, rationalEuclideanPoint,
      euclideanOne]
  have houtputNear :
      |(incidenceScalarDecode output : ℝ) - b| < incidenceRadius r := by
    have hdist : dist (euclideanOne (incidenceScalarDecode output : ℝ))
        (euclideanOne b) < dyadicRadius r := by
      rw [houtputCenter]
      exact hknear
    rw [euclideanOne_dist, Real.dist_eq] at hdist
    rw [incidenceRadius_eq_dyadicRadius]
    exact hdist
  have hcomplexity :
      oraclePrefixComplexityNat A output (incidenceSlopeCode r j) ≤
        conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r := by
    rw [oracleConditionalIndexComplexity] at hkcomplexity
    simpa [output, incidenceSlopeCode_canonical r j] using hkcomplexity
  obtain ⟨program, hprod, hlength⟩ :=
    exists_program_of_KP_ne_top
      (M := optimalOraclePrefix A) (x := output)
      (y := incidenceSlopeCode r j)
      (exists_optimalOraclePrefix_finite A output (incidenceSlopeCode r j))
  have hlengthNat :
      program.length =
        oraclePrefixComplexityNat A output (incidenceSlopeCode r j) := by
    apply Nat.cast_injective (R := ℕ∞)
    calc
      (program.length : ENat) =
          KP (optimalOraclePrefix A) output (incidenceSlopeCode r j) := by
            simpa [programLength] using hlength
      _ = (oraclePrefixComplexityNat A output
          (incidenceSlopeCode r j) : ENat) := by
            symm
            exact oraclePrefixComplexity_coe A output
              (incidenceSlopeCode r j)
  have hprogramLength := hlengthNat.trans_le hcomplexity
  have hslopenear : |incidenceSlope r j - m| < incidenceRadius r := by
    have h := hjnear
    rw [incidenceSlopeCode_center, euclideanOne_dist, Real.dist_eq] at h
    rw [incidenceRadius_eq_dyadicRadius]
    exact h
  exact ⟨{
    index := j
    index_lt := hjrange
    slope_eq := hjslope
    slope_mem := incidenceSlope_bounds hm hjslope
    slope_near := hslopenear
    program := program
    output := output
    output_near := houtputNear
    produces_output := hprod
    program_length_le := hprogramLength
  }⟩

private structure IncidenceConditionFamily
    (A : Set ℕ) (m b : ℝ) where
  witness : ∀ r : ℕ, IncidenceConditionWitness A m b r

private theorem exists_incidenceConditionFamily
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    Nonempty (IncidenceConditionFamily A m b) := by
  classical
  refine ⟨⟨fun r => Classical.choice
    (exists_incidenceConditionWitness A m b hm r)⟩⟩

private noncomputable def incidenceConditionFamily
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    IncidenceConditionFamily A m b :=
  Classical.choice (exists_incidenceConditionFamily A m b hm)

private structure IncidencePlaneFamily (A : Set ℕ) where
  constant : ℕ
  code : EuclideanSpace ℝ (Fin 2) → ℕ → BitString
  near : ∀ z r,
    dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (code z r))) z <
      dyadicRadius r
  complexity_le : ∀ z r,
    oracleComplexity A (code z r) ≤
      precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) + constant

private theorem exists_incidencePlaneFamily (A : Set ℕ) :
    Nonempty (IncidencePlaneFamily A) := by
  classical
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_canonical_attained A 2
  let index : EuclideanSpace ℝ (Fin 2) → ℕ → ℕ :=
    fun z r => Classical.choose (hc z r)
  let code : EuclideanSpace ℝ (Fin 2) → ℕ → BitString :=
    fun z r => natBits (euclideanCanonicalIndex 2 (index z r))
  refine ⟨{
    constant := c
    code := code
    near := ?_
    complexity_le := ?_
  }⟩
  · intro z r
    have hi := Classical.choose_spec (hc z r)
    have hcenter := incidenceCanonicalCode_center 2 (index z r)
    show dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2
      (natBits (euclideanCanonicalIndex 2 (index z r))))) z < dyadicRadius r
    rw [hcenter]
    exact hi.1
  · intro z r
    have hi := Classical.choose_spec (hc z r)
    exact hi.2

private noncomputable def incidencePlaneFamily (A : Set ℕ) :
    IncidencePlaneFamily A :=
  Classical.choice (exists_incidencePlaneFamily A)

private theorem incidencePlaneFamily_coordinate_near
    (A : Set ℕ) (z : EuclideanSpace ℝ (Fin 2)) (r : ℕ) :
    |(rationalEuclideanVectorDecode 2
        ((incidencePlaneFamily A).code z r) (0 : Fin 2) : ℝ) - z 0| <
        incidenceRadius r ∧
      |(rationalEuclideanVectorDecode 2
        ((incidencePlaneFamily A).code z r) (1 : Fin 2) : ℝ) - z 1| <
        incidenceRadius r := by
  let p := rationalEuclideanPoint
    (rationalEuclideanVectorDecode 2 ((incidencePlaneFamily A).code z r))
  have hnear := (incidencePlaneFamily A).near z r
  have hzero := lt_of_le_of_lt
    (euclidean_coordinate_dist_le p z (0 : Fin 2)) hnear
  have hone := lt_of_le_of_lt
    (euclidean_coordinate_dist_le p z (1 : Fin 2)) hnear
  rw [incidenceRadius_eq_dyadicRadius]
  constructor
  · simpa [p, Real.dist_eq] using hzero
  · simpa [p, Real.dist_eq] using hone

private noncomputable def incidenceValue
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r i : ℕ) : Option ℚ :=
  incidenceProgramValue A
    ((incidenceConditionFamily A m b hm).witness r).program r i

private noncomputable def incidencePlaneCodeAt
    (A : Set ℕ) (m b x : ℝ) (r : ℕ) : BitString :=
  (incidencePlaneFamily A).code (kakeyaPlanePoint x (m * x + b)) r

private noncomputable def incidenceParameterAt
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : BitString :=
  incidenceParameterCode (incidencePlaneCodeAt A m b x r)
    ((incidenceConditionFamily A m b hm).witness r).program r

private noncomputable def incidenceDistinguishedRecord
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : BitString :=
  let h := (incidenceConditionFamily A m b hm).witness r
  incidenceRecordCode h.index h.program h.output

private theorem incidencePassRat_of_real (r i : ℕ) (p q w : ℚ)
    (h : |incidenceSlope r i * (p : ℝ) + (q : ℝ) - (w : ℝ)| <
      4 * incidenceRadius r) :
    |incidenceSlopeRat r i * p + q - w| < 4 * incidenceRadiusRat r := by
  have h' : ((|incidenceSlopeRat r i * p + q - w| : ℚ) : ℝ) <
      ((4 * incidenceRadiusRat r : ℚ) : ℝ) := by
    push_cast
    rw [incidenceSlope_real, incidenceRadiusRat_real]
    exact h
  exact Rat.cast_lt.mp h'

private theorem incidencePassReal_of_rat (r i : ℕ) (p q w : ℚ)
    (h : |incidenceSlopeRat r i * p + q - w| < 4 * incidenceRadiusRat r) :
    |incidenceSlope r i * (p : ℝ) + (q : ℝ) - (w : ℝ)| <
      4 * incidenceRadius r := by
  have h' : ((|incidenceSlopeRat r i * p + q - w| : ℚ) : ℝ) <
      ((4 * incidenceRadiusRat r : ℚ) : ℝ) := Rat.cast_lt.mpr h
  push_cast at h'
  rw [incidenceSlope_real, incidenceRadiusRat_real] at h'
  exact h'

private theorem incidenceRecordRun_eq_of_check (a w : BitString)
    (h : w = incidenceRecordCode (incidenceRecordIndex w)
      (incidenceParameterProgram a) (incidenceRecordOutput w)) :
    incidenceRecordRun w =
      pairCode (incidenceParameterProgram a) (incidenceRecordOutput w) := by
  have h' := congrArg incidenceRecordRun h
  rw [incidenceRecordRun_code] at h'
  exact h'

private theorem incidenceRecordRelation_of_witness
    (A : Set ℕ) (plane : BitString) (r index : ℕ)
    (program output : BitString)
    (hindex : index < 2 ^ r + 1)
    (hprod : produces (optimalOraclePrefix A) program
      (incidenceSlopeCode r index) output)
    (hpass :
      |incidenceSlopeRat r index *
          rationalEuclideanVectorDecode 2 plane (0 : Fin 2) +
        incidenceScalarDecode output -
          rationalEuclideanVectorDecode 2 plane (1 : Fin 2)| <
        4 * incidenceRadiusRat r) :
    incidenceRecordRelation A (incidenceParameterCode plane program r)
      (incidenceRecordCode index program output) := by
  unfold incidenceRecordRelation
  refine ⟨?_, ?_⟩
  · rw [incidenceParameterPrecision_code, incidenceRecordIndex_code,
      incidenceRecordRun_code]
    exact (oracleOutputRecord_pair A (incidenceSlopeCode r index)
      program output).2 hprod
  · apply (incidenceRecordCheck_spec _ _).2
    have habs := abs_lt.mp hpass
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · rw [incidenceRecordIndex_code, incidenceParameterPrecision_code]
      exact hindex
    · simp only [incidencePassBound, incidencePassExpression,
        incidenceParameterPrecision_code, incidenceRecordIndex_code,
        incidencePlaneX_code, incidencePlaneY_code,
        incidenceRecordIntercept_code]
      linarith [habs.1]
    · simp only [incidencePassBound, incidencePassExpression,
        incidenceParameterPrecision_code, incidenceRecordIndex_code,
        incidencePlaneX_code, incidencePlaneY_code,
        incidenceRecordIntercept_code]
      linarith [habs.2]

private theorem incidenceDistinguishedRecord_relation
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    incidenceRecordRelation A (incidenceParameterAt A m b x hm r)
      (incidenceDistinguishedRecord A m b hm r) := by
  let h := (incidenceConditionFamily A m b hm).witness r
  let plane := incidencePlaneCodeAt A m b x r
  have hplaneNear := incidencePlaneFamily_coordinate_near A
    (kakeyaPlanePoint x (m * x + b)) r
  have hpNear :
      |(rationalEuclideanVectorDecode 2 plane (0 : Fin 2) : ℝ) - x| <
        incidenceRadius r := by
    have h0 := hplaneNear.1
    rw [incidencePlanePoint_zero] at h0
    exact h0
  have hwNear :
      |(rationalEuclideanVectorDecode 2 plane (1 : Fin 2) : ℝ) -
        (m * x + b)| < incidenceRadius r := by
    have h1 := hplaneNear.2
    rw [incidencePlanePoint_one] at h1
    exact h1
  have hpassReal := incidencePassing_estimate m b x
    (incidenceSlope r h.index)
    (rationalEuclideanVectorDecode 2 plane (0 : Fin 2) : ℝ)
    (incidenceScalarDecode h.output : ℝ)
    (rationalEuclideanVectorDecode 2 plane (1 : Fin 2) : ℝ)
    (incidenceRadius r) hx h.slope_mem (incidenceRadius_pos r)
    h.slope_near hpNear h.output_near hwNear
  have hpassRat := incidencePassRat_of_real r h.index _ _ _ hpassReal
  exact incidenceRecordRelation_of_witness A plane r h.index h.program
    h.output h.index_lt h.produces_output hpassRat

private noncomputable def incidenceRank
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : ℕ :=
  enumRank A (incidenceRecordRelation A)
    (incidenceRecordRelation_uniformlyREIn A)
    (incidenceParameterAt A m b x hm r)
    (incidenceDistinguishedRecord A m b hm r)

private noncomputable def incidenceRecordIndices
    (A : Set ℕ) (a : BitString) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ incidenceParameterPrecision a + 1)).filter
    (fun i => ∃ w, incidenceRecordRelation A a w ∧ incidenceRecordIndex w = i)

private theorem incidenceRecord_index_injective
    (A : Set ℕ) (a u v : BitString)
    (hu : incidenceRecordRelation A a u)
    (hv : incidenceRecordRelation A a v)
    (hindex : incidenceRecordIndex u = incidenceRecordIndex v) :
    u = v := by
  have hcu := (incidenceRecordCheck_spec a u).1 hu.2
  have hcv := (incidenceRecordCheck_spec a v).1 hv.2
  have hrunU := incidenceRecordRun_eq_of_check a u hcu.1
  have hrunV := incidenceRecordRun_eq_of_check a v hcv.1
  have hvOracle : oracleOutputRecord A
      (incidenceSlopeCode (incidenceParameterPrecision a)
        (incidenceRecordIndex u)) (incidenceRecordRun v) := by
    rw [hindex]
    exact hv.1
  have hprogram : decodeFirst (incidenceRecordRun u) =
      decodeFirst (incidenceRecordRun v) := by
    rw [hrunU, hrunV, decodeFirst_pairCode, decodeFirst_pairCode]
  have hrun : incidenceRecordRun u = incidenceRecordRun v :=
    oracleOutputRecord_program_injective A
      (incidenceSlopeCode (incidenceParameterPrecision a)
        (incidenceRecordIndex u))
      (incidenceRecordRun u) (incidenceRecordRun v)
      hu.1 hvOracle hprogram
  have hout : incidenceRecordOutput u = incidenceRecordOutput v := by
    unfold incidenceRecordOutput
    rw [hrun]
  calc
    u = incidenceRecordCode (incidenceRecordIndex u)
        (incidenceParameterProgram a) (incidenceRecordOutput u) := hcu.1
    _ = incidenceRecordCode (incidenceRecordIndex v)
        (incidenceParameterProgram a) (incidenceRecordOutput v) := by
          rw [hindex, hout]
    _ = v := hcv.1.symm

private theorem incidenceEnumRank_le_recordIndices
    (A : Set ℕ) (a w : BitString)
    (hw : incidenceRecordRelation A a w) :
    enumRank A (incidenceRecordRelation A)
        (incidenceRecordRelation_uniformlyREIn A) a w ≤
      (incidenceRecordIndices A a).card := by
  classical
  apply enumRank_le_card A (incidenceRecordRelation A)
    (incidenceRecordRelation_uniformlyREIn A)
    incidenceRecordIndex (incidenceRecordIndices A)
  · intro a' v hv
    have hc := (incidenceRecordCheck_spec a' v).1 hv.2
    rw [incidenceRecordIndices, Finset.mem_filter, Finset.mem_range]
    exact ⟨hc.2.1, ⟨v, hv, rfl⟩⟩
  · intro a' u v hu hv hkey
    exact incidenceRecord_index_injective A a' u v hu hv hkey
  · exact hw

private theorem incidenceEnumRank_le_range
    (A : Set ℕ) (a w : BitString)
    (hw : incidenceRecordRelation A a w) :
    enumRank A (incidenceRecordRelation A)
        (incidenceRecordRelation_uniformlyREIn A) a w ≤
      2 ^ incidenceParameterPrecision a + 1 := by
  classical
  calc
    enumRank A (incidenceRecordRelation A)
        (incidenceRecordRelation_uniformlyREIn A) a w ≤
      (incidenceRecordIndices A a).card :=
        incidenceEnumRank_le_recordIndices A a w hw
    _ ≤ (Finset.range (2 ^ incidenceParameterPrecision a + 1)).card := by
      exact Finset.card_filter_le _ _
    _ = 2 ^ incidenceParameterPrecision a + 1 := Finset.card_range _

private theorem incidenceRecordRun_produces
    (A : Set ℕ) (a w : BitString)
    (hw : incidenceRecordRelation A a w) :
    produces (optimalOraclePrefix A) (incidenceParameterProgram a)
      (incidenceSlopeCode (incidenceParameterPrecision a)
        (incidenceRecordIndex w))
      (incidenceRecordOutput w) := by
  have hc := (incidenceRecordCheck_spec a w).1 hw.2
  have hrun := incidenceRecordRun_eq_of_check a w hc.1
  have h := hw.1
  rw [hrun, oracleOutputRecord_pair] at h
  exact h

private theorem incidenceRank_le_multiplicity
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    incidenceRank A m b x hm r ≤
      incidenceMultiplicity m b (incidenceValue A m b hm) r x := by
  classical
  let a := incidenceParameterAt A m b x hm r
  let w := incidenceDistinguishedRecord A m b hm r
  have hw := incidenceDistinguishedRecord_relation A m b x hm hx r
  have hcard : (incidenceRecordIndices A a).card ≤
      ((Finset.range (2 ^ r + 1)).filter
        (fun i => x ∈ incidenceEnvelope m b r i
          (incidenceValue A m b hm r i))).card := by
    apply Finset.card_le_card
    intro i hi
    rw [incidenceRecordIndices, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hirange, record, hrecord, hindex⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hprecision : incidenceParameterPrecision a = r := by
      simp [a, incidenceParameterAt]
    have hirange' : i < 2 ^ r + 1 := by simpa [hprecision] using hirange
    refine ⟨hirange', ?_⟩
    have hrun := incidenceRecordRun_produces A a record hrecord
    have hprogram : incidenceParameterProgram a =
        ((incidenceConditionFamily A m b hm).witness r).program := by
      simp [a, incidenceParameterAt]
    have hvalue : incidenceValue A m b hm r i =
        some (incidenceRecordIntercept record) := by
      have hprod : produces (optimalOraclePrefix A)
          ((incidenceConditionFamily A m b hm).witness r).program
          (incidenceSlopeCode r i) (incidenceRecordOutput record) := by
        simpa [hprecision, hindex, hprogram] using hrun
      simpa [incidenceValue, incidenceRecordIntercept] using
        incidenceProgramValue_eq_some_of_produces A
          ((incidenceConditionFamily A m b hm).witness r).program
          (incidenceRecordOutput record) r i hprod
    have hc := (incidenceRecordCheck_spec a record).1 hrecord.2
    have hpassRat :
        |incidencePassExpression a record| < incidencePassBound a :=
      abs_lt.mpr ⟨hc.2.2.1, hc.2.2.2⟩
    have hplaneNear := incidencePlaneFamily_coordinate_near A
      (kakeyaPlanePoint x (m * x + b)) r
    have hpNear :
        |(incidencePlaneX a : ℝ) - x| < incidenceRadius r := by
      simpa [a, incidenceParameterAt, incidencePlaneCodeAt,
        incidencePlaneX, incidencePlanePoint_zero] using hplaneNear.1
    have hwNear :
        |(incidencePlaneY a : ℝ) - (m * x + b)| < incidenceRadius r := by
      simpa [a, incidenceParameterAt, incidencePlaneCodeAt,
        incidencePlaneY, incidencePlanePoint_one] using hplaneNear.2
    have hpassReal :
        |incidenceSlope r i * (incidencePlaneX a : ℝ) +
            (incidenceRecordIntercept record : ℝ) -
            (incidencePlaneY a : ℝ)| < 4 * incidenceRadius r := by
      have h := hpassRat
      unfold incidencePassExpression incidencePassBound at h
      rw [hprecision, hindex] at h
      exact incidencePassReal_of_rat r i _ _ _ h
    have hslopeMem := incidenceSlope_mem_of_lt hirange'
    have henvelope := incidenceEnvelope_estimate m b x
      (incidenceSlope r i) (incidencePlaneX a : ℝ)
      (incidenceRecordIntercept record : ℝ) (incidencePlaneY a : ℝ)
      (incidenceRadius r) hx hslopeMem (incidenceRadius_pos r)
      hpassReal hpNear hwNear
    rw [hvalue]
    exact ⟨hx, henvelope⟩
  calc
    incidenceRank A m b x hm r =
        enumRank A (incidenceRecordRelation A)
          (incidenceRecordRelation_uniformlyREIn A) a w := rfl
    _ ≤ (incidenceRecordIndices A a).card :=
      incidenceEnumRank_le_recordIndices A a w hw
    _ ≤ ((Finset.range (2 ^ r + 1)).filter
        (fun i => x ∈ incidenceEnvelope m b r i
          (incidenceValue A m b hm r i))).card := hcard
    _ = incidenceMultiplicity m b (incidenceValue A m b hm) r x := by
      rfl

private theorem incidenceRank_pos
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    1 ≤ incidenceRank A m b x hm r := by
  have hw := incidenceDistinguishedRecord_relation A m b x hm hx r
  exact enumRank_pos A (incidenceRecordRelation A)
    (incidenceRecordRelation_uniformlyREIn A)
    (incidenceParameterAt A m b x hm r)
    (incidenceDistinguishedRecord A m b hm r) hw

private theorem incidenceRank_le_range
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    incidenceRank A m b x hm r ≤ 2 ^ r + 1 := by
  have hw := incidenceDistinguishedRecord_relation A m b x hm hx r
  simpa [incidenceRank, incidenceParameterAt] using
    incidenceEnumRank_le_range A
      (incidenceParameterAt A m b x hm r)
      (incidenceDistinguishedRecord A m b hm r) hw

private theorem incidenceNat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

private theorem incidenceLogb_nat_le (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hpowNat := incidenceNat_le_two_pow n
  have hpowReal : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hpowNat
  calc
    Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) := by
      exact (Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr hn)
        (by positivity)).2 hpowReal
    _ = (n : ℝ) * Real.logb 2 2 := by
      rw [Real.logb_pow]
    _ = (n : ℝ) := by
      rw [Real.logb_self_eq_one (by norm_num)]
      ring

private theorem incidenceLogb_precision_mono (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact (Real.logb_le_logb (by norm_num) (by positivity)
    (by positivity)).2 (by norm_num)

private theorem incidenceConditionProgram_linear
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M c : ℝ, 0 < M ∧ 0 ≤ c ∧
      ∀ r : ℕ,
        (((incidenceConditionFamily A m b hm).witness r).program.length : ℝ) + 1 ≤
          M * ((r : ℝ) + 2) + c := by
  obtain ⟨cCondition, hCondition⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat
      1 1 (by decide) (by decide) A
  obtain ⟨M, hM, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A 1 1
  refine ⟨M, (cCondition : ℝ), hM, Nat.cast_nonneg _, ?_⟩
  intro r
  have hbShell : ∀ j : Fin 1, |euclideanOne b j| ≤ ((1 : ℕ) : ℝ) := by
    intro j
    fin_cases j
    simpa [euclideanOne, abs_of_nonneg hb.1] using hb.2
  have hshell := hShell (euclideanOne b) hbShell r
  have hcondition := hCondition (euclideanOne b) (euclideanOne m) r
  have hprogram :=
    ((incidenceConditionFamily A m b hm).witness r).program_length_le
  have hnat : ((incidenceConditionFamily A m b hm).witness r).program.length ≤
      precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne b) (dyadicRadius r) + cCondition :=
    le_trans hprogram hcondition
  have hreal : (((incidenceConditionFamily A m b hm).witness r).program.length : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne b) (dyadicRadius r) : ℝ) + (cCondition : ℝ) := by
    exact_mod_cast hnat
  linarith

private theorem incidenceTwoField_complexity_bound
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ r : ℕ,
        (oracleComplexity A
          (incidenceTwoFieldCode
            [((incidenceConditionFamily A m b hm).witness r).program,
              natBits r]) : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cLiteral, hLiteral⟩ :=
    oracleComplexity_framed_le_length_add_log A 2
      incidenceTwoFieldCode incidenceTwoFieldCode_computable
  obtain ⟨M, cLinear, hM, hcLinear, hLinear⟩ :=
    incidenceConditionProgram_linear A m b hm hb
  let D : ℝ := M + cLinear + 4
  let c : ℝ := max 0 (1 + 4 * Real.logb 2 D + cLiteral)
  refine ⟨5, c, by norm_num, le_max_left _ _, ?_⟩
  intro r
  let p := ((incidenceConditionFamily A m b hm).witness r).program
  let K := conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
    A (euclideanOne b) (euclideanOne m) r r
  have hraw :
      (oracleComplexity A (incidenceTwoFieldCode [p, natBits r]) : ℝ) ≤
        (p.length : ℝ) + ((natBits r).length : ℝ) +
          4 * Real.logb 2
            ((p.length : ℝ) + ((natBits r).length : ℝ) + 2) +
          cLiteral := by
    have h := hLiteral [p, natBits r] (by simp)
    have hs : ((([p, natBits r].map List.length).sum : ℕ) : ℝ) =
        (p.length : ℝ) + ((natBits r).length : ℝ) := by
      simp
    have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rw [hs, h4] at h
    exact h
  have hpK : (p.length : ℝ) ≤ (K : ℝ) := by
    have hle : p.length ≤ K :=
      ((incidenceConditionFamily A m b hm).witness r).program_length_le
    exact_mod_cast hle
  have hpLinear : (p.length : ℝ) + 1 ≤ M * ((r : ℝ) + 2) + cLinear :=
    hLinear r
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hnOne : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  have hlogMonoBits : Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, Real.logb_zero, zero_add]
      exact Real.logb_nonneg (by norm_num) (by norm_num)
    · exact Real.logb_le_logb_of_le (by norm_num)
        (Nat.cast_pos.mpr h0) (by linarith)
  have hbits : ((natBits r).length : ℝ) ≤
      Real.logb 2 ((r : ℝ) + 2) + 1 := by
    have h0 : ((natBits r).length : ℝ) ≤ Real.logb 2 (r : ℝ) + 1 :=
      natBits_length_le_logb_add_one r
    linarith
  have hlogNLinear : Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
    have h := incidenceLogb_nat_le (r + 2) (by omega)
    push_cast at h
    exact h
  have hbitsLinear : ((natBits r).length : ℝ) ≤ 2 * ((r : ℝ) + 2) := by
    linarith
  have hDpos : 0 < D := by
    show 0 < M + cLinear + 4
    linarith
  have hsumLinear :
      (p.length : ℝ) + ((natBits r).length : ℝ) + 2 ≤
        D * ((r : ℝ) + 2) := by
    have hcScale : cLinear + 1 ≤ cLinear * ((r : ℝ) + 2) +
        2 * ((r : ℝ) + 2) := by
      nlinarith [mul_nonneg hcLinear hr0]
    show _ ≤ (M + cLinear + 4) * ((r : ℝ) + 2)
    nlinarith [hpLinear, hbitsLinear, hcScale]
  have hlogSum :
      Real.logb 2 ((p.length : ℝ) + ((natBits r).length : ℝ) + 2) ≤
        Real.logb 2 D + Real.logb 2 ((r : ℝ) + 2) := by
    calc
      Real.logb 2 ((p.length : ℝ) + ((natBits r).length : ℝ) + 2) ≤
          Real.logb 2 (D * ((r : ℝ) + 2)) := by
        exact (Real.logb_le_logb (by norm_num) (by positivity)
          (mul_pos hDpos (by positivity))).2 hsumLinear
      _ = Real.logb 2 D + Real.logb 2 ((r : ℝ) + 2) := by
        rw [Real.logb_mul hDpos.ne' (by positivity : (r : ℝ) + 2 ≠ 0)]
  have hcDom : 1 + 4 * Real.logb 2 D + cLiteral ≤ c :=
    le_max_right _ _
  have key : (oracleComplexity A (incidenceTwoFieldCode [p, natBits r]) : ℝ) ≤
      (K : ℝ) + 5 * Real.logb 2 ((r : ℝ) + 2) + c := by
    linarith
  exact key

private theorem incidenceParameter_complexity_bound
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ x : ℝ, ∀ r : ℕ,
        (oracleComplexity A (incidenceParameterAt A m b x hm r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨Ctail, cTail, hCtail, hcTail, hTail⟩ :=
    incidenceTwoField_complexity_bound A m b hm hb
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cErase, hErase⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let c : ℝ := max 0
    (cTail + cChain + (cErase : ℝ) +
      ((incidencePlaneFamily A).constant : ℝ))
  refine ⟨Ctail, c, hCtail, le_max_left _ _, ?_⟩
  intro x r
  let plane := incidencePlaneCodeAt A m b x r
  let tail := incidenceTwoFieldCode
    [((incidenceConditionFamily A m b hm).witness r).program, natBits r]
  have hpair : (oracleComplexity A (pairCode plane tail) : ℝ) ≤
      (oracleComplexity A plane : ℝ) +
        (oraclePrefixComplexityNat A tail plane : ℝ) + cChain :=
    (hChain plane tail).1
  have heraseNat : oraclePrefixComplexityNat A tail plane ≤
      oracleComplexity A tail + cErase := hErase tail plane
  have heraseBound : (oraclePrefixComplexityNat A tail plane : ℝ) ≤
      (oracleComplexity A tail : ℝ) + (cErase : ℝ) := by
    exact_mod_cast heraseNat
  have hplaneNat : oracleComplexity A plane ≤
      precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) +
        (incidencePlaneFamily A).constant :=
    (incidencePlaneFamily A).complexity_le
      (kakeyaPlanePoint x (m * x + b)) r
  have hplane : (oracleComplexity A plane : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
        ((incidencePlaneFamily A).constant : ℝ) := by
    exact_mod_cast hplaneNat
  have htail : (oracleComplexity A tail : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        A (euclideanOne b) (euclideanOne m) r r : ℝ) +
        Ctail * Real.logb 2 ((r : ℝ) + 2) + cTail := hTail r
  have hcDom :
      cTail + cChain + (cErase : ℝ) +
        ((incidencePlaneFamily A).constant : ℝ) ≤ c :=
    le_max_right _ _
  have key : (oracleComplexity A (pairCode plane tail) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        A (euclideanOne b) (euclideanOne m) r r : ℝ) +
        Ctail * Real.logb 2 ((r : ℝ) + 2) + c := by
    linarith
  exact key

private def incidenceTripleFirstCode (s : BitString) : BitString :=
  decodeFirst (rationalEuclideanSplitCode 1 2 s)

private def incidenceTripleSecondCode (s : BitString) : BitString :=
  decodeFirst (rationalEuclideanSplitCode 1 1
    (decodeSecond (rationalEuclideanSplitCode 1 2 s)))

private def incidenceTripleThirdCode (s : BitString) : BitString :=
  decodeSecond (rationalEuclideanSplitCode 1 1
    (decodeSecond (rationalEuclideanSplitCode 1 2 s)))

private theorem incidenceTripleFirstCode_computable :
    Computable incidenceTripleFirstCode :=
  decodeFirst_computable.comp (rationalEuclideanSplitCode_computable 1 2)

private theorem incidenceTripleSecondCode_computable :
    Computable incidenceTripleSecondCode := by
  exact decodeFirst_computable.comp
    ((rationalEuclideanSplitCode_computable 1 1).comp
      (decodeSecond_computable.comp
        (rationalEuclideanSplitCode_computable 1 2)))

private theorem incidenceTripleThirdCode_computable :
    Computable incidenceTripleThirdCode := by
  exact decodeSecond_computable.comp
    ((rationalEuclideanSplitCode_computable 1 1).comp
      (decodeSecond_computable.comp
        (rationalEuclideanSplitCode_computable 1 2)))

private theorem incidencePointCode_split (q u : ℚ) :
    rationalEuclideanSplitCode 1 1 (incidencePointCode q u) =
      pairCode (incidenceScalarCode q) (incidenceScalarCode u) := by
  rw [incidencePointCode, incidenceScalarCode, incidenceScalarCode,
    rationalEuclideanJoinCode_pair]
  exact rationalEuclideanSplitCode_vector 1 1 (incidenceScalarVector q)
    (incidenceScalarVector u)

private theorem incidenceTripleCode_split (p q u : ℚ) :
    rationalEuclideanSplitCode 1 2 (incidenceTripleCode p q u) =
      pairCode (incidenceScalarCode p) (incidencePointCode q u) := by
  have hpoint : incidencePointCode q u =
      rationalEuclideanVectorCode 2
        (Fin.append (incidenceScalarVector q) (incidenceScalarVector u)) := by
    rw [incidencePointCode, incidenceScalarCode, incidenceScalarCode,
      rationalEuclideanJoinCode_pair]
  rw [incidenceTripleCode, hpoint, incidenceScalarCode,
    rationalEuclideanJoinCode_pair]
  exact rationalEuclideanSplitCode_vector 1 2 (incidenceScalarVector p)
    (Fin.append (incidenceScalarVector q) (incidenceScalarVector u))

private theorem incidenceTripleFirstCode_apply (p q u : ℚ) :
    incidenceTripleFirstCode (incidenceTripleCode p q u) =
      incidenceScalarCode p := by
  rw [incidenceTripleFirstCode, incidenceTripleCode_split,
    decodeFirst_pairCode]

private theorem incidenceTripleSecondCode_apply (p q u : ℚ) :
    incidenceTripleSecondCode (incidenceTripleCode p q u) =
      incidenceScalarCode q := by
  rw [incidenceTripleSecondCode, incidenceTripleCode_split,
    decodeSecond_pairCode, incidencePointCode_split, decodeFirst_pairCode]

private theorem incidenceTripleThirdCode_apply (p q u : ℚ) :
    incidenceTripleThirdCode (incidenceTripleCode p q u) =
      incidenceScalarCode u := by
  rw [incidenceTripleThirdCode, incidenceTripleCode_split,
    decodeSecond_pairCode, incidencePointCode_split, decodeSecond_pairCode]

private abbrev IncidenceOffsetAdvice :=
  (Fin (nearbyAdviceBound 1 + 1) × Fin (nearbyAdviceBound 1 + 1)) ×
    Fin (nearbyAdviceBound 1 + 1)

private def incidenceThreeOffsetCode
    (a : IncidenceOffsetAdvice) (z : BitString × ℕ) : BitString :=
  rationalEuclideanJoinCode 1 2
    (pairCode
      (rationalConditionalNearbyCode 1
        (incidenceTripleFirstCode z.1) z.2 a.1.1.val)
      (rationalEuclideanJoinCode 1 1
        (pairCode
          (rationalConditionalNearbyCode 1
            (incidenceTripleSecondCode z.1) z.2 a.1.2.val)
          (rationalConditionalNearbyCode 1
            (incidenceTripleThirdCode z.1) z.2 a.2.val))))

private theorem computable_nearbyCode_at (f : BitString → BitString)
    (hf : Computable f) (k : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalNearbyCode 1 (f z.1) z.2 k) := by
  have hz1 : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hz2 : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hf' : Computable (fun z : BitString × ℕ => f z.1) := by
    have h := hf.comp hz1
    exact h
  have hargs : Computable (fun z : BitString × ℕ => ((f z.1, z.2), k)) := by
    have h := (hf'.pair hz2).pair (Computable.const k)
    exact h
  have h := (rationalConditionalNearbyCode_computable 1).comp hargs
  exact h

private theorem incidenceThreeOffsetCode_computable
    (a : IncidenceOffsetAdvice) :
    Computable (incidenceThreeOffsetCode a) := by
  have hfirst := computable_nearbyCode_at incidenceTripleFirstCode
    incidenceTripleFirstCode_computable a.1.1.val
  have hsecond := computable_nearbyCode_at incidenceTripleSecondCode
    incidenceTripleSecondCode_computable a.1.2.val
  have hthird := computable_nearbyCode_at incidenceTripleThirdCode
    incidenceTripleThirdCode_computable a.2.val
  have htail := computable_joinCode_of 1 1 hsecond hthird
  have h := computable_joinCode_of 1 2 hfirst htail
  exact h

private theorem incidenceScalar_mem_ball
    (q : ℚ) (t : ℝ) (r : ℕ)
    (h : |(q : ℝ) - t| < incidenceRadius r) :
    rationalEuclideanPoint (incidenceScalarVector q) ∈
      Metric.ball (euclideanOne t) (dyadicRadius r) := by
  rw [Metric.mem_ball]
  have heq : rationalEuclideanPoint (incidenceScalarVector q) =
      euclideanOne (q : ℝ) := by
    ext j
    fin_cases j
    rfl
  rw [heq, euclideanOne_dist, Real.dist_eq]
  exact lt_of_lt_of_eq h (incidenceRadius_eq_dyadicRadius r)

private theorem incidenceScalarGridCode (t : ℝ) (r : ℕ) :
    rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne t) r) =
      incidenceScalarCode (realDyadicFloor t r) := by
  rfl

private theorem incidenceTripleGridCode (m b x : ℝ) (r : ℕ) :
    incidenceTripleCode (realDyadicFloor x r)
        (realDyadicFloor b r) (realDyadicFloor m r) =
      rationalEuclideanVectorCode 3
        (realDyadicGrid (kakeyaTriplePoint m b x) r) := by
  rw [incidenceTripleCode_vector]
  congr 1
  funext j
  fin_cases j
  · simp [realDyadicGrid, incidenceTriplePoint_zero]
  · simp [realDyadicGrid, incidenceTriplePoint_one]
  · simp [realDyadicGrid, incidenceTriplePoint_two]

private theorem incidenceThreeOffsetCode_exists
    (m b x : ℝ) (p q u : ℚ) (r : ℕ)
    (hp : |(p : ℝ) - x| < incidenceRadius r)
    (hq : |(q : ℝ) - b| < incidenceRadius r)
    (hu : |(u : ℝ) - m| < incidenceRadius r) :
    ∃ a : IncidenceOffsetAdvice,
      incidenceThreeOffsetCode a (incidenceTripleCode p q u, r) =
        rationalEuclideanVectorCode 3
          (realDyadicGrid (kakeyaTriplePoint m b x) r) := by
  obtain ⟨ap, hap, hapCode⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne x) (incidenceScalarVector p) r
    (incidenceScalar_mem_ball p x r hp)
  obtain ⟨aq, haq, haqCode⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne b) (incidenceScalarVector q) r
    (incidenceScalar_mem_ball q b r hq)
  obtain ⟨au, hau, hauCode⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne m) (incidenceScalarVector u) r
    (incidenceScalar_mem_ball u m r hu)
  refine ⟨((⟨ap, lt_trans hap (Nat.lt_succ_self _)⟩,
    ⟨aq, lt_trans haq (Nat.lt_succ_self _)⟩),
    ⟨au, lt_trans hau (Nat.lt_succ_self _)⟩), ?_⟩
  have hapCode' : rationalConditionalNearbyCode 1 (incidenceScalarCode p) r ap =
      rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne x) r) :=
    hapCode
  have haqCode' : rationalConditionalNearbyCode 1 (incidenceScalarCode q) r aq =
      rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne b) r) :=
    haqCode
  have hauCode' : rationalConditionalNearbyCode 1 (incidenceScalarCode u) r au =
      rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne m) r) :=
    hauCode
  simp only [incidenceThreeOffsetCode, incidenceTripleFirstCode_apply,
    incidenceTripleSecondCode_apply, incidenceTripleThirdCode_apply,
    hapCode', haqCode', hauCode']
  rw [incidenceScalarGridCode, incidenceScalarGridCode,
    incidenceScalarGridCode]
  exact incidenceTripleGridCode m b x r

private def incidenceApproximationCode (s : BitString) : BitString :=
  let a := decodeFirst s
  let w := decodeSecond s
  incidenceTripleCode (incidencePlaneX a) (incidenceRecordIntercept w)
    (incidenceSlopeRat (incidenceParameterPrecision a)
      (incidenceRecordIndex w))

private theorem incidenceApproximationCode_computable :
    Computable incidenceApproximationCode := by
  have hp : Computable (fun s : BitString =>
      incidencePlaneX (decodeFirst s)) := by
    have h := incidencePlaneX_computable.comp decodeFirst_computable
    exact h
  have hq : Computable (fun s : BitString =>
      incidenceRecordIntercept (decodeSecond s)) := by
    have h := incidenceRecordIntercept_computable.comp decodeSecond_computable
    exact h
  have hprecision : Computable (fun s : BitString =>
      incidenceParameterPrecision (decodeFirst s)) := by
    have h := incidenceParameterPrecision_computable.comp decodeFirst_computable
    exact h
  have hindex : Computable (fun s : BitString =>
      incidenceRecordIndex (decodeSecond s)) := by
    have h := incidenceRecordIndex_computable.comp decodeSecond_computable
    exact h
  have hu := computable_slopeRat_of hprecision hindex
  have h := computable_tripleCode_of hp hq hu
  exact h

private theorem incidenceApproximationCode_at
    (A : Set ℕ) (m b x : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    incidenceApproximationCode
      (pairCode (incidenceParameterAt A m b x hm r)
        (incidenceDistinguishedRecord A m b hm r)) =
      incidenceTripleCode
        (rationalEuclideanVectorDecode 2
          (incidencePlaneCodeAt A m b x r) (0 : Fin 2))
        (incidenceScalarDecode
          ((incidenceConditionFamily A m b hm).witness r).output)
        (incidenceSlopeRat r
          ((incidenceConditionFamily A m b hm).witness r).index) := by
  simp [incidenceApproximationCode, incidenceParameterAt,
    incidenceDistinguishedRecord, decodeFirst_pairCode, decodeSecond_pairCode]

/-- Lutz–Lutz (2018), Claims 2–4: for bounded slope and intercept, the finite
incidence enumeration, its multiplicity rank, and the coefficient-one
finite-precision complexity estimate exist uniformly in the precision and
horizontal coordinate. -/
theorem exists_kakeyaIncidenceCompiler
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Nonempty (KakeyaIncidenceCompiler A m b) := by
  classical
  obtain ⟨Cparameter, cParameter, hCparameter, hcParameter,
      hParameter⟩ := incidenceParameter_complexity_bound A m b hm hb
  obtain ⟨cRank, hRankCode⟩ :=
    oraclePrefixComplexityNat_le_enumRank A
      (incidenceRecordRelation A) (incidenceRecordRelation_uniformlyREIn A)
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cOutput, hOutput⟩ :=
    oracle_output_map_le A incidenceApproximationCode
      incidenceApproximationCode_computable
  obtain ⟨cOffset, hOffset⟩ :=
    oracle_precision_parameter_finite_cost
      (ι := IncidenceOffsetAdvice) A incidenceThreeOffsetCode
      incidenceThreeOffsetCode_computable
  obtain ⟨cCoarse, hCoarse⟩ :=
    euclideanPrecisionComplexity_le_coarseGridCode A 3
  let C : ℝ := Cparameter + 6
  let c : ℝ := max 0
    (cParameter + (cRank : ℝ) + cChain + (cOutput : ℝ) +
      cOffset + cCoarse)
  refine ⟨{
    value := incidenceValue A m b hm
    rank := fun r x => incidenceRank A m b x hm r
    rank_pos := ?_
    rank_le_range := ?_
    rank_le_multiplicity := ?_
    logCoefficient := C
    additiveConstant := c
    logCoefficient_nonneg := ?_
    additiveConstant_nonneg := ?_
    upper := ?_
  }⟩
  · intro r x hx
    exact incidenceRank_pos A m b x hm hx r
  · intro r x hx
    exact incidenceRank_le_range A m b x hm hx r
  · intro r x hx
    exact incidenceRank_le_multiplicity A m b x hm hx r
  · dsimp [C]
    linarith
  · exact le_max_left _ _
  · intro r x hx
    let a := incidenceParameterAt A m b x hm r
    let w := incidenceDistinguishedRecord A m b hm r
    let plane := incidencePlaneCodeAt A m b x r
    let condition := (incidenceConditionFamily A m b hm).witness r
    let p : ℚ := rationalEuclideanVectorDecode 2 plane (0 : Fin 2)
    let q : ℚ := incidenceScalarDecode condition.output
    let u : ℚ := incidenceSlopeRat r condition.index
    let approximation := incidenceTripleCode p q u
    have hrelation : incidenceRecordRelation A a w :=
      incidenceDistinguishedRecord_relation A m b x hm hx r
    have hrankNat : oraclePrefixComplexityNat A w a ≤
        oracleNatComplexity A (incidenceRank A m b x hm r) + cRank :=
      hRankCode a w hrelation
    have hrank :
        (oraclePrefixComplexityNat A w a : ℝ) ≤
          (oracleNatComplexity A (incidenceRank A m b x hm r) : ℝ) +
            (cRank : ℝ) := by
      exact_mod_cast hrankNat
    have hpair :
        (oracleComplexity A (pairCode a w) : ℝ) ≤
          (oracleComplexity A a : ℝ) +
          (oraclePrefixComplexityNat A w a : ℝ) + cChain :=
      (hChain a w).1
    have houtputNat : oracleComplexity A
          (incidenceApproximationCode (pairCode a w)) ≤
        oracleComplexity A (pairCode a w) + cOutput :=
      hOutput (pairCode a w) []
    have houtputReal :
        (oracleComplexity A
          (incidenceApproximationCode (pairCode a w)) : ℝ) ≤
        (oracleComplexity A (pairCode a w) : ℝ) + (cOutput : ℝ) := by
      exact_mod_cast houtputNat
    have hplaneNear := incidencePlaneFamily_coordinate_near A
      (kakeyaPlanePoint x (m * x + b)) r
    have hpNear : |(p : ℝ) - x| < incidenceRadius r := by
      have h0 := hplaneNear.1
      rw [incidencePlanePoint_zero] at h0
      exact h0
    have hqNear : |(q : ℝ) - b| < incidenceRadius r :=
      condition.output_near
    have huNear : |(u : ℝ) - m| < incidenceRadius r := by
      have h0 := condition.slope_near
      rw [← incidenceSlope_real] at h0
      exact h0
    obtain ⟨offsetAdvice, hoffsetCode⟩ :=
      incidenceThreeOffsetCode_exists m b x p q u r hpNear hqNear huNear
    have hoffset := hOffset offsetAdvice approximation r
    have hcode : incidenceThreeOffsetCode offsetAdvice (approximation, r) =
        rationalEuclideanVectorCode 3
          (realDyadicGrid (kakeyaTriplePoint m b x) r) := hoffsetCode
    rw [hcode] at hoffset
    have hoffsetReal :
        (oracleComplexity A
          (rationalEuclideanVectorCode 3
            (realDyadicGrid (kakeyaTriplePoint m b x) r)) : ℝ) ≤
        (oracleComplexity A approximation : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + cOffset := hoffset
    have hcoarse := hCoarse (kakeyaTriplePoint m b x) r
    have hparameter :
        (oracleComplexity A a : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r : ℝ) +
          Cparameter * Real.logb 2 ((r : ℝ) + 2) + cParameter :=
      hParameter x r
    have happroximation :
        incidenceApproximationCode (pairCode a w) = approximation :=
      incidenceApproximationCode_at A m b x hm r
    have hlogMono := incidenceLogb_precision_mono r
    have hcDom :
        cParameter + (cRank : ℝ) + cChain + (cOutput : ℝ) +
          cOffset + cCoarse ≤ c := le_max_right _ _
    rw [happroximation] at houtputReal
    have hC : C * Real.logb 2 ((r : ℝ) + 2) =
        Cparameter * Real.logb 2 ((r : ℝ) + 2) +
          6 * Real.logb 2 ((r : ℝ) + 2) := by
      show (Cparameter + 6) * Real.logb 2 ((r : ℝ) + 2) = _
      ring
    have key :
        (precisionComplexityNat (euclideanPresentation 3) A
          (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          A (euclideanOne b) (euclideanOne m) r r : ℝ) +
        (oracleNatComplexity A (incidenceRank A m b x hm r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
      linarith
    exact key

end

end Kolmogorov.PointToSet
