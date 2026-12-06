/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalFibre
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational cap-parameter description length

The description cost of a rational cap parameter is controlled by a
concrete pairing of its signed numerator and denominator, rather than
by the index of that rational in the Primcodable enumeration.

The yellow and teal parameters in Stull's local fibre argument are
rational because the precision profile takes natural-number values.
The one-step precision-refinement estimate supplies a quadratic
bound on those values, sufficient for logarithmic cap-parameter cost.

References: Stull, Theorem 13, Section 3.4, equations (3.4)--(3.6);
Lutz--Lutz (2018), Theorem 3 and Appendix A.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability Topology
open Encodable

noncomputable section

/-- Reconstruct a rational-vector parameter code from the concrete
numerator-and-denominator code of its rational entry.
Lutz--Lutz (2018), Theorem 3, effective rational coding. -/
private def stullProjection_parameterFromRationalCode
    (z : BitString × ℕ) : BitString :=
  pairCode z.1
    (rationalEuclideanVectorCode 1
      (fun _ : Fin 1 => Kolmogorov.ratOfCode z.2))

/-- Concrete rational decoding and formation of the one-coordinate
vector code are computable. Lutz--Lutz (2018), Theorem 3. -/
private theorem stullProjection_parameterFromRationalCode_computable :
    Computable stullProjection_parameterFromRationalCode := by
  have hsnd : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hrat := Kolmogorov.computable_ratOfCode.comp hsnd
  have hvector : Computable
      (fun z : BitString × ℕ =>
        fun _ : Fin 1 => Kolmogorov.ratOfCode z.2) := by
    have hv : Computable
        (fun z : BitString × ℕ =>
          List.Vector.ofFn (fun _ : Fin 1 => Kolmogorov.ratOfCode z.2)) :=
      Computable.vector_ofFn (fun _ => hrat)
    have h := Primrec.vector_get'.to_comp.comp hv
    exact h.of_eq (fun z => by
      funext j
      simp only [List.Vector.get_ofFn])
  have hcode := (rationalEuclideanVectorCode_computable 1).comp hvector
  have hfirst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have h := pairCode_computable.comp (hfirst.pair hcode)
  exact h.of_eq (fun _ => rfl)

/-- The concrete rational code of a bounded numerator and denominator
has polynomial size in the precision parameter. This uses the signed
integer encoding and Cantor pairing of Lutz--Lutz (2018), Appendix A. -/
private theorem stullProjection_ratCode_polynomial
    (η : ℚ) (b k : ℕ)
    (hnum : η.num.natAbs ≤ (b + 2) ^ k)
    (hden : η.den ≤ (b + 2) ^ k) :
    Kolmogorov.ratCode η + 1 ≤ (b + 2) ^ (k * 2 + 4) := by
  let H : ℕ := (b + 2) ^ k
  have hH : 1 ≤ H := by
    have hp : 0 < H := pow_pos (by omega : 0 < b + 2) k
    omega
  have hEncode :
      (encode η.num : ℕ) ≤ 2 * η.num.natAbs + 1 := by
    cases h : η.num with
    | ofNat n =>
        simp [Kolmogorov.int_encode_natCast]
    | negSucc n =>
        simp [Kolmogorov.int_encode_negSucc]
  have hnumH : η.num.natAbs ≤ H := by
    change η.num.natAbs ≤ (b + 2) ^ k
    exact hnum
  have hdenH : η.den ≤ H := by
    change η.den ≤ (b + 2) ^ k
    exact hden
  have hEncodeBound : (encode η.num : ℕ) ≤ 2 * H + 1 := by
    calc
      (encode η.num : ℕ) ≤ 2 * η.num.natAbs + 1 := hEncode
      _ ≤ 2 * H + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hnumH) 1
  have hDenBound : η.den ≤ 2 * H + 1 := by
    calc
      η.den ≤ H := hdenH
      _ ≤ 2 * H + 1 := by omega
  have hMax :
      max (encode η.num : ℕ) η.den ≤ 2 * H + 1 :=
    max_le hEncodeBound hDenBound
  have hPair := Nat.pair_lt_max_add_one_sq
    (encode η.num : ℕ) η.den
  have hFirst :
      Kolmogorov.ratCode η + 1 ≤ (2 * H + 2) ^ 2 := by
    have hm :
        (max (encode η.num : ℕ) η.den + 1) ^ 2 ≤ (2 * H + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [Kolmogorov.ratCode]
    omega
  have hSixteen : 16 ≤ (b + 2) ^ 4 := by
    have hp := Nat.pow_le_pow_left
      (by omega : (2 : ℕ) ≤ b + 2) 4
    norm_num at hp
    exact hp
  calc
    Kolmogorov.ratCode η + 1 ≤ (2 * H + 2) ^ 2 := hFirst
    _ ≤ (4 * H) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    _ = 16 * H ^ 2 := by ring
    _ ≤ (b + 2) ^ 4 * H ^ 2 :=
      Nat.mul_le_mul_right _ hSixteen
    _ = (b + 2) ^ (k * 2 + 4) := by
      dsimp only [H]
      rw [pow_add, pow_mul]
      ring

/-- A polynomially bounded rational numerator and denominator yield
at most a logarithmic concrete-code description. Lutz--Lutz (2018),
Appendix A, logarithmic integer coding. -/
private theorem stullProjection_ratCode_logarithmic
    (η : ℚ) (b k : ℕ)
    (hnum : η.num.natAbs ≤ (b + 2) ^ k)
    (hden : η.den ≤ (b + 2) ^ k) :
    2 * Real.logb 2 ((Kolmogorov.ratCode η : ℝ) + 1) ≤
      2 * ((k * 2 + 4 : ℕ) : ℝ) *
        Real.logb 2 ((b : ℝ) + 2) := by
  have hNat := stullProjection_ratCode_polynomial η b k hnum hden
  have hReal :
      ((Kolmogorov.ratCode η : ℝ) + 1) ≤
        ((b : ℝ) + 2) ^ (k * 2 + 4) := by
    exact_mod_cast hNat
  have hLog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity) hReal
  rw [Real.logb_pow] at hLog
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hLog
      (by norm_num : (0 : ℝ) ≤ 2))

/-- Rational local parameters with numerator and denominator bounded
by a fixed polynomial in b have oracle-relative description cost
O(log(b+2)); the coefficient is chosen before b and the parameter.
Stull, Theorem 13, equation (3.5), and Lutz--Lutz (2018),
Appendix A. The machine-dependent additive constant is selected for
the fixed oracle A. -/
theorem stullProjection_fibreParameterComplexity_logarithmic
    (A : Set ℕ) (θ : ℚ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℕ) (η : ℚ),
        η.num.natAbs ≤ (b + 2) ^ k →
        η.den ≤ (b + 2) ^ k →
        fibreParameterComplexity A θ η ≤
          C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨c, hCode⟩ :=
    oracle_precision_parameter_cost A
      stullProjection_parameterFromRationalCode
      stullProjection_parameterFromRationalCode_computable
  let w : BitString :=
    rationalEuclideanVectorCode 1 (fun _ : Fin 1 => θ)
  let C : ℝ :=
    (oracleComplexity A w : ℝ) + |c| +
      2 * ((k * 2 + 4 : ℕ) : ℝ) + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b η hnum hden
  have hRaw := hCode w (Kolmogorov.ratCode η)
  have hDecode :
      stullProjection_parameterFromRationalCode
        (w, Kolmogorov.ratCode η) =
      pairCode w (rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => η)) := by
    simp only [stullProjection_parameterFromRationalCode,
      Kolmogorov.ratOfCode_ratCode]
  rw [hDecode] at hRaw
  have hCost :
      fibreParameterComplexity A θ η ≤
        (oracleComplexity A w : ℝ) +
          2 * Real.logb 2 ((Kolmogorov.ratCode η : ℝ) + 1) + c := by
    change (oracleComplexity A
      (pairCode w (rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => η))) : ℝ) ≤ _
    exact hRaw
  have hLog := stullProjection_ratCode_logarithmic η b k hnum hden
  have hNonneg :
      0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith only [hb]
  have hCoeff :
      2 * ((k * 2 + 4 : ℕ) : ℝ) ≤ C := by
    dsimp only [C]
    have hc : (0 : ℝ) ≤ (oracleComplexity A w : ℝ) := Nat.cast_nonneg _
    linarith only [hc, abs_nonneg c]
  have hConst : (oracleComplexity A w : ℝ) + c ≤ C := by
    dsimp only [C]
    have hk : (0 : ℝ) ≤ ((k * 2 + 4 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith only [le_abs_self c, hk]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hNonneg
  linarith only [hCost, hLog, hScaled, hConst]

/-- For nonnegative integer precision, the binary logarithm of
r+2 is at most r+2. Lutz--Lutz (2018), Appendix A, dyadic
precision coding. -/
private theorem stullProjection_precisionLog_le (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hTwoPow : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hp : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n
        rw [pow_succ]
        omega
  have hBound : ((r : ℝ) + 2) ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hTwoPow (r + 2)
  have hLog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity) hBound
  have hEval :
      Real.logb 2 ((2 : ℝ) ^ (r + 2)) = (r : ℝ) + 2 := by
    rw [Real.logb_pow]
    norm_num
  rwa [hEval] at hLog

/-- The integer-valued precision-complexity profile of a fixed planar
point has a quadratic upper bound with coefficient chosen before r.
This follows by iterating the one-step precision refinement bound
of Lutz--Lutz (2018), Theorem 3 and Appendix A, as used in Stull,
Theorem 13. -/
private theorem stullProjection_precisionProfile_quadratic
    (A : Set ℕ) (x : PlanePoint) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ r : ℕ,
        precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius r) ≤ M * (r + 2) ^ 2 := by
  obtain ⟨d, hd, hRefine⟩ :=
    precisionComplexityNat_refine_const A 2 1
  let k0 : ℕ :=
    precisionComplexityNat (euclideanPresentation 2) A x
      (dyadicRadius 0)
  let M : ℕ := ⌈d + (k0 : ℝ)⌉₊ + 1
  have hCeil : d + (k0 : ℝ) ≤ (M : ℝ) := by
    have h := Nat.le_ceil (d + (k0 : ℝ))
    dsimp only [M]
    push_cast
    linarith only [h]
  have hMd : d ≤ (M : ℝ) := by
    have hk : (0 : ℝ) ≤ (k0 : ℝ) := Nat.cast_nonneg k0
    linarith only [hCeil, hk]
  have hMk : (k0 : ℝ) ≤ (M : ℝ) := by
    linarith only [hCeil, hd]
  have hBound :
      ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius r) : ℝ) ≤
          (M : ℝ) * ((r : ℝ) + 2) ^ 2 := by
    intro r
    induction r with
    | zero =>
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        dsimp only [k0] at hMk
        norm_num
        nlinarith only [hMk, hM0]
    | succ r ih =>
        have hStep :
            (precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius (r + 1)) : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius r) : ℝ) +
              d * Real.logb 2 ((r : ℝ) + 2) + d := by
          simpa only [Nat.succ_eq_add_one] using hRefine x r
        have hLog := stullProjection_precisionLog_le r
        have hScale := mul_le_mul_of_nonneg_left hLog hd
        have hPos : 0 ≤ (M : ℝ) * ((r : ℝ) + 2) := by
          positivity
        have hScaleMd :
            d * ((r : ℝ) + 3) ≤ (M : ℝ) * ((r : ℝ) + 3) :=
          mul_le_mul_of_nonneg_right hMd (by positivity)
        have hGap :
            (M : ℝ) * ((r : ℝ) + 3) ^ 2 =
              (M : ℝ) * ((r : ℝ) + 2) ^ 2 +
                (M : ℝ) * ((r : ℝ) + 3) +
                (M : ℝ) * ((r : ℝ) + 2) := by
          ring
        calc
          (precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius (Nat.succ r)) : ℝ) ≤
              (precisionComplexityNat (euclideanPresentation 2) A x
                (dyadicRadius r) : ℝ) +
              d * Real.logb 2 ((r : ℝ) + 2) + d := by
                simpa only [Nat.succ_eq_add_one] using hStep
          _ ≤ (M : ℝ) * ((r : ℝ) + 2) ^ 2 +
                d * ((r : ℝ) + 2) + d := by
            linarith only [ih, hScale]
          _ ≤ (M : ℝ) * ((r : ℝ) + 3) ^ 2 := by
            rw [hGap]
            linarith only [hScaleMd, hPos]
          _ = (M : ℝ) * (((Nat.succ r : ℕ) : ℝ) + 2) ^ 2 := by
            push_cast
            ring
  refine ⟨M, by dsimp [M]; omega, ?_⟩
  intro r
  exact_mod_cast hBound r

/-- The right-endpoint precision represented in a self-delimiting
cap-parameter triple. Stull, Theorem 13, Section 3.4. -/
private def stullProjection_capPrecision (n : ℕ) : ℕ :=
  (Nat.unpair n).1 + 1

/-- The left endpoint represented in a self-delimiting cap-parameter
triple. Stull, Theorem 13, Section 3.4. -/
private def stullProjection_capLeft (n : ℕ) : ℕ :=
  (Nat.unpair (Nat.unpair n).2).1

/-- The integer profile value represented in a self-delimiting
cap-parameter triple. Stull, Theorem 13, Section 3.4. -/
private def stullProjection_capProfile (n : ℕ) : ℕ :=
  (Nat.unpair (Nat.unpair n).2).2

/-- The integer numerator of the rational yellow/teal cap rate,
after clearing the denominator of theta. Stull, Theorem 13,
equations (3.4)--(3.6). -/
private def stullProjection_capNumerator
    (θ : ℚ) (n : ℕ) : ℤ :=
  (((stullProjection_capProfile n : ℕ) : ℤ) +
    ((stullProjection_capPrecision n : ℕ) : ℤ) -
    ((stullProjection_capLeft n : ℕ) : ℤ)) *
      (θ.den : ℤ) -
    3 * θ.num * ((stullProjection_capPrecision n : ℕ) : ℤ)

/-- The positive integer denominator of the rational yellow/teal
cap rate. Stull, Theorem 13, Section 3.4. -/
private def stullProjection_capDenominator
    (θ : ℚ) (n : ℕ) : ℕ :=
  stullProjection_capPrecision n * θ.den

/-- An exact rational cap rate obtained from a precision, a left
endpoint and an integer profile value. Stull, Theorem 13,
Section 3.4, yellow and teal cap targets. -/
private def stullProjection_capRate (θ : ℚ) (n : ℕ) : ℚ :=
  (stullProjection_capNumerator θ n : ℚ) /
    (stullProjection_capDenominator θ n : ℚ)

/-- The components of a self-delimiting cap triple are computable.
Lutz--Lutz (2018), Appendix A, finite tuple codes. -/
private theorem stullProjection_capComponents_computable :
    Computable stullProjection_capPrecision ∧
      Computable stullProjection_capLeft ∧
      Computable stullProjection_capProfile := by
  have hPair := Primrec.unpair.to_comp
  have hFst : Computable (@Prod.fst ℕ ℕ) := Computable.fst
  have hSnd : Computable (@Prod.snd ℕ ℕ) := Computable.snd
  have hFirst := hFst.comp hPair
  have hSecond := hSnd.comp hPair
  have hInner := hPair.comp hSecond
  have hPlus := Primrec.nat_add.to_comp.comp hFirst (Computable.const 1)
  exact ⟨hPlus.of_eq (fun _ => rfl),
    (hFst.comp hInner).of_eq (fun _ => rfl),
    (hSnd.comp hInner).of_eq (fun _ => rfl)⟩

/-- The cleared integer numerator is computable uniformly in its
natural-number triple. Lutz--Lutz (2018), Appendix A, rational
arithmetic. -/
private theorem stullProjection_capNumerator_computable (θ : ℚ) :
    Computable (stullProjection_capNumerator θ) := by
  obtain ⟨hB, hA, hM⟩ := stullProjection_capComponents_computable
  have hb := ComputableReals.primrec_natCastInt.to_comp.comp hB
  have ha := ComputableReals.primrec_natCastInt.to_comp.comp hA
  have hm := ComputableReals.primrec_natCastInt.to_comp.comp hM
  have hsum := Kolmogorov.primrec_intAdd.to_comp.comp hm hb
  have hdiff := Kolmogorov.primrec_intSub.to_comp.comp hsum ha
  have hfirst := Kolmogorov.primrec_intMul.to_comp.comp hdiff
    (Computable.const (θ.den : ℤ))
  have hsecond := Kolmogorov.primrec_intMul.to_comp.comp
    (Computable.const (3 * θ.num)) hb
  have h := Kolmogorov.primrec_intSub.to_comp.comp hfirst hsecond
  exact h.of_eq (fun _ => by
    dsimp only [stullProjection_capNumerator])

/-- The cap denominator is computable and strictly positive,
since a rational's canonical denominator is positive.
Stull, Theorem 13, Section 3.4. -/
private theorem stullProjection_capDenominator_computable (θ : ℚ) :
    Computable (stullProjection_capDenominator θ) := by
  have hB := stullProjection_capComponents_computable.1
  have h := Primrec.nat_mul.to_comp.comp hB (Computable.const θ.den)
  exact h.of_eq (fun _ => rfl)

/-- The rational cap rate is computable from its three integer
parameters. Lutz--Lutz (2018), Appendix A, rational quotient coding. -/
private theorem stullProjection_capRate_computable (θ : ℚ) :
    Computable (stullProjection_capRate θ) := by
  have h := Kolmogorov.computable_of_num_den
    (f := stullProjection_capRate θ)
    (N := stullProjection_capNumerator θ)
    (D := stullProjection_capDenominator θ)
    (stullProjection_capNumerator_computable θ)
    (stullProjection_capDenominator_computable θ)
    (fun n => by
      dsimp [stullProjection_capDenominator,
        stullProjection_capPrecision]
      exact Nat.mul_pos (by omega) θ.pos)
    (fun n => by simp only [stullProjection_capRate])
  exact h

/-- The rational parameter pair associated with the integer
precision/profile triple. Stull, Theorem 13, equation (3.5). -/
private def stullProjection_capParameterFromCounts
    (θ : ℚ) (z : BitString × ℕ) : BitString :=
  pairCode
    (rationalEuclideanVectorCode 1 (fun _ : Fin 1 => θ))
    (rationalEuclideanVectorCode 1
      (fun _ : Fin 1 => stullProjection_capRate θ z.2))

/-- The exact parameter pair for a fixed rational tolerance is a
computable function of its integer triple.
Lutz--Lutz (2018), Theorem 3, finite parameter coding. -/
private theorem stullProjection_capParameterFromCounts_computable
    (θ : ℚ) :
    Computable (stullProjection_capParameterFromCounts θ) := by
  have hsnd : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hRate := (stullProjection_capRate_computable θ).comp hsnd
  have hVector : Computable
      (fun z : BitString × ℕ =>
        fun _ : Fin 1 => stullProjection_capRate θ z.2) := by
    have hv : Computable
        (fun z : BitString × ℕ =>
          List.Vector.ofFn
            (fun _ : Fin 1 => stullProjection_capRate θ z.2)) :=
      Computable.vector_ofFn (fun _ => hRate)
    have h := Primrec.vector_get'.to_comp.comp hv
    exact h.of_eq (fun z => by
      funext j
      simp only [List.Vector.get_ofFn])
  have hCode := (rationalEuclideanVectorCode_computable 1).comp hVector
  have h := pairCode_computable.comp
    ((Computable.const
      (rationalEuclideanVectorCode 1 (fun _ : Fin 1 => θ))).pair hCode)
  exact h.of_eq (fun _ => rfl)

/-- The exact cap parameter represented by the triple has the
expected affine form at every positive right endpoint.
Stull, Theorem 13, Section 3.4, yellow and teal target formulas. -/
private theorem stullProjection_capRate_mul
    (θ : ℚ) (a b m : ℕ) (hb : 0 < b) :
    stullProjection_capRate θ
      (Nat.pair (b - 1) (Nat.pair a m)) * (b : ℚ) =
      (m : ℚ) + ((b : ℚ) - (a : ℚ)) -
        3 * θ * (b : ℚ) := by
  have hPrev : b - 1 + 1 = b := by omega
  have hDen : (θ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr θ.den_nz
  have hbDen : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTheta : (θ.den : ℚ) * θ = θ.num := by
    have hRat : (θ.num : ℚ) / (θ.den : ℚ) = θ :=
      Rat.num_div_den θ
    have hMul := congrArg (fun q : ℚ => (θ.den : ℚ) * q) hRat
    have hLeft :
        (θ.den : ℚ) * ((θ.num : ℚ) / (θ.den : ℚ)) = θ.num := by
      field_simp [hDen]
    rw [hLeft] at hMul
    exact hMul.symm
  dsimp only [stullProjection_capRate,
    stullProjection_capNumerator, stullProjection_capDenominator,
    stullProjection_capPrecision, stullProjection_capLeft,
    stullProjection_capProfile]
  simp only [Nat.unpair_pair, hPrev]
  push_cast
  field_simp [hDen, hbDen]
  rw [← hTheta]; ring

/-- Cantor pairing of three bounded naturals has a fourth-power
size bound. Lutz--Lutz (2018), Appendix A, tuple coding. -/
private theorem stullProjection_capTriple_bound
    (u a m U : ℕ)
    (hu : u ≤ U) (ha : a ≤ U) (hm : m ≤ U) :
    Nat.pair u (Nat.pair a m) + 1 ≤ (U + 2) ^ 4 := by
  have hInner := Nat.pair_lt_max_add_one_sq a m
  have hInnerBound :
      Nat.pair a m + 1 ≤ (U + 1) ^ 2 := by
    have hMono :
        (max a m + 1) ^ 2 ≤ (U + 1) ^ 2 := by
      simpa only [Nat.succ_eq_add_one] using
        (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le ha hm)) 2)
    have hPair :
        Nat.pair a m + 1 ≤ (max a m + 1) ^ 2 := by
      simpa only [Nat.succ_eq_add_one] using
        (Nat.succ_le_iff.mpr hInner)
    exact hPair.trans hMono
  have hUbase : U + 1 ≤ (U + 2) ^ 2 := by nlinarith
  have hInnerPlus :
      Nat.pair a m + 1 ≤ (U + 2) ^ 2 :=
    hInnerBound.trans
      (Nat.pow_le_pow_left (by omega : U + 1 ≤ U + 2) 2)
  have hmax :
      max u (Nat.pair a m) + 1 ≤ (U + 2) ^ 2 := by
    rcases le_total u (Nat.pair a m) with h | h
    · rw [max_eq_right h]
      exact hInnerPlus
    · rw [max_eq_left h]
      exact (Nat.succ_le_succ hu).trans hUbase
  have hOuter := Nat.pair_lt_max_add_one_sq u (Nat.pair a m)
  have hOuterBound :
      Nat.pair u (Nat.pair a m) + 1 ≤
        (max u (Nat.pair a m) + 1) ^ 2 := by
    simpa only [Nat.succ_eq_add_one] using
      (Nat.succ_le_iff.mpr hOuter)
  calc
    Nat.pair u (Nat.pair a m) + 1 ≤
        (max u (Nat.pair a m) + 1) ^ 2 := hOuterBound
    _ ≤ ((U + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hmax 2
    _ = (U + 2) ^ 4 := by rw [← pow_mul]

/-- If a <= b and an integer profile value is at most
M(b+2)^2, the complete cap triple has description parameter
bounded by (M+3)^4(b+2)^8.
Lutz--Lutz (2018), Appendix A, paired precision parameters. -/
private theorem stullProjection_capTriple_polynomial
    (M a b m : ℕ) (hb : 1 ≤ b) (hab : a ≤ b)
    (hm : m ≤ M * (b + 2) ^ 2) :
    Nat.pair (b - 1) (Nat.pair a m) + 1 ≤
      (M + 3) ^ 4 * (b + 2) ^ 8 := by
  let P : ℕ := b + 2
  let U : ℕ := (M + 1) * P ^ 2
  have hP : 1 ≤ P ^ 2 := by
    dsimp only [P]
    nlinarith
  have hB :
      b ≤ P ^ 2 := by
    dsimp only [P]
    nlinarith
  have hP_le_U : P ^ 2 ≤ U := by
    dsimp only [U]
    have h := Nat.mul_le_mul_right (P ^ 2)
      (by omega : 1 ≤ M + 1)
    simpa only [one_mul] using h
  have hU : 1 ≤ U := by omega
  have hM : m ≤ U := by
    have h := Nat.mul_le_mul_right (P ^ 2)
      (by omega : M ≤ M + 1)
    dsimp only [U, P] at *
    omega
  have hUplus : U + 2 ≤ (M + 3) * P ^ 2 := by
    dsimp only [U]
    nlinarith only [hP]
  have hPair :
      Nat.pair (b - 1) (Nat.pair a m) + 1 ≤
        (U + 2) ^ 4 :=
    stullProjection_capTriple_bound (b - 1) a m U
      (by omega) (by omega) hM
  calc
    Nat.pair (b - 1) (Nat.pair a m) + 1 ≤
        (U + 2) ^ 4 := hPair
    _ ≤ ((M + 3) * P ^ 2) ^ 4 :=
      Nat.pow_le_pow_left hUplus 4
    _ = (M + 3) ^ 4 * (b + 2) ^ 8 := by
      dsimp only [P]
      rw [mul_pow, ← pow_mul]

/-- The self-delimiting precision/profile triple has logarithmic
description length, uniformly in its endpoints and bounded
profile value. Lutz--Lutz (2018), Appendix A. -/
private theorem stullProjection_capTriple_logarithmic
    (M a b m : ℕ) (hb : 1 ≤ b) (hab : a ≤ b)
    (hm : m ≤ M * (b + 2) ^ 2) :
    2 * Real.logb 2
      ((Nat.pair (b - 1) (Nat.pair a m) : ℝ) + 1) ≤
        8 * Real.logb 2 ((M : ℝ) + 3) +
          16 * Real.logb 2 ((b : ℝ) + 2) := by
  have hNat := stullProjection_capTriple_polynomial M a b m hb hab hm
  have hReal :
      ((Nat.pair (b - 1) (Nat.pair a m) : ℝ) + 1) ≤
        ((M : ℝ) + 3) ^ 4 * ((b : ℝ) + 2) ^ 8 := by
    exact_mod_cast hNat
  have hLog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity) hReal
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow] at hLog
  have hLogTwice :=
    mul_le_mul_of_nonneg_left hLog
      (by norm_num : (0 : ℝ) ≤ 2)
  calc
    2 * Real.logb 2
        ((Nat.pair (b - 1) (Nat.pair a m) : ℝ) + 1) ≤
        2 * (4 * Real.logb 2 ((M : ℝ) + 3) +
          8 * Real.logb 2 ((b : ℝ) + 2)) := hLogTwice
    _ = 8 * Real.logb 2 ((M : ℝ) + 3) +
        16 * Real.logb 2 ((b : ℝ) + 2) := by ring

/-- A rational cap target computed from a positive right endpoint,
a left endpoint and a polynomially bounded integer profile value has
O(log(b+2)) oracle description cost, with its coefficient chosen
before all three integers. Stull, Theorem 13, equation (3.5). -/
theorem stullProjection_capCount_parameterCost
    (A : Set ℕ) (θ : ℚ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b m : ℕ),
        1 ≤ b → a ≤ b → m ≤ M * (b + 2) ^ 2 →
        fibreParameterComplexity A θ
          (stullProjection_capRate θ
            (Nat.pair (b - 1) (Nat.pair a m))) ≤
          C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨c, hCode⟩ :=
    oracle_precision_parameter_cost A
      (stullProjection_capParameterFromCounts θ)
      (stullProjection_capParameterFromCounts_computable θ)
  let C : ℝ :=
    17 + (oracleComplexity A ([] : BitString) : ℝ) + |c| +
      8 * Real.logb 2 ((M : ℝ) + 3)
  have hLM : 0 ≤ Real.logb 2 ((M : ℝ) + 3) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hM]
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b m hb hab hm
  let n : ℕ := Nat.pair (b - 1) (Nat.pair a m)
  have hRaw := hCode ([] : BitString) n
  have hCodeEq :
      stullProjection_capParameterFromCounts θ
        (([] : BitString), n) =
        pairCode
          (rationalEuclideanVectorCode 1
            (fun _ : Fin 1 => θ))
          (rationalEuclideanVectorCode 1
            (fun _ : Fin 1 => stullProjection_capRate θ n)) := by
    rfl
  rw [hCodeEq] at hRaw
  have hParameter :
      fibreParameterComplexity A θ (stullProjection_capRate θ n) ≤
        (oracleComplexity A ([] : BitString) : ℝ) +
          2 * Real.logb 2 ((n : ℝ) + 1) + c := by
    change
      (oracleComplexity A
        (pairCode
          (rationalEuclideanVectorCode 1
            (fun _ : Fin 1 => θ))
          (rationalEuclideanVectorCode 1
            (fun _ : Fin 1 => stullProjection_capRate θ n))) : ℝ) ≤ _
    exact hRaw
  have hLog := stullProjection_capTriple_logarithmic M a b m hb hab hm
  have hL : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith only [hb0]
  have hCoeff : 16 ≤ C := by
    dsimp only [C]
    have hCostNonneg :
        (0 : ℝ) ≤ (oracleComplexity A ([] : BitString) : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hCostNonneg, abs_nonneg c, hLM]
  have hConst :
      (oracleComplexity A ([] : BitString) : ℝ) + c +
        8 * Real.logb 2 ((M : ℝ) + 3) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self c]
  have hScale := mul_le_mul_of_nonneg_right hCoeff hL
  dsimp only [n] at hParameter hLog
  linarith only [hParameter, hLog, hScale, hConst]

/-- Both cap targets are genuine rationals, and their parameter
complexities are logarithmic in the right precision with one
coefficient fixed before the interval and the target.
Stull, Lemmas 14--15 and Theorem 13, equations (3.4)--(3.6). -/
theorem stullProjection_fibreCapParametersCost
    (A : Set ℕ) (x : PlanePoint) (θ : ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
        (∀ η : ℚ,
          (η : ℝ) * (b : ℝ) =
            pinnedDistancePrecisionProfile A x a +
              ((b - a : ℕ) : ℝ) - 3 * (θ : ℝ) * (b : ℝ) →
          fibreParameterComplexity A θ η ≤
            C * Real.logb 2 ((b : ℝ) + 2) + C) ∧
        (∀ η : ℚ,
          (η : ℝ) * (b : ℝ) =
            pinnedDistancePrecisionProfile A x b -
              3 * (θ : ℝ) * (b : ℝ) →
          fibreParameterComplexity A θ η ≤
            C * Real.logb 2 ((b : ℝ) + 2) + C) := by
  obtain ⟨M, hM, hProfile⟩ :=
    stullProjection_precisionProfile_quadratic A x
  obtain ⟨C, hC, hCost⟩ :=
    stullProjection_capCount_parameterCost A θ M
  refine ⟨C, hC, ?_⟩
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le (by omega : 0 < a) hab
  let ma : ℕ :=
    precisionComplexityNat (euclideanPresentation 2)
      A x (dyadicRadius a)
  let mb : ℕ :=
    precisionComplexityNat (euclideanPresentation 2)
      A x (dyadicRadius b)
  have hMon : ma ≤ mb := by
    dsimp only [ma, mb]
    exact euclideanPrecisionComplexityNat_scale_monotone
      2 A x a b hab
  have hMa : ma ≤ M * (b + 2) ^ 2 :=
    hMon.trans (hProfile b)
  have hMb : mb ≤ M * (b + 2) ^ 2 := hProfile b
  have hDiff :
      ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) :=
    Nat.cast_sub hab
  have hYellowRat :=
    stullProjection_capRate_mul θ a b ma hb
  have hYellowReal :
      ((stullProjection_capRate θ
        (Nat.pair (b - 1) (Nat.pair a ma)) : ℚ) : ℝ) * (b : ℝ) =
        pinnedDistancePrecisionProfile A x a +
          ((b - a : ℕ) : ℝ) - 3 * (θ : ℝ) * (b : ℝ) := by
    have hCast :
        ((stullProjection_capRate θ
          (Nat.pair (b - 1) (Nat.pair a ma)) : ℚ) : ℝ) *
            (b : ℝ) =
          (ma : ℝ) + ((b : ℝ) - (a : ℝ)) -
            3 * (θ : ℝ) * (b : ℝ) := by
      exact_mod_cast hYellowRat
    simpa only [pinnedDistancePrecisionProfile, ma, hDiff] using hCast
  have hTealRat :=
    stullProjection_capRate_mul θ b b mb hb
  have hTealReal :
      ((stullProjection_capRate θ
        (Nat.pair (b - 1) (Nat.pair b mb)) : ℚ) : ℝ) * (b : ℝ) =
        pinnedDistancePrecisionProfile A x b -
          3 * (θ : ℝ) * (b : ℝ) := by
    have hCast :
        ((stullProjection_capRate θ
          (Nat.pair (b - 1) (Nat.pair b mb)) : ℚ) : ℝ) *
            (b : ℝ) =
          (mb : ℝ) + ((b : ℝ) - (b : ℝ)) -
            3 * (θ : ℝ) * (b : ℝ) := by
      exact_mod_cast hTealRat
    dsimp only [pinnedDistancePrecisionProfile, mb]
    linarith only [hCast]
  have hbNe : (b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hb)
  constructor
  · intro η hTarget
    have hReal :
        (η : ℝ) =
          ((stullProjection_capRate θ
            (Nat.pair (b - 1) (Nat.pair a ma)) : ℚ) : ℝ) := by
      apply mul_right_cancel₀ hbNe
      linarith only [hTarget, hYellowReal]
    have hRat :
        η = stullProjection_capRate θ
          (Nat.pair (b - 1) (Nat.pair a ma)) := by
      exact_mod_cast hReal
    rw [hRat]
    exact hCost a b ma hb hab hMa
  · intro η hTarget
    have hReal :
        (η : ℝ) =
          ((stullProjection_capRate θ
            (Nat.pair (b - 1) (Nat.pair b mb)) : ℚ) : ℝ) := by
      apply mul_right_cancel₀ hbNe
      linarith only [hTarget, hTealReal]
    have hRat :
        η = stullProjection_capRate θ
          (Nat.pair (b - 1) (Nat.pair b mb)) := by
      exact_mod_cast hReal
    rw [hRat]
    exact hCost b b mb hb le_rfl hMb

end

end Kolmogorov.PointToSet
