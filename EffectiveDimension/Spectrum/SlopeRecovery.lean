/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Line.LocalizedLineEnumeration
import EffectiveDimension.Line.LocalizedEnumerationInformation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering line parameters from a copied slope block

A dyadic prefix is determined from every nearby rational abscissa
up to a bounded integer offset, even if its binary expansion is not
canonical. The copied slope digits and the approximate ordinate
then recover the line parameters at logarithmic conditional cost.

Reference: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines" (2022), Lemma 10.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Every binary series lies between its finite prefix value and
that value plus one dyadic unit, without a canonical-expansion
hypothesis. Stull (2022), Lemma 10, binary-prefix enclosure. -/
theorem slopeRecovery_binary_prefix_bounds
    (w : ℕ → Bool) (r : ℕ) :
    ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) ≤
        binaryReal w ∧
      binaryReal w ≤
        ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) +
          dyadicRadius r := by
  constructor
  · rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact Kolmogorov.bitsValue_cantorPrefix_le w r
  · rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    have hle := Kolmogorov.le_bitsValue_cantorPrefix_add w r
    simpa only [Kolmogorov.cantorReal, dyadicRadius, inv_pow, one_div] using hle

/-- A rational abscissa within one scale-r dyadic unit of a
binary real determines the numerator of the written r-bit
prefix up to one of five signed integer offsets. This remains
valid when the binary series represents a dyadic endpoint
with an eventually-one expansion.
Stull (2022), Lemma 10, finite-neighbor recovery. -/
theorem slopeRecovery_binary_prefix_neighbor
    (w : ℕ → Bool) (r : ℕ) (t : ℚ)
    (ht : dist (t : ℝ) (binaryReal w) < dyadicRadius r) :
    ∃ e : ℕ, e < 5 ∧
      rationalDyadicFloor t r +
        ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹ =
      Kolmogorov.bitsValue (binaryPrefix w r) := by
  let m : ℕ := Kolmogorov.bitsNum (binaryPrefix w r)
  let P : ℝ := (2 : ℝ) ^ r
  have hP : 0 < P := by dsimp only [P]; positivity
  have hPne : P ≠ 0 := ne_of_gt hP
  have hrad : dyadicRadius r = 1 / P := by
    dsimp only [P]
    simp only [dyadicRadius, inv_pow, one_div]
  have hv :
      ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) =
        (m : ℝ) / P := by
    dsimp only [m, P]
    rw [Kolmogorov.bitsValue, binaryPrefix_length]
    push_cast
    ring
  obtain ⟨hlow, hhigh⟩ := slopeRecovery_binary_prefix_bounds w r
  rw [hv] at hlow hhigh
  rw [hrad] at hhigh
  have hmCancel : ((m : ℝ) / P) * P = (m : ℝ) := by
    field_simp [hPne]
  have hunit : (1 / P) * P = (1 : ℝ) := by
    field_simp [hPne]
  have hmLow : (m : ℝ) ≤ binaryReal w * P := by
    have hh := mul_le_mul_of_nonneg_right hlow hP.le
    simpa only [hmCancel] using hh
  have hmHigh : binaryReal w * P ≤ (m : ℝ) + 1 := by
    have hh := mul_le_mul_of_nonneg_right hhigh hP.le
    rw [add_mul, hmCancel, hunit] at hh
    exact hh
  have hnear : |(t : ℝ) - binaryReal w| < 1 / P := by
    simpa only [Real.dist_eq, hrad] using ht
  obtain ⟨hnearLow, hnearHigh⟩ := abs_lt.mp hnear
  have hscaledLow : (m : ℝ) - 1 < (t : ℝ) * P := by
    have hh := mul_lt_mul_of_pos_right hnearLow hP
    nlinarith only [hh, hmLow, hunit]
  have hscaledHigh : (t : ℝ) * P < (m : ℝ) + 2 := by
    have hh := mul_lt_mul_of_pos_right hnearHigh hP
    nlinarith only [hh, hmHigh, hunit]
  let f : ℤ := ⌊(t : ℝ) * P⌋
  have hfLow : (f : ℝ) ≤ (t : ℝ) * P := by
    exact Int.floor_le _
  have hfHigh : (t : ℝ) * P < (f : ℝ) + 1 := by
    exact Int.lt_floor_add_one _
  have hdiffLowReal :
      (-2 : ℝ) < (m : ℝ) - (f : ℝ) := by
    linarith only [hscaledHigh, hfLow]
  have hdiffHighReal :
      (m : ℝ) - (f : ℝ) < (2 : ℝ) := by
    linarith only [hscaledLow, hfHigh]
  have hdiffLow : (-2 : ℤ) < (m : ℤ) - f := by
    exact_mod_cast hdiffLowReal
  have hdiffHigh : (m : ℤ) - f < (2 : ℤ) := by
    exact_mod_cast hdiffHighReal
  let e : ℕ := ((m : ℤ) - f + 2).toNat
  have heNonneg : 0 ≤ (m : ℤ) - f + 2 := by omega
  have heCast : (e : ℤ) = (m : ℤ) - f + 2 := by
    exact Int.toNat_of_nonneg heNonneg
  have heBound : e < 5 := by omega
  have hfloor : ⌊t * (2 : ℚ) ^ r⌋ = f := by
    dsimp only [f, P]
    norm_cast
  have hnum : (m : ℤ) = f + (e : ℤ) - 2 := by omega
  have hnumRat : (m : ℚ) = (f : ℚ) + (e : ℚ) - 2 := by
    exact_mod_cast hnum
  refine ⟨e, heBound, ?_⟩
  have hvalue :
      Kolmogorov.bitsValue (binaryPrefix w r) =
        (m : ℚ) / (2 : ℚ) ^ r := by
    simp only [Kolmogorov.bitsValue, binaryPrefix_length, m]
  rw [hvalue]
  unfold rationalDyadicFloor
  rw [hfloor, hnumRat]
  have hp : (2 : ℚ) ^ r ≠ 0 := by positivity
  field_simp [hp]
  ring

/-- A finite rational decoder reads a rational line point, a
copy cut and a precision, and one bounded signed offset; its
integer slope part is hardwired for the fixed real slope.
Stull (2022), Lemma 10, rational slope-and-intercept recovery. -/
noncomputable def slopeRecoveryDecode
    (a : ℝ) (z : (ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) : ℚ × ℚ :=
  let q := z.2.1.1
  let r := z.2.1.2
  let e := z.2.2
  let prefixValue : ℚ :=
    rationalDyadicFloor z.1.1 r +
      ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹
  let bits : BitString :=
    slopeGridPrefixTail
      ((rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => prefixValue), r), q)
  let a₀ := slopeFractionalApproximation a bits
  (a₀, z.1.2 - a₀ * z.1.1)

/-- The fixed-slope rational recovery decoder is computable.
The real slope contributes only its one fixed signed integer
part, not a variable real-valued program input.
Stull (2022), Lemma 10, finite-description decoding. -/
theorem slopeRecoveryDecode_computable (a : ℝ) :
    Computable (slopeRecoveryDecode a) := by
  have hp : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.1) := Computable.fst
  have hqrE : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.2) := Computable.snd
  have hqr : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.2.1) := by
    have h := Computable.fst.comp hqrE
    exact h
  have hx : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.1.1) := by
    have h := Computable.fst.comp hp
    exact h
  have hy : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.1.2) := by
    have h := Computable.snd.comp hp
    exact h
  have hq : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.2.1.1) := by
    have h := Computable.fst.comp hqr
    exact h
  have hr : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.2.1.2) := by
    have h := Computable.snd.comp hqr
    exact h
  have he : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => z.2.2) := by
    have h := Computable.snd.comp hqrE
    exact h
  have hfloor :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        rationalDyadicFloor z.1.1 z.2.1.2) := by
    have h := rationalDyadicFloor_computable.comp (hx.pair hr)
    exact h
  have heRat : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => (z.2.2 : ℚ)) := by
    have h := computable_nat_to_rat.comp he
    exact h
  have heShift :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) => (z.2.2 : ℚ) - 2) := by
    have h := computable₂_ratSub.comp heRat (Computable.const 2)
    exact h
  have hunit :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        ((2 : ℚ) ^ z.2.1.2)⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hr
    exact h
  have hvalue :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        rationalDyadicFloor z.1.1 z.2.1.2 +
          ((z.2.2 : ℚ) - 2) * ((2 : ℚ) ^ z.2.1.2)⁻¹) := by
    have h := computable₂_ratAdd.comp hfloor
        (computable₂_ratMul.comp heShift hunit)
    exact h
  have hv :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        fun _ : Fin 1 =>
          rationalDyadicFloor z.1.1 z.2.1.2 +
            ((z.2.2 : ℚ) - 2) * ((2 : ℚ) ^ z.2.1.2)⁻¹) := by
    apply computable_rational_coordinates
    intro j
    exact hvalue
  have hcode :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalDyadicFloor z.1.1 z.2.1.2 +
              ((z.2.2 : ℚ) - 2) * ((2 : ℚ) ^ z.2.1.2)⁻¹)) := by
    have h := (rationalEuclideanVectorCode_computable 1).comp hv
    exact h
  have htail :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        slopeGridPrefixTail
          ((rationalEuclideanVectorCode 1
              (fun _ : Fin 1 =>
                rationalDyadicFloor z.1.1 z.2.1.2 +
                  ((z.2.2 : ℚ) - 2) *
                    ((2 : ℚ) ^ z.2.1.2)⁻¹),
            z.2.1.2), z.2.1.1)) := by
    have h := slopeGridPrefixTail_computable.comp
        ((hcode.pair hr).pair hq)
    exact h
  have hslope : Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
      slopeFractionalApproximation a
        (slopeGridPrefixTail
          ((rationalEuclideanVectorCode 1
            (fun _ : Fin 1 =>
              rationalDyadicFloor z.1.1 z.2.1.2 +
                ((z.2.2 : ℚ) - 2) *
                  ((2 : ℚ) ^ z.2.1.2)⁻¹), z.2.1.2),
              z.2.1.1))) := by
    have h := (slopeFractionalApproximation_computable a).comp htail
    exact h
  have hintercept :
      Computable (fun z : ((ℚ × ℚ) × ((ℕ × ℕ) × ℕ)) =>
        z.1.2 -
          (slopeFractionalApproximation a
            (slopeGridPrefixTail
              ((rationalEuclideanVectorCode 1
                (fun _ : Fin 1 =>
                  rationalDyadicFloor z.1.1 z.2.1.2 +
                    ((z.2.2 : ℚ) - 2) *
                      ((2 : ℚ) ^ z.2.1.2)⁻¹), z.2.1.2),
                  z.2.1.1))) * z.1.1) := by
    have h := computable₂_ratSub.comp hy (computable₂_ratMul.comp hslope hx)
    exact h
  exact (hslope.pair hintercept).of_eq (fun _ => rfl)

/-- View a rational slope-and-intercept pair as a rational
Euclidean parameter vector.
Stull (2022), Lemma 10, parameter coding. -/
def slopeRecoveryVector (v : ℚ × ℚ) : Fin 2 → ℚ :=
  fun i => if i = 0 then v.1 else v.2

/-- The recovered parameter vector is encoded as the canonical
rational-vector word, with the two integer scales packed into
one natural argument.
Stull (2022), Lemma 10, conditional program. -/
noncomputable def slopeRecoveryCode (a : ℝ)
    (s : BitString) (n e : ℕ) : BitString :=
  let p := rationalEuclideanVectorDecode 2 s
  let r := (Nat.unpair n).1
  let q := (Nat.unpair n).2
  rationalEuclideanVectorCode 2
    (slopeRecoveryVector
      (slopeRecoveryDecode a ((p 0, p 1), ((q, r), e))))

/-- The parameter-code reconstruction is computable uniformly in
the rational condition, the packed cut and precision, and the
finite neighboring-cell index.
Stull (2022), Lemma 10, finite-neighbor decoding. -/
theorem slopeRecoveryCode_computable (a : ℝ) :
    Computable
      (fun z : (BitString × ℕ) × ℕ =>
        slopeRecoveryCode a z.1.1 z.1.2 z.2) := by
  let T := (BitString × ℕ) × ℕ
  have hleft : Computable (fun z : T => z.1) := Computable.fst
  have hright : Computable (fun z : T => z.2) := Computable.snd
  have hs : Computable (fun z : T => z.1.1) :=
    Computable.fst.comp hleft
  have hn : Computable (fun z : T => z.1.2) :=
    Computable.snd.comp hleft
  have hunpair : Computable (fun z : T => Nat.unpair z.1.2) :=
    Primrec.unpair.to_comp.comp hn
  have hr : Computable (fun z : T => (Nat.unpair z.1.2).1) :=
    Computable.fst.comp hunpair
  have hq : Computable (fun z : T => (Nat.unpair z.1.2).2) :=
    Computable.snd.comp hunpair
  have hp : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1) :=
    (rationalEuclideanVectorDecode_computable 2).comp hs
  have hx : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1 0) :=
    Computable.fin_app.comp hp (Computable.const (0 : Fin 2))
  have hy : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1 1) :=
    Computable.fin_app.comp hp (Computable.const (1 : Fin 2))
  have hargs :
      Computable (fun z : T =>
        ((rationalEuclideanVectorDecode 2 z.1.1 0,
          rationalEuclideanVectorDecode 2 z.1.1 1),
          (((Nat.unpair z.1.2).2, (Nat.unpair z.1.2).1), z.2))) :=
    (hx.pair hy).pair ((hq.pair hr).pair hright)
  have hdecoded :=
    (slopeRecoveryDecode_computable a).comp hargs
  have hvector : Computable (fun z : T =>
      slopeRecoveryVector
        (slopeRecoveryDecode a
          ((rationalEuclideanVectorDecode 2 z.1.1 0,
            rationalEuclideanVectorDecode 2 z.1.1 1),
            (((Nat.unpair z.1.2).2, (Nat.unpair z.1.2).1), z.2)))) := by
    apply computable_rational_coordinates
    intro i
    fin_cases i
    · simpa [slopeRecoveryVector] using
        (Computable.fst.comp hdecoded)
    · simpa [slopeRecoveryVector] using
        (Computable.snd.comp hdecoded)
  have h := (rationalEuclideanVectorCode_computable 2).comp hvector
  exact h.of_eq (fun _ => rfl)

/-- Evaluation on an exact rational condition code uses the
original rational coordinates and unpacks the precision and cut
in their declared order.
Stull (2022), Lemma 10, condition coding. -/
theorem slopeRecoveryCode_rational_condition
    (a : ℝ) (p : Fin 2 → ℚ) (q r e : ℕ) :
    slopeRecoveryCode a (rationalEuclideanVectorCode 2 p)
        (Nat.pair r q) e =
      rationalEuclideanVectorCode 2
        (slopeRecoveryVector
          (slopeRecoveryDecode a ((p 0, p 1), ((q, r), e)))) := by
  simp only [slopeRecoveryCode, Nat.unpair_pair,
    rationalEuclideanVectorDecode_code]

/-- Every admissible rational condition point on a copied block
has one of five finite-neighbor reconstructions of the slope
and intercept within a fixed multiple of the output dyadic
radius, independently of canonicality and of the fresh bits.
Stull (2022), Lemma 10, finite-neighbor geometry. -/
theorem slopeRecovery_near_line_parameters
    (a b y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j r : ℕ) (hj : J₀ ≤ j)
    (hqr : slopeCopyCut s h j < r) (hr : r ≤ h j)
    (p : Fin 2 → ℚ)
    (hp : dist (rationalEuclideanPoint p)
      (linePoint a b (slopeInsertedAbscissa a y s h J₀)) <
        dyadicRadius r) :
    ∃ e : ℕ, e < 5 ∧
      dist
        (rationalEuclideanPoint
          (slopeRecoveryVector
            (slopeRecoveryDecode a
              ((p 0, p 1),
                ((slopeCopyCut s h j, r), e)))))
        (lineParameters a b) ≤
      (2 * (|a| + 4)) *
        dyadicRadius (r - slopeCopyCut s h j) := by
  let w : ℕ → Bool := slopeInsertedBits a y s h J₀
  let x : ℝ := slopeInsertedAbscissa a y s h J₀
  let q : ℕ := slopeCopyCut s h j
  let k : ℕ := r - q
  have hxBinary : x = binaryReal w := rfl
  have hxNonneg : 0 ≤ x :=
    slopeInsertedAbscissa_nonneg a y s h J₀
  have hxUpper : x ≤ 1 := by
    have hh := (slopeRecovery_binary_prefix_bounds w 0).2
    rw [← hxBinary] at hh
    simpa [binaryPrefix, Kolmogorov.bitsValue,
      Kolmogorov.bitsNum, dyadicRadius] using hh
  have hxAbs : |x| ≤ 1 := by
    rw [abs_of_nonneg hxNonneg]
    exact hxUpper
  have hnearX : dist (p 0 : ℝ) x < dyadicRadius r := by
    have hh := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p) (linePoint a b x) (0 : Fin 2)
    simpa only [rationalEuclideanPoint_apply, linePoint_zero] using
      hh.trans_lt (by simpa only [x] using hp)
  have hnearY :
      dist (p 1 : ℝ) (a * x + b) < dyadicRadius r := by
    have hh := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p) (linePoint a b x) (1 : Fin 2)
    simpa only [rationalEuclideanPoint_apply, linePoint_one] using
      hh.trans_lt (by simpa only [x] using hp)
  obtain ⟨e, he, hvalue⟩ :=
    slopeRecovery_binary_prefix_neighbor w r (p 0)
      (by simpa only [← hxBinary] using hnearX)
  let recovered : ℚ × ℚ :=
    slopeRecoveryDecode a ((p 0, p 1), ((q, r), e))
  have hprefix :
      slopeGridPrefixTail
        ((rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalDyadicFloor (p 0) r +
              ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹), r), q) =
        binaryPrefix (signedBinaryBit a) k := by
    have hcode :
        rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalDyadicFloor (p 0) r +
              ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹) =
        binaryPrefixToGridCode (binaryPrefix w r) := by
      unfold binaryPrefixToGridCode
      congr 1
      funext i
      exact hvalue
    have hgrid :
        binaryGridCodeToPrefix
          (binaryPrefixToGridCode (binaryPrefix w r), r) =
        binaryPrefix w r := by
      simpa only [binaryPrefix_length] using
        binaryGridCodeToPrefix_value (binaryPrefix w r)
    change
      (binaryGridCodeToPrefix
        (rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalDyadicFloor (p 0) r +
              ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹), r)).drop q =
          binaryPrefix (signedBinaryBit a) k
    rw [hcode, hgrid]
    simpa only [w, q, k] using
      slopeInsertedBits_prefix_drop
        a y s h J₀ hsep j r hj hqr hr
  have hslopeCode :
      recovered.1 =
        slopeFractionalApproximation a
          (binaryPrefix (signedBinaryBit a) k) := by
    change slopeFractionalApproximation a
      (slopeGridPrefixTail
        ((rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalDyadicFloor (p 0) r +
              ((e : ℚ) - 2) * ((2 : ℚ) ^ r)⁻¹), r), q)) =
        slopeFractionalApproximation a
          (binaryPrefix (signedBinaryBit a) k)
    rw [hprefix]
  have hslopeError :
      0 ≤ a - (recovered.1 : ℝ) ∧
        a - (recovered.1 : ℝ) < dyadicRadius k := by
    rw [hslopeCode]
    exact slopeFractionalApproximation_error a k
  have hkR : k ≤ r := Nat.sub_le r q
  have hradMono : dyadicRadius r ≤ dyadicRadius k :=
    dyadicRadius_antitone hkR
  have hradOne : dyadicRadius k ≤ (1 : ℝ) := by
    simpa only [dyadicRadius, pow_zero] using
      (dyadicRadius_antitone (Nat.zero_le k))
  have hSlopeAbs :
      |(recovered.1 : ℝ) - a| ≤ dyadicRadius k := by
    rw [abs_sub_comm, abs_of_nonneg hslopeError.1]
    exact hslopeError.2.le
  have hSlopeMagnitude :
      |(recovered.1 : ℝ)| ≤ |a| + 1 := by
    have herror : |a - (recovered.1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg hslopeError.1]
      exact hslopeError.2.le.trans hradOne
    have he := abs_le.mp herror
    have ha1 := le_abs_self a
    have ha2 := neg_abs_le a
    rw [abs_le]
    constructor <;> linarith
  have hsecond :
      (recovered.2 : ℝ) =
        (p 1 : ℝ) - (recovered.1 : ℝ) * (p 0 : ℝ) := by
    dsimp only [recovered, slopeRecoveryDecode]
    push_cast
    rfl
  have hnearXAbs :
      |x - (p 0 : ℝ)| < dyadicRadius r := by
    simpa only [Real.dist_eq, abs_sub_comm] using hnearX
  have hnearYAbs :
      |a * x + b - (p 1 : ℝ)| < dyadicRadius r := by
    simpa only [Real.dist_eq, abs_sub_comm] using hnearY
  have hmul :
      |(recovered.1 : ℝ)| * |x - (p 0 : ℝ)| ≤
        (|a| + 1) * dyadicRadius r := by
    have h₁ := mul_le_mul_of_nonneg_left
      hnearXAbs.le (abs_nonneg (recovered.1 : ℝ))
    have h₂ := mul_le_mul_of_nonneg_right
      hSlopeMagnitude (dyadicRadius_pos r).le
    linarith only [h₁, h₂]
  have hmulMono :
      (|a| + 1) * dyadicRadius r ≤
        (|a| + 1) * dyadicRadius k :=
    mul_le_mul_of_nonneg_left hradMono
      (by positivity)
  have hInterceptAbs :
      |(recovered.2 : ℝ) - b| ≤
        (|a| + 3) * dyadicRadius k := by
    have hh :=
      slopeInsertion_intercept_error_unit a b x
        (recovered.1 : ℝ) (p 0 : ℝ) (p 1 : ℝ) hxAbs
    have heq :
        |(recovered.2 : ℝ) - b| =
          |b - ((p 1 : ℝ) - (recovered.1 : ℝ) * (p 0 : ℝ))| := by
      rw [hsecond]
      exact abs_sub_comm _ _
    rw [heq]
    have hnearSlope : |a - (recovered.1 : ℝ)| ≤ dyadicRadius k := by
      rw [abs_of_nonneg hslopeError.1]
      exact hslopeError.2.le
    have hradPos : 0 ≤ dyadicRadius k := (dyadicRadius_pos k).le
    nlinarith only [hh, hnearYAbs.le, hnearSlope,
      hmul, hmulMono, hradMono, hradPos]
  let D : ℝ := (|a| + 4) * dyadicRadius k
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (by positivity) (dyadicRadius_pos k).le
  have hcoord₀ : |(recovered.1 : ℝ) - a| ≤ D := by
    dsimp only [D]
    have hrpos := (dyadicRadius_pos k).le
    nlinarith only [hSlopeAbs, abs_nonneg a, hrpos]
  have hcoord₁ : |(recovered.2 : ℝ) - b| ≤ D := by
    dsimp only [D]
    have hrpos := (dyadicRadius_pos k).le
    nlinarith only [hInterceptAbs, hrpos]
  have hsq₀ :
      ((recovered.1 : ℝ) - a) ^ 2 ≤ D ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hD).mpr hcoord₀
    simpa only [sq_abs] using hh
  have hsq₁ :
      ((recovered.2 : ℝ) - b) ^ 2 ≤ D ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hD).mpr hcoord₁
    simpa only [sq_abs] using hh
  have hdistSq :
      dist (rationalEuclideanPoint (slopeRecoveryVector recovered))
        (lineParameters a b) ^ 2 =
          ((recovered.1 : ℝ) - a) ^ 2 +
            ((recovered.2 : ℝ) - b) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, rationalEuclideanPoint_apply,
      slopeRecoveryVector, sq_abs]
  have hdist :
      dist (rationalEuclideanPoint (slopeRecoveryVector recovered))
        (lineParameters a b) ≤ 2 * D := by
    apply (sq_le_sq₀ dist_nonneg (by positivity : (0 : ℝ) ≤ 2 * D)).mp
    nlinarith only [hdistSq, hsq₀, hsq₁, sq_nonneg D]
  refine ⟨e, he, ?_⟩
  simpa only [recovered, q, k, D, mul_assoc] using hdist

/-- The finite minimum of advised precision complexity is
attained by a legal rational-center index.
Lutz–Lutz (2018), Section 4; Stull (2022), Lemma 10. -/
theorem slopeRecovery_advisedPrecision_attained
    (A : Set ℕ) (z : PlanePoint) (t : ℕ)
    (condition : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius t ∧
        advisedPrecisionComplexityNat 2 A z t condition =
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i)) condition := by
  classical
  let S : Set ℕ :=
    {v | ∃ i : ℕ,
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius t ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i)) condition = v}
  let i₀ : ℕ := euclideanPointIndex z t
  have hi₀ :
      dist ((euclideanPresentation 2).ι i₀) z < dyadicRadius t :=
    euclideanPointIndex_spec z t
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation 2).ι j) z < dyadicRadius t) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i)) condition ≤
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 j)) condition := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity 2 A z t condition =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex 2 i)) condition : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity 2 A z t condition).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex 2 i)) condition
  rw [hvalue]
  rfl

/-- When a copy block contains the requested output digits, every
admissible rational condition yields a parameter description with
logarithmic cost in the block endpoint, uniformly in the copy
stage and precision.
Stull (2022), Lemma 10, conditional-precision estimate. -/
theorem slopeInsertion_recovers_parameters
    (a b y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ,
        slopeCopyCut s h j < r → r ≤ h j →
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          (lineParameters a b)
          (linePoint a b (slopeInsertedAbscissa a y s h J₀))
          (r - slopeCopyCut s h j) r : ℝ) ≤
          C * Real.logb 2 ((h j : ℝ) + 2) + C := by
  let B : ℝ := 2 * (|a| + 4)
  have _hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨cRefine, hRefine⟩ :=
    localizedLine_refinement_from_code ∅ B
  obtain ⟨cAdvice, hAdvice⟩ :=
    oracle_advice_cost_conditional_pair ∅
      (slopeRecoveryCode a) (slopeRecoveryCode_computable a) 5
  obtain ⟨cSelf, hcSelf, hSelf⟩ :=
    oraclePrefixComplexityNat_self_bound (∅ : Set ℕ)
  let C₀ : ℝ := 12 + cSelf + |cAdvice| + |cRefine|
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    positivity
  refine ⟨C₀ + 1, by linarith only [hC₀], ?_⟩
  intro j hj r hqr hr
  let q : ℕ := slopeCopyCut s h j
  let k : ℕ := r - q
  let H : ℕ := h j
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  let T : ℝ := C₀ * L + C₀
  have hqle : q ≤ r := Nat.le_of_lt hqr
  have hkH : k ≤ H := by
    dsimp only [k, H, q]
    omega
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith only [hh]
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity
  have hpairNat : Nat.pair r q + 2 ≤ (H + 2) ^ 2 := by
    have hh := Nat.pair_lt_max_add_one_sq r q
    have hmax : max r q = r := max_eq_left hqle
    rw [hmax] at hh
    have hpow : (r + 1) ^ 2 ≤ (H + 1) ^ 2 :=
      Nat.pow_le_pow_left (by simpa only [H] using
        (show r + 1 ≤ h j + 1 by omega)) 2
    have hgap : (H + 1) ^ 2 + 1 ≤ (H + 2) ^ 2 := by
      nlinarith only [(Nat.zero_le H)]
    omega
  have hpairReal :
      (Nat.pair r q : ℝ) + 2 ≤ ((H : ℝ) + 2) ^ 2 := by
    exact_mod_cast hpairNat
  have hlogPair :
      Real.logb 2 ((Nat.pair r q : ℝ) + 2) ≤ 2 * L := by
    calc
      Real.logb 2 ((Nat.pair r q : ℝ) + 2) ≤
          Real.logb 2 (((H : ℝ) + 2) ^ 2) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2)
          (by positivity) hpairReal
      _ = 2 * L := by
        rw [Real.logb_pow]
        ring
  have hlogK :
      Real.logb 2 ((k : ℝ) + 2) ≤ L := by
    dsimp only [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hcast : (k : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast hkH
    linarith only [hcast]
  have hlogKNonneg :
      0 ≤ Real.logb 2 ((k : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hk]
  have hCoeff : 8 + |cRefine| ≤ C₀ := by
    dsimp only [C₀]
    linarith only [hcSelf, abs_nonneg cAdvice]
  have hConstant :
      cSelf + cAdvice + cRefine ≤ C₀ := by
    dsimp only [C₀]
    linarith only [le_abs_self cAdvice, le_abs_self cRefine]
  have hScale := mul_le_mul_of_nonneg_right hCoeff hL
  have hPairScaled :
      4 * Real.logb 2 ((Nat.pair r q : ℝ) + 2) ≤
        8 * L := by
    linarith only [hlogPair]
  have hRefineScaled :
      cRefine * Real.logb 2 ((k : ℝ) + 2) ≤
        |cRefine| * L := by
    have hh₀ :=
      mul_le_mul_of_nonneg_right
        (le_abs_self cRefine) hlogKNonneg
    have hh₁ :=
      mul_le_mul_of_nonneg_left hlogK (abs_nonneg cRefine)
    linarith only [hh₀, hh₁]
  have hRBound (condition : BitString)
      (p : Fin 2 → ℚ)
      (hp : rationalEuclideanVectorCode 2 p = condition)
      (hnear : dist (rationalEuclideanPoint p)
        (linePoint a b (slopeInsertedAbscissa a y s h J₀)) <
          dyadicRadius r) :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k condition : ℝ) ≤ T := by
    obtain ⟨e, he, hgeometry⟩ :=
      slopeRecovery_near_line_parameters
        a b y s h J₀ hsep j r hj hqr hr p hnear
    let u : ℚ × ℚ :=
      slopeRecoveryDecode a ((p 0, p 1), ((q, r), e))
    let v : Fin 2 → ℚ := slopeRecoveryVector u
    let word : BitString := rationalEuclideanVectorCode 2 v
    have hword :
        slopeRecoveryCode a condition (Nat.pair r q) e = word := by
      rw [← hp]
      simpa only [u, v, word, q] using
        slopeRecoveryCode_rational_condition a p q r e
    have hCostAdvice :
        (oraclePrefixComplexityNat ∅ word condition : ℝ) ≤
          (oraclePrefixComplexityNat ∅ condition condition : ℝ) +
            4 * Real.logb 2 ((Nat.pair r q : ℝ) + 2) +
            cAdvice := by
      have hh := hAdvice condition condition (Nat.pair r q) e he
      rw [hword] at hh
      exact hh
    have hCostSelf :
        (oraclePrefixComplexityNat ∅ condition condition : ℝ) ≤
          cSelf := hSelf condition
    have hCost :
        (oraclePrefixComplexityNat ∅ word condition : ℝ) ≤
          cSelf + 4 * Real.logb 2 ((Nat.pair r q : ℝ) + 2) +
            cAdvice := by
      linarith only [hCostAdvice, hCostSelf]
    have hgeom :
        dist (rationalEuclideanPoint v) (lineParameters a b) ≤
          B * dyadicRadius k := by
      simpa only [v, u, B, k, q] using hgeometry
    have hRefineCost :
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters a b) k condition : ℝ) ≤
          (oraclePrefixComplexityNat ∅ word condition : ℝ) +
            cRefine * Real.logb 2 ((k : ℝ) + 2) + cRefine := by
      have hh :=
        hRefine condition (lineParameters a b) v k k
          (oraclePrefixComplexityNat ∅ word condition : ℝ)
          le_rfl hgeom (by simpa only [word] using le_rfl)
      simpa only [sub_self, mul_zero, add_zero] using hh
    change
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k condition : ℝ) ≤ C₀ * L + C₀
    linarith only [hRefineCost, hCost, hPairScaled,
      hRefineScaled, hScale, hConstant]
  have hPrecision :
      conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b)
        (linePoint a b (slopeInsertedAbscissa a y s h J₀))
        k r ≤ Nat.ceil T := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
      2 2 (by decide) (by decide) ∅
      (lineParameters a b)
      (linePoint a b (slopeInsertedAbscissa a y s h J₀))
      k r (Nat.ceil T)
    intro jcondition hjcondition
    let p : Fin 2 → ℚ :=
      (@Encodable.decode (Fin 2 → ℚ)
        (@Primcodable.toEncodable _ _) jcondition).getD 0
    have hp :
        dist (rationalEuclideanPoint p)
          (linePoint a b (slopeInsertedAbscissa a y s h J₀)) <
          dyadicRadius r := by
      simpa only [p, euclideanPresentation_center_rationalVector] using
        hjcondition
    let condition : BitString :=
      natBits (euclideanCanonicalIndex 2 jcondition)
    have hcode :
        rationalEuclideanVectorCode 2 p = condition := rfl
    have hb := hRBound condition p hcode hp
    obtain ⟨i, hi, hmin⟩ :=
      slopeRecovery_advisedPrecision_attained
        (∅ : Set ℕ) (lineParameters a b) k condition
    refine ⟨i, hi, ?_⟩
    have hminReal :
        (oraclePrefixComplexityNat ∅
          (natBits (euclideanCanonicalIndex 2 i)) condition : ℝ) ≤
          T := by
      rw [hmin] at hb
      exact hb
    have hceil :
        (oraclePrefixComplexityNat ∅
          (natBits (euclideanCanonicalIndex 2 i)) condition : ℝ) ≤
          (Nat.ceil T : ℝ) :=
      hminReal.trans (Nat.le_ceil T)
    have hnat :
        oraclePrefixComplexityNat ∅
          (natBits (euclideanCanonicalIndex 2 i)) condition ≤
          Nat.ceil T := by
      exact_mod_cast hceil
    simpa only [oracleConditionalIndexComplexity, condition] using hnat
  have hPrecisionReal :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b)
        (linePoint a b (slopeInsertedAbscissa a y s h J₀))
        k r : ℝ) ≤ (Nat.ceil T : ℝ) := by
    exact_mod_cast hPrecision
  have hCeil : (Nat.ceil T : ℝ) < T + 1 :=
    Nat.ceil_lt_add_one hT
  change
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) ∅
      (lineParameters a b)
      (linePoint a b (slopeInsertedAbscissa a y s h J₀))
      k r : ℝ) ≤ (C₀ + 1) * L + (C₀ + 1)
  dsimp only [T] at hCeil
  linarith only [hPrecisionReal, hCeil, hL]

end Kolmogorov.PointToSet
