/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedAngularGeometry
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Line.CoarseRefinement

namespace Kolmogorov.PointToSet
open scoped Computability
open Filter Asymptotics
noncomputable section
private def rationalInverseNumerator (q : ℚ) : ℤ :=
  (q.den : ℤ) * q.num

/-- A positive denominator for the rational formula for the inverse.
See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private def rationalInverseDenominator (q : ℚ) : ℕ :=
  max 1 (q.num.natAbs * q.num.natAbs)

/-- The inverse of a rational number is a quotient of a computable
integer numerator and a computable positive natural denominator.
See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private theorem rationalInverse_num_den (q : ℚ) :
    q⁻¹ =
      ((((q.den : ℤ) * q.num : ℤ) : ℚ) /
        ((max 1 (q.num.natAbs * q.num.natAbs) : ℕ) : ℚ)) := by
  by_cases hzero : q.num = 0
  · have hq : q = 0 := by
      calc
        q = (q.num : ℚ) / (q.den : ℚ) :=
          (Rat.num_div_den q).symm
        _ = 0 := by simp [hzero]
    simp [hq]
  · have habspos : 0 < q.num.natAbs :=
      Int.natAbs_pos.mpr hzero
    have hsqpos : 0 < q.num.natAbs * q.num.natAbs :=
      Nat.mul_pos habspos habspos
    have hmax :
        max 1 (q.num.natAbs * q.num.natAbs) =
          q.num.natAbs * q.num.natAbs :=
      max_eq_right (by omega)
    have hsquareInt :
        (((q.num.natAbs * q.num.natAbs : ℕ) : ℤ)) = q.num ^ 2 := by
      simpa only [pow_two, Int.natCast_mul] using (Int.natAbs_sq q.num)
    have hsquare :
        ((q.num.natAbs * q.num.natAbs : ℕ) : ℚ) =
          (q.num : ℚ) ^ 2 := by
      calc
        ((q.num.natAbs * q.num.natAbs : ℕ) : ℚ) =
            (((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) : ℚ) := by
          norm_cast
        _ = ((q.num ^ 2 : ℤ) : ℚ) :=
          congrArg (fun z : ℤ => (z : ℚ)) hsquareInt
        _ = (q.num : ℚ) ^ 2 := by norm_cast
    have hnum : (q.num : ℚ) ≠ 0 := by
      exact_mod_cast hzero
    calc
      q⁻¹ = ((q.num : ℚ) / (q.den : ℚ))⁻¹ :=
        congrArg (fun z : ℚ => z⁻¹) (Rat.num_div_den q).symm
      _ = (q.den : ℚ) / (q.num : ℚ) := by
        exact inv_div _ _
      _ = (((q.den : ℤ) * q.num : ℤ) : ℚ) /
          ((max 1 (q.num.natAbs * q.num.natAbs) : ℕ) : ℚ) := by
            rw [hmax, hsquare]
            push_cast
            field_simp [hnum]

/-- The inverse of a rational number is computable by its numerator and
denominator. See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private theorem rationalInverse_computable :
    Computable (fun q : ℚ => q⁻¹) := by
  have hNum : Computable (fun q : ℚ => q.num) :=
    Kolmogorov.computable_ratNum
  have hDen : Computable (fun q : ℚ => q.den) :=
    Kolmogorov.computable_ratDen
  have hDenInt : Computable (fun q : ℚ => (q.den : ℤ)) :=
    Kolmogorov.ComputableReals.primrec_natCastInt.to_comp.comp hDen
  have hNumerator : Computable rationalInverseNumerator := by
    unfold rationalInverseNumerator
    exact Computable₂.comp Kolmogorov.primrec_intMul.to_comp hDenInt hNum
  have hAbs : Computable (fun q : ℚ => q.num.natAbs) :=
    Kolmogorov.ComputableReals.primrec_intNatAbs.to_comp.comp hNum
  have hSquare : Computable (fun q : ℚ => q.num.natAbs * q.num.natAbs) :=
    Computable₂.comp Primrec.nat_mul.to_comp hAbs hAbs
  have hMax : Computable (fun n : ℕ => max 1 n) :=
    (Primrec.nat_max.comp (Primrec.const 1) Primrec.id).to_comp
  have hDenominator : Computable rationalInverseDenominator := by
    unfold rationalInverseDenominator
    exact hMax.comp hSquare
  exact Kolmogorov.computable_of_num_den
    (f := fun q : ℚ => q⁻¹)
    (N := rationalInverseNumerator)
    (D := rationalInverseDenominator)
    hNumerator hDenominator
    (fun q => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rationalInverse_num_den


private theorem angularAbs_computable : Computable (fun q : ℚ => |q|) := by
  have hsign := computable₂_ratLt.comp Computable.id (Computable.const (0 : ℚ))
  have hneg := computable₂_ratSub.comp (Computable.const (0 : ℚ)) Computable.id
  refine (Computable.cond hsign hneg Computable.id).of_eq ?_
  intro q
  by_cases h : q < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

private def angularBase (q : Fin 2 → ℚ) : ℚ := q 0/(1+|q 1|)

private theorem angularBase_computable : Computable angularBase := by
  have h₀ : Computable (fun q : Fin 2 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  have h₁ : Computable (fun q : Fin 2 → ℚ => q 1) :=
    Computable.fin_app.comp Computable.id (Computable.const 1)
  have hden := computable₂_ratAdd.comp (Computable.const (1 : ℚ))
    (angularAbs_computable.comp h₁)
  exact (computable₂_ratMul.comp h₀ (rationalInverse_computable.comp hden)).of_eq
    (fun _ => by simp [angularBase, div_eq_mul_inv])

private theorem angularChart_computable (s : ℚ) : Computable (pinnedAngularChartRat s) := by
  apply computable_rational_coordinates
  intro j
  have hSq : Computable (fun t : ℚ => t*t) :=
    computable₂_ratMul.comp Computable.id Computable.id
  have hden := rationalInverse_computable.comp
    (computable₂_ratAdd.comp (Computable.const (1 : ℚ)) hSq)
  by_cases h : j = 0
  · exact (computable₂_ratMul.comp
      (computable₂_ratMul.comp (Computable.const (2 : ℚ)) Computable.id)
      hden).of_eq (fun _ => by simp [pinnedAngularChartRat,h,pow_two,div_eq_mul_inv])
  · exact (computable₂_ratMul.comp
      (computable₂_ratMul.comp (Computable.const s)
        (computable₂_ratSub.comp (Computable.const (1 : ℚ)) hSq))
      hden).of_eq (fun _ => by simp [pinnedAngularChartRat,h,pow_two,div_eq_mul_inv])

private def angularDecoder (s : ℚ) (w : BitString) : BitString :=
  let q := rationalEuclideanVectorDecode 2
    (decodeFirst (decodeFirst (decodeFirst w)))
  let u := decodeBits (decodeSecond (decodeFirst (decodeFirst w)))
  let b := decodeBits (decodeSecond (decodeFirst w))
  let a := decodeBits (decodeSecond w)
  let R := (2 : ℕ)^(b-u+3)
  let t := angularBase q + ((a : ℚ) - (R : ℚ)) * ((2 : ℚ)^(b+2))⁻¹
  rationalEuclideanVectorCode 2 (pinnedAngularChartRat s t)

private theorem angularDecoder_computable (s : ℚ) : Computable (angularDecoder s) := by
  have hw := decodeFirst_computable.comp decodeFirst_computable
  have hq := (rationalEuclideanVectorDecode_computable 2).comp
    (decodeFirst_computable.comp hw)
  have hu := decodeBits_computable.comp (decodeSecond_computable.comp hw)
  have hb := decodeBits_computable.comp (decodeSecond_computable.comp decodeFirst_computable)
  have ha := decodeBits_computable.comp decodeSecond_computable
  have hsub := Primrec.nat_sub.to_comp.comp hb hu
  have hshift := Primrec.nat_add.to_comp.comp hsub (Computable.const 3)
  have hR := computable_nat_to_rat.comp (comp_pow.comp hshift)
  have hbr := Primrec.nat_add.to_comp.comp hb (Computable.const 2)
  have hδ := computable_rational_dyadic_unit.comp hbr
  have hdigit := computable₂_ratSub.comp (computable_nat_to_rat.comp ha) hR
  have ht := computable₂_ratAdd.comp (angularBase_computable.comp hq)
    (computable₂_ratMul.comp hdigit hδ)
  exact (rationalEuclideanVectorCode_computable 2).comp ((angularChart_computable s).comp ht)

private theorem angularCanonical (i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (natBits (euclideanCanonicalIndex 2 i))) =
      (euclideanPresentation 2).ι i := by
  calc
    _ = (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i) := by
      rw [euclideanPresentation_center_rationalVector]
      simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits]
      rfl
    _ = _ := euclideanCanonicalIndex_center 2 i

private theorem angularRemainder (t : ℝ) (q : ℚ) (u b : ℕ) (hub : u ≤ b)
    (h : |(q : ℝ)-t| < 2 * dyadicRadius u) :
    ∃ a : ℕ, a < 2^(b-u+4) ∧
      |(q : ℝ) + ((a : ℝ) - (2 : ℝ)^(b-u+3)) * dyadicRadius (b+2) - t| <
        dyadicRadius (b+2) := by
  let P := (2 : ℝ)^(b+2)
  let R : ℕ := 2^(b-u+3)
  have hP : 0 < P := by dsimp [P]; positivity
  have hPow : 2 * dyadicRadius u * P = (R : ℝ) := by
    dsimp [dyadicRadius,P,R]
    push_cast
    have hcancel : (2 : ℝ) ^ u ≠ 0 := by positivity
    calc
      2 * (2 : ℝ)⁻¹ ^ u * (2 : ℝ)^(b+2) =
          2 * (2 : ℝ)^(b-u+2) := by
        rw [show b+2 = u+(b-u+2) by omega, pow_add, inv_pow]
        field_simp [hcancel]
      _ = _ := by
        calc
          2 * (2 : ℝ) ^ (b-u+2) = (2 : ℝ) ^ (b-u+2) * 2 := mul_comm _ _
          _ = (2 : ℝ) ^ ((b-u+2)+1) := (pow_succ _ _).symm
          _ = _ := by congr 1
  let z := (t-(q : ℝ))*P
  have hz : |z| < (R : ℝ) := by
    dsimp [z]
    rw [abs_mul, abs_of_pos hP, abs_sub_comm, ← hPow]
    exact mul_lt_mul_of_pos_right h hP
  obtain ⟨hzL,hzU⟩ := abs_lt.mp hz
  let i := ⌊z⌋
  have hiL : -(R : ℤ) ≤ i := by
    apply Int.le_floor.mpr
    push_cast
    exact hzL.le
  have hiU : i < (R : ℤ) := by
    exact_mod_cast (Int.floor_le z).trans_lt hzU
  let a := (i + (R : ℤ)).toNat
  have ha : (a : ℤ) = i + (R : ℤ) := Int.toNat_of_nonneg (by omega)
  have haR : a < 2*R := by
    have h' : (a : ℤ) < ((2*R : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast h'
  refine ⟨a, by simpa [R, pow_succ, mul_comm] using haR, ?_⟩
  have hcast : (a : ℝ) - (R : ℝ) = (i : ℝ) := by
    have hh := congrArg (fun x : ℤ => (x : ℝ)) ha
    push_cast at hh
    linarith only [hh]
  have hr : dyadicRadius (b+2) = P⁻¹ := by simp [dyadicRadius, P, inv_pow]
  have hbound : |(i : ℝ)-z| < 1 := by
    apply abs_lt.mpr
    have hh₁ := Int.floor_le z
    have hh₂ := Int.lt_floor_add_one z
    change (i : ℝ) ≤ z at hh₁
    change z < (i : ℝ)+1 at hh₂
    constructor <;> linarith only [hh₁,hh₂]
  have hRC : (R : ℝ) = (2 : ℝ)^(b-u+3) := by simp [R]
  rw [← hRC, hcast, hr, show (q : ℝ) + (i : ℝ)*P⁻¹ - t = ((i : ℝ)-z)*P⁻¹ by
    dsimp [z]; field_simp; ring, abs_mul, abs_of_pos (inv_pos.mpr hP)]
  simpa using mul_lt_mul_of_pos_right hbound (inv_pos.mpr hP)


private theorem angularOutput (s : ℚ) (hs : (s : ℝ)^2 = 1)
    (e : PlanePoint) (he : ‖e‖ = 1) (hpos : 0 ≤ (s : ℝ)*e 1)
    (i u b : ℕ) (hub : u ≤ b)
    (hi : dist ((euclideanPresentation 2).ι i) e < dyadicRadius u) :
    ∃ a < 2^(b-u+4), ∃ f : Fin 2 → ℚ,
      angularDecoder s
        (pairCode
          (pairCode (pairCode (natBits (euclideanCanonicalIndex 2 i)) (natBits u))
            (natBits b))
          (natBits a)) = rationalEuclideanVectorCode 2 f ∧
      dist (rationalEuclideanPoint f) e < dyadicRadius b := by
  let q := rationalEuclideanVectorDecode 2 (natBits (euclideanCanonicalIndex 2 i))
  let t : ℝ := e 0/(1+(s : ℝ)*e 1)
  have hq : dist (rationalEuclideanPoint q) e < dyadicRadius u := by
    simpa only [q, angularCanonical i] using hi
  have ht : |(angularBase q : ℝ) - t| < 2*dyadicRadius u := by
    have hnear := pinnedAngularParameter_near e (rationalEuclideanPoint q)
      he (s : ℝ) (dyadicRadius u) hs hpos hq
    simpa [angularBase, t, rationalEuclideanPoint_apply] using hnear
  obtain ⟨a, ha, hnear⟩ := angularRemainder t (angularBase q) u b hub ht
  let v := angularBase q + ((a : ℚ)-((2 : ℕ)^(b-u+3) : ℕ)) * ((2 : ℚ)^(b+2))⁻¹
  refine ⟨a, ha, pinnedAngularChartRat s v, ?_, ?_⟩
  · simp only [angularDecoder, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits, v, q]
  · have hv : |(v : ℝ)-t| < dyadicRadius (b+2) := by
      simpa [v, dyadicRadius, inv_pow] using hnear
    have hE : e = pinnedAngularChart s t := pinnedAngularChart_of_unit e he s hs hpos
    have hrad : 2*dyadicRadius (b+2) ≤ dyadicRadius b := by
      rw [dyadicRadius, dyadicRadius, pow_add]
      norm_num
      have h : 0 ≤ (2 : ℝ)⁻¹^b := by positivity
      nlinarith only [h]
    rw [pinnedAngularChartRat_point, hE]
    exact ((pinnedAngularChart_dist _ _ _ hs).trans_lt
      (mul_lt_mul_of_pos_left hv (by norm_num))).trans_le hrad

private theorem angularAtCondition (A : Set ℕ) (e y : PlanePoint)
    (u b j : ℕ) (hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius b) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) e < dyadicRadius u ∧
      oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 i)
        (euclideanCanonicalIndex 2 j) ≤
      conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b := by
  let K := conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b
  by_contra hh
  have hcost : ∀ i : ℕ, dist ((euclideanPresentation 2).ι i) e < dyadicRadius u →
      K+1 ≤ oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 i)
        (euclideanCanonicalIndex 2 j) := by
    intro i hi
    by_contra! hc
    exact hh ⟨i, hi, by omega⟩
  have h := conditionalPrecisionComplexityNat_ge_of_condition 2 2
    (by decide) (by decide) A e y u b (K+1) j hj hcost
  change K+1 ≤ K at h
  omega

private theorem angularParamLen (b n : ℕ) (hnb : n ≤ b) :
    ((natBits n).length : ℝ) ≤ Real.logb 2 ((b : ℝ)+2)+1 := by
  have hn : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (n : ℝ)+1) (show (n : ℝ)+1 ≤ (b : ℝ)+2 by linarith)
  have hh := length_bits_le_logb_add_one n
  simpa only [natBits] using
    (show ((Nat.bits n).length : ℝ) ≤ _ by linarith only [h,hh])

private theorem angularWordLog (b : ℕ) (w : BitString) (hw : w.length ≤ b+4) :
    Real.logb 2 ((w.length : ℝ)+1) ≤ Real.logb 2 ((b : ℝ)+2)+2 := by
  have hw' : (w.length : ℝ) ≤ (b : ℝ)+4 := by exact_mod_cast hw
  have hbb : ((w.length : ℝ)+1) ≤ 4*((b : ℝ)+2) := by
    linarith only [hw', Nat.cast_nonneg (α := ℝ) b]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (w.length : ℝ)+1) hbb
  rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)] at h
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  linarith only [h,h4]

private theorem angularChartRefinement (A : Set ℕ) (s : ℚ) (hs : (s : ℝ)^2=1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e y : PlanePoint) (u b : ℕ), u ≤ b →
      ‖e‖ = 1 → 0 ≤ (s : ℝ)*e 1 →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y b b : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b : ℝ) +
          ((b-u : ℕ) : ℝ) + C * Real.logb 2 ((b : ℝ)+2) + C := by
  obtain ⟨m,hm⟩ := oracle_output_map_le A (angularDecoder s) (angularDecoder_computable s)
  obtain ⟨c,hc⟩ := oracle_literal_refinement_pair_bound A
  let C : ℝ := 22+3*|c|+(m:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro e y u b hub he hpos
  let K := conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b
  let L := Real.logb 2 ((b : ℝ)+2)
  have hL : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  let B := (K : ℝ) + ((b-u : ℕ) : ℝ) + C*L+C
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAt : conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y b b ≤
      ⌊B⌋₊ := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
    intro j hj
    obtain ⟨i, hi, hKi⟩ := angularAtCondition A e y u b j hj
    obtain ⟨a, ha, f, hf, hclose⟩ := angularOutput s hs e he hpos i u b hub hi
    let x := natBits (euclideanCanonicalIndex 2 i)
    let ycode := natBits (euclideanCanonicalIndex 2 j)
    let w₁ := pairCode x (natBits u)
    let w₂ := pairCode w₁ (natBits b)
    let w₃ := pairCode w₂ (natBits a)
    let l := decodeBits (rationalEuclideanVectorCode 2 f)
    have hCanonical : euclideanCanonicalIndex 2 l = l := euclideanCanonicalIndex_rationalVectorCode 2 f
    have hCode : natBits l = rationalEuclideanVectorCode 2 f := by
      simp [l,rationalEuclideanVectorCode,natBits,decodeBits_natBits]
    refine ⟨l, ?_, ?_⟩
    · simpa only [l, euclideanPresentation_rationalVectorCode_center] using hclose
    · apply Nat.le_floor
      have h₁ := hc ycode x (natBits u)
      have h₂ := hc ycode w₁ (natBits b)
      have h₃ := hc ycode w₂ (natBits a)
      have h₄ : (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 f) ycode : ℝ) ≤
          (oraclePrefixComplexityNat A w₃ ycode : ℝ) + (m : ℝ) := by
        have hh := hm w₃ ycode
        rw [show angularDecoder s w₃ = rationalEuclideanVectorCode 2 f from hf] at hh
        exact_mod_cast hh
      have hKi' : (oraclePrefixComplexityNat A x ycode : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast hKi
      have huLen : (natBits u).length ≤ b+4 := by
        simpa only [natBits, ← Nat.size_eq_bits_len] using
          (Nat.size_le.mpr (u.lt_two_pow_self.trans_le
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show u ≤ b+4 by omega))))
      have hbLen : (natBits b).length ≤ b+4 := by
        simpa only [natBits, ← Nat.size_eq_bits_len] using
          (Nat.size_le.mpr (b.lt_two_pow_self.trans_le
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+4 by omega))))
      have haLen : (natBits a).length ≤ b-u+4 := by
        simpa only [natBits, ← Nat.size_eq_bits_len] using (Nat.size_le.mpr ha)
      have haLen' : ((natBits a).length : ℝ) ≤ ((b-u : ℕ) : ℝ)+4 := by exact_mod_cast haLen
      have hu' := angularParamLen b u hub
      have hb' := angularParamLen b b le_rfl
      have hlogu := angularWordLog b (natBits u) huLen
      have hlogb := angularWordLog b (natBits b) hbLen
      have hloga := angularWordLog b (natBits a) (haLen.trans (by omega))
      have hc' : c ≤ |c| := le_abs_self _
      have hC8 : 8 ≤ C := by dsimp [C]; linarith [abs_nonneg c, Nat.cast_nonneg (α := ℝ) m]
      have hCL : 8*L ≤ C*L := mul_le_mul_of_nonneg_right hC8 hL
      change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 l)) ycode : ℝ) ≤ B
      rw [hCanonical, hCode]
      change (_ : ℝ) ≤ _ at h₁ h₂ h₃
      have h₁' : (oraclePrefixComplexityNat A w₁ ycode : ℝ) ≤ _ := h₁
      have h₂' : (oraclePrefixComplexityNat A w₂ ycode : ℝ) ≤ _ := h₂
      have h₃' : (oraclePrefixComplexityNat A w₃ ycode : ℝ) ≤ _ := h₃
      change ((natBits u).length : ℝ) ≤ L+1 at hu'
      change ((natBits b).length : ℝ) ≤ L+1 at hb'
      change _ ≤ L+2 at hlogu hlogb hloga
      dsimp only [B]
      have hconst : 18+3*c+(m:ℝ) ≤ C := by dsimp [C]; linarith only [hc']
      linarith only [h₁',h₂',h₃',h₄,hKi',hu',hb',haLen',hlogu,hlogb,hloga,hCL,hconst]
  exact ((show (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y b b : ℝ) ≤
    (⌊B⌋₊ : ℝ) by exact_mod_cast hAt).trans (Nat.floor_le hB))

/-- Refinement on the unit circle costs one bit per gained precision,
uniformly over the rational condition centres. -/
theorem pinnedAngularRefinement (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e y : PlanePoint) (u b : ℕ), u ≤ b →
      ‖e‖ = 1 →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y b b : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b : ℝ) +
          ((b-u : ℕ) : ℝ) + C * Real.logb 2 ((b : ℝ)+2) + C := by
  obtain ⟨Cp,hCp,hfp⟩ := angularChartRefinement A 1 (by norm_num)
  obtain ⟨Cm,hCm,hfm⟩ := angularChartRefinement A (-1) (by norm_num)
  let C := Cp+Cm
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro e y u b hub he
  have hL : 0 ≤ Real.logb 2 ((b : ℝ)+2) := by
    apply Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  by_cases h : 0 ≤ e 1
  · have ht := hfp e y u b hub he (by simpa using h)
    dsimp only [C]
    linarith only [ht, mul_nonneg hCm hL, hCm]
  · have ht := hfm e y u b hub he (by simpa using (neg_nonneg.mpr (le_of_not_ge h)))
    dsimp only [C]
    linarith only [ht, mul_nonneg hCp hL, hCp]

private theorem angularLogAbsorb (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ b : ℕ, R ≤ b →
      C*Real.logb 2 ((b : ℝ)+2)+C ≤ δ*(b : ℝ) := by
  let θ : ℝ := δ/(4*(C+1))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hlog : Real.logb (2 : ℝ) =o[atTop] id := Real.isLittleO_logb_id_atTop
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((isLittleO_iff.mp hlog) hθ)
  let R := max 2 (max ⌈r⌉₊ ⌈2*C/δ⌉₊)
  refine ⟨R, ?_⟩
  intro b hb
  have hB : (2 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (le_max_left 2 _).trans hb
  have hR : r ≤ (b : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
  have hδb : 2*C/δ ≤ (b : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hSmall := hr ((b : ℝ)+2) (by linarith only [hR])
  have hSmall' : Real.logb 2 ((b : ℝ)+2) ≤ θ*((b : ℝ)+2) := by
    have hp : 0 ≤ (b : ℝ)+2 := by linarith only [hB]
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hp] at hSmall
    exact (le_abs_self _).trans hSmall
  have hMul := mul_le_mul_of_nonneg_left hSmall' hC
  have hθδ : θ*C ≤ δ/4 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 4*(C+1) by positivity)).2
    nlinarith only [hδ]
  have hδb' := (div_le_iff₀ hδ).mp hδb
  have hCoeff := mul_le_mul_of_nonneg_right hθδ
    (show 0 ≤ (b : ℝ)+2 by linarith only [hB])
  have hTail := mul_le_mul_of_nonneg_left (show (b : ℝ)+2 ≤ 2*(b : ℝ) by linarith only [hB])
    (show 0 ≤ δ/4 by positivity)
  nlinarith only [hMul,hCoeff,hTail,hδb']

/-- Uniform mixed-scale lower half of C5. The threshold controls
the condition scale b, with no lower cutoff on the output scale u. -/
theorem pinnedConditionC5_mixed_lower {A : Set ℕ} {e y : PlanePoint}
    (hunit : ‖e‖ = 1) (hC5 : PinnedConditionC5 A e y) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ u b : ℕ, u ≤ b → R ≤ b →
      (u : ℝ) - δ * (b : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y u b : ℝ) := by
  intro δ hδ
  obtain ⟨C,hC,hf⟩ := pinnedAngularRefinement A
  obtain ⟨P,hP⟩ := hC5.lower (δ/2) (by positivity)
  obtain ⟨Q,hQ⟩ := angularLogAbsorb C (δ/2) hC (by positivity)
  refine ⟨max P Q, ?_⟩
  intro u b hub hb
  have h₁ := hP b ((le_max_left P Q).trans hb)
  have h₂ := hQ b ((le_max_right P Q).trans hb)
  have h₃ := hf e y u b hub hunit
  rw [Nat.cast_sub hub] at h₃
  linarith only [h₁,h₂,h₃]

end
end Kolmogorov.PointToSet
