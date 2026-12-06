/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalRecoveryAlgebra

/-!
# Slope recovery from a reciprocal continuation

Stable inversion and a finite dyadic correction produce a slope
description with logarithmic metadata. See Stull, arXiv:2102.00134,
Lemma 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem reciprocalRecovery_nat_lt_two_pow (n : ℕ) :
    n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

/-- A sufficiently large fixed threshold makes twice the
dyadic radius smaller than half the positive normalized
reciprocal. Stull (2022), Lemma 20, stable inversion. -/
theorem reciprocalRecovery_threshold
    (β : ℝ) (hβ : 0 < β) :
    ∃ T : ℕ,
      4 * dyadicRadius T < β := by
  obtain ⟨T, hT⟩ := exists_nat_gt (4 / β)
  have hpow : (T : ℝ) < (2 : ℝ) ^ T := by
    exact_mod_cast reciprocalRecovery_nat_lt_two_pow T
  have hlarge : (4 : ℝ) / β < (2 : ℝ) ^ T :=
    hT.trans hpow
  have hscaled : 4 < β * (2 : ℝ) ^ T := by
    have hh := (div_lt_iff₀ hβ).mp hlarge
    nlinarith only [hh]
  refine ⟨T, ?_⟩
  have hp : 0 < (2 : ℝ) ^ T := by positivity
  have hh : dyadicRadius T = 1 / (2 : ℝ) ^ T := by
    simp [dyadicRadius, inv_pow]
  rw [hh]
  have hquot : (4 : ℝ) / (2 : ℝ) ^ T < β :=
    (div_lt_iff₀ hp).mpr hscaled
  simpa only [one_div, div_eq_mul_inv, one_mul] using hquot

/-- Finitely many precision levels allow a fixed rational
approximation to an arbitrary real slope.
Stull (2022), Lemma 20, finite exceptional precisions. -/
theorem reciprocalRecovery_rational_small (a : ℝ) (T : ℕ) :
    ∃ q : ℚ,
      |(q : ℝ) - a| < dyadicRadius T := by
  have hr : 0 < dyadicRadius T := dyadicRadius_pos T
  obtain ⟨q, hleft, hright⟩ :=
    exists_rat_btwn
      (show a - dyadicRadius T < a + dyadicRadius T by
        linarith only [hr])
  refine ⟨q, abs_lt.mpr ?_⟩
  constructor <;> linarith only [hleft, hright]

/-- A dyadic reciprocal multiplier is an ordinary rational
constant that can be built into a finite decoder.
Stull (2022), Lemma 20, signed normalization. -/
theorem reciprocalRecovery_rational_multiplier
    (lam : ℝ)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    ∃ lamQ : ℚ, (lamQ : ℝ) = lam := by
  obtain ⟨e, k, hlam⟩ := hDyadic
  refine ⟨(e : ℚ) * ((2 : ℚ) ^ k)⁻¹, ?_⟩
  rw [hlam]
  push_cast
  rfl

/-- The rational reciprocal estimate has an error bounded by
a fixed multiple of one output dyadic grid cell. The bound is
uniform in the rational condition, prefix, shift, and output
precision, while the constants depend only on the fixed line.
Stull (2022), Lemma 20(1), stable reciprocal inversion. -/
theorem reciprocalSlopeEstimate_near
    (a β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (lamQ : ℚ) (hlam : (lamQ : ℝ) = a * β) :
    ∃ (aSmall : ℚ) (threshold : ℕ) (B : ℝ),
      0 ≤ B ∧
      ∀ (q : ℚ) (shift bits : ℕ) (J : ℤ),
        (|(q : ℝ) * (2 : ℝ) ^ shift -
            ((J : ℝ) + β)| <
          2 * dyadicRadius bits) →
        ∃ e : ℕ, e < 7 ∧
          |((reciprocalSlopeEstimate lamQ aSmall threshold
              q shift bits e : ℚ) : ℝ) - a| ≤
            B * dyadicRadius bits := by
  obtain ⟨T, hT⟩ := reciprocalRecovery_threshold β hβ.1
  obtain ⟨qSmall, hSmall⟩ :=
    reciprocalRecovery_rational_small a T
  let B : ℝ := 4 * |a| / β + 2
  have hB : 0 ≤ B := by
    have hquot : 0 ≤ 4 * |a| / β :=
      div_nonneg (by positivity) hβ.1.le
    dsimp only [B]
    linarith only [hquot]
  refine ⟨qSmall, T, B, hB, ?_⟩
  intro q shift bits J hq
  have hrad : 0 < dyadicRadius bits :=
    dyadicRadius_pos bits
  have hradOne : dyadicRadius bits ≤ 1 := by
    simpa only [dyadicRadius, pow_zero] using
      dyadicRadius_antitone (Nat.zero_le bits)
  let qscaled : ℚ := q * (2 : ℚ) ^ shift
  have hscaled : (qscaled : ℝ) =
      (q : ℝ) * (2 : ℝ) ^ shift := by
    dsimp only [qscaled]
    push_cast
    rfl
  have hnear :
      |(qscaled : ℝ) - ((J : ℝ) + β)| <
        2 * dyadicRadius bits := by
    simpa only [hscaled] using hq
  obtain ⟨e, he, hfrac⟩ :=
    reciprocalRationalFraction_nearby β hβ qscaled J
      (2 * dyadicRadius bits) (by positivity)
      (by nlinarith only [hradOne]) hnear
  refine ⟨e, he, ?_⟩
  by_cases hshort : bits < T
  · have hradT : dyadicRadius T ≤ dyadicRadius bits :=
      dyadicRadius_antitone (by omega)
    have hSmall' :
        |((qSmall : ℚ) : ℝ) - a| ≤ B * dyadicRadius bits := by
      have hmult : dyadicRadius bits ≤ B * dyadicRadius bits := by
        apply le_mul_of_one_le_left hrad.le
        dsimp only [B]
        have hpos : 0 ≤ 4 * |a| / β :=
          div_nonneg (by positivity) hβ.1.le
        linarith only [hpos]
      exact hSmall.le.trans (hradT.trans hmult)
    simpa only [reciprocalSlopeEstimate, ite_eq_left hshort] using hSmall'
  · have hbig : T ≤ bits := Nat.le_of_not_gt hshort
    have hradT : dyadicRadius bits ≤ dyadicRadius T :=
      dyadicRadius_antitone hbig
    have hβgap :
        2 * dyadicRadius bits < β / 2 := by
      have hh := hT
      nlinarith only [hradT, hh]
    let u : ℚ :=
      reciprocalScaledFraction q shift + (e : ℚ) - 3
    have huNear :
        |(u : ℝ) - β| < 2 * dyadicRadius bits := by
      simpa [u, reciprocalScaledFraction, qscaled,
        Rat.cast_add, Rat.cast_sub, add_sub_assoc] using hfrac
    have huPositive : 0 < (u : ℝ) := by
      obtain ⟨hleft, _⟩ := abs_lt.mp huNear
      linarith only [hleft, hβgap, hβ.1]
    have huNonzero : u ≠ 0 := by
      intro hz
      simp only [hz, Rat.cast_zero] at huPositive
      exact (lt_irrefl 0 huPositive).elim
    have hinverse :
        (((lamQ / u : ℚ) : ℝ) - a) * (u : ℝ) =
          a * (β - (u : ℝ)) := by
      have huNonzeroR : (u : ℝ) ≠ 0 := by
        exact_mod_cast huNonzero
      push_cast
      rw [hlam]
      field_simp [huNonzeroR]
    have herror :
        |(((lamQ / u : ℚ) : ℝ) - a)| * (u : ℝ) =
          |a| * |β - (u : ℝ)| := by
      have hh := congrArg abs hinverse
      rw [abs_mul, abs_mul, abs_of_pos huPositive] at hh
      exact hh
    have hβhalf : β / 2 < (u : ℝ) := by
      have hh := abs_lt.mp huNear
      linarith only [hh.1, hβgap]
    have hScaled :
        |(((lamQ / u : ℚ) : ℝ) - a)| ≤
          B * dyadicRadius bits := by
      have habs :
          |a| * |β - (u : ℝ)| ≤
            2 * |a| * dyadicRadius bits := by
        have hh :=
          mul_le_mul_of_nonneg_left
            (by simpa only [abs_sub_comm] using huNear.le)
            (abs_nonneg a)
        nlinarith only [hh]
      have hBu : 2 * |a| ≤ B * (u : ℝ) := by
        have hh := mul_le_mul_of_nonneg_left hβhalf.le hB
        have hcalibration :
            B * (β / 2) = 2 * |a| + β := by
          dsimp only [B]
          field_simp [ne_of_gt hβ.1]
          ring
        linarith only [hh, hcalibration, hβ.1]
      have hbound :
          2 * |a| * dyadicRadius bits ≤
            B * dyadicRadius bits * (u : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hBu hrad.le
        nlinarith only [hh]
      have haux : |(((lamQ / u : ℚ) : ℝ) - a)| *
          (u : ℝ) ≤ B * dyadicRadius bits * (u : ℝ) := by
        rw [herror]
        exact habs.trans hbound
      exact (mul_le_mul_iff_of_pos_right huPositive).mp haux
    simp only [reciprocalSlopeEstimate, ite_eq_right hshort,
      u, huNonzero, ite_false]
    exact hScaled


/-- Correct a rational approximation by an integer number of
dyadic cells. The finite offset is the only remaining advice
after recovering a coarse slope or parameter estimate.
Stull (2022), Lemma 20; Lutz–Lutz (2018), Appendix A. -/
def reciprocalDyadicCorrection
    (q : ℚ) (t c K e : ℕ) : ℚ :=
  q + ((e : ℚ) - (K : ℚ)) * ((2 : ℚ) ^ (t + c))⁻¹

/-- A bounded rational dyadic correction is computable
uniformly in its rational argument and precision.
Lutz–Lutz (2018), Appendix A, finite rational advice. -/
theorem reciprocalDyadicCorrection_computable
    (c K : ℕ) :
    Computable (fun z : (ℚ × ℕ) × ℕ =>
      reciprocalDyadicCorrection z.1.1 z.1.2 c K z.2) := by
  have houter : Computable (@Prod.fst (ℚ × ℕ) ℕ) :=
    Computable.fst
  have hq : Computable (fun z : (ℚ × ℕ) × ℕ => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℚ ℕ)).comp houter
    exact h
  have ht : Computable (fun z : (ℚ × ℕ) × ℕ => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℚ ℕ)).comp houter
    exact h
  have he : Computable (fun z : (ℚ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have heRat : Computable (fun z : (ℚ × ℕ) × ℕ =>
      (z.2 : ℚ)) := by
    have h := computable_nat_to_rat.comp he
    exact h
  have heSigned : Computable (fun z : (ℚ × ℕ) × ℕ =>
      (z.2 : ℚ) - K) := by
    have h := computable₂_ratSub.comp heRat
      (Computable.const (K : ℚ))
    exact h
  have hscale : Computable (fun z : (ℚ × ℕ) × ℕ =>
      ((2 : ℚ) ^ (z.1.2 + c))⁻¹) := by
    have hadd := (Primrec.nat_add.to_comp).comp ht
      (Computable.const c)
    have h := computable_rational_dyadic_unit.comp hadd
    exact h
  have hmul : Computable (fun z : (ℚ × ℕ) × ℕ =>
      ((z.2 : ℚ) - K) * ((2 : ℚ) ^ (z.1.2 + c))⁻¹) := by
    have h := computable₂_ratMul.comp heSigned hscale
    exact h
  have h := computable₂_ratAdd.comp hq hmul
  exact h.of_eq (fun _ => rfl)

/-- If the coarse rational error is at most B dyadic cells,
one of 2K+1 signed corrections at precision t+c is
strictly within one finer cell, provided K is chosen above
B·2^c+2. Stull (2022), Lemma 20, finite neighbor choice. -/
theorem reciprocalDyadicCorrection_exists
    (z : ℝ) (q : ℚ) (t c K : ℕ) (B : ℝ)
    (_hB : 0 ≤ B)
    (hK : B * (2 : ℝ) ^ c + 2 ≤ (K : ℝ))
    (hnear : |(q : ℝ) - z| ≤ B * dyadicRadius t) :
    ∃ e : ℕ, e < 2 * K + 1 ∧
      dist ((reciprocalDyadicCorrection q t c K e : ℚ) : ℝ) z <
        dyadicRadius (t + c) := by
  let R : ℝ := (2 : ℝ) ^ (t + c)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRne : R ≠ 0 := ne_of_gt hR
  have hscale :
      dyadicRadius t * R = (2 : ℝ) ^ c := by
    have hunit : dyadicRadius t * (2 : ℝ) ^ t = 1 := by
      simp only [dyadicRadius, ← mul_pow]
      norm_num
    dsimp only [R]
    rw [pow_add]
    calc
      dyadicRadius t * ((2 : ℝ) ^ t * (2 : ℝ) ^ c) =
          (dyadicRadius t * (2 : ℝ) ^ t) * (2 : ℝ) ^ c := by ring
      _ = (2 : ℝ) ^ c := by rw [hunit, one_mul]
  have hnearScaled :
      |(z - (q : ℝ)) * R| ≤ B * (2 : ℝ) ^ c := by
    rw [abs_mul, abs_of_pos hR, abs_sub_comm]
    have hh := mul_le_mul_of_nonneg_right hnear hR.le
    simpa only [mul_assoc, hscale] using hh
  let u : ℝ := (z - (q : ℝ)) * R
  let j : ℤ := ⌊u⌋
  have hjLow : (j : ℝ) ≤ u := by
    dsimp only [j]
    exact Int.floor_le u
  have hjHigh : u < (j : ℝ) + 1 := by
    dsimp only [j]
    exact Int.lt_floor_add_one u
  have hscaleRange : -(K : ℝ) < u ∧ u < (K : ℝ) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hnearScaled
    have hh : B * (2 : ℝ) ^ c + 2 ≤ (K : ℝ) := hK
    constructor <;> linarith only [hl, hr, hh]
  have hjBoundLow : -(K : ℤ) ≤ j := by
    have hh : (-(K : ℤ) : ℝ) < (j : ℝ) + 1 := by
      exact lt_trans hscaleRange.1 hjHigh
    have hi : -(K : ℤ) < j + 1 := by
      exact_mod_cast hh
    omega
  have hjBoundHigh : j ≤ (K : ℤ) := by
    have hh : (j : ℝ) < (K : ℝ) :=
      hjLow.trans_lt hscaleRange.2
    have hi : j < (K : ℤ) := by exact_mod_cast hh
    omega
  let e : ℕ := (j + (K : ℤ)).toNat
  have heNonneg : 0 ≤ j + (K : ℤ) := by omega
  have heCast : (e : ℤ) = j + (K : ℤ) :=
    Int.toNat_of_nonneg heNonneg
  have heBound : e < 2 * K + 1 := by omega
  refine ⟨e, heBound, ?_⟩
  have heReal :
      (e : ℝ) - (K : ℝ) = (j : ℝ) := by
    exact_mod_cast (by omega :
      (e : ℤ) - (K : ℤ) = j)
  have hvalue :
      ((reciprocalDyadicCorrection q t c K e : ℚ) : ℝ) =
        (q : ℝ) + (j : ℝ) / R := by
    dsimp only [reciprocalDyadicCorrection, R]
    push_cast
    rw [heReal]
    simp only [div_eq_mul_inv]
  have herror :
      0 ≤ z - ((reciprocalDyadicCorrection q t c K e : ℚ) : ℝ) ∧
        z - ((reciprocalDyadicCorrection q t c K e : ℚ) : ℝ) <
          dyadicRadius (t + c) := by
    have hdiv : dyadicRadius (t + c) = 1 / R := by
      simp [dyadicRadius, R, inv_pow]
    have hlo : 0 ≤ u - (j : ℝ) := by
      linarith only [hjLow]
    have hhi : u - (j : ℝ) < 1 := by
      linarith only [hjHigh]
    have hquot :
        z - ((q : ℝ) + (j : ℝ) / R) =
          (u - (j : ℝ)) / R := by
      dsimp only [u]
      field_simp [hRne]
      ring
    rw [hvalue, hquot, hdiv]
    constructor
    · exact div_nonneg hlo hR.le
    · have hquotLess : (u - (j : ℝ)) / R < (1 : ℝ) / R :=
        (div_lt_div_iff_of_pos_right hR).mpr hhi
      simpa only [one_div] using hquotLess
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg herror.1]
  exact herror.2

/-- A one-dimensional rational corrected at t+1 precision is
strictly inside the coarser dyadic radius at t.
Stull (2022), Lemma 20(1), strict center selection. -/
theorem reciprocalDyadicCorrection_one_dimension
    (a : ℝ) (q : ℚ) (t K : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hK : B * 2 + 2 ≤ (K : ℝ))
    (hnear : |(q : ℝ) - a| ≤ B * dyadicRadius t) :
    ∃ e < 2 * K + 1,
      dist (rationalEuclideanPoint
        (fun _ : Fin 1 => reciprocalDyadicCorrection q t 1 K e))
        (euclideanOne a) < dyadicRadius t := by
  obtain ⟨e, he, hdist⟩ :=
    reciprocalDyadicCorrection_exists a q t 1 K B hB
      (by simpa only [pow_one] using hK) hnear
  refine ⟨e, he, ?_⟩
  have heq :
      rationalEuclideanPoint
        (fun _ : Fin 1 => reciprocalDyadicCorrection q t 1 K e) =
      euclideanOne
        ((reciprocalDyadicCorrection q t 1 K e : ℚ) : ℝ) := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [heq]
  have hmetric :
      dist (euclideanOne
        ((reciprocalDyadicCorrection q t 1 K e : ℚ) : ℝ))
        (euclideanOne a) =
        dist ((reciprocalDyadicCorrection q t 1 K e : ℚ) : ℝ) a := by
    rw [EuclideanSpace.dist_eq]
    simp [euclideanOne]
  rw [hmetric]
  have hh : dyadicRadius (t + 1) ≤ dyadicRadius t :=
    dyadicRadius_antitone (by omega)
  exact hdist.trans_le hh


/-- A fixed rational reciprocal and a fixed low-precision
slope approximation define a rational slope center from
a condition code, packed scales, and finite neighbor advice.
Stull (2022), Lemma 20(1), output reconstruction. -/
def reciprocalSlopeRecoveryCode
    (lamQ aSmall : ℚ) (threshold K : ℕ)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let p : ℚ := rationalEuclideanVectorDecode 1 z.1.1.1 0
  let H : ℕ := (Nat.unpair z.1.2).1
  let n : ℕ := (Nat.unpair z.1.2).2
  let e : ℕ := (Nat.unpair z.2).1
  let h : ℕ := (Nat.unpair z.2).2
  let q : ℚ :=
    reciprocalSlopeEstimate lamQ aSmall threshold
      p (H - n) n e
  rationalEuclideanVectorCode 1
    (fun _ : Fin 1 => reciprocalDyadicCorrection q n 1 K h)

/-- The rational slope recovery code is computable from the
rational condition, packed precision parameters, and a bounded
advice integer. Stull (2022), Lemma 20(1). -/
theorem reciprocalSlopeRecoveryCode_computable
    (lamQ aSmall : ℚ) (threshold K : ℕ) :
    Computable (reciprocalSlopeRecoveryCode lamQ aSmall threshold K) := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have houter : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hinner :
      Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp houter
    exact h
  have hword : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hinner
    exact h
  have hprec : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp houter
    exact h
  have hlast : Computable (fun z : T => z.2) :=
    Computable.snd
  have hdecode :
      Computable (fun z : T =>
        rationalEuclideanVectorDecode 1 z.1.1.1) := by
    have h := (rationalEuclideanVectorDecode_computable 1).comp hword
    exact h
  have hp : Computable (fun z : T =>
      rationalEuclideanVectorDecode 1 z.1.1.1 0) := by
    have h := Computable.fin_app.comp hdecode
      (Computable.const (0 : Fin 1))
    exact h
  have hscales : Computable (fun z : T => Nat.unpair z.1.2) := by
    have h := Primrec.unpair.to_comp.comp hprec
    exact h
  have hH : Computable (fun z : T =>
      (Nat.unpair z.1.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hscales
    exact h
  have hn : Computable (fun z : T =>
      (Nat.unpair z.1.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hscales
    exact h
  have hshift : Computable (fun z : T =>
      (Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2) := by
    have h := Primrec.nat_sub.to_comp.comp hH hn
    exact h
  have hadvice : Computable (fun z : T => Nat.unpair z.2) := by
    have h := Primrec.unpair.to_comp.comp hlast
    exact h
  have he : Computable (fun z : T =>
      (Nat.unpair z.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hadvice
    exact h
  have hf : Computable (fun z : T =>
      (Nat.unpair z.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hadvice
    exact h
  have hSlope :
      Computable (fun z : T =>
        reciprocalSlopeEstimate lamQ aSmall threshold
          (rationalEuclideanVectorDecode 1 z.1.1.1 0)
          ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
          (Nat.unpair z.1.2).2
          (Nat.unpair z.2).1) := by
    have hargs := ((hp.pair hshift).pair hn).pair he
    have h := (reciprocalSlopeEstimate_computable
      lamQ aSmall threshold).comp hargs
    exact h
  have hcorrect :
      Computable (fun z : T =>
        reciprocalDyadicCorrection
          (reciprocalSlopeEstimate lamQ aSmall threshold
            (rationalEuclideanVectorDecode 1 z.1.1.1 0)
            ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
            (Nat.unpair z.1.2).2 (Nat.unpair z.2).1)
          (Nat.unpair z.1.2).2 1 K (Nat.unpair z.2).2) := by
    have hargs := (hSlope.pair hn).pair hf
    have h := (reciprocalDyadicCorrection_computable 1 K).comp hargs
    exact h
  have hv :
      Computable (fun z : T =>
        (fun _ : Fin 1 =>
          reciprocalDyadicCorrection
            (reciprocalSlopeEstimate lamQ aSmall threshold
              (rationalEuclideanVectorDecode 1 z.1.1.1 0)
              ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
              (Nat.unpair z.1.2).2 (Nat.unpair z.2).1)
            (Nat.unpair z.1.2).2 1 K (Nat.unpair z.2).2)) := by
    apply computable_rational_coordinates
    intro j
    exact hcorrect
  have h := (rationalEuclideanVectorCode_computable 1).comp hv
  exact h.of_eq (fun _ => rfl)

/-- Two integers bounded by H can be encoded by a single
natural whose binary logarithm is at most two times the
binary logarithm of H+2.
Stull (2022), Lemma 20, scale metadata. -/
theorem reciprocalRecovery_pair_log_bound
    (H n : ℕ) (hn : n ≤ H) :
    Real.logb 2 ((Nat.pair H n : ℝ) + 2) ≤
      2 * Real.logb 2 ((H : ℝ) + 2) := by
  have hpair := Nat.pair_lt_max_add_one_sq H n
  have hmax : max H n = H := max_eq_left hn
  rw [hmax] at hpair
  have hgap : (H + 1) ^ 2 + 1 ≤ (H + 2) ^ 2 := by
    nlinarith only [Nat.zero_le H]
  have hbound : Nat.pair H n + 2 ≤ (H + 2) ^ 2 := by
    omega
  have hcast :
      (Nat.pair H n : ℝ) + 2 ≤ ((H : ℝ) + 2) ^ 2 := by
    exact_mod_cast hbound
  calc
    Real.logb 2 ((Nat.pair H n : ℝ) + 2) ≤
        Real.logb 2 (((H : ℝ) + 2) ^ 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hcast
    _ = 2 * Real.logb 2 ((H : ℝ) + 2) := by
      rw [Real.logb_pow]
      ring


/-- An H-precision condition on the continued abscissa
determines a slope at output precision n with only
logarithmic metadata and bounded neighboring-grid ambiguity.
Stull (2022), Lemma 20(1). -/
theorem reciprocalContinuation_slope_recovery
    (a β lam : ℝ) (_ha : a ≠ 0)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ)^k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : BitString) (H m n : ℕ),
        n ≤ m → m ≤ H → w.length = H - m →
        (conditionalPrecisionComplexityNat 1 1
          (by decide) (by decide) ∅
          (euclideanOne a)
          (euclideanOne
            (reciprocalContinuationAbscissa β w H n))
          n H : ℝ) ≤
          C * Real.logb 2 ((H : ℝ) + 2) + C := by
  obtain ⟨lamQ, hlamQ⟩ :=
    reciprocalRecovery_rational_multiplier lam hDyadic
  have hlamQ' : (lamQ : ℝ) = a * β := by
    rw [hlamQ, ← hlam]
  obtain ⟨aSmall, threshold, B, hB, hNear⟩ :=
    reciprocalSlopeEstimate_near a β hβ lamQ hlamQ'
  let K : ℕ := Nat.ceil (B * 2 + 2)
  have hK : B * 2 + 2 ≤ (K : ℝ) :=
    Nat.le_ceil _
  let adviceBound : ℕ := (max 7 (2 * K + 1)) ^ 2
  obtain ⟨cRec, hcRec, hRec⟩ :=
    conditionalPrecisionComplexityNat_le_of_reconstruction
      ∅ 1 1 (by decide) (by decide)
      (reciprocalSlopeRecoveryCode lamQ aSmall threshold K)
      (reciprocalSlopeRecoveryCode_computable lamQ aSmall threshold K)
      adviceBound
  let C : ℝ := 2 * cRec + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro w H m n hn hm hw
  let x : ℝ := reciprocalContinuationAbscissa β w H n
  let metadata : ℕ := Nat.pair H n
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hReconstruct :
      ∀ j : ℕ,
        dist ((euclideanPresentation 1).ι j) (euclideanOne x) <
          dyadicRadius H →
        ∃ index < adviceBound, ∃ q : Fin 1 → ℚ,
          reciprocalSlopeRecoveryCode lamQ aSmall threshold K
            (((natBits (euclideanCanonicalIndex 1 j), []), metadata), index) =
              rationalEuclideanVectorCode 1 q ∧
          dist (rationalEuclideanPoint q) (euclideanOne a) <
            dyadicRadius n := by
    intro j hj
    let p : Fin 1 → ℚ :=
      (@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hp :
        dist (rationalEuclideanPoint p) (euclideanOne x) <
          dyadicRadius H := by
      simpa only [p, euclideanPresentation_center_rationalVector]
        using hj
    have hp0 :
        dist (p 0 : ℝ) x < dyadicRadius H := by
      have hh := euclidean_coordinate_dist_le
        (rationalEuclideanPoint p) (euclideanOne x) (0 : Fin 1)
      simpa only [rationalEuclideanPoint_apply, euclideanOne] using
        hh.trans_lt hp
    let J : ℤ :=
      (Kolmogorov.bitsNum w : ℤ) * (2 : ℤ) ^ (m - n)
    have hscaled :
        |(p 0 : ℝ) * (2 : ℝ) ^ (H - n) -
            ((J : ℝ) + β)| < 2 * dyadicRadius n := by
      simpa only [J, x] using
        reciprocalRecovery_slope_condition β hβ w H m n
          hn hm hw (p 0) hp0
    obtain ⟨e, he, hSlope⟩ :=
      hNear (p 0) (H - n) n J hscaled
    let qSlope : ℚ :=
      reciprocalSlopeEstimate lamQ aSmall threshold
        (p 0) (H - n) n e
    obtain ⟨f, hf, hCorrect⟩ :=
      reciprocalDyadicCorrection_one_dimension
        a qSlope n K B hB hK
        (by simpa only [qSlope] using hSlope)
    let q : Fin 1 → ℚ :=
      fun _ : Fin 1 => reciprocalDyadicCorrection qSlope n 1 K f
    have hBound : Nat.pair e f < adviceBound := by
      have hmax :
          max e f + 1 ≤ max 7 (2 * K + 1) := by
        omega
      have hh := Nat.pair_lt_max_add_one_sq e f
      exact hh.trans_le (Nat.pow_le_pow_left hmax 2)
    refine ⟨Nat.pair e f, hBound, q, ?_, ?_⟩
    · have hword :
          natBits (euclideanCanonicalIndex 1 j) =
            rationalEuclideanVectorCode 1 p := by
        rfl
      simp only [reciprocalSlopeRecoveryCode,
        metadata, Nat.unpair_pair, hword,
        rationalEuclideanVectorDecode_code, q, qSlope]
    · simpa only [q, qSlope] using hCorrect
  have hCost :=
    hRec (euclideanOne a) (euclideanOne x)
      ([] : BitString) metadata n H hReconstruct
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith only [hH]
  have hPair :
      Real.logb 2 ((metadata : ℝ) + 2) ≤ 2 * L := by
    simpa only [metadata, L] using
      reciprocalRecovery_pair_log_bound H n (hn.trans hm)
  have hPairScaled :=
    mul_le_mul_of_nonneg_left hPair hcRec
  have hTwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hRaw :
      (conditionalPrecisionComplexityNat 1 1
        (by decide) (by decide) ∅
        (euclideanOne a) (euclideanOne x)
        n H : ℝ) ≤
          cRec * Real.logb 2 ((metadata : ℝ) + 2) +
          2 * cRec := by
    simp only [List.length_nil, Nat.cast_zero, zero_add,
      hTwo, mul_one] at hCost
    linarith only [hCost]
  have hCoeff : 2 * cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hCoeffScaled :=
    mul_le_mul_of_nonneg_right hCoeff hL
  change
    (conditionalPrecisionComplexityNat 1 1
      (by decide) (by decide) ∅
      (euclideanOne a) (euclideanOne x)
      n H : ℝ) ≤ C * L + C
  linarith only [hRaw, hPairScaled, hCoeffScaled, hCoeff]

end Kolmogorov.PointToSet
