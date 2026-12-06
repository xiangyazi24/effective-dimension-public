/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalBlocks
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Rational fractional parts and line conditions

Scaling a rational approximant and retaining its signed fractional part
recovers the copied reciprocal segment. The preceding prefix contributes
an integral offset. This is the finite arithmetic used in Stull,
arXiv:2102.00134, Lemma 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The fractional part of a rational number, computed from its
signed rational dyadic floor. Stull (2022), Lemma 20,
integer-prefix cancellation. -/
def reciprocalRationalFraction (q : ℚ) : ℚ :=
  q - (Rat.floor q : ℚ)

private theorem reciprocal_rat_floor_eq (q : ℚ) : Rat.floor q = ⌊q⌋ := rfl

/-- The rational fractional part is computable from the rational
input, without using an oracle for the line parameters.
Stull (2022), Lemma 20, finite reconstruction. -/
theorem reciprocalRationalFraction_computable :
    Computable reciprocalRationalFraction := by
  have hfloor : Computable (fun q : ℚ => rationalDyadicFloor q 0) := by
    have h := rationalDyadicFloor_computable.comp
      (Computable.id.pair (Computable.const 0))
    exact h
  have h := computable₂_ratSub.comp Computable.id hfloor
  exact h.of_eq (fun q => by
    simp only [id, rationalDyadicFloor, pow_zero, mul_one, div_one,
      reciprocalRationalFraction, reciprocal_rat_floor_eq])

/-- The signed rational fractional part lies in the half-open
unit interval. Stull (2022), Lemma 20, finite recovery. -/
theorem reciprocalRationalFraction_bounds (q : ℚ) :
    0 ≤ reciprocalRationalFraction q ∧
      reciprocalRationalFraction q < 1 := by
  unfold reciprocalRationalFraction
  rw [reciprocal_rat_floor_eq]
  constructor
  · exact sub_nonneg.mpr (Int.floor_le q)
  · have h := Int.lt_floor_add_one q
    linarith only [h]

/-- Integer translation does not change the rational fractional
part. Stull (2022), Lemma 20, integer-prefix cancellation. -/
theorem reciprocalRationalFraction_add_int
    (q : ℚ) (z : ℤ) :
    reciprocalRationalFraction (q + z) = reciprocalRationalFraction q := by
  unfold reciprocalRationalFraction
  rw [reciprocal_rat_floor_eq, reciprocal_rat_floor_eq, Int.floor_add_intCast]
  push_cast
  ring

/-- A short word of zeros followed by the reciprocal digits has
the finite copied numerator from the compiled continuation word.
Stull (2022), Lemma 20, exact rational suffix. -/
theorem reciprocalRecovery_suffix_value
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n : ℕ) (hn : n ≤ m) :
    Kolmogorov.bitsValue (reciprocalContinuationWord β m n) =
      (Nat.floor ((2 : ℝ) ^ n * β) : ℚ) /
        (2 : ℚ) ^ m :=
  reciprocalContinuationWord_value β hβ m n hn

/-- The finite reciprocal abscissa is in the half-open unit
interval. Stull (2022), Lemma 20, no-carry bound. -/
theorem reciprocalRecovery_abscissa_bounds
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hn : n ≤ m) (hm : m ≤ H)
    (w : BitString) (hw : w.length = H - m) :
    0 ≤ reciprocalContinuationAbscissa β w H n ∧
      reciprocalContinuationAbscissa β w H n < 1 :=
  reciprocalContinuationAbscissa_bounds β hβ m n H hn hm w hw


/-- A real approximation to an integer plus the normalized
reciprocal can be reduced to the rational fractional part
with one of seven uniformly bounded integer offsets.
Stull (2022), Lemma 20(1), neighbor ambiguity. -/
theorem reciprocalRationalFraction_nearby
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (q : ℚ) (J : ℤ) (eps : ℝ)
    (_heps : 0 < eps) (hepsTwo : eps ≤ 2)
    (hq : |(q : ℝ) - ((J : ℝ) + β)| < eps) :
    ∃ e : ℕ, e < 7 ∧
      |((reciprocalRationalFraction q : ℚ) : ℝ) +
          ((e : ℝ) - 3) - β| < eps := by
  let f : ℤ := ⌊q⌋
  have hfLow : (f : ℝ) ≤ (q : ℝ) := by
    dsimp only [f]
    exact_mod_cast Int.floor_le q
  have hfHigh : (q : ℝ) < (f : ℝ) + 1 := by
    dsimp only [f]
    exact_mod_cast Int.lt_floor_add_one q
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hq
  have hJLow : (J : ℝ) - 2 < (q : ℝ) := by
    linarith only [hlow, hβ.1, hepsTwo]
  have hJHigh : (q : ℝ) < (J : ℝ) + 3 := by
    linarith only [hhigh, hβ.2, hepsTwo]
  have hfBoundLow : J - 3 < f := by
    have hh : ((J - 3 : ℤ) : ℝ) < (f : ℝ) := by
      push_cast
      linarith only [hJLow, hfHigh]
    exact_mod_cast hh
  have hfBoundHigh : f < J + 3 := by
    have hh : (f : ℝ) < ((J + 3 : ℤ) : ℝ) := by
      push_cast
      linarith only [hJHigh, hfLow]
    exact_mod_cast hh
  let e : ℕ := (f - J + 3).toNat
  have he : 0 ≤ f - J + 3 := by omega
  have hecast : (e : ℤ) = f - J + 3 :=
    Int.toNat_of_nonneg he
  have hbound : e < 7 := by omega
  refine ⟨e, hbound, ?_⟩
  have hfrac :
      ((reciprocalRationalFraction q : ℚ) : ℝ) =
        (q : ℝ) - (f : ℝ) := by
    dsimp only [reciprocalRationalFraction]
    push_cast
    rfl
  have heReal : (e : ℝ) = (f : ℝ) - (J : ℝ) + 3 := by
    exact_mod_cast hecast
  have harg :
      ((reciprocalRationalFraction q : ℚ) : ℝ) +
          ((e : ℝ) - 3) - β =
        (q : ℝ) - ((J : ℝ) + β) := by
    rw [hfrac, heReal]
    ring
  rw [harg]
  exact hq

/-- The scaled rational fractional part is computable in the
scale and rational condition. Stull (2022), Lemma 20,
finite reciprocal decoding. -/
def reciprocalScaledFraction (q : ℚ) (shift : ℕ) : ℚ :=
  reciprocalRationalFraction (q * (2 : ℚ) ^ shift)

/-- A rational program calculates the scaled fractional part
without knowing the preceding binary word.
Stull (2022), Lemma 20, rational decoding. -/
theorem reciprocalScaledFraction_computable :
    Computable (fun z : ℚ × ℕ =>
      reciprocalScaledFraction z.1 z.2) := by
  have hq : Computable (@Prod.fst ℚ ℕ) := Computable.fst
  have hs : Computable (@Prod.snd ℚ ℕ) := Computable.snd
  have hpow : Computable (fun z : ℚ × ℕ =>
      (2 : ℚ) ^ z.2) := by
    have hnat : Computable (fun n : ℕ => 2 ^ n) := comp_pow
    have hnatZ : Computable (fun z : ℚ × ℕ => 2 ^ z.2) :=
      hnat.comp hs
    have h := computable_nat_to_rat.comp hnatZ
    exact h.of_eq (fun _ => by push_cast; rfl)
  have hmul : Computable (fun z : ℚ × ℕ =>
      z.1 * (2 : ℚ) ^ z.2) := by
    have hh := computable₂_ratMul.comp hq hpow
    exact hh
  have hh := reciprocalRationalFraction_computable.comp hmul
  exact hh

/-- Division by a variable rational is computable, including the
zero-denominator convention, by a positive-denominator
integer fraction with squared denominator numerator.
Stull (2022), Lemma 20, effective rational inversion. -/
theorem reciprocalRecovery_ratQuot_computable (lamQ : ℚ) :
    Computable (fun u : ℚ => lamQ / u) := by
  let N : ℚ → ℤ := fun u =>
    lamQ.num * (u.den : ℤ) * u.num
  let D : ℚ → ℕ := fun u =>
    lamQ.den * (max 1 u.num.natAbs) ^ 2
  have hn : Computable (fun u : ℚ => u.num) := computable_ratNum
  have hd : Computable (fun u : ℚ => u.den) := computable_ratDen
  have hcast : Computable (fun u : ℚ => (u.den : ℤ)) := by
    have h := ComputableReals.primrec_natCastInt.to_comp.comp hd
    exact h
  have hN : Computable N := by
    have hfirst := (Kolmogorov.primrec_intMul.to_comp).comp
      (Computable.const lamQ.num) hcast
    have h := (Kolmogorov.primrec_intMul.to_comp).comp hfirst hn
    exact h
  have habs : Computable (fun u : ℚ => u.num.natAbs) := by
    have h := ComputableReals.primrec_intNatAbs.to_comp.comp hn
    exact h
  have hmax : Computable (fun u : ℚ => max 1 u.num.natAbs) := by
    have h := Primrec.nat_max.to_comp.comp
      (Computable.const 1) habs
    exact h
  have hsquare : Computable (fun u : ℚ =>
      (max 1 u.num.natAbs) ^ 2) := by
    have h := Primrec.nat_mul.to_comp.comp hmax hmax
    exact h.of_eq (fun _ => by ring)
  have hD : Computable D := by
    have h := Primrec.nat_mul.to_comp.comp
      (Computable.const lamQ.den) hsquare
    exact h
  have hDpos (u : ℚ) : 0 < D u := by
    dsimp only [D]
    have hdPos : 0 < lamQ.den := lamQ.den_pos
    have hmaxPos : 0 < max 1 u.num.natAbs :=
      lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_left _ _)
    positivity
  apply computable_of_num_den hN hD hDpos
  intro u
  by_cases hu : u = 0
  · subst u
    simp [N, D]
  · have hnum : u.num ≠ 0 := by
      intro hz
      have hh : u = 0 := by
        calc
          u = (u.num : ℚ) / (u.den : ℚ) :=
            (Rat.num_div_den u).symm
          _ = 0 := by simp [hz]
      exact hu hh
    have habs : 1 ≤ u.num.natAbs := by
      have hn : u.num.natAbs ≠ 0 := by
        intro hz
        exact hnum (Int.natAbs_eq_zero.mp hz)
      omega
    have hmax : max 1 u.num.natAbs = u.num.natAbs :=
      max_eq_right habs
    have hsq :
        ((u.num.natAbs : ℕ) : ℚ) ^ 2 =
          (u.num : ℚ) ^ 2 := by
      have hh : ((u.num.natAbs : ℕ) : ℤ) ^ 2 =
          u.num ^ 2 := Int.natAbs_sq u.num
      have hhQ := congrArg (fun z : ℤ => (z : ℚ)) hh
      simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hhQ
    change lamQ / u =
      ((lamQ.num * (u.den : ℤ) * u.num : ℤ) : ℚ) /
        ((lamQ.den * (max 1 u.num.natAbs) ^ 2 : ℕ) : ℚ)
    rw [hmax]
    push_cast
    rw [hsq]
    have hden : (u.num : ℚ) ≠ 0 := by exact_mod_cast hnum
    have huDen : (u.den : ℚ) ≠ 0 := by positivity
    have hlDen : (lamQ.den : ℚ) ≠ 0 := by positivity
    calc
      lamQ / u =
          ((lamQ.num : ℚ) / (lamQ.den : ℚ)) /
            ((u.num : ℚ) / (u.den : ℚ)) := by
              rw [Rat.num_div_den lamQ, Rat.num_div_den u]
      _ =
          ((lamQ.num : ℚ) * (u.den : ℚ) * (u.num : ℚ)) /
            ((lamQ.den : ℚ) * (u.num : ℚ) ^ 2) := by
              field_simp [hden, huDen, hlDen]

/-- The finite rational reciprocal estimate uses the fixed
dyadic numerator and a bounded offset to the fractional part.
Stull (2022), Lemma 20, finite slope estimate. -/
def reciprocalSlopeEstimate
    (lamQ aSmall : ℚ) (threshold : ℕ)
    (q : ℚ) (shift bits e : ℕ) : ℚ :=
  if bits < threshold then aSmall
  else
    let u : ℚ := reciprocalScaledFraction q shift + (e : ℚ) - 3
    if u = 0 then aSmall else lamQ / u

/-- A fixed dyadic reciprocal multiplier and a fixed rational
small-scale approximation yield a computable slope estimate.
Stull (2022), Lemma 20(1), rational recovery. -/
theorem reciprocalSlopeEstimate_computable
    (lamQ aSmall : ℚ) (threshold : ℕ) :
    Computable
      (fun z : ((ℚ × ℕ) × ℕ) × ℕ =>
        reciprocalSlopeEstimate lamQ aSmall threshold
          z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let T := ((ℚ × ℕ) × ℕ) × ℕ
  have houter : Computable (@Prod.fst ((ℚ × ℕ) × ℕ) ℕ) :=
    Computable.fst
  have hcenter : Computable (@Prod.fst (ℚ × ℕ) ℕ) :=
    Computable.fst
  have hx : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℚ ℕ)).comp (hcenter.comp houter)
    exact h
  have hshift : Computable (fun z : T => z.1.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℚ ℕ)).comp (hcenter.comp houter)
    exact h
  have hbits : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (ℚ × ℕ) ℕ)).comp houter
    exact h
  have he : Computable (fun z : T => z.2) := Computable.snd
  have hsmall : Computable (fun z : T =>
      decide (z.1.2 < threshold)) := by
    have h := (PrimrecRel.decide Primrec.nat_lt).to_comp.comp
      hbits (Computable.const threshold)
    exact h
  have hf : Computable (fun z : T =>
      reciprocalScaledFraction z.1.1.1 z.1.1.2) := by
    have h := reciprocalScaledFraction_computable.comp
      (hx.pair hshift)
    exact h
  have heRat : Computable (fun z : T => (z.2 : ℚ)) := by
    have h := computable_nat_to_rat.comp he
    exact h
  have hu : Computable (fun z : T =>
      reciprocalScaledFraction z.1.1.1 z.1.1.2 + (z.2 : ℚ) - 3) := by
    have h0 := computable₂_ratAdd.comp hf heRat
    have h := computable₂_ratSub.comp h0 (Computable.const 3)
    exact h
  have hzero : Computable (fun z : T =>
      decide (reciprocalScaledFraction z.1.1.1 z.1.1.2 +
        (z.2 : ℚ) - 3 = 0)) := by
    have h := (PrimrecRel.decide (Primrec.eq (α := ℚ))).to_comp.comp
      hu (Computable.const 0)
    exact h
  have hquot : Computable (fun z : T =>
      lamQ / (reciprocalScaledFraction z.1.1.1 z.1.1.2 +
        (z.2 : ℚ) - 3)) := by
    have h := (reciprocalRecovery_ratQuot_computable lamQ).comp hu
    exact h
  have hinner : Computable (fun z : T =>
      bif decide (reciprocalScaledFraction z.1.1.1 z.1.1.2 +
          (z.2 : ℚ) - 3 = 0) then
        aSmall else
        lamQ / (reciprocalScaledFraction z.1.1.1 z.1.1.2 +
          (z.2 : ℚ) - 3)) := by
    exact Computable.cond hzero (Computable.const aSmall) hquot
  have hinnerIf : Computable (fun z : T =>
      if reciprocalScaledFraction z.1.1.1 z.1.1.2 +
          (z.2 : ℚ) - 3 = 0 then
        aSmall else
        lamQ / (reciprocalScaledFraction z.1.1.1 z.1.1.2 +
          (z.2 : ℚ) - 3)) := by
    apply hinner.of_eq
    intro z
    by_cases hz : reciprocalScaledFraction z.1.1.1 z.1.1.2 +
        (z.2 : ℚ) - 3 = 0 <;> simp [hz]
  have h := Computable.cond hsmall (Computable.const aSmall) hinnerIf
  apply h.of_eq
  intro z
  dsimp only [reciprocalSlopeEstimate]
  by_cases hb : z.1.2 < threshold <;> simp [hb]


/-- The dyadic multiplier converts one H-grid cell to one
n-grid cell. Stull (2022), Lemma 20(1), scale identity. -/
theorem reciprocalRecovery_radius_scale
    (H n : ℕ) (hn : n ≤ H) :
    dyadicRadius H * (2 : ℝ) ^ (H - n) =
      dyadicRadius n := by
  have hsum : H = (H - n) + n := by omega
  have hP : (2 : ℝ) ^ (H - n) ≠ 0 := by positivity
  simp only [dyadicRadius, inv_pow]
  conv_lhs => rw [hsum, pow_add]
  field_simp [hP]
  congr 1
  omega

/-- Scaling a preceding width-(H−m) word by 2^(H−n)
produces an integer multiple of 2^(m−n).
Stull (2022), Lemma 20(1), unknown-prefix cancellation. -/
theorem reciprocalRecovery_prefix_integer
    (w : BitString) (H m n : ℕ)
    (hn : n ≤ m) (hm : m ≤ H)
    (hw : w.length = H - m) :
    ((Kolmogorov.bitsValue w : ℚ) : ℝ) *
        (2 : ℝ) ^ (H - n) =
      (Kolmogorov.bitsNum w : ℝ) * (2 : ℝ) ^ (m - n) := by
  have hsplit : H - n = (H - m) + (m - n) := by omega
  have hP : (2 : ℝ) ^ (H - m) ≠ 0 := by positivity
  have hword :
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) =
        (Kolmogorov.bitsNum w : ℝ) / (2 : ℝ) ^ (H - m) := by
    simp only [Kolmogorov.bitsValue, hw]
    push_cast
    ring
  rw [hword, hsplit, pow_add]
  field_simp [hP]

/-- At condition precision H, scaling the rational abscissa
by 2^(H−n) produces the normalized reciprocal within two
n-grid cells of an integer. The finite prefix is unknown
but contributes only that integer.
Stull (2022), Lemma 20(1), rational-condition geometry. -/
theorem reciprocalRecovery_slope_condition
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (w : BitString) (H m n : ℕ)
    (hn : n ≤ m) (hm : m ≤ H)
    (hw : w.length = H - m)
    (q : ℚ)
    (hq : dist (q : ℝ)
      (reciprocalContinuationAbscissa β w H n) <
        dyadicRadius H) :
    let J : ℤ :=
      (Kolmogorov.bitsNum w : ℤ) * (2 : ℤ) ^ (m - n)
    |((q : ℝ) * (2 : ℝ) ^ (H - n)) -
        ((J : ℝ) + β)| <
      2 * dyadicRadius n := by
  dsimp only
  let x : ℝ := reciprocalContinuationAbscissa β w H n
  let J : ℤ := (Kolmogorov.bitsNum w : ℤ) * (2 : ℤ) ^ (m - n)
  have hJ :
      (J : ℝ) =
        (Kolmogorov.bitsNum w : ℝ) * (2 : ℝ) ^ (m - n) := by
    dsimp only [J]
    norm_cast
  have hprefix :
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) *
          (2 : ℝ) ^ (H - n) = (J : ℝ) := by
    rw [reciprocalRecovery_prefix_integer w H m n hn hm hw]
    exact hJ.symm
  have hscale :
      dyadicRadius H * (2 : ℝ) ^ (H - n) =
        dyadicRadius n :=
    reciprocalRecovery_radius_scale H n (by omega)
  obtain ⟨_, hfloorLow, hfloorHigh⟩ :=
    reciprocalContinuation_precision β hβ m n H
      hn hm w hw
  have hpow : 0 < (2 : ℝ) ^ (H - n) := by positivity
  have hclose :
      |(q : ℝ) - x| < dyadicRadius H := by
    simpa only [Real.dist_eq] using hq
  have hqScaled :
      |((q : ℝ) - x) * (2 : ℝ) ^ (H - n)| <
        dyadicRadius n := by
    rw [abs_mul, abs_of_pos hpow]
    have hh := mul_lt_mul_of_pos_right hclose hpow
    simpa only [hscale] using hh
  have hfloorScaled :
      0 ≤ ((J : ℝ) + β) -
          x * (2 : ℝ) ^ (H - n) ∧
        ((J : ℝ) + β) -
          x * (2 : ℝ) ^ (H - n) <
            dyadicRadius n := by
    have hterm :
        ((Kolmogorov.bitsValue w : ℚ) : ℝ) *
            (2 : ℝ) ^ (H - n) +
          β * (2 : ℝ) ^ n * dyadicRadius H *
            (2 : ℝ) ^ (H - n) =
          (J : ℝ) + β := by
      rw [hprefix, mul_assoc, hscale]
      have hrad : (2 : ℝ) ^ n * dyadicRadius n = 1 := by
        simp [dyadicRadius, inv_pow]
      rw [mul_assoc, hrad, mul_one]
    have hscaledExpr :
        (((Kolmogorov.bitsValue w : ℚ) : ℝ) +
          β * (2 : ℝ) ^ n * dyadicRadius H - x) *
            (2 : ℝ) ^ (H - n) =
          ((J : ℝ) + β) - x * (2 : ℝ) ^ (H - n) := by
      calc
        _ = (((Kolmogorov.bitsValue w : ℚ) : ℝ) *
            (2 : ℝ) ^ (H - n) +
          β * (2 : ℝ) ^ n * dyadicRadius H *
            (2 : ℝ) ^ (H - n)) -
              x * (2 : ℝ) ^ (H - n) := by ring
        _ = ((J : ℝ) + β) - x * (2 : ℝ) ^ (H - n) := by
          rw [hterm]
    have hpos :
        0 ≤ ((J : ℝ) + β) - x * (2 : ℝ) ^ (H - n) := by
      rw [← hscaledExpr]
      exact mul_nonneg hfloorLow hpow.le
    have hstrict :
        ((J : ℝ) + β) - x * (2 : ℝ) ^ (H - n) <
          dyadicRadius n := by
      rw [← hscaledExpr, ← hscale]
      exact mul_lt_mul_of_pos_right hfloorHigh hpow
    exact ⟨hpos, hstrict⟩
  have htri :
      |((q : ℝ) * (2 : ℝ) ^ (H - n)) - ((J : ℝ) + β)| ≤
      |((q : ℝ) - x) * (2 : ℝ) ^ (H - n)| +
      |x * (2 : ℝ) ^ (H - n) - ((J : ℝ) + β)| := by
    have heq : ((q : ℝ) * (2 : ℝ) ^ (H - n)) - ((J : ℝ) + β) =
        ((q : ℝ) - x) * (2 : ℝ) ^ (H - n) +
          (x * (2 : ℝ) ^ (H - n) - ((J : ℝ) + β)) := by ring
    calc
      _ = |((q : ℝ) - x) * (2 : ℝ) ^ (H - n) +
          (x * (2 : ℝ) ^ (H - n) - ((J : ℝ) + β))| := congrArg abs heq
      _ ≤ _ := abs_add_le _ _
  have hfloorAbs :
      |x * (2 : ℝ) ^ (H - n) - ((J : ℝ) + β)| <
        dyadicRadius n := by
    rw [abs_sub_comm, abs_of_nonneg hfloorScaled.1]
    exact hfloorScaled.2
  linarith only [htri, hqScaled, hfloorAbs]

/-- The last m reciprocal bits of a finite continuation yield
an r-precision fractional-part estimate with t=r−(H−m)
good bits, for every H−m≤r≤H.
Stull (2022), Lemma 20(3), condition geometry. -/
theorem reciprocalRecovery_parameter_condition
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (w : BitString) (H m r : ℕ)
    (hm : m ≤ H) (hw : w.length = H - m)
    (hr0 : H - m ≤ r) (hr1 : r ≤ H)
    (q : ℚ)
    (hq : dist (q : ℝ)
      (reciprocalContinuationAbscissa β w H m) <
        dyadicRadius r) :
    let S : ℕ := H - m
    let t : ℕ := r - S
    let J : ℤ := (Kolmogorov.bitsNum w : ℤ)
    |((q : ℝ) * (2 : ℝ) ^ S) -
        ((J : ℝ) + β)| < 2 * dyadicRadius t := by
  dsimp only
  let S : ℕ := H - m
  let t : ℕ := r - S
  let x : ℝ := reciprocalContinuationAbscissa β w H m
  let J : ℤ := (Kolmogorov.bitsNum w : ℤ)
  have hS : S ≤ H := by dsimp only [S]; omega
  have ht : t ≤ m := by dsimp only [t, S]; omega
  have hJ : ((Kolmogorov.bitsValue w : ℚ) : ℝ) *
      (2 : ℝ) ^ S = (J : ℝ) := by
    have hh := reciprocalRecovery_prefix_integer w H m m le_rfl hm hw
    have hcast : (J : ℝ) = (Kolmogorov.bitsNum w : ℝ) := by
      dsimp only [J]
      norm_cast
    rw [hcast]
    simpa only [S, Nat.sub_self, pow_zero, mul_one] using hh
  have hscale :
      dyadicRadius H * (2 : ℝ) ^ S = dyadicRadius m := by
    simpa only [S] using
      reciprocalRecovery_radius_scale H m hm
  have hscaleR :
      dyadicRadius r * (2 : ℝ) ^ S = dyadicRadius t := by
    have hr : r = S + t := by dsimp only [t]; omega
    have hpos : (2 : ℝ) ^ S ≠ 0 := by positivity
    rw [hr, dyadicRadius, pow_add, inv_pow]
    field_simp [hpos]
    simp [dyadicRadius, inv_pow]
  obtain ⟨_, hfloorLow, hfloorHigh⟩ :=
    reciprocalContinuation_precision β hβ m m H le_rfl hm w hw
  have hpow : 0 < (2 : ℝ) ^ S := by positivity
  have hqClose : |(q : ℝ) - x| < dyadicRadius r := by
    simpa only [Real.dist_eq] using hq
  have hqScaled :
      |((q : ℝ) - x) * (2 : ℝ) ^ S| < dyadicRadius t := by
    rw [abs_mul, abs_of_pos hpow]
    have hh := mul_lt_mul_of_pos_right hqClose hpow
    simpa only [hscaleR] using hh
  have hfloorScaled :
      0 ≤ ((J : ℝ) + β) - x * (2 : ℝ) ^ S ∧
        ((J : ℝ) + β) - x * (2 : ℝ) ^ S <
          dyadicRadius m := by
    have hterm :
        ((Kolmogorov.bitsValue w : ℚ) : ℝ) * (2 : ℝ) ^ S +
        β * (2 : ℝ) ^ m * dyadicRadius H * (2 : ℝ) ^ S =
          (J : ℝ) + β := by
      rw [hJ, mul_assoc, hscale]
      have hh : (2 : ℝ) ^ m * dyadicRadius m = 1 := by
        simp [dyadicRadius, inv_pow]
      rw [mul_assoc, hh, mul_one]
    have hscaledExpr :
        (((Kolmogorov.bitsValue w : ℚ) : ℝ) +
          β * (2 : ℝ) ^ m * dyadicRadius H - x) *
            (2 : ℝ) ^ S =
          ((J : ℝ) + β) - x * (2 : ℝ) ^ S := by
      calc
        _ = (((Kolmogorov.bitsValue w : ℚ) : ℝ) *
            (2 : ℝ) ^ S +
          β * (2 : ℝ) ^ m * dyadicRadius H *
            (2 : ℝ) ^ S) -
              x * (2 : ℝ) ^ S := by ring
        _ = ((J : ℝ) + β) - x * (2 : ℝ) ^ S := by
          rw [hterm]
    have hpos : 0 ≤ ((J : ℝ) + β) - x * (2 : ℝ) ^ S := by
      rw [← hscaledExpr]
      exact mul_nonneg hfloorLow hpow.le
    have hstrict :
        ((J : ℝ) + β) - x * (2 : ℝ) ^ S <
          dyadicRadius m := by
      rw [← hscaledExpr, ← hscale]
      exact mul_lt_mul_of_pos_right hfloorHigh hpow
    exact ⟨hpos, hstrict⟩
  have hradMonotone : dyadicRadius m ≤ dyadicRadius t :=
    dyadicRadius_antitone ht
  have hfloorAbs :
      |x * (2 : ℝ) ^ S - ((J : ℝ) + β)| <
        dyadicRadius t := by
    rw [abs_sub_comm, abs_of_nonneg hfloorScaled.1]
    exact hfloorScaled.2.trans_le hradMonotone
  have htri :
      |(q : ℝ) * (2 : ℝ) ^ S - ((J : ℝ) + β)| ≤
        |((q : ℝ) - x) * (2 : ℝ) ^ S| +
        |x * (2 : ℝ) ^ S - ((J : ℝ) + β)| := by
    have heq : (q : ℝ) * (2 : ℝ) ^ S - ((J : ℝ) + β) =
        ((q : ℝ) - x) * (2 : ℝ) ^ S +
          (x * (2 : ℝ) ^ S - ((J : ℝ) + β)) := by ring
    calc
      _ = |((q : ℝ) - x) * (2 : ℝ) ^ S +
          (x * (2 : ℝ) ^ S - ((J : ℝ) + β))| := congrArg abs heq
      _ ≤ _ := abs_add_le _ _
  linarith only [htri, hqScaled, hfloorAbs]

end Kolmogorov.PointToSet
