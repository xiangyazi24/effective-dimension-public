/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionStreamInformation
import EffectiveDimension.Spectrum.ReciprocalRecovery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional information of indexed reciprocal blocks

A rational approximation to the slope determines the reciprocal
continuation, up to a fixed finite number of dyadic neighboring
centers. The previously selected cut prefix is given literally.
Stull (2022), Proposition 16, and Stull (2025), Sections 5.2–5.3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem indexedReciprocalConditional_scale
    (n H : ℕ) (hn : n ≤ H) :
    0 ≤ (2 : ℝ) ^ n * dyadicRadius H ∧
      (2 : ℝ) ^ n * dyadicRadius H ≤ 1 := by
  have hfactor :=
    reciprocalRecovery_radius_scale H (H - n) (Nat.sub_le H n)
  have hsub : H - (H - n) = n := by omega
  rw [hsub, mul_comm] at hfactor
  have hle : dyadicRadius (H - n) ≤ 1 := by
    have hh := dyadicRadius_antitone (Nat.zero_le (H - n))
    simpa only [dyadicRadius, pow_zero] using hh
  constructor
  · exact mul_nonneg
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
      (dyadicRadius_pos H).le
  · rw [hfactor]
    exact hle

/-- Rational approximation to a nonzero slope determines the
normalized reciprocal with error bounded by a fixed multiple
of its condition precision.
Stull (2022), Lemma 20, stable rational inversion. -/
theorem indexedReciprocal_rational_reciprocal_near
    (a β lam : ℝ) (ha : a ≠ 0)
    (hlam : a * β = lam) (lamQ : ℚ)
    (hlamQ : (lamQ : ℝ) = lam) :
    ∃ T : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (H : ℕ) (q : ℚ), T ≤ H →
        |(q : ℝ) - a| < dyadicRadius H →
        |((lamQ / q : ℚ) : ℝ) - β| ≤
          B * dyadicRadius H := by
  have haAbs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨T, hT⟩ :=
    reciprocalRecovery_threshold |a| haAbs
  let B : ℝ := 2 * |β| / |a|
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg β))
      haAbs.le
  refine ⟨T, B, hB, ?_⟩
  intro H q hTH hnear
  have hrad : dyadicRadius H ≤ dyadicRadius T :=
    dyadicRadius_antitone hTH
  have hsmall : |(q : ℝ) - a| < |a| / 4 := by
    linarith only [hnear, hrad, hT]
  have htriangle :
      |a| ≤ |(q : ℝ) - a| + |(q : ℝ)| := by
    have hh := abs_add_le (a - (q : ℝ)) (q : ℝ)
    rw [show a - (q : ℝ) + (q : ℝ) = a by ring,
      abs_sub_comm] at hh
    exact hh
  have hqaHalf : |a| / 2 ≤ |(q : ℝ)| := by
    linarith only [htriangle, hsmall, haAbs]
  have hqaPos : 0 < |(q : ℝ)| :=
    (half_pos haAbs).trans_le hqaHalf
  have hqaNe : (q : ℝ) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hqaPos
    exact (lt_irrefl 0 hqaPos)
  have hquot :
      ((lamQ / q : ℚ) : ℝ) - β =
        β * (a - (q : ℝ)) / (q : ℝ) := by
    have hcast :
        ((lamQ / q : ℚ) : ℝ) = (lamQ : ℝ) / (q : ℝ) := by
      norm_cast
    rw [hcast, hlamQ, ← hlam]
    field_simp [hqaNe]
  have hquotAbs :
      |((lamQ / q : ℚ) : ℝ) - β| * |(q : ℝ)| =
        |β| * |(q : ℝ) - a| := by
    rw [hquot, abs_div, abs_mul, abs_sub_comm]
    field_simp [ne_of_gt hqaPos]
  have hTwice : |a| ≤ 2 * |(q : ℝ)| := by
    linarith only [hqaHalf]
  have hMul :=
    mul_le_mul_of_nonneg_left hTwice (abs_nonneg β)
  have hBqa : |β| ≤ B * |(q : ℝ)| := by
    calc
      |β| = |β| * |a| / |a| := by
        field_simp [ne_of_gt haAbs]
      _ ≤ |β| * (2 * |(q : ℝ)|) / |a| :=
        div_le_div_of_nonneg_right hMul haAbs.le
      _ = B * |(q : ℝ)| := by
        dsimp only [B]
        ring
  have hlow :=
    mul_le_mul_of_nonneg_left hnear.le (abs_nonneg β)
  have hhigh :=
    mul_le_mul_of_nonneg_right hBqa (dyadicRadius_pos H).le
  have hcombined :
      |β| * |(q : ℝ) - a| ≤
        (B * dyadicRadius H) * |(q : ℝ)| := by
    nlinarith only [hlow, hhigh]
  have hresult :
      |((lamQ / q : ℚ) : ℝ) - β| * |(q : ℝ)| ≤
        (B * dyadicRadius H) * |(q : ℝ)| := by
    rw [hquotAbs]
    exact hcombined
  exact (mul_le_mul_iff_of_pos_right hqaPos).mp hresult

private def indexedReciprocalConditionalApprox
    (lamQ : ℚ) (threshold : ℕ)
    (p : Fin 2 → ℚ) (lit : BitString) (H n : ℕ) : ℚ :=
  let qBeta : ℚ :=
    if H < threshold then 0 else lamQ / p 0
  Kolmogorov.bitsValue lit +
    qBeta * (2 : ℚ) ^ n * ((2 : ℚ) ^ H)⁻¹

/-- Unfolding the rational reciprocal approximation gives the
finite prefix value and its dyadic reciprocal correction.
Stull (2022), Proposition 16, finite rational reconstruction. -/
private theorem indexedReciprocalConditionalApprox_value
    (lamQ : ℚ) (threshold : ℕ)
    (p : Fin 2 → ℚ) (lit : BitString) (H n : ℕ) :
    indexedReciprocalConditionalApprox lamQ threshold p lit H n =
      Kolmogorov.bitsValue lit +
        (if H < threshold then (0 : ℚ) else (lamQ / p 0 : ℚ)) *
          (2 : ℚ) ^ n * ((2 : ℚ) ^ H)⁻¹ := by
  simp only [indexedReciprocalConditionalApprox]

private theorem indexedReciprocalConditionalApprox_computable
    (lamQ : ℚ) (threshold : ℕ) :
    Computable (fun z : ((Fin 2 → ℚ) × BitString) × (ℕ × ℕ) =>
      indexedReciprocalConditionalApprox lamQ threshold
        z.1.1 z.1.2 z.2.1 z.2.2) := by
  let D := ((Fin 2 → ℚ) × BitString) × (ℕ × ℕ)
  have houter : Computable (@Prod.fst
      ((Fin 2 → ℚ) × BitString) (ℕ × ℕ)) := Computable.fst
  have hscales : Computable (@Prod.snd
      ((Fin 2 → ℚ) × BitString) (ℕ × ℕ)) := Computable.snd
  have hp : Computable (fun z : D => z.1.1) :=
    (Computable.fst :
      Computable (@Prod.fst (Fin 2 → ℚ) BitString)).comp houter
  have hlit : Computable (fun z : D => z.1.2) :=
    (Computable.snd :
      Computable (@Prod.snd (Fin 2 → ℚ) BitString)).comp houter
  have hH : Computable (fun z : D => z.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hscales
  have hn : Computable (fun z : D => z.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hscales
  have hqa : Computable (fun z : D => z.1.1 0) := by
    have h := Computable.fin_app.comp hp (Computable.const (0 : Fin 2))
    exact h
  have htest : Computable (fun z : D =>
      decide (z.2.1 < threshold)) := by
    have h := (PrimrecRel.decide Primrec.nat_lt).to_comp.comp
      hH (Computable.const threshold)
    exact h
  have hquot : Computable (fun z : D =>
      (lamQ / (z.1.1 0) : ℚ)) := by
    have h := (reciprocalRecovery_ratQuot_computable lamQ).comp hqa
    exact h
  have hBeta : Computable (fun z : D =>
      if z.2.1 < threshold then (0 : ℚ)
      else (lamQ / (z.1.1 0) : ℚ)) := by
    have h : Computable (fun z : D =>
        cond (decide (z.2.1 < threshold)) (0 : ℚ)
          (lamQ / (z.1.1 0) : ℚ)) :=
      Computable.cond htest (Computable.const (0 : ℚ)) hquot
    exact h.of_eq (fun z => by
      by_cases hs : z.2.1 < threshold
      · simp only [hs, decide_true, Bool.cond_true, ite_true]
      · simp only [hs, decide_false, Bool.cond_false, ite_false])
  have hbits : Computable (fun z : D =>
      Kolmogorov.bitsValue z.1.2) := by
    have h := Kolmogorov.computable_bitsValue.comp hlit
    exact h
  have htwoNat : Computable (fun z : D => (2 : ℕ) ^ z.2.2) := by
    have h := comp_pow.comp hn
    exact h
  have htwo : Computable (fun z : D =>
      (2 : ℚ) ^ z.2.2) := by
    have h := computable_nat_to_rat.comp htwoNat
    exact h.of_eq (fun _ => by push_cast; rfl)
  have hunit : Computable (fun z : D =>
      ((2 : ℚ) ^ z.2.1)⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hH
    exact h
  have hmul : Computable (fun z : D =>
      (if z.2.1 < threshold then (0 : ℚ)
        else (lamQ / (z.1.1 0) : ℚ)) * (2 : ℚ) ^ z.2.2) := by
    have h := computable₂_ratMul.comp hBeta htwo
    exact h
  have hscaled : Computable (fun z : D =>
      ((if z.2.1 < threshold then (0 : ℚ)
        else (lamQ / (z.1.1 0) : ℚ)) * (2 : ℚ) ^ z.2.2) *
        ((2 : ℚ) ^ z.2.1)⁻¹) := by
    have h := computable₂_ratMul.comp hmul hunit
    exact h
  have hsum : Computable (fun z : D =>
      Kolmogorov.bitsValue z.1.2 +
      ((if z.2.1 < threshold then (0 : ℚ)
        else (lamQ / (z.1.1 0) : ℚ)) * (2 : ℚ) ^ z.2.2) *
        ((2 : ℚ) ^ z.2.1)⁻¹) := by
    have h := computable₂_ratAdd.comp hbits hscaled
    exact h
  exact hsum.of_eq (fun z =>
    (indexedReciprocalConditionalApprox_value lamQ threshold
      z.1.1 z.1.2 z.2.1 z.2.2).symm)

private def indexedReciprocalConditionalCode
    (lamQ : ℚ) (threshold K : ℕ)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let p : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 z.1.1.1
  let H : ℕ := (Nat.unpair z.1.2).1
  let n : ℕ := (Nat.unpair z.1.2).2
  let q : ℚ := indexedReciprocalConditionalApprox lamQ threshold
    p z.1.1.2 H n
  rationalEuclideanVectorCode 1
    (fun _ : Fin 1 =>
      reciprocalDyadicCorrection q H 1 K z.2)

/-- A rational correction code is computed from the decoded
line parameters and the two stage scales.
Stull (2022), Proposition 16, finite rational reconstruction. -/
private theorem indexedReciprocalConditionalCode_value
    (lamQ : ℚ) (threshold K : ℕ)
    (z : ((BitString × BitString) × ℕ) × ℕ) :
    indexedReciprocalConditionalCode lamQ threshold K z =
      rationalEuclideanVectorCode 1
        (fun _ : Fin 1 =>
          reciprocalDyadicCorrection
            (indexedReciprocalConditionalApprox lamQ threshold
              (rationalEuclideanVectorDecode 2 z.1.1.1)
              z.1.1.2 (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2)
            (Nat.unpair z.1.2).1 1 K z.2) := by
  simp only [indexedReciprocalConditionalCode]

/-- Packing the endpoint and reciprocal-prefix length does not
change the finite rational correction.
Stull (2022), Proposition 16, stage metadata. -/
private theorem indexedReciprocalConditionalCode_pair
    (lamQ : ℚ) (threshold K : ℕ)
    (code lit : BitString) (H n e : ℕ) :
    indexedReciprocalConditionalCode lamQ threshold K
      (((code, lit), Nat.pair H n), e) =
    rationalEuclideanVectorCode 1
      (fun _ : Fin 1 =>
        reciprocalDyadicCorrection
          (indexedReciprocalConditionalApprox lamQ threshold
            (rationalEuclideanVectorDecode 2 code) lit H n)
          H 1 K e) := by
  rw [indexedReciprocalConditionalCode_value]
  simp only [Nat.unpair_pair]

private theorem indexedReciprocalConditionalCode_computable
    (lamQ : ℚ) (threshold K : ℕ) :
    Computable (indexedReciprocalConditionalCode lamQ threshold K) := by
  let D := ((BitString × BitString) × ℕ) × ℕ
  have htop : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hwords : Computable (fun z : D => z.1.1) :=
    (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp htop
  have hs : Computable (fun z : D => z.1.1.1) :=
    (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hwords
  have hlit : Computable (fun z : D => z.1.1.2) :=
    (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hwords
  have hparam : Computable (fun z : D => z.1.2) :=
    (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp htop
  have hadvice : Computable (fun z : D => z.2) := Computable.snd
  have hscales : Computable (fun z : D =>
      Nat.unpair z.1.2) :=
    Primrec.unpair.to_comp.comp hparam
  have hH : Computable (fun z : D => (Nat.unpair z.1.2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hscales
  have hn : Computable (fun z : D => (Nat.unpair z.1.2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hscales
  have hp : Computable (fun z : D =>
      rationalEuclideanVectorDecode 2 z.1.1.1) :=
    (rationalEuclideanVectorDecode_computable 2).comp hs
  have hcenter : Computable (fun z : D =>
      indexedReciprocalConditionalApprox lamQ threshold
        (rationalEuclideanVectorDecode 2 z.1.1.1)
        z.1.1.2 (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2) := by
    have h := (indexedReciprocalConditionalApprox_computable
      lamQ threshold).comp ((hp.pair hlit).pair (hH.pair hn))
    exact h
  have hcorrect : Computable (fun z : D =>
      reciprocalDyadicCorrection
        (indexedReciprocalConditionalApprox lamQ threshold
          (rationalEuclideanVectorDecode 2 z.1.1.1)
          z.1.1.2 (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2)
        (Nat.unpair z.1.2).1 1 K z.2) := by
    have h := (reciprocalDyadicCorrection_computable 1 K).comp
      ((hcenter.pair hH).pair hadvice)
    exact h
  have hvector : Computable (fun z : D => fun _ : Fin 1 =>
      reciprocalDyadicCorrection
        (indexedReciprocalConditionalApprox lamQ threshold
          (rationalEuclideanVectorDecode 2 z.1.1.1)
          z.1.1.2 (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2)
        (Nat.unpair z.1.2).1 1 K z.2) := by
    apply computable_rational_coordinates
    intro j
    exact hcorrect
  have hencoded : Computable (fun z : D =>
      rationalEuclideanVectorCode 1
        (fun _ : Fin 1 =>
          reciprocalDyadicCorrection
            (indexedReciprocalConditionalApprox lamQ threshold
              (rationalEuclideanVectorDecode 2 z.1.1.1)
              z.1.1.2 (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2)
            (Nat.unpair z.1.2).1 1 K z.2)) := by
    have h := (rationalEuclideanVectorCode_computable 1).comp hvector
    exact h
  exact hencoded.of_eq (fun z =>
    (indexedReciprocalConditionalCode_value lamQ threshold K z).symm)

/-- The finite reciprocal-copy suffix can be reconstructed from
a rational line-parameter condition, the literal cut prefix,
and bounded advice, uniformly over its length.
Stull (2022), Proposition 16, finite-neighbor estimate. -/
theorem indexedReciprocalConditionalApprox_near
    (a β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (lamQ : ℚ)
    (T : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hEstimate : ∀ (H : ℕ) (q : ℚ), T ≤ H →
      |(q : ℝ) - a| < dyadicRadius H →
      |((lamQ / q : ℚ) : ℝ) - β| ≤ B * dyadicRadius H)
    (pref : BitString) (H m n : ℕ)
    (hn : n ≤ m) (hm : m ≤ H)
    (hw : pref.length = H - m)
    (p : Fin 2 → ℚ)
    (hp : |(p 0 : ℝ) - a| < dyadicRadius H)
    (z : ℝ)
    (hz : |z - reciprocalContinuationAbscissa β pref H n| ≤
      dyadicRadius H) :
    |((indexedReciprocalConditionalApprox lamQ T
      p pref H n : ℚ) : ℝ) - z| ≤
      (max B ((2 : ℝ) ^ T) + 2) * dyadicRadius H := by
  let x : ℝ := reciprocalContinuationAbscissa β pref H n
  let ideal : ℝ := ((Kolmogorov.bitsValue pref : ℚ) : ℝ) +
    β * (2 : ℝ) ^ n * dyadicRadius H
  let M : ℝ := max B ((2 : ℝ) ^ T)
  have hM : 0 ≤ M := (hB.trans (le_max_left _ _))
  have hradPos : 0 < dyadicRadius H := dyadicRadius_pos H
  have hradNonneg : 0 ≤ dyadicRadius H := hradPos.le
  have hscale := indexedReciprocalConditional_scale n H (hn.trans hm)
  obtain ⟨_, hIdealNonneg, hIdealUpper⟩ :=
    reciprocalContinuation_precision β hβ m n H hn hm pref hw
  have hIdeal : |ideal - x| ≤ dyadicRadius H := by
    rw [abs_of_nonneg hIdealNonneg]
    exact hIdealUpper.le
  have hTail : |x - z| ≤ dyadicRadius H := by
    simpa only [x, abs_sub_comm] using hz
  have hApprox : |((indexedReciprocalConditionalApprox lamQ T
      p pref H n : ℚ) : ℝ) - ideal| ≤ M * dyadicRadius H := by
    by_cases hsmall : H < T
    · have hnT : n ≤ T := by omega
      have hpowN : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ T := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide) hnT)
      have hβlt : β ≤ 1 := le_of_lt (hβ.2.trans (by norm_num))
      have hscaled :
          β * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ T := by
        calc
          β * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hβlt (by positivity)
          _ = (2 : ℝ) ^ n := by ring
          _ ≤ (2 : ℝ) ^ T := hpowN
      have hId :
          ((indexedReciprocalConditionalApprox lamQ T
            p pref H n : ℚ) : ℝ) - ideal =
            -(β * (2 : ℝ) ^ n * dyadicRadius H) := by
        simp [indexedReciprocalConditionalApprox, hsmall, ideal]
      rw [hId, abs_neg, abs_of_nonneg
        (mul_nonneg (mul_nonneg hβ.1.le (by positivity)) hradNonneg)]
      have heq := mul_le_mul_of_nonneg_right hscaled hradNonneg
      have hMlarge : (2 : ℝ) ^ T ≤ M := le_max_right _ _
      have hscaleM :=
        mul_le_mul_of_nonneg_right hMlarge hradNonneg
      exact heq.trans hscaleM
    · have hTH : T ≤ H := Nat.le_of_not_gt hsmall
      have hβBound := hEstimate H (p 0) hTH hp
      have hEq :
          ((indexedReciprocalConditionalApprox lamQ T
            p pref H n : ℚ) : ℝ) - ideal =
            (((lamQ / p 0 : ℚ) : ℝ) - β) *
              ((2 : ℝ) ^ n * dyadicRadius H) := by
        simp [indexedReciprocalConditionalApprox, hsmall, ideal,
          dyadicRadius, inv_pow]; ring
      rw [hEq, abs_mul, abs_of_nonneg hscale.1]
      have hScaled :=
        mul_le_mul_of_nonneg_right hβBound hscale.1
      have hBound :
          (B * dyadicRadius H) *
              ((2 : ℝ) ^ n * dyadicRadius H) ≤
            B * dyadicRadius H := by
        have hBpos : 0 ≤ B * dyadicRadius H :=
          mul_nonneg hB hradNonneg
        have hh := mul_le_mul_of_nonneg_left hscale.2 hBpos
        simpa only [mul_one] using hh
      have hBM : B ≤ M := le_max_left _ _
      have hBMscaled :=
        mul_le_mul_of_nonneg_right hBM hradNonneg
      exact hScaled.trans (hBound.trans hBMscaled)
  have hTriangleOne :
      |((indexedReciprocalConditionalApprox lamQ T
        p pref H n : ℚ) : ℝ) - x| ≤
        |((indexedReciprocalConditionalApprox lamQ T
          p pref H n : ℚ) : ℝ) - ideal| + |ideal - x| := by
    have ht := abs_add_le
      (((indexedReciprocalConditionalApprox lamQ T
        p pref H n : ℚ) : ℝ) - ideal) (ideal - x)
    have hsum :
        (((indexedReciprocalConditionalApprox lamQ T
          p pref H n : ℚ) : ℝ) - ideal) + (ideal - x) =
          (((indexedReciprocalConditionalApprox lamQ T
            p pref H n : ℚ) : ℝ) - x) := by ring
    simpa only [hsum] using ht
  have hTriangleTwo :
      |((indexedReciprocalConditionalApprox lamQ T
        p pref H n : ℚ) : ℝ) - z| ≤
        |((indexedReciprocalConditionalApprox lamQ T
          p pref H n : ℚ) : ℝ) - x| + |x - z| := by
    have ht := abs_add_le
      (((indexedReciprocalConditionalApprox lamQ T
        p pref H n : ℚ) : ℝ) - x) (x - z)
    have hsum :
        (((indexedReciprocalConditionalApprox lamQ T
          p pref H n : ℚ) : ℝ) - x) + (x - z) =
          (((indexedReciprocalConditionalApprox lamQ T
            p pref H n : ℚ) : ℝ) - z) := by ring
    simpa only [hsum] using ht
  nlinarith only [hTriangleOne, hTriangleTwo, hApprox,
    hIdeal, hTail, hradNonneg]

/-- A selected indexed stage contains its entire copied suffix
and puts the binary real within one dyadic cell of the finite
reciprocal continuation.
Stull (2022), Lemma 15 and Proposition 16. -/
theorem indexedReciprocalConditional_stage_word
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n y w)
    (j : ℕ) (hj : 0 < j)
    (hCut : highDimensionIndexedCut rate h j < h j) :
    (binaryPrefix w (highDimensionIndexedCut rate h j)).length =
      highDimensionIndexedCut rate h j ∧
    n j ≤ h j - highDimensionIndexedCut rate h j ∧
    |binaryReal w -
      reciprocalContinuationAbscissa β
        (binaryPrefix w (highDimensionIndexedCut rate h j))
        (h j) (n j)| ≤ dyadicRadius (h j) := by
  exact ⟨binaryPrefix_length w (highDimensionIndexedCut rate h j),
    (hw.2 j hj).1,
    indexedReciprocalBlockStream_stage_near β rate h n y w
      hw j hj hβ hCut (hw.2 j hj).1⟩

/-- The conditional information of the selected abscissa given the
line parameters at a completed stage is at most the cut length plus
logarithmic overhead, with one constant depending only on the slope
data, chosen before the rates, the scales, the copy lengths and the
stream. Stull (2022), Proposition 16, and Stull (2025), Section 5.2. -/
theorem indexedReciprocalBlockStream_conditional_upper_uniform
    (a b β lam : ℝ)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (ha : a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (rate : ℕ → ℚ) (h n : ℕ → ℕ) (y w : ℕ → Bool),
      (∀ j,
        0 < highDimensionIndexedCut rate h j ∧
        highDimensionIndexedCut rate h j < h j ∧
        h j < highDimensionIndexedCut rate h (j + 1)) →
      IsIndexedReciprocalBlockStream β rate h n y w →
      ∀ j, 0 < j →
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne (binaryReal w))
        (lineParameters a b) (h j) (h j) : ℝ) ≤
      (highDimensionIndexedCut rate h j : ℝ) +
        C * Real.logb 2 ((h j : ℝ) + 2) + C := by
  obtain ⟨lamQ, hlamQ⟩ :=
    reciprocalRecovery_rational_multiplier lam hDyadic
  obtain ⟨T, B, hB, hEstimate⟩ :=
    indexedReciprocal_rational_reciprocal_near
      a β lam ha hlam lamQ hlamQ
  let M : ℝ := max B ((2 : ℝ) ^ T) + 2
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact add_nonneg (hB.trans (le_max_left _ _))
      (by norm_num : (0 : ℝ) ≤ 2)
  let K : ℕ := Nat.ceil (M * 2 + 2)
  have hK : M * 2 + 2 ≤ (K : ℝ) :=
    Nat.le_ceil _
  obtain ⟨cRec, hcRec, hRec⟩ :=
    conditionalPrecisionComplexityNat_le_of_reconstruction
      ∅ 2 1 (by decide) (by decide)
      (indexedReciprocalConditionalCode lamQ T K)
      (indexedReciprocalConditionalCode_computable lamQ T K)
      (2 * K + 1)
  let C : ℝ := 3 * cRec + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hcRec)
      (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨C, hC, ?_⟩
  intro rate h n y w hsep hw j hj
  let H : ℕ := h j
  let S : ℕ := highDimensionIndexedCut rate h j
  let lit : BitString := binaryPrefix w S
  let metadata : ℕ := Nat.pair H (n j)
  have hSH : S ≤ H := (hsep j).2.1.le
  obtain ⟨hLitLength, hn, hNear⟩ :=
    indexedReciprocalConditional_stage_word
      β hβ rate h n y w hw j hj (hsep j).2.1
  have hLen : lit.length = H - (H - S) := by
    dsimp only [lit]
    rw [hLitLength]
    omega
  have hnH : n j ≤ H := hn.trans (Nat.sub_le _ _)
  have hReconstruct :
      ∀ i : ℕ,
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius H →
        ∃ e < 2 * K + 1, ∃ q : Fin 1 → ℚ,
          indexedReciprocalConditionalCode lamQ T K
            (((natBits (euclideanCanonicalIndex 2 i), lit),
              metadata), e) =
            rationalEuclideanVectorCode 1 q ∧
          dist (rationalEuclideanPoint q)
            (euclideanOne (binaryReal w)) < dyadicRadius H := by
    intro i hi
    let p : Fin 2 → ℚ :=
      rationalEuclideanVectorDecode 2
        (natBits (euclideanCanonicalIndex 2 i))
    have hcenter :
        rationalEuclideanPoint p =
          (euclideanPresentation 2).ι i := by
      calc
        rationalEuclideanPoint p =
            (euclideanPresentation 2).ι
              (euclideanCanonicalIndex 2 i) := by
              rw [euclideanPresentation_center_rationalVector]
              have hm :
                  decodeBits (natBits (euclideanCanonicalIndex 2 i)) =
                    euclideanCanonicalIndex 2 i :=
                decodeBits_natBits _
              simp only [p, rationalEuclideanVectorDecode, hm]
              rfl
        _ = (euclideanPresentation 2).ι i :=
          euclideanCanonicalIndex_center 2 i
    have hp : dist (rationalEuclideanPoint p)
        (lineParameters a b) < dyadicRadius H := by
      simpa only [hcenter] using hi
    have hp0 : |(p 0 : ℝ) - a| < dyadicRadius H := by
      have hh := euclidean_coordinate_dist_le
        (rationalEuclideanPoint p) (lineParameters a b) (0 : Fin 2)
      have hcoord :
          dist (p 0 : ℝ) a < dyadicRadius H := by
        simpa only [rationalEuclideanPoint_apply,
          lineParameters_zero] using hh.trans_lt hp
      simpa only [Real.dist_eq] using hcoord
    let qCenter : ℚ :=
      indexedReciprocalConditionalApprox lamQ T
        p lit H (n j)
    have hCenterNear :
        |(qCenter : ℝ) - binaryReal w| ≤
          M * dyadicRadius H := by
      have hnear' :
          |binaryReal w -
            reciprocalContinuationAbscissa β lit H (n j)| ≤
            dyadicRadius H := by
        simpa only [lit, S, H] using hNear
      simpa only [qCenter, M] using
        indexedReciprocalConditionalApprox_near
          a β hβ lamQ T B hB hEstimate
          lit H (H - S) (n j) hn (Nat.sub_le _ _) hLen
          p hp0 (binaryReal w) hnear'
    obtain ⟨e, he, hCorrect⟩ :=
      reciprocalDyadicCorrection_one_dimension
        (binaryReal w) qCenter H K M hM hK hCenterNear
    let q : Fin 1 → ℚ :=
      fun _ => reciprocalDyadicCorrection qCenter H 1 K e
    refine ⟨e, he, q, ?_, ?_⟩
    · dsimp only [metadata]
      rw [indexedReciprocalConditionalCode_pair]
    · simpa only [q, qCenter] using hCorrect
  have hCost :=
    hRec (euclideanOne (binaryReal w)) (lineParameters a b)
      lit metadata H H hReconstruct
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith only [hh]
  have hLenLog :
      Real.logb 2 ((lit.length : ℝ) + 2) ≤ L := by
    rw [show lit.length = S by simpa only [lit] using hLitLength]
    dsimp only [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hh : (S : ℝ) ≤ (H : ℝ) := by exact_mod_cast hSH
    linarith only [hh]
  have hMetaLog :
      Real.logb 2 ((metadata : ℝ) + 2) ≤ 2 * L := by
    simpa only [metadata, L] using
      reciprocalRecovery_pair_log_bound H (n j) hnH
  have hFirstScaled :=
    mul_le_mul_of_nonneg_left hLenLog hcRec
  have hSecondScaled :=
    mul_le_mul_of_nonneg_left hMetaLog hcRec
  have hCostShort :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne (binaryReal w))
        (lineParameters a b) H H : ℝ) ≤
        (S : ℝ) + 3 * cRec * L + cRec := by
    have hLitEq : lit.length = S := by
      simpa only [lit] using hLitLength
    rw [hLitEq] at hCost hFirstScaled
    nlinarith only [hCost, hFirstScaled, hSecondScaled]
  have hCoef : 3 * cRec ≤ C := by
    dsimp only [C]
    linarith
  have hConst : cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoef hL
  change
    (conditionalPrecisionComplexityNat 1 2
      (by decide) (by decide) ∅
      (euclideanOne (binaryReal w))
      (lineParameters a b) H H : ℝ) ≤
      (S : ℝ) + C * L + C
  linarith only [hCostShort, hScaled, hConst]

end Kolmogorov.PointToSet
