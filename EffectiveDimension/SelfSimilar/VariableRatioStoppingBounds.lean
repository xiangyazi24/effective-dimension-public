/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioStopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information bounds for variable-ratio stopping prefixes

The safety margin turns the rational stopping test into a strict
weighted-information band.  Adjacent stopping words then have bounded
information and length increments.
Lutz--Mayordomo (2008), Lemma 4.5 and equation (4.19).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped BigOperators Topology

noncomputable section

private theorem variableStoppingThreshold_cast (r m₀ : ℕ) :
    (variableStoppingThreshold r m₀ : ℝ) =
      (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
  simp [variableStoppingThreshold]

private theorem two_mul_half_pow_succ (n : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by
  rw [pow_succ]
  calc
    2 * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹) =
        (2 * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ n := by ring
    _ = (2 : ℝ)⁻¹ ^ n := by norm_num

/-- The fixed safety margin makes the information upper bound
strict.  Lutz--Mayordomo (2008), Lemma 4.5(iii). -/
def StoppingSafetyMargin {k : ℕ}
    (S : VariableRatioSystem k) (d α : ℝ) (m₀ : ℕ) : Prop :=
  2 ≤ m₀ ∧
    S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) >
      (2 : ℝ) ^ (-(α / d))

/-- The information hypothesis permits a fixed safety margin to be
chosen before the precision.  Lutz--Mayordomo (2008), Lemma 4.5. -/
theorem exists_stoppingSafetyMargin {k : ℕ}
    (S : VariableRatioSystem k) (d α : ℝ)
    (hd : IsSimilarityDimension S d)
    (hα : d * Real.logb 2 (S.minRatio⁻¹) < α) :
    ∃ m₀, StoppingSafetyMargin S d α m₀ := by
  have hlog : Real.logb 2 (S.minRatio⁻¹) < α / d :=
    (lt_div_iff₀ hd.1).2 (by simpa [mul_comm] using hα)
  have hpow :
      S.minRatio⁻¹ < (2 : ℝ) ^ (α / d) :=
    (Real.logb_lt_iff_lt_rpow
      (by norm_num : (1 : ℝ) < 2)
      (inv_pos.mpr S.minRatio_pos)).mp hlog
  have htarget :
      (2 : ℝ) ^ (-(α / d)) < S.minRatio := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv :=
      one_div_lt_one_div_of_lt
        (inv_pos.mpr S.minRatio_pos) hpow
    simpa only [one_div, inv_inv] using hinv
  have hε :
      0 < (S.minRatio - (2 : ℝ) ^ (-(α / d))) /
        (2 * S.minRatio) :=
    div_pos (sub_pos.mpr htarget)
      (mul_pos (by norm_num : (0 : ℝ) < 2) S.minRatio_pos)
  have hlim :
      Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hsmall :
      ∀ᶠ m : ℕ in atTop,
        (2 : ℝ)⁻¹ ^ m <
          (S.minRatio - (2 : ℝ) ^ (-(α / d))) /
            (2 * S.minRatio) :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  let m₀ := max N 2
  have hm₀ : 2 ≤ m₀ := le_max_right N 2
  have hsmall' := hN m₀ (le_max_left N 2)
  have hmul :
      2 * S.minRatio * (2 : ℝ)⁻¹ ^ m₀ <
        S.minRatio - (2 : ℝ) ^ (-(α / d)) := by
    have h := mul_lt_mul_of_pos_left hsmall'
      (mul_pos (by norm_num : (0 : ℝ) < 2) S.minRatio_pos)
    have heq :
        (2 * S.minRatio) *
            ((S.minRatio - (2 : ℝ) ^ (-(α / d))) /
              (2 * S.minRatio)) =
          S.minRatio - (2 : ℝ) ^ (-(α / d)) := by
      field_simp [ne_of_gt S.minRatio_pos]
    rw [heq] at h
    nlinarith
  have hmargin :
      S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) >
        (2 : ℝ) ^ (-(α / d)) := by
    nlinarith
  exact ⟨m₀, hm₀, hmargin⟩

private theorem variableCanonicalPrefix_ratio_band {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S d α m₀)
    (r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S A m₀ r w) :
    (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
        variableWordRatio S w ∧
      variableWordRatio S w < (2 : ℝ)⁻¹ ^ r := by
  have hlenpos : 0 < w.length := by
    cases w with
    | nil =>
        have hstopNil :
            (1 : ℚ) ≤ variableStoppingThreshold r m₀ := by
          simpa [variableWordProductApprox] using hw.1
        have hstopR :
            (1 : ℝ) ≤ (variableStoppingThreshold r m₀ : ℝ) := by
          exact_mod_cast hstopNil
        have htheta : (variableStoppingThreshold r m₀ : ℝ) < 1 := by
          rw [variableStoppingThreshold_cast]
          have hpowle : (2 : ℝ)⁻¹ ^ r ≤ 1 := by
            simpa only [pow_zero] using
              (pow_le_pow_of_le_one
                (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
                (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (Nat.zero_le r))
          have hpos :
              0 < (2 : ℝ)⁻¹ ^ (r + m₀) :=
            pow_pos (by norm_num) _
          nlinarith
        linarith
    | cons i w =>
        simp
  have hE :
      2 * (2 : ℝ)⁻¹ ^ (r + m₀ + 1) =
        (2 : ℝ)⁻¹ ^ (r + m₀) := by
    simpa [Nat.add_assoc] using two_mul_half_pow_succ (r + m₀)
  have hprev : w.length - 1 < w.length := by omega
  have hprevApprox :=
    hw.2 (w.length - 1) hprev
  have hprevErr :=
    variableWordProductApprox_error_lt S A
      (w.take (w.length - 1)) (r + m₀ + 1)
  have hprevCast :
      (variableStoppingThreshold r m₀ : ℝ) <
        ((variableWordProductApprox S A
          (w.take (w.length - 1)) (r + m₀ + 1) : ℚ) : ℝ) := by
    exact_mod_cast hprevApprox
  have hprevLow := (abs_lt.mp hprevErr).2
  have hfactor :
      (variableStoppingThreshold r m₀ : ℝ) -
          (2 : ℝ)⁻¹ ^ (r + m₀) =
        (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) := by
    rw [variableStoppingThreshold_cast, pow_add]
    ring
  have hprevRatio :
      (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) <
        variableWordRatio S (w.take (w.length - 1)) := by
    have htmp :
        (variableStoppingThreshold r m₀ : ℝ) -
            (2 : ℝ)⁻¹ ^ (r + m₀) <
          variableWordRatio S (w.take (w.length - 1)) := by
      rw [hE] at hprevLow
      linarith
    rw [hfactor] at htmp
    exact htmp
  have htailLen :
      (w.drop (w.length - 1)).length = 1 := by
    simp [List.length_drop]
    omega
  have htail :
      S.minRatio ≤ variableWordRatio S (w.drop (w.length - 1)) := by
    have h := (variableWordRatio_bounds S
      (w.drop (w.length - 1))).1
    rw [htailLen] at h
    simpa using h
  have hprevPos :
      0 < variableWordRatio S (w.take (w.length - 1)) :=
    variableWordRatio_pos S _
  have hdecomp :
      variableWordRatio S w =
        variableWordRatio S (w.take (w.length - 1)) *
          variableWordRatio S (w.drop (w.length - 1)) := by
    calc
      variableWordRatio S w =
          variableWordRatio S
            (w.take (w.length - 1) ++ w.drop (w.length - 1)) := by
              rw [List.take_append_drop]
      _ = variableWordRatio S (w.take (w.length - 1)) *
            variableWordRatio S (w.drop (w.length - 1)) :=
        variableWordRatio_append S _ _
  have hprod :
      (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) * S.minRatio <
        variableWordRatio S w := by
    calc
      _ < variableWordRatio S (w.take (w.length - 1)) *
          S.minRatio :=
        mul_lt_mul_of_pos_right hprevRatio S.minRatio_pos
      _ ≤ variableWordRatio S (w.take (w.length - 1)) *
          variableWordRatio S (w.drop (w.length - 1)) :=
        mul_le_mul_of_nonneg_left htail (le_of_lt hprevPos)
      _ = variableWordRatio S w := hdecomp.symm
  have hsafe := hm₀.2
  have hscaled :
      (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
        (2 : ℝ)⁻¹ ^ r *
          (S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀)) :=
    mul_lt_mul_of_pos_left hsafe
      (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r)
  have hupper := variableStoppingCrossing_ratio_lt S A m₀ r w hw
  constructor
  · calc
      (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
          (2 : ℝ)⁻¹ ^ r *
            (S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀)) := hscaled
      _ = (2 : ℝ)⁻¹ ^ r *
            (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) * S.minRatio := by ring
      _ < variableWordRatio S w := hprod
  · exact hupper

private theorem similarityProbabilityWord_eq_wordRatio_rpow {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) :
    similarityProbabilityWord S d w = (variableWordRatio S w) ^ d := by
  induction w with
  | nil =>
      simp [similarityProbabilityWord, variableWordRatio]
  | cons i w ih =>
      change S.ratio i ^ d * similarityProbabilityWord S d w =
        (S.ratio i * variableWordRatio S w) ^ d
      rw [ih, Real.mul_rpow (le_of_lt (S.ratio_pos i))
        (le_of_lt (variableWordRatio_pos S w))]

private theorem variableInformation_eq_d_mul_logb_inverse {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) :
    variableInformation S d w =
      d * Real.logb 2 (variableWordRatio S w)⁻¹ := by
  rw [variableInformation_eq_neg_logb_probabilityWord,
    similarityProbabilityWord_eq_wordRatio_rpow]
  rw [Real.logb_rpow_eq_mul_logb_of_pos (variableWordRatio_pos S w)]
  rw [Real.logb_inv]
  ring

private theorem dyadicInverseLog (r : ℕ) :
    Real.logb 2 (((2 : ℝ)⁻¹ ^ r)⁻¹) = (r : ℝ) := by
  have hpow : ((2 : ℝ)⁻¹ ^ r)⁻¹ = (2 : ℝ) ^ r := by
    rw [inv_pow, inv_inv]
  rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp

private theorem dyadicProductInverseLog (r : ℕ) (d α : ℝ) :
    Real.logb 2
      (((2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)))⁻¹) =
        (r : ℝ) + α / d := by
  have hprod :
      ((2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)))⁻¹ =
        ((2 : ℝ)⁻¹ ^ r)⁻¹ *
          ((2 : ℝ) ^ (-(α / d)))⁻¹ := by
    rw [mul_inv_rev]
    ring
  have hpow :
      ((2 : ℝ) ^ (-(α / d)))⁻¹ =
        (2 : ℝ) ^ (α / d) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  rw [hprod, hpow]
  rw [Real.logb_mul
    (ne_of_gt (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r)))
    (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))]
  rw [dyadicInverseLog, Real.logb_rpow (by norm_num) (by norm_num)]

/-- The canonical prefix has weighted information in a uniform
precision band.  Lutz--Mayordomo (2008), Lemma 4.5(iii). -/
theorem variableCanonicalPrefix_information_band {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (r : ℕ) (T : KarySequence k)
    (w : List (Fin k))
    (hw : VariableCanonicalPrefix S A m₀ r T w) :
    (r : ℝ) * d < variableInformation S d w ∧
      variableInformation S d w <
        (r : ℝ) * d + α := by
  have hratio :=
    variableCanonicalPrefix_ratio_band S A d α m₀ hm₀ r w hw.1
  have hInvLower :
      ((2 : ℝ)⁻¹ ^ r)⁻¹ <
        (variableWordRatio S w)⁻¹ := by
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt (variableWordRatio_pos S w) hratio.2)
  have hInvUpper :
      (variableWordRatio S w)⁻¹ <
        ((2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)))⁻¹ := by
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt
        (mul_pos (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r)
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
        hratio.1)
  have hlogLower :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (inv_pos.mpr
        (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r)) hInvLower
  have hlogUpper :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (inv_pos.mpr (variableWordRatio_pos S w)) hInvUpper
  rw [dyadicInverseLog] at hlogLower
  rw [dyadicProductInverseLog] at hlogUpper
  have hinfo := variableInformation_eq_d_mul_logb_inverse S d w
  constructor
  · rw [hinfo]
    calc
      (r : ℝ) * d = d * (r : ℝ) := by ring
      _ < d * Real.logb 2 (variableWordRatio S w)⁻¹ :=
        mul_lt_mul_of_pos_left hlogLower hd.1
  · rw [hinfo]
    have hmul := mul_lt_mul_of_pos_left hlogUpper hd.1
    have heq :
        d * ((r : ℝ) + α / d) = (r : ℝ) * d + α := by
      field_simp [ne_of_gt hd.1]
    rw [heq] at hmul
    exact hmul

private theorem variableInformation_ge_maxRatio_cost {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) (w : List (Fin k)) :
    (d * Real.logb 2 (S.maxRatio⁻¹)) * (w.length : ℝ) ≤
      variableInformation S d w := by
  induction w with
  | nil =>
      simp [variableInformation]
  | cons i w ih =>
      have hletter :=
        (variableInformation_symbol_bounds S d hd i).1
      have happend := variableInformation_append S d [i] w
      calc
        (d * Real.logb 2 (S.maxRatio⁻¹)) *
            ((i :: w).length : ℝ) =
          d * Real.logb 2 (S.maxRatio⁻¹) +
            (d * Real.logb 2 (S.maxRatio⁻¹)) * (w.length : ℝ) := by
              simp
              ring
        _ ≤ variableInformation S d [i] +
            variableInformation S d w := by
              apply add_le_add
              · simpa [variableInformation] using hletter
              · exact ih
        _ = variableInformation S d (i :: w) := by
              simpa using happend.symm

/-- Taking an initial segment of an address prefix recovers
the shorter address prefix.
Lutz--Mayordomo (2008), Lemma 4.5(ii). -/
private theorem variableStoppingPrefix_take {k : ℕ}
    (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    (kAryPrefix T n).take m = kAryPrefix T m := by
  simp only [kAryPrefix]
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left hmn]

private theorem variableCanonicalPrefix_nested {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (hm₀ : 2 ≤ m₀)
    (T : KarySequence k)
    (wr wrNext : List (Fin k))
    (hwr : CanonicalAt S A m₀ r T wr)
    (hnext : CanonicalAt S A m₀ (r + 1) T wrNext) :
    VariableListPrefix wr wrNext := by
  have hlen : wr.length ≤ wrNext.length := by
    by_contra hnot
    have hlt : wrNext.length < wr.length := Nat.lt_of_not_ge hnot
    have htake := variableStoppingPrefix_take T (Nat.le_of_lt hlt)
    have hprefix : wrNext = wr.take wrNext.length := by
      calc
        wrNext = kAryPrefix T wrNext.length := hnext.2
        _ = (kAryPrefix T wr.length).take wrNext.length := by
          rw [← htake]
        _ = wr.take wrNext.length := by rw [← hwr.2]
    have hcross :=
      variableCanonicalPrefix_cross_level S A m₀ r (r + 1)
        hm₀ (Nat.lt_succ_self r) T wr wrNext hwr hnext
    exact hcross ⟨hprefix, hlt⟩
  constructor
  · have htake := variableStoppingPrefix_take T hlen
    calc
      wr = kAryPrefix T wr.length := hwr.2
      _ = (kAryPrefix T wrNext.length).take wr.length := by
        rw [← htake]
      _ = wrNext.take wr.length := by rw [← hnext.2]
  · exact hlen

/-- Weighted information increments between adjacent canonical
precisions are uniformly bounded.  Lutz--Mayordomo (2008),
equation (4.19). -/
theorem variableCanonicalPrefix_information_gap {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (r : ℕ) (T : KarySequence k)
    (wr wrNext : List (Fin k))
    (hwr : CanonicalAt S A m₀ r T wr)
    (hnext : CanonicalAt S A m₀ (r + 1) T wrNext) :
    variableInformation S d wrNext -
      variableInformation S d wr ≤ d + α := by
  have hwrBand :=
    variableCanonicalPrefix_information_band S A d α hd m₀ hm₀ r T wr hwr
  have hnextBand :=
    variableCanonicalPrefix_information_band
      S A d α hd m₀ hm₀ (r + 1) T wrNext hnext
  have hnextUpper :
      variableInformation S d wrNext <
        (r : ℝ) * d + d + α := by
    have h := hnextBand.2
    norm_num at h
    linarith
  linarith [hwrBand.1]

/-- The lengths of adjacent canonical prefixes differ by at most
the information band divided by the minimum information cost per
symbol.  Lutz--Mayordomo (2008), equation (4.19). -/
theorem variableCanonicalPrefix_length_gap {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (r : ℕ) (T : KarySequence k)
    (wr wrNext : List (Fin k))
    (hwr : CanonicalAt S A m₀ r T wr)
    (hnext : CanonicalAt S A m₀ (r + 1) T wrNext) :
    ((wrNext.length - wr.length : ℕ) : ℝ) ≤
      (d + α) / (d * Real.logb 2 (S.maxRatio⁻¹)) := by
  have hprefix :=
    variableCanonicalPrefix_nested S A m₀ r hm₀.1 T wr wrNext hwr hnext
  have hdecomp :
      wrNext = wr ++ wrNext.drop wr.length := by
    calc
      wrNext = wrNext.take wr.length ++ wrNext.drop wr.length :=
        (List.take_append_drop wr.length wrNext).symm
      _ = wr ++ wrNext.drop wr.length := by rw [← hprefix.1]
  have hinfo :
      variableInformation S d wrNext =
        variableInformation S d wr +
          variableInformation S d (wrNext.drop wr.length) := by
    calc
      variableInformation S d wrNext =
          variableInformation S d (wr ++ wrNext.drop wr.length) :=
        congrArg (variableInformation S d) hdecomp
      _ = variableInformation S d wr +
            variableInformation S d (wrNext.drop wr.length) :=
        variableInformation_append S d wr (wrNext.drop wr.length)
  have hgap :=
    variableCanonicalPrefix_information_gap
      S A d α hd m₀ hm₀ r T wr wrNext hwr hnext
  have hdropInfo :
      variableInformation S d (wrNext.drop wr.length) ≤ d + α := by
    rw [hinfo] at hgap
    linarith
  have hcost :=
    variableInformation_ge_maxRatio_cost S d hd
      (wrNext.drop wr.length)
  have hmul :
      (d * Real.logb 2 (S.maxRatio⁻¹)) *
          ((wrNext.drop wr.length).length : ℝ) ≤ d + α :=
    hcost.trans hdropInfo
  have hlen :
      (wrNext.drop wr.length).length =
        wrNext.length - wr.length := by
    simp [List.length_drop]
  have hcast :
      ((wrNext.length - wr.length : ℕ) : ℝ) =
        ((wrNext.drop wr.length).length : ℝ) := by
    exact_mod_cast hlen.symm
  have hinv : 1 < S.maxRatio⁻¹ :=
    (one_lt_inv₀ S.maxRatio_pos).2 S.maxRatio_lt_one
  have hlog : 0 < Real.logb 2 (S.maxRatio⁻¹) := by
    have h := Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
    simpa using h
  have hc : 0 < d * Real.logb 2 (S.maxRatio⁻¹) :=
    mul_pos hd.1 hlog
  rw [hcast]
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hmul)

end
end Kolmogorov.PointToSet
