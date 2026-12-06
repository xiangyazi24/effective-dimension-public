/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.TuretskyRationalSegments
import EffectiveDimension.Spectrum.StullRandomBlockTranslation
import EffectiveDimension.Spectrum.SlopeInsertion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Set
open scoped ENNReal

noncomputable section

/-- The vertical rational segment with endpoints (1/4, 0) and (1/4, 1)
contains a point of lower effective dimension one, by the rational-segment
argument associated with Stull, arXiv:2102.00134v3, Theorem 1 (Turetsky). -/
private theorem quarter_slope_dimension_one :
    ∃ b : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters (1 / 4 : ℝ) b)).1 = 1 := by
  let p : Fin 2 → ℚ := ![1 / 4, 0]
  let q : Fin 2 → ℚ := ![1 / 4, 1]
  have hne : rationalEuclideanPoint p ≠ rationalEuclideanPoint q := by
    intro he
    have hcoord := congrArg (fun z : PlanePoint => z 1) he
    norm_num [p, q, rationalEuclideanPoint_apply] at hcoord
  obtain ⟨z, hz, hd⟩ := turetsky_rationalSegment_dimension_one p q hne
  have hp : rationalEuclideanPoint p 0 = (1 / 4 : ℝ) := by
    norm_num [p, rationalEuclideanPoint_apply]
  have hq : rationalEuclideanPoint q 0 = (1 / 4 : ℝ) := by
    norm_num [q, rationalEuclideanPoint_apply]
  have hfirst : z 0 = (1 / 4 : ℝ) := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, _, ht⟩ := hz
    rw [← ht]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hp, hq]
    ring
  have hparam : lineParameters (1 / 4 : ℝ) (z 1) = z := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (lineParameters_zero (1 / 4 : ℝ) (z 1)).trans hfirst.symm
    · exact lineParameters_one (1 / 4 : ℝ) (z 1)
  exact ⟨z 1, by rw [hparam]; exact hd⟩

/-- Stull, arXiv:2102.00134v3, Section 4.2, the common copy rule
preceding Lemmas 10–13, is not well-defined without a separation or
priority convention. There is a line with slope one quarter and
parameter dimension one, an actual sparse first-hitting schedule, a
rate strictly between zero and one, and a bounded-deficiency relative
random filler, for which the first two positive copy stages demand
different values of the same binary digit.

The construction uses the canonical zero-based binary digits and the
paper's floored copy cuts. It refutes existence of a stream obeying
every unguarded copy assignment, not the dimension conclusions for
the separated-tail construction. -/
theorem stull2102_low_copy_rule_inconsistent :
    ∃ (b s : ℝ) (h : ℕ → ℕ) (y : RealPoint),
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters (1 / 4 : ℝ) b)).1 = 1 ∧
      0 < s ∧ s < 1 ∧
      IsSparseDimensionScales ∅ (lineParameters (1 / 4 : ℝ) b) 1 h ∧
      StullRandomBlockFiller (lineParameterOracle ∅ (1 / 4 : ℝ) b) y ∧
      slopeCopyCut s h 1 = 0 ∧ slopeCopyCut s h 2 = 1 ∧
      ¬ ∃ w : ℕ → Bool, ∀ j i : ℕ, 0 < j →
        slopeCopyCut s h j ≤ i → i < h j →
        w i = signedBinaryBit (1 / 4 : ℝ) (i - slopeCopyCut s h j) := by
  obtain ⟨b, hDim⟩ := quarter_slope_dimension_one
  obtain ⟨h, hStage⟩ := exists_isSparseDimensionScales ∅
    (lineParameters (1 / 4 : ℝ) b) 1 (by norm_num)
    (by simpa only [ENNReal.ofReal_one] using hDim)
  have hfirst : 1 < h 1 := by
    have hh := hStage.2.1 (show (0 : ℕ) < 1 by decide)
    simpa only [hStage.1] using hh
  have hnext : h 1 < h 2 :=
    hStage.2.1 (show (1 : ℕ) < 2 by decide)
  have hsecond : 1 < h 2 := hfirst.trans hnext
  have hsecondR : (1 : ℝ) < (h 2 : ℝ) := by
    exact_mod_cast hsecond
  have hpositive : 0 < (h 2 : ℝ) := zero_lt_one.trans hsecondR
  have hnextR : (h 1 : ℝ) < (h 2 : ℝ) := by
    exact_mod_cast hnext
  let s : ℝ := 1 / (h 2 : ℝ)
  have hs : 0 < s := div_pos zero_lt_one hpositive
  have hsone : s < 1 := by
    change (1 : ℝ) / (h 2 : ℝ) < 1
    exact (div_lt_iff₀ hpositive).2
      (by simpa only [one_mul] using hsecondR)
  have hcutFirst : slopeCopyCut s h 1 = 0 := by
    unfold slopeCopyCut
    apply Nat.floor_eq_zero.mpr
    calc
      s * (h 1 : ℝ) = (h 1 : ℝ) / (h 2 : ℝ) := by
        dsimp only [s]
        ring
      _ < 1 := (div_lt_iff₀ hpositive).2
        (by simpa only [one_mul] using hnextR)
  have hcutSecond : slopeCopyCut s h 2 = 1 := by
    have he : s * (h 2 : ℝ) = 1 := by
      dsimp only [s]
      exact div_mul_cancel₀ _ hpositive.ne'
    rw [slopeCopyCut, he, Nat.floor_one]
  obtain ⟨y, hy⟩ := exists_stullRandomBlockFiller
    (lineParameterOracle ∅ (1 / 4 : ℝ) b)
  refine ⟨b, s, h, y, hDim, hs, hsone, hStage, hy,
    hcutFirst, hcutSecond, ?_⟩
  intro hex
  obtain ⟨w, hw⟩ := hex
  have hfloorZero : ⌊(1 / 4 : ℝ)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num
  have hfloorFirst : ⌊(2 : ℝ) * (1 / 4 : ℝ)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num
  have hfloorSecond : ⌊(2 : ℝ) ^ 2 * (1 / 4 : ℝ)⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num
  have hbitZero : signedBinaryBit (1 / 4 : ℝ) 0 = false := by
    change decide (⌊(2 : ℝ) ^ 1 * (1 / 4 : ℝ)⌋ -
      2 * ⌊(2 : ℝ) ^ 0 * (1 / 4 : ℝ)⌋ = (1 : ℤ)) = false
    simp only [pow_one, pow_zero, one_mul, hfloorFirst, hfloorZero]
    decide
  have hbitOne : signedBinaryBit (1 / 4 : ℝ) 1 = true := by
    change decide (⌊(2 : ℝ) ^ 2 * (1 / 4 : ℝ)⌋ -
      2 * ⌊(2 : ℝ) ^ 1 * (1 / 4 : ℝ)⌋ = (1 : ℤ)) = true
    simp only [pow_one, hfloorSecond, hfloorFirst]
    decide
  have hwFirst := hw 1 1 (by decide)
    (by simpa only [hcutFirst] using (Nat.zero_le 1)) hfirst
  have hwSecond := hw 2 1 (by decide)
    (by simpa only [hcutSecond] using (le_refl (1 : ℕ))) hsecond
  have htrue : w 1 = true := by
    simpa only [hcutFirst, Nat.sub_zero, hbitOne] using hwFirst
  have hfalse : w 1 = false := by
    simpa only [hcutSecond, Nat.sub_self, hbitZero] using hwSecond
  have hcontr : true = false := htrue.symm.trans hfalse
  cases hcontr

end

end Kolmogorov.PointToSet
