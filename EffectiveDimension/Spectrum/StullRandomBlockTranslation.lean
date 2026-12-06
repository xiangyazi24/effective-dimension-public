/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalBlocks
import EffectiveDimension.Spectrum.SlopeRecovery

/-!
# Restoring a copied block by rational translation

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Lemma 11(2). The rational translation uses only a prefix at the end of the
copy block. Matching subsequent digits control its error at every later scale
in the fresh interval.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

/-- A filler with bounded precision deficiency at every dyadic precision. -/
def StullRandomBlockFiller (B : Set ℕ) (y : RealPoint) : Prop :=
  0 ≤ y 0 ∧ y 0 < 1 ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
    (r : ℝ) - D ≤
      (precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) : ℝ)

/-- Bounded-deficiency fillers exist relative to every oracle. -/
theorem exists_stullRandomBlockFiller (B : Set ℕ) : ∃ y : RealPoint, StullRandomBlockFiller B y := by
  obtain ⟨y, hy₀, hy₁, hy⟩ := exists_relative_real_precision_random B
  obtain ⟨c, hc⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  refine ⟨euclideanOne y, hy₀, hy₁, (c : ℝ) + 2, by positivity, fun r => ?_⟩
  have hcmp : (precisionComplexityNat realPresentation B y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne y) (dyadicRadius r) : ℝ) + c := by
    exact_mod_cast (hc y r).1
  linarith only [hy r, hcmp]

/-- The logarithmic coding allowance is nonnegative at every natural precision. -/
theorem stullRandomBlock_log_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  linarith only [Nat.cast_nonneg (α := ℝ) r]

/-- Bounded deficiency implies the logarithmic estimate used to establish
canonicality and the pre-copy bound. -/
theorem StullRandomBlockFiller.isRelativePrefixRandom {B : Set ℕ} {y : RealPoint}
    (hy : StullRandomBlockFiller B y) : IsRelativePrefixRandom B y := by
  obtain ⟨hy₀, hy₁, D, hD, hb⟩ := hy
  refine ⟨hy₀, hy₁, D, hD, fun r => ?_⟩
  linarith only [hb r, mul_nonneg hD (stullRandomBlock_log_nonneg r)]

/-- Translating by the change in the first `H` digits puts two binary
reals within a dyadic unit at `r` when their digits on `[H,r)` coincide. -/
theorem stullBlockTranslation_error (u v : ℕ → Bool) (H r : ℕ) (hHr : H ≤ r)
    (hbits : binaryPrefix v r = binaryPrefix v H ++ (binaryPrefix u r).drop H) :
    |binaryReal u + ((bitsValue (binaryPrefix v H) - bitsValue (binaryPrefix u H) : ℚ) : ℝ) -
      binaryReal v| ≤ dyadicRadius r := by
  have hu : binaryPrefix u r = binaryPrefix u H ++ (binaryPrefix u r).drop H := by
    have htake : (binaryPrefix u r).take H = binaryPrefix u H := by
      unfold binaryPrefix
      rw [← List.map_take, List.take_range, Nat.min_eq_left hHr]
    rw [← htake, List.take_append_drop]
  have heq : bitsValue (binaryPrefix v r) - bitsValue (binaryPrefix u r) =
      bitsValue (binaryPrefix v H) - bitsValue (binaryPrefix u H) := by
    calc
      bitsValue (binaryPrefix v r) - bitsValue (binaryPrefix u r) =
          bitsValue (binaryPrefix v H ++ (binaryPrefix u r).drop H) -
            bitsValue (binaryPrefix u H ++ (binaryPrefix u r).drop H) :=
        congrArg₂ (fun b c => bitsValue b - bitsValue c) hbits hu
      _ = _ := by
        rw [reciprocal_bitsValue_append, reciprocal_bitsValue_append]
        simp only [binaryPrefix_length]
        ring
  have hcast := congrArg (fun t : ℚ => (t : ℝ)) heq
  push_cast at hcast ⊢
  obtain ⟨hul, huu⟩ := slopeRecovery_binary_prefix_bounds u r
  obtain ⟨hvl, hvu⟩ := slopeRecovery_binary_prefix_bounds v r
  exact abs_le.mpr ⟨by linarith only [hul, hvu, hcast], by linarith only [huu, hvl, hcast]⟩

end Kolmogorov.PointToSet
