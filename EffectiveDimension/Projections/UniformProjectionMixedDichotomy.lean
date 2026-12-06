/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionExtraction
import EffectiveDimension.Projections.UniformProjectionGreenCost
import EffectiveDimension.Projections.UniformRoundingMixed

/-! # The rounded Lemma 21 dichotomy at native integer precisions -/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal

noncomputable section

/-- The partition used by the integer directional bootstrap: bounded
non-yellow cost or bounded deficit from a full green window, with an
independent per-piece logarithmic green excess. -/
def StullIntegerProjectionDichotomy (A : Set ℕ) (x : PlanePoint) (K : ℝ) : Prop :=
  ∀ C : ℕ, 2 ≤ C →
    ∃ S L : ℝ, 0 ≤ S ∧ 0 ≤ L ∧
      ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t ≤ r → r ≤ C * t →
        ∃ P : StullPrecisionPartition r t (2 * (6 * C + 2) + 1),
          ∃ colors : ℕ → StullBootstrapColor,
            StullRoundingIntervalColors A x P colors
              (K * (Real.logb 2 ((r : ℝ) + 2) + 1)) ∧
            ((P.toBootstrap (stullPrecisionAffineProfile A x) colors).nonYellowLength ≤ S ∨
              (t : ℝ) - L ≤
                (P.toBootstrap (stullPrecisionAffineProfile A x) colors).greenLength)

private def widen {r t M M' : ℕ}
    (P : StullPrecisionPartition r t M) (h : M ≤ M') :
    StullPrecisionPartition r t M' where
  pieces := P.pieces
  endpoint := P.endpoint
  count_le := P.count_le.trans h
  left := P.left
  right := P.right
  strict := P.strict
  upper := P.upper
  width := P.width

/-- Use the pinned interpolation/growth leaf and round the positive
real chain, retaining the explicit (n), (2n) length losses. -/
theorem stullIntegerProjectionDichotomy
    (A : Set ℕ) (x : PlanePoint)
    (hDim : (1 : ℝ≥0∞) < (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∃ K : ℝ, 0 ≤ K ∧ StullIntegerProjectionDichotomy A x K := by
  obtain ⟨c, hc, hcCost⟩ := stullPrecisionFloorGreenCost A x
  refine ⟨c, hc, ?_⟩
  intro C hC
  let I := stullPrecisionIntegerProfile A x
  let F := stullPrecisionAffineProfile A x
  let m : ℕ := 6*C + 2
  obtain ⟨_, _, s, hs, _⟩ :=
    stullPrecisionIntegerProfile_growth_of_dimension_gt A x hDim
  refine ⟨(s : ℝ) + m, 2 * (m : ℝ), by positivity, by positivity, C * (s+1), ?_⟩
  intro r t hr _htr hrt
  have hstNat : s + 1 ≤ t := by
    by_contra! h
    have hprod := Nat.mul_lt_mul_of_pos_left h (show 0 < C by omega)
    exact (not_lt_of_ge (hr.trans hrt)) hprod
  have htNat : 1 ≤ t := by omega
  have hst : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show s ≤ t by omega)
  have hsr : (s : ℝ) ≤ (r : ℝ) := by linarith [hst, (show (t : ℝ) ≤ (r : ℝ) by exact_mod_cast _htr)]
  have ht : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htNat
  have hlen : (r : ℝ) ≤ (C : ℝ) * (t : ℝ) := by exact_mod_cast hrt
  have hprofile : ∀ i : ℕ, (I.value i : ℝ) = pinnedDistancePrecisionProfile A x i :=
    fun _ => rfl
  let E := c * (Real.logb 2 ((r : ℝ) + 2) + 1)
  have hclose : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (r : ℝ) →
      Green (interpolate I.value) (t : ℝ) a b →
      |((I.value ⌊b⌋₊ : ℝ) - (I.value ⌊a⌋₊ : ℝ)) -
        ((⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ))| ≤ E := by
    intro a b ha hab hb hG
    have k := hcCost r (t : ℝ) a b ha hab.le hb hG
    change |((I.value ⌊b⌋₊ : ℝ) - (⌊b⌋₊ : ℝ)) -
      ((I.value ⌊a⌋₊ : ℝ) - (⌊a⌋₊ : ℝ))| ≤ E at k
    convert k using 2
    ring
  have hround (n : ℕ) (hn : n ≤ m)
      (p : Chain (Admissible (interpolate I.value) (t : ℝ)) 0 (r : ℝ) n) :
      ∃ P : StullPrecisionPartition r t (2 * m + 1),
        ∃ colors : ℕ → StullBootstrapColor,
          StullRoundingIntervalColors A x P colors E ∧
          (P.toBootstrap F colors).nonYellowLength ≤
            p.sum (nonYellow (interpolate I.value)) + (n : ℝ) ∧
          p.sum (greenLength (interpolate I.value) (t : ℝ)) - 2*(n : ℝ) ≤
            (P.toBootstrap F colors).greenLength := by
    obtain ⟨P, colors, hcolors, hy, hg⟩ :=
      stullPrecisionPartition_mixed_round A x I E hprofile htNat p hclose
    refine ⟨widen P (by omega), colors, ?_, ?_, ?_⟩
    · exact hcolors
    · exact hy
    · exact hg
  rcases lemma21_dichotomy I C hC ht hst hsr (Nat.cast_nonneg r) hlen hs with
    ⟨n, hn, p, hp⟩ | ⟨n, hn, p, hp⟩
  · have hnm : n ≤ m := by dsimp [m]; omega
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    obtain ⟨P, colors, hcolors, hy, _⟩ := hround n hnm p
    exact ⟨P, colors, hcolors, Or.inl (by linarith only [hy, hp, hnmR])⟩
  · have hnm : n ≤ m := hn
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    obtain ⟨P, colors, hcolors, _, hg⟩ := hround n hnm p
    exact ⟨P, colors, hcolors, Or.inr (by linarith only [hg, hp, hnmR])⟩

end

end Kolmogorov.PointToSet
