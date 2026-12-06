/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapChordSeparation
import EffectiveDimension.Distance.PinnedDistanceChordCoarse
import EffectiveDimension.Distance.PinnedDistanceChordDirectionCode

namespace Kolmogorov.PointToSet

noncomputable section

private theorem capShort_advised_mono (A : Set ℕ) (y : PlanePoint) (σ : BitString)
    (s s' : ℕ) (hs : s ≤ s') :
    advisedPrecisionComplexityNat 2 A y s σ ≤
      advisedPrecisionComplexityNat 2 A y s' σ := by
  unfold advisedPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_ (advisedPrecisionComplexity_finite 2 A y s' σ)
  unfold advisedPrecisionComplexity
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i (iInf_le_of_le (hi.trans_le (dyadicRadius_antitone hs)) le_rfl)

private theorem capShort_advised_output_mono (A : Set ℕ) (x y : PlanePoint)
    (σ : BitString) (s s' r : ℕ) (hs : s ≤ s') :
    advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y s r σ ≤
      advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y s' r σ := by
  unfold advisedConditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_ (advisedConditionalPrecisionComplexity_finite
    2 2 (by decide) (by decide) A x y s' r σ)
  unfold advisedConditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  apply le_iSup_of_le j
  apply le_iSup_of_le hj
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i (iInf_le_of_le (hi.trans_le (dyadicRadius_antitone hs)) le_rfl)

/-- The two shared coding estimates yield the short-chord row with
a universal *one-bit* shift, due only to the floor/ceil convention
for the annulus. The boundary s=r preserves precision zero. -/
theorem pinned28ShortChordCoding_proved (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    Pinned28ShortChordCoding A x y := by
  obtain ⟨a, ha, hcoarse⟩ := pinnedDistanceChordCoarseChain A y
  obtain ⟨b, hb, hdir⟩ := pinnedDistanceChordDirectionFromFineGrid A x y hxy
  refine ⟨1, a + b, add_nonneg ha hb, ?_⟩
  intro z σ r hyz hsmall hrz heq s hs
  obtain ⟨hsr, hlo, hhi⟩ := pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz
  change s ≤ r at hsr
  change dyadicRadius (s+1) < dist y z at hlo
  change dist y z ≤ dyadicRadius s at hhi
  classical
  let q := if dist y z = dyadicRadius s then s else s+1
  have hsq : s ≤ q := by dsimp [q]; split <;> omega
  have hqr : q ≤ r := by
    dsimp [q]
    split
    · exact hsr
    · rename_i hn
      have hlt : s < r := by
        by_contra! hrr
        have hEq : s = r := by omega
        exact hn (le_antisymm hhi (by simpa [hEq] using hrz))
      omega
  have hhalf : r-q ≤ q := by omega
  have hcut : r-s-1 ≤ r-q := by dsimp [q]; split <;> omega
  have h2 : 2 * dyadicRadius (s+1) = dyadicRadius s := by
    simp [dyadicRadius, pow_succ, mul_comm]
  have hQr : dyadicRadius q ≤ dist z y := by
    rw [dist_comm z y]
    dsimp [q]
    split
    · rename_i he
      exact he.ge
    · exact hlo.le
  have hQh : dist z y < 2 * dyadicRadius q := by
    rw [dist_comm z y]
    dsimp [q]
    split
    · linarith only [hhi, dyadicRadius_pos s]
    · rename_i hn
      rw [h2]
      exact lt_of_le_of_ne hhi hn
  have hC := hcoarse z r q σ hqr hQh.le
  have hD := hdir z r q σ hyz.symm heq hqr hhalf hQr hQh
  have hM : (advisedPrecisionComplexityNat 2 A y s σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A y q σ : ℝ) := by
    exact_mod_cast capShort_advised_mono A y σ s q hsq
  have hO : (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A (pinnedRadialDirection x y) y (r-s-1) r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A (pinnedRadialDirection x y) y (r-q) r σ : ℝ) := by
    exact_mod_cast capShort_advised_output_mono A (pinnedRadialDirection x y) y σ (r-s-1)
      (r-q) r hcut
  unfold pinned28Log
  rw [add_mul]
  linarith only [hC, hD, hM, hO]

/-- The exact cap outer row, using only the direction-uniform
projection theorem beyond the original Theorem 28 conditions. -/
theorem pinned28CapOuterSeparation_of_projection
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x) :
    Pinned28CapOuterSeparation d A x y :=
  pinned28CapOuterSeparation_of_projection_and_shortCoding d A x y hd h h13
    (pinned28ShortChordCoding_proved A x y h.1.1)

end

end Kolmogorov.PointToSet
