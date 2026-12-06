/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullEvenFirstHitting
import EffectiveDimension.Spectrum.StullHalfRateSelection

/-!
# Selected finite-scale failure of Proposition 16(2)

Stull, arXiv:2102.00134v3, Section 5.2, Lemma 15 and Proposition 16(2).
Use the same reference prefix machine, an exact even first-hitting
tower and a canonical stream with genuinely selected later endpoints.
The initial zero continuation yields a one-bit conditional description
at precision four, whereas the error-free inequality demands two bits.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

noncomputable section

/-- Stull (2022), Proposition 16(2), with all half-rate cuts integral
and with the later continuation words satisfying the endpoint
selection criterion of Lemma 15 (with its corrected binding).
The counterexample is realized by a single canonical reciprocal
stream, not by an arbitrary numerical information profile.

The parameters have full lower effective dimension, the schedule
consists of actual first-hitting precisions, and the filler satisfies
bounded prefix deficiency on the same reference machine.
The first stage nevertheless violates the error-free conditional
information inequality. -/
theorem stull2102_proposition16_selected_counterexample :
    ∃ (a b y : ℝ) (h n : ℕ → ℕ) (w : ℕ → Bool) (J D : ℕ),
      16 < a ∧
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters a b)).1 = 2 ∧
      IsStullFirstHittingSchedule a b h ∧
      h 0 = 2 ∧ h 1 = 4 ∧ (∀ j, 2 ∣ h j) ∧
      0 ≤ y ∧ y < 1 ∧
      (∀ r : ℕ, r ≤
        (KP (stullReferenceMachine (lineParameterOracle ∅ a b))
          (binaryPrefix (signedBinaryBit y) r) []).toNat + D) ∧
      IsIndexedReciprocalBlockStream (1/a) (fun _ => (1/2 : ℚ))
        h n (signedBinaryBit y) w ∧ HasCanonicalBinaryExpansion w ∧
      2 ≤ J ∧
      (∀ j, 0 < j → j < J → n j = 0) ∧
      (∀ j, J ≤ j → ∀ x : ℝ, 0 ≤ x → x < 1 →
        (∀ i < h j, signedBinaryBit x i = w i) →
        |(stullReferencePrecisionNat 2 ∅ (linePoint a b x) (h j) : ℝ) -
          (3/2 : ℝ) * (h j : ℝ)| < (h j : ℝ) / (j : ℝ)) ∧
      h 1 ≤ 4 ∧ (4 : ℝ) < (1/2 : ℝ) * (h 2 : ℝ) ∧
      (stullReferenceConditionalPrecisionNat 1 2 ∅
        (euclideanOne (binaryReal w)) (lineParameters a b) 4 4 : ℝ) <
        (1/2 : ℝ) * (h 1 : ℝ) + 4 - (h 1 : ℝ) := by
  obtain ⟨a, b, h, C, ha, _, _, _, hDim, hSchedule, h0, h1,
    hTower, hEven, hC, hParam⟩ := stull2102_exists_even_firstHitting
  obtain ⟨y, D, hy0, hy4, hyZero, hyRandom, hyDef⟩ :=
    stull2102_exists_zero_prefix_filler (lineParameterOracle ∅ a b)
  have hy1 : y < 1 := by
    have hr : dyadicRadius 4 = (1 / 16 : ℝ) := by
      norm_num [dyadicRadius]
    linarith only [hy4, hr]
  obtain ⟨J, n, w, hJ, hStream, hCanonical, hEarly, hSelected⟩ :=
    stull2102_halfRate_endpoint_selection a b ha h h0 hTower C hC hParam
      y ⟨hy0, hy1⟩ hyRandom hyZero
  have hFirstZero : n 1 = 0 :=
    hEarly 1 (by norm_num) (by omega)
  have hCut : highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h 1 = 2 := by
    rw [stull_half_cut, h1]
  have hFour : ∀ i < 4, w i = false := by
    intro i hi
    by_cases hlow : i < 2
    · exact (hStream.1 i (by rw [h0]; exact hlow)).trans (hyZero i hi)
    · obtain ⟨_, _, hCopy⟩ := hStream.2 1 one_pos
      have hbit := hCopy i (by rw [hCut]; omega) (by rw [h1]; exact hi)
      rw [hFirstZero, reciprocalContinuationWord_zero] at hbit
      rw [hbit]
      simp
  have hPrefix : binaryPrefix w 4 = List.replicate 4 false := by
    apply List.ext_getElem
    · simp only [binaryPrefix_length, List.length_replicate]
    · intro i hi _
      have hi' : i < 4 := by simpa only [binaryPrefix_length] using hi
      simp only [binaryPrefix, List.getElem_map, List.getElem_range,
        List.getElem_replicate, hFour i hi']
  have hValue : Kolmogorov.bitsValue (binaryPrefix w 4) = 0 := by
    rw [hPrefix]
    norm_num [Kolmogorov.bitsValue, Kolmogorov.bitsNum]
  have hUpper := binaryReal_prefix_strict_upper w hCanonical 4
  rw [hValue, Rat.cast_zero, zero_add] at hUpper
  have hw4 : binaryReal w < dyadicRadius 4 := by
    simpa only [dyadicRadius, inv_pow, one_div] using hUpper
  have hw0 : 0 ≤ binaryReal w := by
    unfold binaryReal
    exact tsum_nonneg (by intro i; split_ifs <;> positivity)
  have hCenter :
      rationalEuclideanPoint ![(1 / 32 : ℚ)] =
        euclideanOne ((1 / 32 : ℚ) : ℝ) := by
    apply PiLp.ext
    intro i
    rw [rationalEuclideanPoint_apply]
    fin_cases i
    rfl
  have hNear :
      dist (rationalEuclideanPoint ![(1 / 32 : ℚ)])
        (euclideanOne (binaryReal w)) < dyadicRadius 4 := by
    have hr : dyadicRadius 4 = (1 / 16 : ℝ) := by
      norm_num [dyadicRadius]
    rw [hCenter, euclideanOne_dist, Real.dist_eq, hr]
    rw [hr] at hw4
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [hw0, hw4]
  have hCost := stullReferenceConditionalPrecisionNat_le_one ∅
    (euclideanOne (binaryReal w)) (lineParameters a b) 4 4 hNear
  have hCostReal :
      (stullReferenceConditionalPrecisionNat 1 2 ∅
        (euclideanOne (binaryReal w)) (lineParameters a b) 4 4 : ℝ) ≤ 1 := by
    exact_mod_cast hCost
  have h2 : h 2 = 16 := by
    change h (1 + 1) = 16
    rw [hTower 1, h1]
    norm_num
  refine ⟨a, b, y, h, n, w, J, D, ha, hDim, hSchedule,
    h0, h1, hEven, hy0, hy1, hyDef, hStream, hCanonical,
    hJ, hEarly, hSelected, h1.le, ?_, ?_⟩
  · rw [h2]
    norm_num
  · rw [h1]
    push_cast
    linarith only [hCostReal]

end

end Kolmogorov.PointToSet
