/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullFirstScaleGeometry
import EffectiveDimension.Spectrum.StullInitialBlock

/-!
# Finite-scale counterexamples to Proposition 16(2) and Lemma 20(2)

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Proposition 16(2) and Lemma 20(2). Complexities in this module are those of the
reference machine of `StullReferenceMachine`: an optimal oracle prefix machine
with three short literal outputs and a sixteen-bit simulation tag. The same
machine defines the precision complexities, the scale schedule of Section 5.2
and the relative randomness (12) of the filler.

* Lemma 20(2) fails at precision four for the reciprocal shifts of indices one
  and two, whenever the slope lies in `(16, 16 + 1/128)` and the intercept in
  `(10, 10 + 1/128)`.
* Proposition 16(2) fails at the first scale `h₁ = 4` with `r = 4` for a line
  of effective dimension two, for every continuation whose first stage is zero,
  as the construction permits for small stages.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem stull_logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
  norm_num

/-- Stull, arXiv:2102.00134v3, Lemma 20(2). Let the base `x` be the dyadic
rational with binary word `00`, so that `s h_j = 2` and `h_j = 4`, and let the
reciprocal points be `x_n = x + 2^(n-4)/a`. At precision `r = 4` the points
`x_1` and `x_2` have costs at most three and at least sixteen on the reference
machine. The printed bound `|K_r(P_2) - K_r(P_1)| < 2 - 1 + log₂ r` fails. -/
theorem stull2102_lemma20_two_false (a b : ℝ)
    (ha : 16 < a) (hb : 10 < b) (hb' : b < 10 + 1 / 128) :
    let x : ℝ := ((Kolmogorov.bitsValue ([false, false] : BitString) : ℚ) : ℝ)
    let P := fun n : ℕ => linePoint a b (x + dyadicRadius (4 - n) / a)
    stullReferencePrecisionNat 2 ∅ (P 1) 4 ≤ 3 ∧
    16 ≤ stullReferencePrecisionNat 2 ∅ (P 2) 4 ∧
    ¬ (|(stullReferencePrecisionNat 2 ∅ (P 2) 4 : ℝ) -
        (stullReferencePrecisionNat 2 ∅ (P 1) 4 : ℝ)| <
      ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + Real.logb 2 ((4 : ℕ) : ℝ)) := by
  intro x P
  have hx : x = 0 := by
    simp only [x]
    norm_num [Kolmogorov.bitsValue, Kolmogorov.bitsNum]
  have hP (n : ℕ) : P n = linePoint a b (dyadicRadius (4 - n) / a) := by
    simp only [P, hx, zero_add]
  obtain ⟨h1, h2, h3⟩ := stull2102_first_reciprocal_dist a b ha hb hb'
  have hup : stullReferencePrecisionNat 2 ∅ (P 1) 4 ≤ 3 := by
    rw [hP]
    exact stullReferencePrecisionNat_le_three_shift ∅ _ 4 h1
  have hlow : 16 ≤ stullReferencePrecisionNat 2 ∅ (P 2) 4 := by
    rw [hP]
    exact stullReferencePrecisionNat_sixteen_le ∅ _ 4 h2 h3
  refine ⟨hup, hlow, ?_⟩
  intro hlt
  have hup' : (stullReferencePrecisionNat 2 ∅ (P 1) 4 : ℝ) ≤ 3 := by exact_mod_cast hup
  have hlow' : (16 : ℝ) ≤ (stullReferencePrecisionNat 2 ∅ (P 2) 4 : ℝ) := by
    exact_mod_cast hlow
  have hlog : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat]
    exact stull_logb_two_four
  rw [hlog] at hlt
  have hle := le_abs_self ((stullReferencePrecisionNat 2 ∅ (P 2) 4 : ℝ) -
    (stullReferencePrecisionNat 2 ∅ (P 1) 4 : ℝ))
  norm_num at hlt
  linarith only [hle, hlt, hup', hlow']

private theorem stull_scalar_center (x : ℝ) (h0 : 0 ≤ x) (h1 : x < dyadicRadius 4) :
    dist (rationalEuclideanPoint ![(1 / 32 : ℚ)]) (euclideanOne x) < dyadicRadius 4 := by
  have hcenter : rationalEuclideanPoint ![(1 / 32 : ℚ)] = euclideanOne ((1 / 32 : ℚ) : ℝ) := by
    apply PiLp.ext
    intro j
    rw [rationalEuclideanPoint_apply]
    fin_cases j
    rfl
  have hrad : dyadicRadius 4 = (1 / 16 : ℝ) := by norm_num [dyadicRadius]
  rw [hcenter, euclideanOne_dist, Real.dist_eq, hrad]
  rw [hrad] at h1
  push_cast
  rw [abs_lt]
  constructor <;> linarith only [h0, h1]

/-- For a stream whose first stage is zero, the first four digits are zero when
the filler starts with four zeros. -/
private theorem stull_stream_prefix_zero {β : ℝ} {h n : ℕ → ℕ} {y w : ℕ → Bool}
    (h0 : h 0 = 2) (hfirst : h 1 = 4) (hn : n 1 = 0) (hy : ∀ i < 4, y i = false)
    (hw : IsIndexedReciprocalBlockStream β (fun _ => (1 / 2 : ℚ)) h n y w) :
    ∀ i < 4, w i = false := by
  intro i hi
  by_cases hlow : i < 2
  · exact (hw.1 i (by rw [h0]; exact hlow)).trans (hy i hi)
  · obtain ⟨_, _, hcont⟩ := hw.2 1 one_pos
    have hcut : highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h 1 = 2 := by
      have := stull_half_cut h 1
      omega
    have hbit := hcont i (by rw [hcut]; omega) (by rw [hfirst]; exact hi)
    rw [hn, reciprocalContinuationWord_zero] at hbit
    rw [hbit]
    simp

private theorem stull_binaryReal_first_four_zero (w : ℕ → Bool)
    (hcan : HasCanonicalBinaryExpansion w) (hw : ∀ i < 4, w i = false) :
    0 ≤ binaryReal w ∧ binaryReal w < dyadicRadius 4 := by
  have hpre : binaryPrefix w 4 = List.replicate 4 false := by
    apply List.ext_getElem
    · simp only [binaryPrefix_length, List.length_replicate]
    · intro i hi _
      have hi' : i < 4 := by simpa only [binaryPrefix_length] using hi
      simp only [binaryPrefix, List.getElem_map, List.getElem_range,
        List.getElem_replicate, hw i hi']
  have hval : Kolmogorov.bitsValue (binaryPrefix w 4) = 0 := by
    rw [hpre]
    norm_num [Kolmogorov.bitsValue, Kolmogorov.bitsNum]
  have hupper := binaryReal_prefix_strict_upper w hcan 4
  rw [hval, Rat.cast_zero, zero_add] at hupper
  refine ⟨?_, by simpa only [dyadicRadius, inv_pow, one_div] using hupper⟩
  unfold binaryReal
  exact tsum_nonneg (by intro i; split_ifs <;> positivity)

/-- Stull, arXiv:2102.00134v3, Proposition 16(2). There are a line of effective
dimension two and a filler satisfying (12) on the reference machine for which
the first scale is `h₁ = 4`. Every stream with the printed copy structure,
a zero first continuation and half-rate cuts then satisfies
`K_4(x | a, b) ≤ 1`, and also `K₄^{a,b}(x) ≤ 1`, while the printed bound
asks for `s h₁ + r - h₁ = 2` at `r = 4`, which lies in `[h₁, s h₂)`. -/
theorem stull2102_proposition16_two_false :
    ∃ (a b x : ℝ) (h : ℕ → ℕ),
      (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = 2 ∧
      IsStullFirstHittingSchedule a b h ∧ h 1 = 4 ∧
      (∃ D : ℕ, ∀ r : ℕ, r ≤ (KP (stullReferenceMachine (lineParameterOracle ∅ a b))
        (binaryPrefix (signedBinaryBit x) r) []).toNat + D) ∧
      (∃ (n : ℕ → ℕ) (w : ℕ → Bool), n 1 = 0 ∧
        IsIndexedReciprocalBlockStream a⁻¹ (fun _ => (1 / 2 : ℚ)) h n (signedBinaryBit x) w ∧
        HasCanonicalBinaryExpansion w) ∧
      ∀ (n : ℕ → ℕ) (w : ℕ → Bool), n 1 = 0 →
        IsIndexedReciprocalBlockStream a⁻¹ (fun _ => (1 / 2 : ℚ)) h n (signedBinaryBit x) w →
        HasCanonicalBinaryExpansion w →
        h 1 ≤ 4 ∧ (4 : ℝ) < (1 / 2 : ℝ) * (h 2 : ℝ) ∧
        (stullReferenceConditionalPrecisionNat 1 2 ∅ (euclideanOne (binaryReal w))
          (lineParameters a b) 4 4 : ℝ) <
          (highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h 1 : ℝ) + ((4 : ℕ) : ℝ) -
            (h 1 : ℝ) ∧
        (stullReferencePrecisionNat 1 (lineParameterOracle ∅ a b)
          (euclideanOne (binaryReal w)) 4 : ℝ) <
          (highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h 1 : ℝ) + ((4 : ℕ) : ℝ) -
            (h 1 : ℝ) := by
  obtain ⟨a, b, ha, ha', hb, hb', hDim⟩ := stull2102_exists_parameters_near
  have ha16 : 16 < a := ha
  have hNear := stull2102_first_parameters_dist a b ha ha' hb hb'
  obtain ⟨h, hh, hfirst⟩ := stull2102_exists_firstHittingSchedule a b hDim hNear
  obtain ⟨x, D, hx₀, hx₄, hzero, _, hRandom⟩ :=
    stull2102_exists_zero_prefix_filler (lineParameterOracle ∅ a b)
  have hβ : 0 < a⁻¹ ∧ a⁻¹ < 1 / 8 := by
    refine ⟨inv_pos.mpr (by linarith only [ha16]), ?_⟩
    have hle : 1 / a ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) ha16.le
    rw [← one_div]
    linarith only [hle]
  obtain ⟨w₀, hw₀, _, hcan₀, _, _⟩ :=
    stull2102_exists_zero_continuation_stream a b x h hh hfirst hβ hzero
  refine ⟨a, b, x, h, hDim, hh, hfirst, ⟨D, hRandom⟩,
    ⟨fun _ => 0, w₀, rfl, hw₀, hcan₀⟩, ?_⟩
  intro n w hn hw hcan
  have hcut : highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h 1 = 2 := by
    have := stull_half_cut h 1
    omega
  have hfour := stull_stream_prefix_zero hh.1 hfirst hn hzero hw
  obtain ⟨hw₁, hw₂⟩ := stull_binaryReal_first_four_zero w hcan hfour
  have hscalar := stull_scalar_center (binaryReal w) hw₁ hw₂
  have hone := stullReferenceConditionalPrecisionNat_le_one ∅ (euclideanOne (binaryReal w))
    (lineParameters a b) 4 4 hscalar
  have hone' := stullReferencePrecisionNat_le_one_scalar (lineParameterOracle ∅ a b)
    (euclideanOne (binaryReal w)) 4 hscalar
  have h16 : 16 ≤ h 2 := by
    simpa [hfirst] using hh.growth 1
  have h16' : (16 : ℝ) ≤ (h 2 : ℝ) := by exact_mod_cast h16
  rw [hcut, hfirst]
  refine ⟨le_rfl, by linarith only [h16'], ?_, ?_⟩
  · have : (stullReferenceConditionalPrecisionNat 1 2 ∅ (euclideanOne (binaryReal w))
        (lineParameters a b) 4 4 : ℝ) ≤ 1 := by exact_mod_cast hone
    push_cast
    linarith only [this]
  · have : (stullReferencePrecisionNat 1 (lineParameterOracle ∅ a b)
        (euclideanOne (binaryReal w)) 4 : ℝ) ≤ 1 := by exact_mod_cast hone'
    push_cast
    linarith only [this]

end Kolmogorov.PointToSet
