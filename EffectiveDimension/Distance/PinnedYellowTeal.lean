/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedIntervals
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import EffectiveDimension.Line.CompetingLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite-advice information on yellow and teal precision intervals

The precision profiles and colors are those of the planar pinned-distance
formalization. Two-scale point-complexity symmetry converts yellow profile
growth into conditional information and teal profile growth into a
conditional description bound, uniformly in the finite advice condition.

Stull, "Pinned Distance Sets Using Effective Dimension", Lemmas 23 and 24,
pp. 23–26; Lutz–Stull (2020), Lemma 2.6(ii).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

noncomputable section

/-- A yellow interval for the finite-condition precision profile has
at least its length in conditional self-information, up to one
logarithmic error with coefficient chosen after the fixed oracle
and before the point, finite condition, and precisions.

Stull (2022), Lemma 23(ii), pp. 23–24;
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem pinnedDistanceYellow_advised_self_information
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (y : PlanePoint) (t r s : ℕ),
        PinnedDistanceYellowInterval
          (fun k => (advisedPrecisionComplexityNat 2 A y k σ : ℝ))
          t r →
        t ≤ s → s ≤ r →
        (s : ℝ) - (t : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A y y s t σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ :=
    advisedPrecisionComplexity_le_coarse_add_conditional
      2 (by decide) A
  let C : ℝ := |c| + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ y t r s hYellow hts hsr
  have hProfile := hYellow.2 s hts hsr
  have hChain := hc σ y s t hts
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoefficient : c ≤ C := by
    dsimp [C]
    linarith only [le_abs_self c]
  have hError :
      c * Real.logb 2 ((s : ℝ) + 2) + c ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
    have hsrLog :
        Real.logb 2 ((s : ℝ) + 2) ≤
          Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity)
      have hs : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
      linarith only [hs]
    have hCNonneg : 0 ≤ C := hC
    have hlogS : 0 ≤ Real.logb 2 ((s : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith only [hs]
    calc
      c * Real.logb 2 ((s : ℝ) + 2) + c ≤
          C * Real.logb 2 ((s : ℝ) + 2) + C :=
        add_le_add
          (mul_le_mul_of_nonneg_right hCoefficient hlogS)
          hCoefficient
      _ ≤ C * Real.logb 2 ((r : ℝ) + 2) + C := by
        have hprod := mul_le_mul_of_nonneg_left hsrLog hCNonneg
        linarith only [hprod]
  linarith only [hProfile, hChain, hError]

/-- At all sufficiently large right endpoints, the fixed
logarithmic error in advised yellow self-information is absorbed
by any prescribed positive rational fraction of the precision.
The threshold is independent of the point, advice, and endpoints.

Stull (2022), Lemma 23(ii), pp. 23–24. -/
theorem pinnedDistanceYellow_advised_information_eventually
    (A : Set ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (σ : BitString) (y : PlanePoint)
      (t r s : ℕ),
      R ≤ r →
      PinnedDistanceYellowInterval
        (fun k => (advisedPrecisionComplexityNat 2 A y k σ : ℝ))
        t r →
      t ≤ s → s ≤ r →
      (s : ℝ) - (t : ℝ) - (ε : ℝ) * (r : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A y y s t σ : ℝ) := by
  obtain ⟨C, _hC, hYellow⟩ :=
    pinnedDistanceYellow_advised_self_information A
  have hεReal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound C (ε : ℝ) hεReal
  refine ⟨R, ?_⟩
  intro σ y t r s hr hInterval hts hsr
  have hBound := hYellow σ y t r s hInterval hts hsr
  have hSmall := hR r hr
  linarith only [hBound, hSmall]

/-- A teal interval for the finite-condition precision profile
bounds the conditional information in its last refinement by
the interval length and a logarithmic term. The coefficient is
fixed after the base oracle and the point, before the advice
string and all three precision parameters.

Stull (2022), Lemma 24(ii), pp. 25–26;
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem pinnedDistanceTeal_advised_self_information
    (A : Set ℕ) (y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (t r s : ℕ),
        PinnedDistanceTealInterval
          (fun k => (advisedPrecisionComplexityNat 2 A y k σ : ℝ))
          t r →
        t ≤ s → s ≤ r →
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A y y r s σ : ℝ) ≤
          (r : ℝ) - (s : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity
      2 (by decide) A y
  let C : ℝ := |c| + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ t r s hTeal hts hsr
  have hProfile := hTeal.2 s hts hsr
  have hChain := hc σ r s hsr
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoefficient : c ≤ C := by
    dsimp [C]
    linarith only [le_abs_self c]
  have hError :
      c * Real.logb 2 ((r : ℝ) + 2) + c ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C :=
    add_le_add
      (mul_le_mul_of_nonneg_right hCoefficient hLog)
      hCoefficient
  linarith only [hProfile, hChain, hError]

/-- The teal two-scale information bound has arbitrarily small
linear slack at all sufficiently large output precisions. The
threshold is uniform over the advice string, the left endpoint,
and the intermediate precision once the base oracle, point,
and error parameter are fixed.

Stull (2022), Lemma 24(ii), pp. 25–26. -/
theorem pinnedDistanceTeal_advised_information_eventually
    (A : Set ℕ) (y : PlanePoint)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (σ : BitString) (t r s : ℕ),
      R ≤ r →
      PinnedDistanceTealInterval
        (fun k => (advisedPrecisionComplexityNat 2 A y k σ : ℝ))
        t r →
      t ≤ s → s ≤ r →
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A y y r s σ : ℝ) ≤
          (r : ℝ) - (s : ℝ) +
            (ε : ℝ) * (r : ℝ) := by
  obtain ⟨C, _hC, hTeal⟩ :=
    pinnedDistanceTeal_advised_self_information A y
  have hεReal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound C (ε : ℝ) hεReal
  refine ⟨R, ?_⟩
  intro σ t r s hr hInterval hts hsr
  have hBound := hTeal σ t r s hInterval hts hsr
  have hSmall := hR r hr
  linarith only [hBound, hSmall]

end

end Kolmogorov.PointToSet
