/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedEnumerationContexts
import Mathlib.Tactic.Linarith

/-!
# Conditional information in localized line enumeration

The center and the bounded-search output are reconstructed from finite
conditional strings, with a fixed oracle and uniform coding constants.
The rational-vector code is canonicalized by a computable map. No
additional oracle or real-valued search parameter is introduced.

References: D. M. Stull, *The Dimension Spectrum Conjecture for
Planar Lines*, ICALP 2022, Lemma 6; N. Lutz and D. M. Stull,
*Bounding the Dimension of Points on a Line* (2020), Lemma 3.1;
J. H. Lutz and N. Lutz (2018), conditional prefix coding.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- A selected bounded-search output has uniformly bounded relative
prefix complexity given the original finite advice, its entire
localized test word, and the integer search budget.
Stull (2022), Lemma 6, localized enumeration. -/
theorem localizedLine_output_midpoint_condition_cost
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ C : ℝ, ∀ (σ X center : BitString)
      (r m budget : ℕ) (y : BitString),
      y ∈ budgetedSearchOutput A
        (localizedLineTest p₀ M)
        (localizedLineTest_computable p₀ M)
        σ (lineMidpointTestWord X center r m) budget →
      (oraclePrefixComplexityNat A y
        (lineMidpointBudgetContext
          σ X center r m budget) : ℝ) ≤ C := by
  obtain ⟨C, hC⟩ :=
    localizedLine_search_from_augmented_condition A p₀ M
  refine ⟨C, ?_⟩
  intro σ X center r m budget y hy
  simpa only [lineMidpointBudgetContext] using
    hC σ (lineMidpointTestWord X center r m) budget y hy

/-- A computable canonicalization of rational-vector codes changes
conditional oracle prefix complexity by at most one uniform constant,
independently of the output word and its finite condition.
Lutz–Stull (2020), Lemma 3.1, rational-center coding. -/
theorem localizedLine_canonical_code_cost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y condition : BitString),
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 y))
        condition : ℝ) ≤
      (oraclePrefixComplexityNat A y condition : ℝ) + C := by
  let F : BitString → BitString := fun y =>
    rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 y)
  have hF : Computable F := by
    exact (rationalEuclideanVectorCode_computable 2).comp
      (rationalEuclideanVectorDecode_computable 2)
  obtain ⟨c, hc⟩ := oracle_output_map_le A F hF
  refine ⟨(c : ℝ), (Nat.cast_nonneg c), ?_⟩
  intro y condition
  have hnat := hc y condition
  have hreal :
      (oraclePrefixComplexityNat A (F y) condition : ℝ) ≤
        (oraclePrefixComplexityNat A y condition : ℝ) +
          (c : ℝ) := by
    exact_mod_cast hnat
  simpa only [F] using hreal

/-- Every finite string has a constant-length description
relative to any fixed oracle when that string itself is supplied
as the condition. Lutz–Lutz (2018), conditional prefix coding. -/
theorem oraclePrefixComplexityNat_self_bound (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : BitString,
      (oraclePrefixComplexityNat A s s : ℝ) ≤ C := by
  let F : BitString × BitString →. BitString :=
    fun sa => Part.some sa.2
  have hF : PartrecIn {charOracle A} F := by
    have h : Computable (fun sa : BitString × BitString => sa.2) :=
      Computable.snd
    exact h.partrecIn
  obtain ⟨cmap, hmap⟩ := oracle_partial_map_le A F hF
  obtain ⟨clit, hlit⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cmap : ℝ) + |clit|, by positivity, ?_⟩
  intro s
  have hs : s ∈ F ([], s) := Part.mem_some s
  have hmapNat :
      oraclePrefixComplexityNat A s s ≤
        oraclePrefixComplexityNat A [] s + cmap :=
    hmap [] s s hs
  have hmapReal :
      (oraclePrefixComplexityNat A s s : ℝ) ≤
        (oraclePrefixComplexityNat A [] s : ℝ) +
          (cmap : ℝ) := by
    exact_mod_cast hmapNat
  have hlitReal :
      (oraclePrefixComplexityNat A [] s : ℝ) ≤ clit := by
    simpa using hlit ([] : BitString) s
  linarith only [hmapReal, hlitReal, le_abs_self clit]

/-- A computable function of a finite condition has bounded
oracle-relative description length when its original input
is provided as the condition. The bound is uniform over all
finite strings. Lutz–Lutz (2018), conditional coding;
Stull (2022), Lemma 6. -/
theorem oraclePrefixComplexityNat_computable_of_condition
    (A : Set ℕ) (f : BitString → BitString) (hf : Computable f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : BitString,
      (oraclePrefixComplexityNat A (f s) s : ℝ) ≤ C := by
  obtain ⟨cmap, hmap⟩ := oracle_condition_map_le A f hf
  obtain ⟨cself, hcself, hself⟩ :=
    oraclePrefixComplexityNat_self_bound A
  have hC : (0 : ℝ) ≤ (cmap : ℝ) + cself :=
    add_nonneg (Nat.cast_nonneg cmap) hcself
  refine ⟨(cmap : ℝ) + cself, hC, ?_⟩
  intro s
  have hnat :
      oraclePrefixComplexityNat A (f s) s ≤
        oraclePrefixComplexityNat A (f s) (f s) + cmap :=
    hmap (f s) s
  have hreal :
      (oraclePrefixComplexityNat A (f s) s : ℝ) ≤
        (oraclePrefixComplexityNat A (f s) (f s) : ℝ) +
          (cmap : ℝ) := by
    exact_mod_cast hnat
  have hselfBound := hself (f s)
  linarith only [hreal, hselfBound]

/-- The rational midpoint center is recovered from the
finite search condition with a constant-length oracle-relative
description, uniformly in advice and all three integer scales.
Stull (2022), Lemma 6, localized conditional information. -/
theorem lineMidpoint_context_center_cost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ X center : BitString) (r m budget : ℕ),
        (oraclePrefixComplexityNat A center
          (lineMidpointBudgetContext
            σ X center r m budget) : ℝ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    oraclePrefixComplexityNat_computable_of_condition A
      lineMidpointConditionCenter
      lineMidpointConditionCenter_computable
  refine ⟨C, hC, ?_⟩
  intro σ X center r m budget
  simpa only [lineMidpointConditionCenter_spec] using
    hbound (lineMidpointBudgetContext σ X center r m budget)

end Kolmogorov.PointToSet
