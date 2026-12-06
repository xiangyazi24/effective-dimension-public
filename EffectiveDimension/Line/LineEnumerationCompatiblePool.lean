/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumeration
import EffectiveDimension.Line.LineEnumerationEffectivePrograms

/-!
# The compatible pool of budgeted line descriptions

For Lutz–Stull, arXiv:1612.00143, Lemma 6. The eventual compatible outputs
form a finite set, with a cardinality bounded by the total program budget.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private noncomputable def lineCompatibleStableStage (k : ℕ) : ℕ :=
  Classical.choose (lineBudgetProgramPrefix_stabilizes k)

/-- The distinct compatible outputs of the ordinary budgeted programs. -/
noncomputable def lineCompatiblePool (p₀ : Fin 2 → ℚ) (M : ℚ) (k : ℕ)
    (query : BitString) : Finset BitString :=
  ((lineBudgetProgramPrefix (k, lineCompatibleStableStage k)).filter
    (lineEnumerationTest p₀ M query)).toFinset

/-- A word belongs to the compatible pool precisely when some finite
stage lists it and it passes the compatibility test. -/
theorem lineCompatiblePool_mem_stage (p₀ : Fin 2 → ℚ) (M : ℚ) (k : ℕ)
    (query w : BitString) :
    w ∈ lineCompatiblePool p₀ M k query ↔
      ∃ t : ℕ, w ∈ (lineBudgetProgramPrefix (k, t)).filter (lineEnumerationTest p₀ M query) := by
  unfold lineCompatiblePool
  rw [List.mem_toFinset]
  constructor
  · exact fun h => ⟨lineCompatibleStableStage k, h⟩
  · rintro ⟨t, hw⟩
    obtain ⟨hw, ht⟩ := List.mem_filter.mp hw
    obtain ⟨tail, htail⟩ := (Classical.choose_spec (lineBudgetProgramPrefix_stabilizes k)).1 t
    apply List.mem_filter.mpr
    refine ⟨?_, ht⟩
    change w ∈ lineBudgetProgramPrefix (k, Classical.choose (lineBudgetProgramPrefix_stabilizes k))
    rw [← htail]
    exact List.mem_append_left _ hw

/-- Pool membership is exactly the ordinary complexity budget and the
computable incidence test. -/
theorem lineCompatiblePool_mem_iff (p₀ : Fin 2 → ℚ) (M : ℚ) (k : ℕ)
    (query w : BitString) :
    w ∈ lineCompatiblePool p₀ M k query ↔
      oracleComplexity ∅ w ≤ k ∧ lineEnumerationTest p₀ M query w = true := by
  rw [lineCompatiblePool_mem_stage]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hm, hb⟩ := List.mem_filter.mp ht
    exact ⟨lineBudgetProgramPrefix_complexity_le k t hm, hb⟩
  · rintro ⟨hbudget, htest⟩
    obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
      (exists_optimalOraclePrefix_finite ∅ w [])
    have hLen : p.length = oracleComplexity ∅ w :=
      ENat.natCast_inj.mp (hlen.trans (oraclePrefixComplexity_coe ∅ w []).symm)
    have hm := (Classical.choose_spec (lineBudgetProgramPrefix_stabilizes k)).2
      p w (hLen.trans_le hbudget) hp
    change w ∈ lineBudgetProgramPrefix (k, lineCompatibleStableStage k) at hm
    exact ⟨lineCompatibleStableStage k, List.mem_filter.mpr ⟨hm, htest⟩⟩

/-- Any final source prefix has at least as many compatible occurrences as
the compatible pool has distinct outputs. -/
theorem lineCompatiblePool_card_le_stage (p₀ : Fin 2 → ℚ) (M : ℚ)
    (k t : ℕ) (query : BitString)
    (hfinal : ∀ s, lineBudgetProgramPrefix (k, s) <+: lineBudgetProgramPrefix (k, t)) :
    (lineCompatiblePool p₀ M k query).card ≤
      ((lineBudgetProgramPrefix (k, t)).filter (lineEnumerationTest p₀ M query)).length := by
  classical
  let L := (lineBudgetProgramPrefix (k, t)).filter (lineEnumerationTest p₀ M query)
  have hsub : lineCompatiblePool p₀ M k query ⊆ L.toFinset := by
    intro w hw
    obtain ⟨s, hs⟩ := (lineCompatiblePool_mem_stage p₀ M k query w).mp hw
    obtain ⟨hs, ht⟩ := List.mem_filter.mp hs
    obtain ⟨tail, htail⟩ := hfinal s
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by
      rw [← htail]
      exact List.mem_append_left _ hs, ht⟩)
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

/-- The pool fits within the total number of programs of length at most k. -/
theorem lineCompatiblePool_card_lt (p₀ : Fin 2 → ℚ) (M : ℚ) (k : ℕ) (query : BitString) :
    (lineCompatiblePool p₀ M k query).card < 2 ^ (k + 1) := by
  unfold lineCompatiblePool
  exact ((List.toFinset_card_le _).trans (List.length_filter_le _ _)).trans_lt
    (lineBudgetProgramPrefix_length_lt k (lineCompatibleStableStage k))

end Kolmogorov.PointToSet
