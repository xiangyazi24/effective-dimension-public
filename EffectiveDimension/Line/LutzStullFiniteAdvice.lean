/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.FiniteAdvice
import EffectiveDimension.Line.LocalizedEnumerationInformation
import KolmogorovMathlib.Complexity.Incompressibility

/-!
# Lutz–Stull, Bounding the Dimension of Points on a Line, Observation A.6

For arXiv:1612.00143v3, the marker in the printed oracle code can also be
an ordinary data bit. We formalize the obstruction for the uniform prefix
machine and give the estimate for the corrected code.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The oracle printed in Observation A.6, assigning the same bit `b` to
the undefined position `τ₀` in every word. The other positions are one-based. -/
def lutzStull1612_printedAdviceOracle (b : Bool) (τ : BitString) : Set ℕ :=
  {k | k = 2 * τ.length + 1 ∨
    (k ≤ 2 * τ.length ∧ (if k / 2 = 0 then b else τ.getD (k / 2 - 1) false) = true)}

private theorem printedAdviceOracle_mem_of_last (b : Bool) (τ : BitString)
    (hpos : 0 < τ.length) (hlast : τ.getD (τ.length - 1) false = true) (k : ℕ) :
    k ∈ lutzStull1612_printedAdviceOracle b τ ↔
      (if k / 2 = 0 then b else τ.getD (k / 2 - 1) false) = true := by
  change k = 2 * τ.length + 1 ∨
    (k ≤ 2 * τ.length ∧ (if k / 2 = 0 then b else τ.getD (k / 2 - 1) false) = true) ↔ _
  by_cases hk : k ≤ 2 * τ.length
  · simp only [show k ≠ 2 * τ.length + 1 by omega, false_or, hk, true_and]
  · by_cases he : k = 2 * τ.length + 1
    · have hdiv : k / 2 = τ.length := by omega
      rw [hdiv, ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_gt hpos)), hlast]
      simp only [he, true_or]
    · have hindex : τ.length ≤ k / 2 - 1 := by omega
      have hzero : k / 2 ≠ 0 := by omega
      have hget : τ.getD (k / 2 - 1) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hindex]
        rfl
      simp only [he, false_or, hk, false_and, hzero, ite_false, hget, Bool.false_eq_true]

private theorem printedAdviceOracle_extend (b : Bool) (τ : BitString) (u : ℕ)
    (hpos : 0 < τ.length) (hlast : τ.getD (τ.length - 1) false = true) :
    ∃ σ : BitString, τ.length < σ.length ∧ σ.getD (σ.length - 1) false = true ∧
      charPrefix (lutzStull1612_printedAdviceOracle b σ) u =
        charPrefix (lutzStull1612_printedAdviceOracle b τ) u := by
  let zeros : BitString := List.ofFn (fun _ : Fin u => false)
  let σ := τ ++ (zeros ++ [true])
  have hzeros : zeros.length = u := by simp [zeros]
  have hlen : σ.length = τ.length + u + 1 := by simp [σ, hzeros, Nat.add_assoc]
  have hσlast : σ.getD (σ.length - 1) false = true := by
    have hindex : σ.length - 1 = τ.length + u := by omega
    rw [hindex, List.getD_eq_getElem?_getD]
    change (τ ++ (zeros ++ [true]))[τ.length + u]?.getD false = true
    rw [List.getElem?_append_right (by omega : τ.length ≤ τ.length + u)]
    rw [show τ.length + u - τ.length = u by omega]
    rw [List.getElem?_append_right (by omega : zeros.length ≤ u), hzeros, Nat.sub_self]
    rfl
  refine ⟨σ, by omega, hσlast, ?_⟩
  unfold charPrefix
  apply List.map_congr_left
  intro k hk
  have hku := List.mem_range.mp hk
  apply charValue_congr
  rw [printedAdviceOracle_mem_of_last b σ (by omega) hσlast,
    printedAdviceOracle_mem_of_last b τ hpos hlast]
  by_cases hdiv : k / 2 = 0
  · simp only [hdiv, ite_true]
  · simp only [hdiv, ite_false]
    have hi : k / 2 - 1 < u := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    change ((τ ++ (zeros ++ [true]))[k / 2 - 1]?.getD false = true) ↔ _
    by_cases hj : k / 2 - 1 < τ.length
    · rw [List.getElem?_append_left hj]
    · have hbound : k / 2 - 1 - τ.length < zeros.length := by omega
      rw [List.getElem?_append_right (le_of_not_gt hj), List.getElem?_append_left hbound,
        List.getElem?_eq_none (le_of_not_gt hj)]
      simp [zeros, show k / 2 - 1 - τ.length < u by omega]

private theorem printedAdviceOracle_avoids_programs (b : Bool) (P : Finset BitString) :
    ∀ (τ : BitString) (u : ℕ), 0 < τ.length → τ.getD (τ.length - 1) false = true →
      ∃ σ : BitString, τ.length < σ.length ∧ σ.getD (σ.length - 1) false = true ∧
        charPrefix (lutzStull1612_printedAdviceOracle b σ) u =
          charPrefix (lutzStull1612_printedAdviceOracle b τ) u ∧
        ∀ p ∈ P, σ ∉ uniformOraclePrefix (lutzStull1612_printedAdviceOracle b σ) (p, []) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      intro τ u hτpos hτlast
      obtain ⟨σ, hlen, hlast, hprefix⟩ := printedAdviceOracle_extend b τ u hτpos hτlast
      refine ⟨σ, hlen, hlast, hprefix, ?_⟩
      intro p hp
      simp at hp
  | @insert p P _ ih =>
      intro τ u hτpos hτlast
      by_cases hex : ∃ ρ : BitString, τ.length < ρ.length ∧ ρ.getD (ρ.length - 1) false = true ∧
          charPrefix (lutzStull1612_printedAdviceOracle b ρ) u =
            charPrefix (lutzStull1612_printedAdviceOracle b τ) u ∧
          ρ ∈ uniformOraclePrefix (lutzStull1612_printedAdviceOracle b ρ) (p, [])
      · obtain ⟨ρ, hρlen, hρlast, hρprefix, hrun⟩ := hex
        obtain ⟨v, hv⟩ := uApprox_complete (lutzStull1612_printedAdviceOracle b ρ) (p, []) ρ hrun
        obtain ⟨σ, hσlen, hσlast, hσprefix, havoid⟩ :=
          ih ρ (max u v) (by omega) hρlast
        have hpersist : ρ ∈ uniformOraclePrefix (lutzStull1612_printedAdviceOracle b σ) (p, []) := by
          apply uApprox_sound _ (max u v)
          rw [hσprefix]
          exact hv (max u v) (le_max_right _ _)
        have hprefix : charPrefix (lutzStull1612_printedAdviceOracle b σ) u =
            charPrefix (lutzStull1612_printedAdviceOracle b ρ) u := by
          simpa only [take_charPrefix _ (le_max_left u v)] using congrArg (List.take u) hσprefix
        refine ⟨σ, hρlen.trans hσlen, hσlast, hprefix.trans hρprefix, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · intro hrunσ
          exact (Nat.ne_of_lt hσlen) (congrArg List.length (Part.mem_unique hpersist hrunσ))
        · exact havoid q hq
      · obtain ⟨σ, hlen, hlast, hprefix, havoid⟩ := ih τ u hτpos hτlast
        refine ⟨σ, hlen, hlast, hprefix, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact fun hrun => hex ⟨σ, hlen, hlast, hprefix, hrun⟩
        · exact havoid q hq

/-- For any fixed value of the undefined bit `τ₀`, the printed code admits
no constant comparison between oracle prefix complexity and complexity
conditional on the string itself. -/
theorem lutzStull1612_observationA6_counterexample (b : Bool) (c : ℕ) :
    ∃ τ : BitString, uK ∅ τ τ + c < uK (lutzStull1612_printedAdviceOracle b τ) τ [] := by
  have hself : ∃ C : ℕ, ∀ τ : BitString, uK ∅ τ τ ≤ C := by
    obtain ⟨D, -, hD⟩ := oraclePrefixComplexityNat_self_bound ∅
    obtain ⟨C, hC⟩ := exists_uK_oraclePrefixComplexityNat_comparison ∅
    refine ⟨⌈D⌉₊ + C, fun τ => (hC τ τ).1.trans (Nat.add_le_add_right ?_ C)⟩
    exact_mod_cast ((hD τ).trans (Nat.le_ceil D))
  obtain ⟨C, hC⟩ := hself
  classical
  obtain ⟨τ, -, -, -, havoid⟩ := printedAdviceOracle_avoids_programs b
    (programsLe (C + c)).toFinset [true] 0 (by simp) (by rfl)
  refine ⟨τ, (Nat.add_le_add_right (hC τ) c).trans_lt ?_⟩
  by_contra! h
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
    (KP_uniformOraclePrefix_ne_top (lutzStull1612_printedAdviceOracle b τ) τ [])
  rw [← uK_coe] at hlen
  have hpLen : p.length = uK (lutzStull1612_printedAdviceOracle b τ) τ [] := by
    exact_mod_cast hlen
  have hmem : p ∈ (programsLe (C + c)).toFinset := by
    apply List.mem_toFinset.mpr
    apply mem_programsLe
    exact hpLen.le.trans h
  exact havoid p hmem hp

/-- Observation A.6 with a separate length signal on the even positions.
Both estimates hold with one constant, uniformly over the base oracle. -/
theorem lutzStull1612_observationA6 :
    ∃ c : ℕ, ∀ (O : Set ℕ) (τ σ : BitString),
      uK (oracleJoin O (finiteAdviceOracle τ)) σ [] ≤ uK O σ τ + c ∧
      uK O σ τ ≤ uK (oracleJoin O (finiteAdviceOracle τ)) σ [] + c := by
  obtain ⟨c₁, h₁⟩ := uK_join_le_of_encoding (g := fun q => q.2) Computable.snd
  obtain ⟨c₂, h₂⟩ := uK_le_join_of_decoding (h := fun w => some ([], w))
    (Computable.option_some.comp (Computable.pair (Computable.const []) Computable.id))
  refine ⟨max c₁ c₂, fun O σ x => ⟨(h₁ O σ x []).trans ?_, (h₂ O σ [] σ x rfl).trans ?_⟩⟩
  · exact Nat.add_le_add_left (le_max_left _ _) _
  · exact Nat.add_le_add_left (le_max_right _ _) _

end Kolmogorov.PointToSet
