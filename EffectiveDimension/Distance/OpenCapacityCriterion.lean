/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ChoquetCapacity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact

/-! Open approximation and strong subadditivity reduce the increasing-union
axiom to an increasing chain of open sets. -/

namespace MeasureTheory

open Set
open scoped ENNReal NNReal BigOperators

/-- Increasing open-chain continuity of an outer regular submodular
functional implies increasing continuity for arbitrary sets. -/
theorem capacity_iUnion_of_open_chain
    {X : Type*} [TopologicalSpace X] {c : Set X → ℝ≥0∞}
    (hm : ∀ ⦃s t : Set X⦄, s ⊆ t → c s ≤ c t)
    (hfin : c univ ≠ ⊤)
    (hsub : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (hreg : ∀ (s : Set X) (ε : ℝ≥0∞), 0 < ε →
      ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧ c U ≤ c s + ε)
    (hO : ∀ U : ℕ → Set X, Monotone U → (∀ n, IsOpen (U n)) →
      c (⋃ n, U n) = ⨆ n, c (U n))
    (s : ℕ → Set X) (hs : Monotone s) :
    c (⋃ n, s n) = ⨆ n, c (s n) := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let δ (n : ℕ) : ℝ≥0∞ := (ε : ℝ≥0∞) * 2 ^ (-1 - n : ℤ)
    have hd (n : ℕ) : 0 < δ n := by
      exact ENNReal.mul_pos (by exact_mod_cast hε.ne') (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne'
    have ht : (∑' n, δ n) = (ε : ℝ≥0∞) := by
      simp [δ, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one]
    choose U hUo hUs hUc using fun n : ℕ => hreg (s n) (δ n) (hd n)
    let V (n : ℕ) := ⋃ k ≤ n, U k
    have hVo (n : ℕ) : IsOpen (V n) := isOpen_iUnion fun k => isOpen_iUnion fun _ => hUo k
    have hVmono : Monotone V := by
      intro m n h x hx
      simp only [V, mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, hi.trans h, hxi⟩
    have hss (n : ℕ) : s n ⊆ V n :=
      (hUs n).trans (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl Subset.rfl))
    have hVu (n : ℕ) : V (n + 1) = V n ∪ U (n + 1) := by
      ext x
      simp only [V, mem_iUnion, exists_prop, mem_union]
      constructor
      · rintro ⟨k, hk, hx⟩
        by_cases h : k ≤ n
        · exact Or.inl ⟨k, h, hx⟩
        · have e : k = n + 1 := by omega
          exact Or.inr (e ▸ hx)
      · rintro (⟨k, hk, hx⟩ | hx)
        · exact ⟨k, hk.trans (Nat.le_succ _), hx⟩
        · exact ⟨n + 1, le_rfl, hx⟩
    have hVzero : V 0 = U 0 := by
      ext x
      simp [V]
    have hbound : ∀ n, c (V n) ≤ c (s n) + ∑ k ∈ Finset.range (n + 1), δ k := by
      intro n
      induction n with
      | zero =>
        simpa [hVzero] using hUc 0
      | succ n ih =>
        have hcross : s n ⊆ V n ∩ U (n + 1) :=
          subset_inter (hss n) ((hs (Nat.le_succ _)).trans (hUs _))
        have hcancel : c (s n) ≠ ⊤ := ne_top_of_le_ne_top hfin (hm (subset_univ _))
        apply ENNReal.le_of_add_le_add_right hcancel
        rw [hVu n, Finset.sum_range_succ]
        calc
          c (V n ∪ U (n + 1)) + c (s n)
              ≤ c (V n ∪ U (n + 1)) + c (V n ∩ U (n + 1)) :=
            add_le_add le_rfl (hm hcross)
          _ ≤ c (V n) + c (U (n + 1)) := hsub _ _
          _ ≤ (c (s n) + ∑ k ∈ Finset.range (n + 1), δ k) +
              (c (s (n + 1)) + δ (n + 1)) := add_le_add ih (hUc _)
          _ = c (s (n + 1)) + ((∑ k ∈ Finset.range (n + 1), δ k) + δ (n + 1)) + c (s n) := by
            ac_rfl
    calc
      c (⋃ n, s n) ≤ c (⋃ n, V n) := hm (iUnion_mono hss)
      _ = ⨆ n, c (V n) := hO _ hVmono hVo
      _ ≤ (⨆ n, c (s n)) + ε := by
        refine iSup_le fun n => (hbound n).trans (add_le_add (le_iSup (fun n => c (s n)) n) ?_)
        rw [← ht]
        exact ENNReal.sum_le_tsum _
  · exact iSup_le fun n => hm (subset_iUnion _ n)

/-- Open regularity gives closed-chain continuity on a compact space. -/
theorem capacity_iInter_closed_of_open_approx
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {c : Set X → ℝ≥0∞}
    (hm : ∀ ⦃s t : Set X⦄, s ⊆ t → c s ≤ c t)
    (hreg : ∀ (s : Set X) (ε : ℝ≥0∞), 0 < ε →
      ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧ c U ≤ c s + ε)
    (s : ℕ → Set X) (hs : Antitone s) (hcl : ∀ n, IsClosed (s n)) :
    c (⋂ n, s n) = ⨅ n, c (s n) := by
  apply le_antisymm
  · exact le_iInf fun n => hm (iInter_subset _ n)
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨U, hUo, hUs, hUc⟩ := hreg (⋂ n, s n) ε (by exact_mod_cast hε)
    have hN : ∃ n, s n ⊆ U := by
      by_contra! h
      have hc : (⋂ n, s n ∩ Uᶜ).Nonempty :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n => s n ∩ Uᶜ)
          (fun n => inter_subset_inter_left _ (hs (Nat.le_succ _)))
          (fun n => (not_subset.mp (h n)).imp fun _ hx => hx)
          ((hcl 0).inter hUo.isClosed_compl).isCompact
          (fun n => (hcl n).inter hUo.isClosed_compl)
      obtain ⟨x, hx⟩ := hc
      have hxK : x ∈ ⋂ n, s n := mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
      exact (mem_iInter.mp hx 0).2 (hUs hxK)
    obtain ⟨n, hn⟩ := hN
    exact (iInf_le (fun n => c (s n)) n).trans ((hm hn).trans hUc)

/-- A useful compact-space criterion: the analytic input still needed is
increasing continuity on opens, not continuity on arbitrary sets. -/
theorem IsChoquetCapacity.of_open_chain
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {c : Set X → ℝ≥0∞}
    (hm : ∀ ⦃s t : Set X⦄, s ⊆ t → c s ≤ c t)
    (hfin : c univ ≠ ⊤)
    (hsub : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (hreg : ∀ (s : Set X) (ε : ℝ≥0∞), 0 < ε →
      ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧ c U ≤ c s + ε)
    (hO : ∀ U : ℕ → Set X, Monotone U → (∀ n, IsOpen (U n)) →
      c (⋃ n, U n) = ⨆ n, c (U n)) :
    IsChoquetCapacity c :=
  ⟨fun h => hm h, capacity_iUnion_of_open_chain hm hfin hsub hreg hO,
    capacity_iInter_closed_of_open_approx hm hreg⟩

end MeasureTheory

