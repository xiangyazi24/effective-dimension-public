/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Countable removal of a geometric tail of exceptional scales -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The exceptional sets at all sufficiently small dyadic scales have
arbitrarily small union mass. No independence or disjointness is needed.
The union is measurable when the individual exceptional sets are. -/
theorem exists_geometricTail_measure_lt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    {c p ε : ℝ≥0∞} (hc : c < ⊤) (hp : p < 1) (hε : 0 < ε)
    (n₀ : ℕ) (hbound : ∀ n ≥ n₀, μ (E n) ≤ c*p^n) :
    ∃ N : ℕ, n₀ ≤ N ∧ ∀ k ≥ N,
      MeasurableSet (⋃ n : ℕ, E (n+k)) ∧ μ (⋃ n : ℕ, E (n+k)) < ε := by
  let H := c * (∑' n : ℕ, p^n)
  have hsum : (∑' n : ℕ, p^n) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hp)
  have hH := (ENNReal.mul_lt_top hc hsum).ne
  have ht : Tendsto (fun k : ℕ => H*p^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) (Or.inr hH)
  obtain ⟨N, hN⟩ := ((tendsto_order.1 ht).2 ε hε).exists_forall_of_atTop
  refine ⟨max n₀ N, le_max_left _ _, ?_⟩
  intro k hk
  refine ⟨MeasurableSet.iUnion (fun n => hE (n+k)), ?_⟩
  have hk₀ : n₀ ≤ k := (le_max_left _ _).trans hk
  calc
    _ ≤ ∑' n : ℕ, μ (E (n+k)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, c*p^(n+k) :=
      ENNReal.tsum_le_tsum (fun n => hbound _ (by omega))
    _ = H*p^k := by
      simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, H]
    _ < ε := hN _ ((le_max_right _ _).trans hk)

/-- Remove a measurable exceptional tail while keeping all but an
arbitrarily small mass. Every retained point avoids all late bad sets. -/
theorem exists_measurable_avoiding_geometricTail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    {c p ε : ℝ≥0∞} (hc : c < ⊤) (hp : p < 1) (hε : 0 < ε)
    (n₀ : ℕ) (hbound : ∀ n ≥ n₀, μ (E n) ≤ c*p^n) :
    ∃ N ≥ n₀, ∃ G : Set X, MeasurableSet G ∧ μ Gᶜ < ε ∧
      μ univ ≤ μ G + ε ∧ ∀ x ∈ G, ∀ n ≥ N, x ∉ E n := by
  obtain ⟨N, hN, hh⟩ := exists_geometricTail_measure_lt μ E hE hc hp hε n₀ hbound
  obtain ⟨hm, ht⟩ := hh N le_rfl
  let S := ⋃ n : ℕ, E (n+N)
  refine ⟨N, hN, Sᶜ, hm.compl, ?_, ?_, ?_⟩
  · simpa only [compl_compl] using ht
  · rw [← measure_add_measure_compl hm.compl, compl_compl]
    exact add_le_add le_rfl ht.le
  · intro x hx n hn hxE
    apply hx
    refine mem_iUnion.mpr ⟨n-N, ?_⟩
    rwa [Nat.sub_add_cancel hn]

end Kolmogorov.PointToSet
