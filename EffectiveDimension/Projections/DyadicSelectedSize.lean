/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicGreedyStabilization

/-! # Exact advice cost in the size of a selected dyadic family -/

namespace Kolmogorov.PointToSet

/-- The concrete selected family charges the original advice once. The two
numeric budgets use the existing linear profile and contribute only log scale
overhead. This does not assert the target is retained. -/
theorem exists_dyadicBudgetSelectedFamily_size
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n a b : ℕ) (w : BitString),
      (a : ℝ) ≤ B*((n:ℝ)+2) → (b:ℝ) ≤ B*((n:ℝ)+2) →
      ∃ T : Finset DyadicCellCode,
        T ⊆ dyadicBudgetInputFamily A R n a w ∧ IsNormalizedDyadicFamily n T ∧
        EnumeratesDyadicFamily (dyadicBudgetSelection A R hR cutoff d)
          n (dyadicProfileAdvice [a,b] w) T ∧
        (∀ m, cutoff ≤ m → m ≤ n → ∀ Q,
          ancestorFibreCard (fun m => dyadicAncestorAddress m n) m Q T ≤
            dyadicBudgetCap d (dyadicBudgetKey n a b w) m) ∧
        (∀ Q ∈ dyadicBudgetInputFamily A R n a w,
          (∀ m, cutoff ≤ m → m ≤ n →
            ancestorFibreCard dyadicGreedyAncestor m
              (dyadicGreedyAncestor m (dyadicCellWord n Q))
              ((dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)) <
              dyadicBudgetCap d (dyadicBudgetKey n a b w) m) →
          Q ∈ T) ∧
        ∀ Q ∈ T, (2:ℝ)^((oracleComplexity A (dyadicCellWord n Q):ℝ) -
          C * Real.logb 2 ((n:ℝ)+2) - (w.length:ℝ)) ≤ (T.card:ℝ) := by
  have hSel : IsUniformlyEnumerableFamily A (dyadicBudgetSelection A R hR cutoff d) :=
    uniformlyREIn_dyadicBudgetSelection A R hR cutoff d
  obtain ⟨c, hc0, hc⟩ := dyadicCell_cardinality_lower_of_linear_profile A _ hSel B hB
  refine ⟨3*c, by positivity, ?_⟩
  intro n a b w ha hb
  obtain ⟨T, hTV, hnorm, henum, hcap, hretain⟩ :=
    exists_dyadicBudgetSelectedFamily_spec A R hR cutoff d n a b w
  refine ⟨T, hTV, hnorm, henum, hcap, hretain, ?_⟩
  intro Q hQ
  have hbud (m : ℕ) (hm : m ∈ [a,b]) : (m:ℝ) ≤ B*((n:ℝ)+2) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ha
    · exact hb
  have h := hc n [a,b] w T Q hbud hnorm henum hQ
  norm_num at h ⊢
  exact h

end Kolmogorov.PointToSet
