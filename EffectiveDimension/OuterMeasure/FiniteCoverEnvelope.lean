/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Union

/-!
# The finite-cover envelope

The normalization of a monotone finite-set report uses a minimum over
deduplicated finite covers. Finite minimization, monotonicity, subadditivity,
and the singleton identity are proved before taking any stage limits.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal

variable {Q : Type*} [DecidableEq Q]

/-- Finite covers of a finite input by subsets of that same input. The
double powerset accounts for all collections without duplicate pieces. -/
def finiteCovers (A : Finset Q) : Finset (Finset (Finset Q)) :=
  A.powerset.powerset.filter (fun S => A ⊆ S.biUnion id)

/-- A cover consists of subpieces of the input and covers every input point. -/
theorem mem_finiteCovers {A : Finset Q} {S : Finset (Finset Q)} :
    S ∈ finiteCovers A ↔ (∀ B ∈ S, B ⊆ A) ∧ A ⊆ S.biUnion id := by
  simp [finiteCovers, Finset.mem_powerset, Finset.subset_iff]

/-- A set can cover itself in a single piece. -/
theorem singleton_mem_finiteCovers (A : Finset Q) :
    {A} ∈ finiteCovers A := by
  rw [mem_finiteCovers]
  simp

/-- Cost of the least expensive finite cover, with nonnegative costs. -/
noncomputable def finiteCoverEnvelope (cost : Finset Q → ℝ≥0∞) (A : Finset Q) : ℝ≥0∞ :=
  ⨅ S : {S // S ∈ finiteCovers A}, ∑ B ∈ S.1, cost B

/-- The finite-cover infimum is attained. -/
theorem finiteCoverEnvelope_attained (cost : Finset Q → ℝ≥0∞) (A : Finset Q) :
    ∃ S ∈ finiteCovers A, finiteCoverEnvelope cost A = ∑ B ∈ S, cost B := by
  obtain ⟨S, hS, hmin⟩ := (finiteCovers A).exists_min_image
    (fun S => ∑ B ∈ S, cost B) ⟨{A}, singleton_mem_finiteCovers A⟩
  refine ⟨S, hS, le_antisymm ?_ ?_⟩
  · exact iInf_le (fun S : {S // S ∈ finiteCovers A} => ∑ B ∈ S.1, cost B) ⟨S, hS⟩
  · exact le_iInf fun T => hmin T.1 T.2

/-- Any particular finite cover bounds the minimum cost from above. -/
theorem finiteCoverEnvelope_le_cost (cost : Finset Q → ℝ≥0∞)
    {A : Finset Q} {S : Finset (Finset Q)} (hS : S ∈ finiteCovers A) :
    finiteCoverEnvelope cost A ≤ ∑ B ∈ S, cost B :=
  iInf_le (fun S : {S // S ∈ finiteCovers A} => ∑ B ∈ S.1, cost B) ⟨S, hS⟩

/-- The envelope lies below the original report. -/
theorem finiteCoverEnvelope_le_report (cost : Finset Q → ℝ≥0∞) (A : Finset Q) :
    finiteCoverEnvelope cost A ≤ cost A := by
  simpa using finiteCoverEnvelope_le_cost cost (singleton_mem_finiteCovers A)

/-- The empty input has zero envelope cost. -/
theorem finiteCoverEnvelope_empty (cost : Finset Q → ℝ≥0∞) :
    finiteCoverEnvelope cost ∅ = 0 := by
  have he : ∅ ∈ finiteCovers (∅ : Finset Q) := by simp [finiteCovers]
  exact le_antisymm (by simpa using finiteCoverEnvelope_le_cost cost he) zero_le

/-- Pointwise increase of the report increases the optimized cost. -/
theorem finiteCoverEnvelope_mono_report {cost cost' : Finset Q → ℝ≥0∞}
    (h : ∀ B, cost B ≤ cost' B) (A : Finset Q) :
    finiteCoverEnvelope cost A ≤ finiteCoverEnvelope cost' A := by
  obtain ⟨S, hS, he⟩ := finiteCoverEnvelope_attained cost' A
  rw [he]
  exact (finiteCoverEnvelope_le_cost cost hS).trans (Finset.sum_le_sum fun _ _ => h _)

private theorem sum_image_le_sum {α β : Type*} [DecidableEq β] (f : α → β)
    (c : β → ℝ≥0∞) (S : Finset α) :
    ∑ b ∈ S.image f, c b ≤ ∑ a ∈ S, c (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hm : f a ∈ S.image f
      · rw [Finset.insert_eq_of_mem hm]
        exact ih.trans (le_add_self)
      · rw [Finset.sum_insert hm]
        exact add_le_add_right ih _

/-- For a monotone report, intersecting a large-input cover with a smaller
input proves monotonicity of the optimized cost. -/
theorem finiteCoverEnvelope_mono_set {cost : Finset Q → ℝ≥0∞}
    (hc : Monotone cost) : Monotone (finiteCoverEnvelope cost) := by
  intro A B hAB
  obtain ⟨S, hS, he⟩ := finiteCoverEnvelope_attained cost B
  let cut (C : Finset Q) := A ∩ C
  have hT : S.image cut ∈ finiteCovers A := by
    rw [mem_finiteCovers] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro C hC
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.1 hC
      exact Finset.inter_subset_left
    · intro q hq
      obtain ⟨C, hC, hqC⟩ := Finset.mem_biUnion.1 (hS.2 (hAB hq))
      exact Finset.mem_biUnion.2 ⟨cut C, Finset.mem_image_of_mem _ hC,
        Finset.mem_inter.2 ⟨hq, hqC⟩⟩
  calc
    _ ≤ ∑ C ∈ S.image cut, cost C := finiteCoverEnvelope_le_cost cost hT
    _ ≤ ∑ C ∈ S, cost (cut C) := sum_image_le_sum cut cost S
    _ ≤ ∑ C ∈ S, cost C := Finset.sum_le_sum (fun _ _ => hc Finset.inter_subset_right)
    _ = _ := he.symm

/-- Concatenating covers, with any duplicate removed, proves binary
subadditivity of the envelope. -/
theorem finiteCoverEnvelope_union_le (cost : Finset Q → ℝ≥0∞) (A B : Finset Q) :
    finiteCoverEnvelope cost (A ∪ B) ≤
      finiteCoverEnvelope cost A + finiteCoverEnvelope cost B := by
  obtain ⟨S, hS, heS⟩ := finiteCoverEnvelope_attained cost A
  obtain ⟨T, hT, heT⟩ := finiteCoverEnvelope_attained cost B
  rw [heS, heT]
  have hST : S ∪ T ∈ finiteCovers (A ∪ B) := by
    rw [mem_finiteCovers] at hS hT ⊢
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.1 hC with hC | hC
      · exact (hS.1 C hC).trans Finset.subset_union_left
      · exact (hT.1 C hC).trans Finset.subset_union_right
    · intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨C, hC, hqC⟩ := Finset.mem_biUnion.1 (hS.2 hq)
        exact Finset.mem_biUnion.2 ⟨C, Finset.mem_union_left T hC, hqC⟩
      · obtain ⟨C, hC, hqC⟩ := Finset.mem_biUnion.1 (hT.2 hq)
        exact Finset.mem_biUnion.2 ⟨C, Finset.mem_union_right S hC, hqC⟩
  calc
    _ ≤ ∑ C ∈ S ∪ T, cost C := finiteCoverEnvelope_le_cost cost hST
    _ ≤ (∑ C ∈ S ∪ T, cost C) + ∑ C ∈ S ∩ T, cost C := le_self_add
    _ = _ := Finset.sum_union_inter

/-- Every cover of a singleton contains that singleton, so the envelope
preserves singleton values. -/
theorem finiteCoverEnvelope_singleton (cost : Finset Q → ℝ≥0∞) (q : Q) :
    finiteCoverEnvelope cost {q} = cost {q} := by
  refine le_antisymm (finiteCoverEnvelope_le_report cost _) ?_
  obtain ⟨S, hS, he⟩ := finiteCoverEnvelope_attained cost ({q} : Finset Q)
  rw [he, mem_finiteCovers] at *
  obtain ⟨C, hC, hqC⟩ := Finset.mem_biUnion.1 (hS.2 (Finset.mem_singleton_self q))
  have hCe : C = {q} := Finset.Subset.antisymm (hS.1 C hC) (Finset.singleton_subset_iff.2 hqC)
  subst C
  exact Finset.single_le_sum (fun _ _ => zero_le) hC

end Kolmogorov.PointToSet
