/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.TuretskyRationalSegments
import EffectiveDimension.Spectrum.TuretskySeparator

/-!
# Rational segments crossing a minimal path separator

For Stull, arXiv:2102.00134v3, Theorem 1 (Turetsky, Theorem 1.3), rational
segments joining the two open endpoint components give points of effective
dimension at most one in every neighborhood in the separator.
-/

namespace Kolmogorov.PointToSet

open Set Metric
open scoped ENNReal

/-- Rational segments cross a minimal closed separator in every neighborhood
of each of its points. The endpoints can be chosen in the two path components. -/
theorem turetsky_minimalSeparator_low_dimension {n : ℕ} {a b z : EuclideanSpace ℝ (Fin n)}
    {Z : Set (EuclideanSpace ℝ (Fin n))} (ha : a ∉ Z) (hb : b ∉ Z) (hz : z ∈ Z)
    (hm : Minimal (fun S : Set (EuclideanSpace ℝ (Fin n)) => IsClosed S ∧ ¬ JoinedIn Sᶜ a b) Z)
    {ε : ℝ} (hε : 0 < ε) : ∃ w ∈ Z, dist w z < ε ∧
      (staticPointDimensions (euclideanPresentation n) ∅ w).1 ≤ 1 := by
  have hm' : Minimal (fun S : Set (EuclideanSpace ℝ (Fin n)) => IsClosed S ∧ ¬ JoinedIn Sᶜ b a) Z :=
    ⟨⟨hm.1.1, fun h => hm.1.2 h.symm⟩, fun ⦃S⦄ hS hSZ => hm.2 ⟨hS.1, fun h => hS.2 h.symm⟩ hSZ⟩
  have pick (c : EuclideanSpace ℝ (Fin n))
      (hf : frontier (pathComponentIn Zᶜ c) = Z) :
      ∃ p : Fin n → ℚ, rationalEuclideanPoint p ∈ ball z ε ∩ pathComponentIn Zᶜ c := by
    have hcl := frontier_subset_closure (hf.symm ▸ hz)
    obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.mp hcl ε hε
    exact turetsky_exists_rationalPoint_mem_open (isOpen_ball.inter (hm.1.1.isOpen_compl.pathComponentIn c))
      ⟨v, by rwa [mem_ball, dist_comm], hv⟩
  obtain ⟨p, hp, hp'⟩ := pick a (minimal_pathSeparator_frontier ha hm)
  obtain ⟨q, hq, hq'⟩ := pick b (minimal_pathSeparator_frontier hb hm')
  let S := segment ℝ (rationalEuclideanPoint p) (rationalEuclideanPoint q)
  have hhit : (S ∩ Z).Nonempty := by
    by_contra hn
    have hsub : S ⊆ Zᶜ := fun w hw hZ => hn ⟨w, hw, hZ⟩
    have hj := (convex_segment (rationalEuclideanPoint p) (rationalEuclideanPoint q)).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩
    have hpath := hj.joinedIn _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
    exact hm.1.2 ((show JoinedIn Zᶜ a _ from hp').trans
      ((hpath.mono hsub).trans (show JoinedIn Zᶜ b _ from hq').symm))
  obtain ⟨w, hw, hw'⟩ := hhit
  exact ⟨w, hw', (convex_ball z ε).segment_subset hp hq hw, turetsky_rationalSegment_dimension_le p q hw⟩

end Kolmogorov.PointToSet
