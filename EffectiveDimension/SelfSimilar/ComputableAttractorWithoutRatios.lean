/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableAttractor

/-!
# Computability of attractors from the domain and generators

The numerical ratios of a similarity system are computable from two
separated ideal points. If no such points exist, the domain is a singleton
and equals its attractor. Neither case requires a ratio-computability
hypothesis.

Lutz--Mayordomo, Theorem 6.1 and Corollary 6.2.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set
open scoped Computability

noncomputable section

/-- A computable closed domain with represented generators has a computable
attractor, with no assumption on computability of the numerical ratios.
Lutz--Mayordomo, Theorem 6.1. -/
theorem ClosedDomainRepresentedIFSIn.attractor_computable
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hD : ComputableEuclideanClosedSet n S.domain)
    (hS : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S) :
    ComputableEuclideanClosedSet n (closedDomainAttractorAmbient S) := by
  classical
  by_cases hsep : ∃ a b : ℕ, 0 < dist (hS.presentation.ι a) (hS.presentation.ι b)
  · obtain ⟨a, b, hab⟩ := hsep
    let H : EuclideanNamedDomain S :=
      { presentation := hS.presentation
        presentation_computable := hS.presentation_computable
        point := hS.presentation.ι 0
        pointName := fun _ => 0
        pointName_computable := Computable.const 0
        pointName_spec := by
          intro p
          simp [dyadicRadius_pos]
        inclusion_represented := hS.inclusion_represented }
    let C : EuclideanComputableClosedDomainIFS S :=
      { domain_computable := hD
        domainPresentation := H
        generators_represented := hS.generator_represented
        ratios_computable := hS.ratios_computableIn_of_separated a b hab }
    exact C.attractor_computable
  · have hideal (j : ℕ) : hS.presentation.ι j = hS.presentation.ι 0 := by
      by_contra hne
      exact hsep ⟨j, 0, dist_pos.mpr hne⟩
    have hconst (x : S.domain) : x = hS.presentation.ι 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := (Metric.denseRange_iff.mp hS.presentation.dense)
        x (dist x (hS.presentation.ι 0)) (dist_pos.mpr hne)
      rw [hideal j] at hj
      exact (lt_irrefl (dist x (hS.presentation.ι 0)))
        (by simpa only [dist_comm] using hj)
    have hsub : closedDomainAttractorAmbient S ⊆ S.domain := by
      rintro x ⟨T, rfl⟩
      exact (S.codingMap T).property
    obtain ⟨y, hy⟩ := closedDomainAttractorAmbient_nonempty S
    have heq : closedDomainAttractorAmbient S = S.domain := by
      apply Subset.antisymm hsub
      intro x hx
      have he : (⟨x, hx⟩ : S.domain) = ⟨y, hsub hy⟩ :=
        (hconst ⟨x, hx⟩).trans (hconst ⟨y, hsub hy⟩).symm
      have hxy : x = y := congrArg Subtype.val he
      simpa only [hxy] using hy
    rw [heq]
    exact hD

/-- For a computable closed domain and represented generators, Hausdorff
dimension of the attractor equals its constructive dimension in
point-supremum form. Lutz--Mayordomo, Corollary 6.2. -/
theorem ClosedDomainRepresentedIFSIn.attractor_dimH_eq
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hD : ComputableEuclideanClosedSet n S.domain)
    (hS : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S) :
    _root_.dimH (closedDomainAttractorAmbient S) =
      ⨆ x ∈ closedDomainAttractorAmbient S,
        (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).1 := by
  have hC := closedDomainAttractorAmbient_compact S
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : VariableRatioSpace n)
  obtain ⟨q, hq⟩ := exists_rat_gt R
  have hzero : rationalEuclideanPoint (0 : Fin n → ℚ) =
      (0 : VariableRatioSpace n) := by
    ext i
    simp [rationalEuclideanPoint]
  have hball : closedDomainAttractorAmbient S ⊆
      Metric.closedBall (rationalEuclideanPoint (0 : Fin n → ℚ)) (q : ℝ) := by
    rw [hzero]
    exact hR.trans (closedBall_subset_closedBall hq.le)
  exact (effectivelyCompactIn_of_computableDistance hC
    (hS.attractor_computable hD).2 (0 : Fin n → ℚ) q hball).pointToSet

/-- The computable-IFS theorem, using the subspace presentation derived
from the computable domain. The only map hypothesis is representability
on that presentation. Lutz--Mayordomo, Theorem 6.1. -/
theorem lutzMayordomo_theorem6_1
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (hD : ComputableEuclideanClosedSet n S.domain)
    (hMaps : let H := Classical.choice (computableEuclideanClosedSet_euclideanNamedDomain S hD)
      ∀ i : Fin k, IsRepresentedMapIn H.presentation H.presentation
        (∅ : Set ℕ) (S.step i)) :
    ComputableEuclideanClosedSet n (closedDomainAttractorAmbient S) := by
  let H := Classical.choice (computableEuclideanClosedSet_euclideanNamedDomain S hD)
  let C : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S :=
    { presentation := H.presentation
      presentation_computable := H.presentation_computable
      inclusion_represented := H.inclusion_represented
      generator_represented := hMaps }
  exact C.attractor_computable hD

/-- The constructive dimension of the attractor of a computable IFS
equals its Hausdorff dimension, with no open set condition.
Lutz--Mayordomo, Corollary 6.2. -/
theorem lutzMayordomo_corollary6_2
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (hD : ComputableEuclideanClosedSet n S.domain)
    (hMaps : let H := Classical.choice (computableEuclideanClosedSet_euclideanNamedDomain S hD)
      ∀ i : Fin k, IsRepresentedMapIn H.presentation H.presentation
        (∅ : Set ℕ) (S.step i)) :
    _root_.dimH (closedDomainAttractorAmbient S) =
      ⨆ x ∈ closedDomainAttractorAmbient S,
        (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).1 := by
  let H := Classical.choice (computableEuclideanClosedSet_euclideanNamedDomain S hD)
  let C : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S :=
    { presentation := H.presentation
      presentation_computable := H.presentation_computable
      inclusion_represented := H.inclusion_represented
      generator_represented := hMaps }
  exact C.attractor_dimH_eq hD

end

end Kolmogorov.PointToSet
