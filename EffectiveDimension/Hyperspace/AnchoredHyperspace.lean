/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.SeparatedNets
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers

/-!
# The anchored hyperspace and the delete-and-replace family

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, repaired proof, equations (4.16) and (4.20)–(4.22).

For a compact set `E` and a point `x ∈ E`, the anchored hyperspace consists of the nonempty
compact subsets of `E` containing `x`; it is compact. Given a member `K`, deleting the part
of `K` in `B(x, a)` and adding back `{x} ∪ I` for a finite set `I` near `x` produces a family
`K_I` of members of the anchored hyperspace within Hausdorff distance `a` of `K`. If `I` ranges
over subsets of a separated net around `x`, distinct members of the family are separated in
the Hausdorff metric, so the family forces large open-ball covering numbers.
-/

namespace Kolmogorov.PointToSet

open Metric TopologicalSpace Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- The nonempty compact subsets of `E` containing `x`. Lutz–Lutz–Mayordomo (2023),
Theorem 5.2 (specified-radius convention), equation (4.16). -/
def anchoredHyperspace (E : Set X) (x : X) : Set (NonemptyCompacts X) :=
  {K | (K : Set X) ⊆ E ∧ x ∈ (K : Set X)}

/-- Membership in the anchored hyperspace.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.16). -/
theorem mem_anchoredHyperspace {E : Set X} {x : X} {K : NonemptyCompacts X} :
    K ∈ anchoredHyperspace E x ↔ (K : Set X) ⊆ E ∧ x ∈ (K : Set X) := Iff.rfl

/-- The anchored hyperspace lies in the hyperspace of `E`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.16). -/
theorem anchoredHyperspace_subset (E : Set X) (x : X) :
    anchoredHyperspace E x ⊆ hyperspaceOver E := fun _ hK => (mem_anchoredHyperspace.mp hK).1

/-- The anchored hyperspace of a compact set is compact.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.16). -/
theorem isCompact_anchoredHyperspace {E : Set X} (hE : IsCompact E) (x : X) :
    IsCompact (anchoredHyperspace E x) := by
  have h1 : IsCompact (hyperspaceOver E) := NonemptyCompacts.isCompact_subsets_of_isCompact hE
  have h2 : IsClosed {K : NonemptyCompacts X | x ∈ (K : Set X)} := by
    refine isClosed_of_closure_subset fun K hK => ?_
    have hz : infDist x (K : Set X) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
      obtain ⟨L, hL, hKL⟩ := Metric.mem_closure_iff.mp hK ε hε
      have h3 := infDist_le_infDist_add_hausdorffDist (x := x) (s := (L : Set X))
        (t := (K : Set X)) (edist_ne_top L K)
      have hL' : x ∈ (L : Set X) := hL
      rw [infDist_zero_of_mem hL', zero_add] at h3
      rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq] at hKL
      linarith [hKL.le]
    exact (K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty).mpr hz
  exact h1.inter_right h2

/-- Delete the part of `K` inside `B(x, a)` and add back `{x} ∪ I`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.20). -/
noncomputable def replaceNear (K : NonemptyCompacts X) (x : X) (a : ℝ) (I : Finset X) :
    NonemptyCompacts X :=
  ⟨⟨(K : Set X) \ ball x a ∪ insert x (↑I : Set X),
    (K.isCompact.diff isOpen_ball).union ((I.finite_toSet.insert x).isCompact)⟩,
    ⟨x, Or.inr (Set.mem_insert _ _)⟩⟩

/-- The underlying set of `replaceNear`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.20). -/
theorem coe_replaceNear (K : NonemptyCompacts X) (x : X) (a : ℝ) (I : Finset X) :
    (replaceNear K x a I : Set X) = (K : Set X) \ ball x a ∪ insert x (↑I : Set X) := rfl

/-- The point `x` belongs to every `replaceNear` set.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.20). -/
theorem mem_replaceNear_self (K : NonemptyCompacts X) (x : X) (a : ℝ) (I : Finset X) :
    x ∈ (replaceNear K x a I : Set X) := Or.inr (Set.mem_insert _ _)

/-- Members of `I` belong to `replaceNear`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.20). -/
theorem mem_replaceNear_of_mem (K : NonemptyCompacts X) (x : X) (a : ℝ) {I : Finset X} {p : X}
    (hp : p ∈ I) : p ∈ (replaceNear K x a I : Set X) :=
  Or.inr (Set.mem_insert_of_mem _ hp)

/-- `replaceNear` stays inside `E`. Lutz–Lutz–Mayordomo (2023), Theorem 5.2
(specified-radius convention), equation (4.20). -/
theorem replaceNear_subset {E : Set X} {K : NonemptyCompacts X} (hK : (K : Set X) ⊆ E) {x : X}
    (hx : x ∈ E) {a : ℝ} {I : Finset X} (hI : (↑I : Set X) ⊆ E) :
    (replaceNear K x a I : Set X) ⊆ E := by
  rintro y (⟨hy, -⟩ | hyx | hy)
  · exact hK hy
  · rw [hyx]; exact hx
  · exact hI hy

/-- `replaceNear` moves `K` by at most `a` in the Hausdorff metric when the added points are
within `a` of the retained point `x ∈ K`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.20). -/
theorem dist_replaceNear_le {K : NonemptyCompacts X} {x : X} (hxK : x ∈ (K : Set X)) {a : ℝ}
    (ha : 0 ≤ a) {I : Finset X} (hI : ∀ i ∈ I, dist i x ≤ a) :
    dist (replaceNear K x a I) K ≤ a := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist ha ?_ ?_
  · rintro y (⟨hy, -⟩ | hyx | hy)
    · exact ⟨y, hy, by rw [dist_self]; exact ha⟩
    · exact ⟨x, hxK, by rw [hyx, dist_self]; exact ha⟩
    · exact ⟨x, hxK, hI y hy⟩
  · intro y hy
    by_cases hyb : y ∈ ball x a
    · exact ⟨x, mem_replaceNear_self K x a I, (mem_ball.mp hyb).le⟩
    · exact ⟨y, Or.inl ⟨hy, hyb⟩, by rw [dist_self]; exact ha⟩

/-- A point added to `I` and absent from `J` is far from `replaceNear K x a J`, hence the two
sets are far apart in the Hausdorff metric.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equations (4.21)
and (4.22). -/
theorem le_dist_replaceNear {K : NonemptyCompacts X} {x : X} {a r : ℝ} (hr : 0 ≤ r)
    (har : 32 * r ≤ a) {I J : Finset X} {p : X} (hpI : p ∈ I) (hpx : dist p x ≤ a / 4) (hpx' : 8 * r ≤ dist p x)
    (hpJ : ∀ q ∈ J, 8 * r ≤ dist p q) :
    8 * r ≤ dist (replaceNear K x a I) (replaceNear K x a J) := by
  have hfar : ∀ q ∈ (replaceNear K x a J : Set X), 8 * r ≤ dist p q := by
    rintro q (⟨hq, hqb⟩ | hqx | hq)
    · have h1 : a ≤ dist q x := not_lt.mp fun h => hqb (mem_ball.mpr h)
      have h2 := dist_triangle q p x
      rw [dist_comm q p] at h2
      linarith
    · rw [hqx]; exact hpx'
    · exact hpJ q hq
  have h3 : 8 * r ≤ infDist p (replaceNear K x a J : Set X) :=
    (le_infDist (replaceNear K x a J).nonempty).mpr hfar
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  exact h3.trans (infDist_le_hausdorffDist_of_mem (mem_replaceNear_of_mem K x a hpI)
    (edist_ne_top (replaceNear K x a I) (replaceNear K x a J)))

/-- The family `replaceNear K x a I`, with `I` ranging over subsets of a separated set around
`x`, has `2^(|P|-1)` members pairwise at distance at least `2r`, so any set of hyperspace
elements containing them needs at least that many `r`-balls to be covered.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.23). -/
theorem two_pow_le_openBallCoveringNumber_of_replaceNear [DecidableEq X]
    {K : NonemptyCompacts X} {x : X} {a r : ℝ} (hr : 0 < r) (har : 32 * r ≤ a) (P : Finset X) (hxP : x ∈ P)
    (hPx : ∀ p ∈ P, dist p x ≤ a / 4)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 8 * r ≤ dist p q)
    (S : Set (NonemptyCompacts X))
    (hS : ∀ I : Finset X, I ⊆ P.erase x → replaceNear K x a I ∈ S) :
    (2 : ℝ≥0∞) ^ (P.card - 1) ≤ openBallCoveringNumber S r := by
  have hcard : ((P.erase x).powerset.card : ℝ≥0∞) = 2 ^ (P.card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem hxP]
    norm_num
  rw [← hcard]
  refine card_le_openBallCoveringNumber_of_separated (P.erase x).powerset
    (fun I => replaceNear K x a I) (fun I hI => hS I (Finset.mem_powerset.mp hI)) ?_
  intro I hI J hJ hIJ
  show 2 * r ≤ dist (replaceNear K x a I) (replaceNear K x a J)
  have hI' := Finset.mem_powerset.mp hI
  have hJ' := Finset.mem_powerset.mp hJ
  have key : ∀ I J : Finset X, I ⊆ P.erase x → J ⊆ P.erase x → (∃ p ∈ I, p ∉ J) →
      8 * r ≤ dist (replaceNear K x a I) (replaceNear K x a J) := by
    rintro I J hI hJ ⟨p, hpI, hpJ⟩
    have hpP : p ∈ P.erase x := hI hpI
    have hpP' : p ∈ P := Finset.mem_of_mem_erase hpP
    have hpne : p ≠ x := Finset.ne_of_mem_erase hpP
    refine le_dist_replaceNear hr.le har hpI (hPx p hpP') (hsep p hpP' x hxP hpne) fun q hq => ?_
    exact hsep p hpP' q (Finset.mem_of_mem_erase (hJ hq)) fun h => hpJ (h ▸ hq)
  by_cases h1 : ∃ p ∈ I, p ∉ J
  · have := key I J hI' hJ' h1
    linarith
  · have h2 : ∃ p ∈ J, p ∉ I := by
      by_contra h2
      push Not at h1 h2
      exact hIJ (Finset.Subset.antisymm h1 h2)
    have := key J I hJ' hI' h2
    rw [dist_comm]
    linarith

end Kolmogorov.PointToSet
