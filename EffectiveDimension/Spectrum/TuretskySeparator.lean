/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Zorn
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Closed separators for the dimension-one level set

In the separator argument for Stull, arXiv:2102.00134v3, Theorem 1
(Turetsky's Theorem 1.3), compactness of paths gives a minimal closed
separator. Every point of it lies on the frontier of each of the two
endpoint path components. In dimension at least two, small spheres
therefore meet the separator at every radius.
-/

namespace Kolmogorov.PointToSet

open Set Metric

/-- A closed set blocking paths between two endpoints contains an
inclusion-minimal closed set with the same property. -/
theorem exists_minimal_closed_pathSeparator {X : Type*} [TopologicalSpace X]
    {a b : X} {F : Set X} (hc : IsClosed F) (hs : ¬ JoinedIn Fᶜ a b) :
    ∃ Z ⊆ F, Minimal (fun S : Set X => IsClosed S ∧ ¬ JoinedIn Sᶜ a b) Z := by
  classical
  apply zorn_superset_nonempty {S : Set X | IsClosed S ∧ ¬ JoinedIn Sᶜ a b} _ F ⟨hc, hs⟩
  intro chain hmem hchain hne
  refine ⟨⋂₀ chain, ⟨isClosed_sInter (fun S hS => (hmem hS).1), ?_⟩,
    fun S hS => sInter_subset_of_mem hS⟩
  rintro ⟨γ, hγ⟩
  let _ : Nonempty chain := hne.to_subtype
  let T (i : chain) := γ ⁻¹' i.val
  have hcT (i : chain) : IsClosed (T i) := (hmem i.property).1.preimage γ.continuous
  have hnT (i : chain) : (T i).Nonempty := by
    by_contra h
    exact (hmem i.property).2 ⟨γ, fun t ht => h ⟨t, ht⟩⟩
  have hd : Directed (· ⊇ ·) T := by
    intro i j
    rcases hchain.total i.property j.property with h | h
    · exact ⟨i, Subset.rfl, preimage_mono h⟩
    · exact ⟨j, preimage_mono h, Subset.rfl⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hnT (fun i => (hcT i).isCompact) hcT
  exact hγ t (fun S hS => mem_iInter.mp ht (⟨S, hS⟩ : chain))

private theorem frontier_blocks_path {X : Type*} [TopologicalSpace X]
    {a b : X} {U : Set X} (hu : IsOpen U) (ha : a ∈ U) (hb : b ∉ U) :
    ¬ JoinedIn (frontier U)ᶜ a b := by
  rintro ⟨γ, hγ⟩
  have hcover : range γ ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨t, rfl⟩
    by_cases hm : γ t ∈ U
    · exact Or.inl hm
    · exact Or.inr (fun hc => hγ t (hu.frontier_eq.symm ▸ ⟨hc, hm⟩))
  have hd : Disjoint U (closure U)ᶜ :=
    disjoint_left.mpr (fun _ hu' hc => hc (subset_closure hu'))
  rcases (isPreconnected_range γ.continuous).subset_or_subset
      hu isClosed_closure.isOpen_compl hd hcover with h | h
  · exact hb (h ⟨1, γ.target⟩)
  · exact h ⟨0, γ.source⟩ (subset_closure ha)

/-- Both endpoint components accumulate at every point of a minimal
closed separator. The conclusion applies to each endpoint separately. -/
theorem minimal_pathSeparator_frontier {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {a b : X} {Z : Set X} (ha : a ∉ Z)
    (hm : Minimal (fun S : Set X => IsClosed S ∧ ¬ JoinedIn Sᶜ a b) Z) :
    frontier (pathComponentIn Zᶜ a) = Z := by
  let U := pathComponentIn Zᶜ a
  have ho := hm.1.1.isOpen_compl
  have hu : IsOpen U := ho.pathComponentIn a
  have hsub : frontier U ⊆ Z := by
    intro z hz
    by_contra hn
    have hzU := (hu.frontier_eq ▸ hz : z ∈ closure U \ U)
    let V := pathComponentIn Zᶜ z
    have hd : Disjoint U V := by
      apply disjoint_left.mpr
      intro w haw hzw
      exact hzU.2 ((show JoinedIn Zᶜ a w from haw).trans
        (show JoinedIn Zᶜ z w from hzw).symm)
    exact (disjoint_left.mp (hd.closure_left (ho.pathComponentIn z))) hzU.1
      (mem_pathComponentIn_self hn)
  exact hsub.antisymm (hm.2
    ⟨isClosed_frontier, frontier_blocks_path hu (mem_pathComponentIn_self ha) hm.1.2⟩ hsub)

private theorem pathComponent_meets_sphere {X : Type*} [PseudoMetricSpace X]
    {U : Set X} (hc : IsPreconnected U) {p a : X} (hp : p ∈ closure U)
    (ha : a ∈ U) {r : ℝ} (hr : 0 < r) (hfar : r ≤ dist a p) :
    ∃ z ∈ U, z ∈ sphere p r := by
  obtain ⟨q, hq, hnear⟩ := Metric.mem_closure_iff.mp hp r hr
  have hnear' : dist q p < r := by rwa [dist_comm]
  have H := hc.image (fun z => dist z p) (continuous_id.dist continuous_const).continuousOn
  exact H.Icc_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ ha)
    (show r ∈ Icc (dist q p) (dist a p) from ⟨hnear'.le, hfar⟩)

/-- If the sphere is path-connected and both endpoints lie outside its
interior, it meets every minimal closed separator at this radius. -/
theorem minimal_pathSeparator_meets_sphere {X : Type*} [PseudoMetricSpace X] [LocallyPathConnectedSpace X]
    {a b p : X} {Z : Set X} (ha : a ∉ Z) (hb : b ∉ Z) (hp : p ∈ Z)
    (hm : Minimal (fun S : Set X => IsClosed S ∧ ¬ JoinedIn Sᶜ a b) Z)
    {r : ℝ} (hr : 0 < r) (hA : r ≤ dist a p) (hB : r ≤ dist b p)
    (hs : IsPathConnected (sphere p r)) : ∃ z ∈ Z, dist z p = r := by
  have hm' : Minimal (fun S : Set X => IsClosed S ∧ ¬ JoinedIn Sᶜ b a) Z := by
    constructor
    · exact ⟨hm.1.1, fun h => hm.1.2 h.symm⟩
    · intro W hW hWZ
      exact hm.2 ⟨hW.1, fun h => hW.2 h.symm⟩ hWZ
  have hfrA := minimal_pathSeparator_frontier ha hm
  have hfrB := minimal_pathSeparator_frontier hb hm'
  obtain ⟨u, hu, hu'⟩ := pathComponent_meets_sphere
    (isPathConnected_pathComponentIn ha).isConnected.isPreconnected
    (frontier_subset_closure (hfrA.symm ▸ hp)) (mem_pathComponentIn_self ha) hr hA
  obtain ⟨v, hv, hv'⟩ := pathComponent_meets_sphere
    (isPathConnected_pathComponentIn hb).isConnected.isPreconnected
    (frontier_subset_closure (hfrB.symm ▸ hp)) (mem_pathComponentIn_self hb) hr hB
  by_contra! hnone
  have hsub : sphere p r ⊆ Zᶜ := fun z hz hZ => hnone z hZ hz
  exact hm.1.2 ((show JoinedIn Zᶜ a u from hu).trans
    (((hs.joinedIn u hu' v hv').mono hsub).trans (show JoinedIn Zᶜ b v from hv).symm))

/-- A dense set meeting every minimal closed separator between its own points
is connected. This criterion uses ordinary paths in the ambient space. -/
theorem isConnected_of_minimal_pathSeparator {X : Type*} [TopologicalSpace X]
    [Nonempty X] {S : Set X} (hd : Dense S)
    (hhit : ∀ a ∈ S, ∀ b ∈ S, ∀ Z : Set X, a ∉ Z → b ∉ Z →
      Minimal (fun F : Set X => IsClosed F ∧ ¬ JoinedIn Fᶜ a b) Z →
      (Z ∩ S).Nonempty) : IsConnected S := by
  refine ⟨hd.nonempty, ?_⟩
  intro U V hU hV hcover hleft hright
  by_contra hn
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, hz, hUV⟩ := hd.exists_mem_open (hU.inter hV) ⟨x, hx, hy⟩
    exact hn ⟨z, hz, hUV⟩
  obtain ⟨a, ha, haU⟩ := hleft
  obtain ⟨b, hb, hbV⟩ := hright
  let F := (U ∪ V)ᶜ
  have hs : ¬ JoinedIn Fᶜ a b := by
    rintro ⟨γ, hγ⟩
    have hR : range γ ⊆ U ∪ V := by
      rintro _ ⟨t, rfl⟩
      simpa only [F, compl_compl] using hγ t
    rcases (isPreconnected_range γ.continuous).subset_or_subset hU hV hdis hR with h | h
    · exact disjoint_left.mp hdis (h ⟨1, γ.target⟩) hbV
    · exact disjoint_left.mp hdis haU (h ⟨0, γ.source⟩)
  obtain ⟨Z, hZF, hm⟩ := exists_minimal_closed_pathSeparator (hU.union hV).isClosed_compl hs
  obtain ⟨z, hz, hzS⟩ := hhit a ha b hb Z (fun h => hZF h (Or.inl haU))
    (fun h => hZF h (Or.inr hbV)) hm
  exact hZF hz (hcover hzS)

end Kolmogorov.PointToSet
