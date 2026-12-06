/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanCompactTree
import EffectiveDimension.Distance.FrostmanAddressRectangles

/-!
# Addresses of points in an effectively compact planar set

Fiedler–Stull, arXiv:2309.11701, Lemma 39. An infinite path passes all the
bounded cover tests exactly when the translated address decodes in the set.
This holds also for addresses on the boundaries of dyadic squares.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Quadtree Set Filter
open scoped Computability Topology

/-- A decidable tree for the original compactness oracle has precisely the
addresses of points of the compact set in the chosen translated square. -/
theorem EffectivelyCompactIn.exists_frostmanAddressTree {K : Set PlanePoint} {A : Set ℕ}
    (hK : EffectivelyCompactIn 2 A K) (z : Fin 2 → ℤ) :
    ∃ T : ℕ × ℕ → Bool, ComputableIn {charOracle A} T ∧
      (∀ w k, k ≤ w.1 → T w = true → T (frostmanAncestor w k) = true) ∧
      ∀ a : Address, (∀ n, T (n, frostmanAddressRank a n) = true) ↔
        frostmanTranslatedPoint z a ∈ K := by
  obtain ⟨T, hc, hp, hpath⟩ := hK.exists_rectangle_tree _ (frostmanAddressBox_computable z)
  refine ⟨T, hc, hp, fun a => (hpath _ (fun k n hk => frostmanAddressRank_div a hk)).trans ?_⟩
  constructor
  · intro h
    by_contra hx
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hK.1.isClosed.isOpen_compl _ hx
    have hlim : Tendsto (fun n => 2 * FrostmanDyadic.side n) atTop (𝓝 0) := by
      have hs : Tendsto FrostmanDyadic.side atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using hs.const_mul 2
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hr).exists
    obtain ⟨y, hy, hyq⟩ := Set.not_disjoint_iff.mp (h n)
    exact hb ((dist_le_of_mem_frostmanAddressBox z _ hyq (frostmanTranslatedPoint_mem_box z a n)).trans_lt hn) hy
  · intro ha n hdis
    exact Set.disjoint_left.mp hdis ha (frostmanTranslatedPoint_mem_box z a n)

end Kolmogorov.PointToSet
