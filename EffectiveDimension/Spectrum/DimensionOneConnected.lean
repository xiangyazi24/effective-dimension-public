/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.TuretskyBalance
import EffectiveDimension.Spectrum.TuretskyPrecisionGain
import EffectiveDimension.Spectrum.TuretskySeparatorSegments

/-!
# Connectedness of the effective-dimension-one level set

Stull, arXiv:2102.00134v3, Theorem 1, with the ambient dimension hypothesis
from Turetsky, *Connectedness properties of dimension level sets*, Theorem 1.3.
A minimal closed separator supplies both the nearby low-dimensional points
and the spheres required by the precision-balancing construction.
-/

namespace Kolmogorov.PointToSet

open Set Filter Metric
open scoped Topology ENNReal

/-- The points of lower effective dimension exactly one form a connected
subset of Euclidean space in every ambient dimension at least two. -/
theorem stull2102_theorem1 (n : ℕ) (hn : 2 ≤ n) :
    IsConnected {z : EuclideanSpace ℝ (Fin n) |
      (staticPointDimensions (euclideanPresentation n) ∅ z).1 = 1} := by
  have hn' : 0 < n := by omega
  apply isConnected_of_minimal_pathSeparator (turetsky_dimensionOne_dense hn')
  intro a _ b _ Z ha hb hm
  have hZ : Z.Nonempty := by
    by_contra he
    have he' : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    apply hm.1.2
    rw [he', compl_empty]
    exact isPathConnected_univ.joinedIn a (mem_univ a) b (mem_univ b)
  obtain ⟨p₀, hp₀⟩ := hZ
  have hnear : 0 < min (dist a p₀) (dist b p₀) :=
    lt_min (dist_pos.mpr (fun h => ha (h.symm ▸ hp₀))) (dist_pos.mpr (fun h => hb (h.symm ▸ hp₀)))
  have hzero : Tendsto (fun l : ℕ => 4 * dyadicRadius l) atTop (𝓝 (0 : ℝ)) := by
    simpa [dyadicRadius] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul 4
  obtain ⟨l₀, hl₀⟩ := (hzero.eventually_lt_const hnear).exists
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  obtain ⟨Cg, hCg, hg⟩ := turetskyLocalGain_of_spheres hn' (Z := Z) (p₀ := p₀) (l₀ := l₀) (by
    intro p hp hpdist l hl t ht ht'
    rcases ht.eq_or_lt with rfl | hpos
    · exact ⟨p, hp, dist_self p⟩
    have hscale := dyadicRadius_antitone hl
    have hA := lt_of_lt_of_le hl₀ (min_le_left _ _)
    have hB := lt_of_lt_of_le hl₀ (min_le_right _ _)
    have hrpos := dyadicRadius_pos l₀
    exact minimal_pathSeparator_meets_sphere ha hb hp hm hpos
      (by linarith [dist_triangle a p p₀]) (by linarith [dist_triangle b p p₀])
      (isPathConnected_sphere hrank p ht))
  obtain ⟨Cs, hCs, hs⟩ := turetskyPrecisionStability n hn'
  exact turetsky_exists_dimensionOne_of_local_gain Z hm.1.1 p₀ hp₀ l₀ 1 Cg Cs
    one_pos hCg hCs hg hs (fun _ hp _ hε => turetsky_minimalSeparator_low_dimension ha hb hp hm hε)

end Kolmogorov.PointToSet
