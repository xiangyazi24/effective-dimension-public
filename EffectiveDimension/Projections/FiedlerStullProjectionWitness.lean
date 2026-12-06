/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanDyadic
import EffectiveDimension.Projections.FiedlerStullWeakFamilies
import EffectiveDimension.Projections.OptimalHausdorffClosure

/-!
# Oracles for a family of thin projected slices

Fiedler–Stull, arXiv:2411.16001v2, Proposition 20. A packing oracle is
fixed on the entire planar family before the direction is selected. A
Hausdorff oracle is then chosen for the projection of one slice. Its first
coordinate covers an interval, so the joined oracle still admits a point
with lower dimension arbitrarily close to one.
-/
namespace Kolmogorov.PointToSet
open Filter Set
open scoped Computability ENNReal Topology

/-- Every oracle has a point of lower dimension above 0.999 on a graph
whose first coordinate covers the unit interval. -/
theorem fiedlerStull_exists_high_point_on_slice (O : Set ℕ) (S : Set PlanePoint)
    (hS : Ico (0 : ℝ) 1 ⊆ (fun x : PlanePoint => x 0) '' S) :
    ∃ x ∈ S, ENNReal.ofReal (999/1000 : ℝ) < (staticPointDimensions (euclideanPresentation 2) O x).1 := by
  have hinterval : dimH (Ico (0 : ℝ) 1) = 1 := by
    have hmem : Ico (0 : ℝ) 1 ∈ 𝓝 (1/2 : ℝ) :=
      mem_of_superset (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1))
        Ioo_subset_Ico_self
    rw [Real.dimH_of_mem_nhds hmem]
    simp
  have hLip : LipschitzWith 1 (fun x : PlanePoint => x 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      FrostmanDyadic.coord_distance_le x y 0
  have h1 : 1 ≤ dimH S := by
    rw [← hinterval]
    exact (dimH_mono hS).trans (hLip.dimH_image_le S)
  have hlt : ENNReal.ofReal (999/1000 : ℝ) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hh := hlt.trans_le (h1.trans (hausdorffLeSupPointDimension (euclideanPresentation 2) S O))
  simpa only [lt_iSup_iff, exists_prop] using hh

/-- Choose the second oracle and a retained point on a slice once its
projected dimension and the packing bound on the whole family are known. -/
theorem fiedlerStull_projection_witness_of_slice
    (A : Set ℕ) (E S : Set PlanePoint) (e : PlanePoint)
    (hA : (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation 2) A x).2) ≤
      ENNReal.ofReal (401/400 : ℝ))
    (hSE : S ⊆ E) (hS : Ico (0 : ℝ) 1 ⊆ (fun x : PlanePoint => x 0) '' S)
    (hproj : dimH (projectionImage e S) ≤ ENNReal.ofReal (1/25 : ℝ)) :
    ∃ (B : Set ℕ) (x : PlanePoint), x ∈ S ∧
      ENNReal.ofReal (201/200 - 1/100 : ℝ) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal (201/200 : ℝ) ∧
      (∀ᶠ r in atTop, finiteFibrePointCost A x r - (1/100 : ℝ) * r ≤
        finiteFibrePointCost (oracleJoin A (oracleJoin B (pointOracle e))) x r) ∧
      (staticPointDimensions realPresentation (oracleJoin A (oracleJoin B (pointOracle e)))
        (projectionScalar e x)).1 ≤ ENNReal.ofReal (1/25 : ℝ) := by
  obtain ⟨B, hB⟩ := hausdorffAchievingOracle realPresentation (projectionImage e S)
  let O := oracleJoin A (oracleJoin B (pointOracle e))
  have hAO : charOracle A ≤ᵀ charOracle O := oracle_joins _ _
  have hBO : charOracle B ≤ᵀ charOracle O :=
    (oracle_joins B (pointOracle e)).trans (oracle_joins_right _ _)
  obtain ⟨x, hx, hlow⟩ := fiedlerStull_exists_high_point_on_slice O S hS
  have hup := (le_iSup₂ (f := fun z _ => (staticPointDimensions
    (euclideanPresentation 2) A z).2) x (hSE hx)).trans hA
  have hu : ENNReal.ofReal (401/400 : ℝ) < ENNReal.ofReal (201/200 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hproj' := hausdorffAchievingOracle_stable realPresentation (projectionImage e S) B O hB hBO
  refine ⟨B, x, hx, (ENNReal.ofReal_le_ofReal (by norm_num : (201/200-1/100:ℝ) ≤ 999/1000)).trans
    (hlow.le.trans (hausdorffRet_dim_mono _ hAO x)), hup.trans hu.le, ?_,
    (le_iSup₂ (f := fun z _ => (staticPointDimensions realPresentation O z).1) (projectionScalar e x)
      (show projectionScalar e x ∈ projectionImage e S from ⟨x, hx, rfl⟩)).trans (hproj'.trans hproj)⟩
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) O x
    hlow
  filter_upwards [eventually_ge_atTop N, precisionDyadic_eventually_le_of_upperDimension_lt
    (euclideanPresentation 2) A x (hup.trans_lt hu)] with r hr hupper
  have hlower := hN r hr
  change (precisionComplexityNat _ A x (dyadicRadius r) : ℝ) - _ ≤
    (precisionComplexityNat _ O x (dyadicRadius r) : ℝ)
  linarith [Nat.cast_nonneg (α := ℝ) r]

end Kolmogorov.PointToSet
