/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pinned distances in the Euclidean plane

The pinned distance image and the metric geometry used in Stull,
"Pinning distance sets using effective dimension", Appendix A,
Observations 34 and 35.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- The pinned distance image of a planar set, as in Stull's definition of
the pinned distance set. -/
def pinnedDistanceSet (x : PlanePoint) (E : Set PlanePoint) : Set ℝ :=
  (fun y : PlanePoint => dist x y) '' E

/-- Membership in the pinned distance image is witnessed by a point of
the original set. See Stull's pinned distance definition. -/
theorem mem_pinnedDistanceSet_iff (x : PlanePoint) (E : Set PlanePoint)
    (d : ℝ) :
    d ∈ pinnedDistanceSet x E ↔
      ∃ y ∈ E, dist x y = d := by
  simp only [pinnedDistanceSet, Set.mem_image]

/-- Inclusion of planar sets preserves their pinned distance images.
See Stull's pinned distance definition. -/
theorem pinnedDistanceSet_mono (x : PlanePoint) {E F : Set PlanePoint}
    (hEF : E ⊆ F) :
    pinnedDistanceSet x E ⊆ pinnedDistanceSet x F := by
  exact Set.image_mono hEF

/-- The pinned distance image of the empty set is empty.
See Stull's pinned distance definition. -/
@[simp] theorem pinnedDistanceSet_empty (x : PlanePoint) :
    pinnedDistanceSet x ∅ = ∅ := by
  simp [pinnedDistanceSet]

/-- The pinned distance image of a singleton is a singleton.
See Stull's pinned distance definition. -/
@[simp] theorem pinnedDistanceSet_singleton (x y : PlanePoint) :
    pinnedDistanceSet x {y} = {dist x y} := by
  simp [pinnedDistanceSet]

/-- Every pinned distance is nonnegative.
See Stull's pinned distance definition. -/
theorem pinnedDistanceSet_nonneg (x : PlanePoint) (E : Set PlanePoint)
    (d : ℝ) (hd : d ∈ pinnedDistanceSet x E) : 0 ≤ d := by
  obtain ⟨y, _, rfl⟩ := (mem_pinnedDistanceSet_iff x E d).mp hd
  exact dist_nonneg

/-- Reverse triangle inequality for the distance from a fixed pin.
This is the stability estimate used in Stull's distance arguments. -/
theorem pinnedDistance_reverse_triangle (x y z : PlanePoint) :
    |dist x y - dist x z| ≤ dist y z := by
  simpa only [dist_comm y x, dist_comm z x] using
    (abs_dist_sub_le y z x)

/-- Changing both the pin and the other point changes the distance by
at most the sum of the two displacements. See Stull's pinned distance map. -/
theorem pinnedDistance_stability (x x' y y' : PlanePoint) :
    |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
  have h₁ : dist x y ≤ dist x x' + dist x' y' + dist y' y :=
    dist_triangle4 x x' y' y
  have h₂ : dist x' y' ≤ dist x' x + dist x y + dist y y' :=
    dist_triangle4 x' x y y'
  rw [dist_comm y' y] at h₁
  rw [dist_comm x' x] at h₂
  apply abs_le.mpr
  constructor <;> linarith

/-- A pinned distance is a one-Lipschitz function of the moving point.
See Stull's definition of the pinned distance map. -/
theorem pinnedDistance_lipschitz (x : PlanePoint) :
    LipschitzWith 1 (fun y : PlanePoint => dist x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    (pinnedDistance_reverse_triangle x y z)

/-- The pinned distance map is continuous. See Stull's pinned distance
construction. -/
theorem pinnedDistance_continuous (x : PlanePoint) :
    Continuous (fun y : PlanePoint => dist x y) :=
  (pinnedDistance_lipschitz x).continuous

/-- The pinned distance image of a compact planar set is compact.
See Stull's pinned distance construction. -/
theorem pinnedDistanceSet_isCompact (x : PlanePoint)
    {E : Set PlanePoint} (hE : IsCompact E) :
    IsCompact (pinnedDistanceSet x E) := by
  exact hE.image (pinnedDistance_continuous x)

/-- A one-Lipschitz pinned distance map cannot increase Hausdorff
dimension. See Stull's pinned distance construction. -/
theorem pinnedDistanceSet_dimH_le (x : PlanePoint) (E : Set PlanePoint) :
    dimH (pinnedDistanceSet x E) ≤ dimH E := by
  exact (pinnedDistance_lipschitz x).dimH_image_le E

/-- Every pinned distance image has Hausdorff dimension at most one,
since it is a subset of the real line. See Stull's pinned distance set. -/
theorem pinnedDistanceSet_dimH_le_one (x : PlanePoint) (E : Set PlanePoint) :
    dimH (pinnedDistanceSet x E) ≤ 1 := by
  calc
    dimH (pinnedDistanceSet x E) ≤ dimH (Set.univ : Set ℝ) :=
      dimH_mono (Set.subset_univ _)
    _ = 1 := Real.dimH_univ

/-- Equal distances to a pin force the chord to be orthogonal to the
pin-to-midpoint vector. This is the division-free bisector identity
underlying Stull, Observation 34. -/
theorem equidistant_chord_midpoint (x y z : PlanePoint)
    (heq : dist x y = dist x z) :
    ⟪y - z, x - (1 / 2 : ℝ) • (y + z)⟫_ℝ = 0 := by
  have hn : ‖x - y‖ = ‖x - z‖ := by
    simpa only [dist_eq_norm] using heq
  have hs :
      (x - y) + (x - z) =
        (2 : ℝ) • (x - (1 / 2 : ℝ) • (y + z)) := by
    calc
      (x - y) + (x - z) = x + x - (y + z) := by abel
      _ = (2 : ℝ) • (x - (1 / 2 : ℝ) • (y + z)) := by
        simp only [smul_sub, smul_smul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          one_smul, two_smul]
  have hd : (x - y) - (x - z) = -(y - z) := by
    abel
  have ho :
      ⟪(x - y) + (x - z), (x - y) - (x - z)⟫_ℝ = 0 :=
    (real_inner_add_sub_eq_zero_iff (x - y) (x - z)).2 hn
  rw [hs, hd, real_inner_smul_left, inner_neg_right] at ho
  calc
    ⟪y - z, x - (1 / 2 : ℝ) • (y + z)⟫_ℝ =
        ⟪x - (1 / 2 : ℝ) • (y + z), y - z⟫_ℝ := by
          exact real_inner_comm _ _
    _ = 0 := by linarith

/-- The radial vector from a pin toward a second point, normalized by
their distance, as in Stull, Observation 34. -/
noncomputable def pinnedRadialDirection (x y : PlanePoint) :
    PlanePoint := (‖y - x‖)⁻¹ • (y - x)

/-- Away from its center, the normalized radial direction has norm one.
See Stull, Observation 34. -/
theorem pinnedRadialDirection_unit (x y : PlanePoint)
    (hxy : x ≠ y) :
    ‖pinnedRadialDirection x y‖ = 1 := by
  have hv : y - x ≠ (0 : PlanePoint) := sub_ne_zero.mpr hxy.symm
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  change ‖(‖y - x‖)⁻¹ • (y - x)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg (y - x))]
  exact inv_mul_cancel₀ hn

/-- When the directions in Stull, Observation 34 are required to be
unit vectors, distinct endpoints and a noncentral midpoint provide
the necessary nonzero denominators. -/
theorem equidistant_chord_unit_directions (x y z : PlanePoint)
    (hxy : x ≠ y) (hyz : y ≠ z)
    (hm : x ≠ (1 / 2 : ℝ) • (y + z))
    (heq : dist x y = dist x z) :
    ⟪pinnedRadialDirection z y,
      pinnedRadialDirection x ((1 / 2 : ℝ) • (y + z))⟫_ℝ = 0 ∧
    ‖pinnedRadialDirection x y‖ = 1 ∧
    ‖pinnedRadialDirection z y‖ = 1 ∧
    ‖pinnedRadialDirection x ((1 / 2 : ℝ) • (y + z))‖ = 1 := by
  have hrev :
      ⟪y - z, (1 / 2 : ℝ) • (y + z) - x⟫_ℝ = 0 := by
    have hv :
        (1 / 2 : ℝ) • (y + z) - x =
          -(x - (1 / 2 : ℝ) • (y + z)) := by abel
    rw [hv, inner_neg_right, equidistant_chord_midpoint x y z heq, neg_zero]
  refine ⟨?_, pinnedRadialDirection_unit x y hxy,
    pinnedRadialDirection_unit z y hyz.symm,
    pinnedRadialDirection_unit x ((1 / 2 : ℝ) • (y + z)) hm⟩
  change ⟪(‖y - z‖)⁻¹ • (y - z),
    (‖(1 / 2 : ℝ) • (y + z) - x‖)⁻¹ •
      ((1 / 2 : ℝ) • (y + z) - x)⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_right, hrev]
  simp

/-- The standard first-coordinate unit vector in the Euclidean plane.
This supplies the radial direction when the reference point is the pin,
as required by Stull, Observation 35. -/
private theorem exists_plane_unit_vector :
    ∃ u : PlanePoint, ‖u‖ = 1 := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
  exact (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).norm_eq_one
    (0 : Fin 2)

/-- A scalar multiple of a unit vector has the prescribed absolute
distance from its starting point. See Stull, Observation 35. -/
private theorem dist_add_smul_unit (x u : PlanePoint) (t : ℝ)
    (hu : ‖u‖ = 1) :
    dist x (x + t • u) = |t| := by
  rw [dist_eq_norm]
  have hv : x - (x + t • u) = -(t • u) := by abel
  rw [hv, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- Points on the same radial line have distance equal to the
difference of their signed radii. See Stull, Observation 35. -/
private theorem dist_smul_unit (x u : PlanePoint) (s t : ℝ)
    (hu : ‖u‖ = 1) :
    dist (x + s • u) (x + t • u) = |s - t| := by
  rw [dist_eq_norm]
  have hv : (x + s • u) - (x + t • u) = (s - t) • u := by
    rw [sub_smul]
    abel
  rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- A nonnegative target radius close to the radius of a reference
point is realized by a point equally close to that reference point.
The coincident pin/reference-point case is included.
Stull, Observation 35. -/
theorem pinned_exact_radius_nearby (x p : PlanePoint)
    (d δ : ℝ) (hd : 0 ≤ d)
    (hclose : |d - dist x p| < δ) :
    ∃ y : PlanePoint, dist x y = d ∧ dist p y < δ := by
  by_cases hxp : x = p
  · subst p
    obtain ⟨u, hu⟩ := exists_plane_unit_vector
    refine ⟨x + d • u, ?_, ?_⟩
    · simpa only [abs_of_nonneg hd] using dist_add_smul_unit x u d hu
    · rw [dist_add_smul_unit x u d hu]
      simpa only [dist_self, sub_zero] using hclose
  · have hpx : p - x ≠ (0 : PlanePoint) := sub_ne_zero.mpr (Ne.symm hxp)
    have hn : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.mpr hpx
    have he : dist x p = ‖p - x‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    have hu : ‖pinnedRadialDirection x p‖ = 1 :=
      pinnedRadialDirection_unit x p hxp
    have hp : p = x + dist x p • pinnedRadialDirection x p := by
      have hsmul :
          dist x p • pinnedRadialDirection x p = p - x := by
        change dist x p • ((‖p - x‖)⁻¹ • (p - x)) = p - x
        rw [he, smul_smul, mul_inv_cancel₀ hn, one_smul]
      calc
        p = x + (p - x) := by abel
        _ = x + dist x p • pinnedRadialDirection x p := by
          rw [hsmul]
    refine ⟨x + d • pinnedRadialDirection x p, ?_, ?_⟩
    · simpa only [abs_of_nonneg hd] using
        dist_add_smul_unit x (pinnedRadialDirection x p) d hu
    · have hdist :=
        dist_smul_unit x (pinnedRadialDirection x p) (dist x p) d hu
      rw [← hp] at hdist
      rw [hdist]
      simpa only [abs_sub_comm] using hclose

end Kolmogorov.PointToSet
