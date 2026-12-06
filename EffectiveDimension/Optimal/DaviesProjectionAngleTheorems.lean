/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DaviesTheorem25
import EffectiveDimension.Optimal.DaviesTheorem29
import EffectiveDimension.Projections.OptimalOracleProjectionAngle
import EffectiveDimension.Kakeya.SegmentGeometry

/-!
# Stull Theorems 25 and 29 in the `stullProjectionAngle` convention

`Optimal/DaviesTheorem25.lean` and `Optimal/DaviesTheorem29.lean` state the
projection direction as `kakeyaPlanePoint (cos θ) (sin θ)`, while the endpoint
construction (`Projections/DaviesEndpointSet.lean`) uses
`stullProjectionAngle θ`. The two vectors are equal, so both formulations of
Theorem 29 are the same statement, and Theorem 25 is restated here in the
`stullProjectionAngle` convention.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorems 25 and 29.
-/

namespace Kolmogorov.PointToSet

/-- The direction vector of the Davies theorems in the two conventions. -/
theorem kakeyaPlanePoint_cos_sin_eq_stullProjectionAngle (θ : ℝ) :
    kakeyaPlanePoint (Real.cos θ) (Real.sin θ) = stullProjectionAngle θ := by
  ext i
  fin_cases i <;> simp [stullProjectionAngle]

/-- Stull, Theorem 25 (under CH), with directions given by `stullProjectionAngle`. -/
theorem stull_theorem25_of_CH_stullAngle (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      dimH E = ENNReal.ofReal (1 + s) ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
        dimH (projectionImage (stullProjectionAngle θ) E) = ENNReal.ofReal s := by
  obtain ⟨E, hE, hP⟩ := stull_theorem25_of_CH CH hs hsone
  refine ⟨E, hE, fun θ hθ => ?_⟩
  rw [← kakeyaPlanePoint_cos_sin_eq_stullProjectionAngle]
  exact hP θ hθ

/-- The two kernel-checked forms of Stull's Theorem 29 have the same statement. -/
theorem stull_theorem29_of_CH_stullAngle (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), dimH E = 1 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
        dimH (projectionImage (stullProjectionAngle θ) E) = 0 := by
  obtain ⟨E, hE, hP⟩ := stull_theorem29_of_CH CH
  refine ⟨E, hE, fun θ hθ => ?_⟩
  rw [← kakeyaPlanePoint_cos_sin_eq_stullProjectionAngle]
  exact hP θ hθ

end Kolmogorov.PointToSet
