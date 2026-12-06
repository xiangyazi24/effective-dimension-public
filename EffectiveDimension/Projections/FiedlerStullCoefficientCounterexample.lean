/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem7
import EffectiveDimension.Projections.FiedlerStullBlockPacking
import EffectiveDimension.Projections.FiedlerStullBlockProjection
import EffectiveDimension.Projections.FiedlerStullDelayedDirection
import EffectiveDimension.Projections.FiedlerStullProjectionWitness

/-!
# The numerical loss in Fiedler–Stull, Proposition 20

Fiedler–Stull, *Universal Sets for Projections* (arXiv:2411.16001v2),
Proposition 20. For the printed direction profile and eventual retention
inequality, the projected dimension can be at most `1/25` with
`ε = 1/100` and `α = 201/200`. The proposed lower bound is `3/4`.
-/

namespace Kolmogorov.PointToSet

open Filter Set
open scoped Computability ENNReal

private theorem twentyFive_mul_le_two_pow (a : ℕ) (ha : 16 ≤ a) : 25 * a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
      rw [pow_succ]
      omega

/-- A delayed perpendicular block construction violates the intended
`min(α,1) - 25ε` bound of Proposition 20 at the printed masked directions. -/
theorem fiedlerStullPropositionTwenty_printedCoefficient_counterexample :
    ∃ (A B : Set ℕ) (x e : PlanePoint),
      ‖e‖ = 1 ∧ FiedlerStullPrintedDelayedDirection A e ∧
      ENNReal.ofReal (201/200 - 1/100 : ℝ) ≤
        (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).1 ≤
        (staticPointDimensions (euclideanPresentation 2) A x).2 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal (201/200 : ℝ) ∧
      (∀ᶠ r in atTop, finiteFibrePointCost A x r - (1/100 : ℝ) * r ≤
        finiteFibrePointCost (oracleJoin A (oracleJoin B (pointOracle e))) x r) ∧
      (staticPointDimensions realPresentation (oracleJoin A (oracleJoin B (pointOracle e)))
        (projectionScalar e x)).1 < ENNReal.ofReal (min (201/200 : ℝ) 1 - 25 * (1/100 : ℝ)) := by
  let a (n : ℕ) := fiedlerStullSparsePrecision (n+2)
  have ha : StrictMono a := fun _ _ h => fiedlerStullSparsePrecision_strictMono
    (Nat.add_lt_add_right h 2)
  have ha₂ (n : ℕ) : 2 ≤ a n := by
    change 2 ≤ fiedlerStullSparsePrecision (n+2)
    have h := fsPrecision_ge (n+2)
    omega
  have hsep (n : ℕ) : 10000 * a n ≤ 400 * a (n+1) := by
    have h₁ : 16 ≤ a n := by
      simpa only [a, show fiedlerStullSparsePrecision 1 = 16 by
          norm_num [fiedlerStullSparsePrecision]]
        using fiedlerStullSparsePrecision_strictMono.monotone (show 1 ≤ n + 2 by omega)
    have h₂ : 25 * a n ≤ 2 ^ a n := twentyFive_mul_le_two_pow _ h₁
    have h₃ : 2 ^ a n ≤ a (n+1) := by
      change 2^(a n) ≤ 2^(2^(a n))
      exact (Nat.lt_two_pow_self (n := 2 ^ a n)).le
    omega
  let E := fiedlerStullBlockSet a
  obtain ⟨A, hA⟩ := packingAchievingOracle (euclideanPresentation 2) E
  have hA' := hA.trans (fiedlerStullBlockSet_packing_le ha ha₂ hsep)
  obtain ⟨φ, hφ, hprof, htail⟩ := exists_fiedlerStull_printedDelayedDirection A
  let S := fiedlerStullBlockSlice a φ
  have hSE : S ⊆ E := by
    intro p hp
    exact mem_iUnion.mpr ⟨φ, mem_iUnion.mpr ⟨hφ, hp⟩⟩
  have hS : Ico (0 : ℝ) 1 ⊆ (fun z : PlanePoint => z 0) '' S := by
    intro u hu
    exact ⟨fiedlerStullBlockPoint a φ u, ⟨u, hu, rfl⟩, fiedlerStullBlockPoint_zero a φ u⟩
  have hp := fiedlerStullBlockSlice_projection_dimH_le ha ha₂ hsep hφ (fun n => htail (n+2))
  obtain ⟨B, x, _, hlo, hhi, hretain, hproj⟩ :=
    fiedlerStull_projection_witness_of_slice A E S (stullProjectionAngle φ) hA' hSE hS hp
  refine ⟨A, B, x, stullProjectionAngle φ, fsAngle_norm φ, hprof, hlo,
    staticPointDimensions_fst_le_snd_plane A x, hhi, hretain, hproj.trans_lt ?_⟩
  rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 201/200)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Kolmogorov.PointToSet
