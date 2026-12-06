/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Distance.PinnedConditionalLimit

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

/-- A rational point within M dyadic radii determines the target's
exact coarse grid given one offset from a fixed finite family. -/
theorem pinnedDistanceGridOffset (M : ℕ) :
    ∃ N : ℕ, ∀ (z : PlanePoint) (p : Fin 2 → ℚ) (s : ℕ),
      dist (rationalEuclideanPoint p) z ≤ (M : ℝ) * dyadicRadius s →
      ∃ i : ℕ, i < N ∧
        rationalConditionalNearbyCode 2 (rationalEuclideanVectorCode 2 p) s i =
          rationalEuclideanVectorCode 2 (realDyadicGrid z s) := by
  classical
  let code (v : Fin 2 → Fin (2 * M + 3)) : ℕ :=
    decodeBits (rationalEuclideanVectorCode 2
      (fun j => ((v j).val : ℚ) - (M + 1 : ℕ)))
  refine ⟨Finset.univ.sup code + 1, ?_⟩
  intro z p s hz
  let e (j : Fin 2) : ℤ := ⌊(z j) * (2 : ℝ)^s⌋ - ⌊(p j : ℝ) * (2 : ℝ)^s⌋
  have he (j : Fin 2) : -((M : ℤ) + 1) ≤ e j ∧ e j ≤ (M : ℤ) + 1 := by
    have h := (euclidean_coordinate_dist_le (rationalEuclideanPoint p) z j).trans hz
    rw [rationalEuclideanPoint_apply, Real.dist_eq] at h
    have hs : (0 : ℝ) < (2 : ℝ)^s := by positivity
    have hS : dyadicRadius s * (2 : ℝ)^s = 1 := by
      rw [dyadicRadius, ← mul_pow]
      norm_num
    have h2 := mul_le_mul_of_nonneg_right h hs.le
    have hh : |((p j : ℝ) - z j) * (2 : ℝ)^s| ≤ (M : ℝ) := by
      rw [mul_assoc, hS, mul_one] at h2
      rw [abs_mul, abs_of_nonneg hs.le]
      exact h2
    rw [sub_mul] at hh
    have hu := abs_le.mp hh
    have hf₁ := Int.floor_le ((z j) * (2 : ℝ)^s)
    have hf₂ := Int.lt_floor_add_one ((z j) * (2 : ℝ)^s)
    have hg₁ := Int.floor_le ((p j : ℝ) * (2 : ℝ)^s)
    have hg₂ := Int.lt_floor_add_one ((p j : ℝ) * (2 : ℝ)^s)
    have hi : -((M : ℝ) + 1) ≤ (e j : ℝ) ∧ (e j : ℝ) ≤ (M : ℝ) + 1 := by
      dsimp [e]
      push_cast
      constructor <;> linarith only [hu.1, hu.2, hf₁, hf₂, hg₁, hg₂]
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  let v : Fin 2 → Fin (2 * M + 3) := fun j =>
    ⟨(e j + ((M : ℤ) + 1)).toNat, by have hh := he j; omega⟩
  have hdecode :
      rationalEuclideanVectorDecode 2 (natBits (code v)) =
        (fun j => ((v j).val : ℚ) - (M + 1 : ℕ)) := by
    have heq : natBits (code v) = rationalEuclideanVectorCode 2
        (fun j => ((v j).val : ℚ) - (M + 1 : ℕ)) := by
      simp [code, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [heq, rationalEuclideanVectorDecode_code]
  refine ⟨code v, Nat.lt_succ_of_le (Finset.le_sup (f := code) (Finset.mem_univ v)), ?_⟩
  unfold rationalConditionalNearbyCode
  change rationalEuclideanVectorCode 2
    (fun j => rationalEuclideanVectorDecode 2
      (rationalCoarseGridCode 2 (rationalEuclideanVectorCode 2 p) s) j +
        rationalEuclideanVectorDecode 2 (natBits (code v)) j * ((2 : ℚ) ^ (s + 0))⁻¹) =
    rationalEuclideanVectorCode 2 (realDyadicGrid z s)
  rw [rationalCoarseGridCode_vector, rationalEuclideanVectorDecode_code, hdecode]
  congr 1
  funext j
  have hval : (((v j).val : ℕ) : ℤ) = e j + ((M : ℤ) + 1) :=
    Int.toNat_of_nonneg (by have hh := he j; omega)
  have hv : (((v j).val : ℕ) : ℤ) - ((M : ℤ) + 1) = e j := by omega
  have hq : ((v j).val : ℚ) - (M + 1 : ℕ) = (e j : ℚ) := by
    exact_mod_cast hv
  change rationalDyadicGrid p s j + (((v j).val : ℚ) -
    (M + 1 : ℕ)) * ((2 : ℚ) ^ (s + 0))⁻¹ = realDyadicGrid z s j
  rw [hq, add_zero]
  simp only [rationalDyadicGrid, rationalDyadicFloor, realDyadicGrid, realDyadicFloor, e]
  have hfloor : ⌊(p j : ℝ) * (2 : ℝ) ^ s⌋ = ⌊p j * (2 : ℚ) ^ s⌋ := by norm_cast
  rw [hfloor]
  push_cast
  ring

end

end Kolmogorov.PointToSet
