/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformLocalDecoder

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem attained_advised_point
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
      advisedPrecisionComplexityNat d A z r σ =
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ := by
  classical
  let S : Set ℕ :=
    {k | ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ = k}
  let i₀ : ℕ := euclideanPointIndex z r
  have hi₀ :
      dist ((euclideanPresentation d).ι i₀) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r) :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d j)) σ := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity d A z r σ =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity d A z r σ).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex d i)) σ
  rw [hvalue]
  rfl

/-- The integer budget can be the actual minimum, uniformly linear
in the scale, preserving the cap estimate and supplying a program. -/
theorem localCapBudget_linear (A : Set ℕ) (z : PlanePoint) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (σ : BitString) (r : ℕ),
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) ≤ B*((r : ℝ)+2) := by
  obtain ⟨R,hR⟩ := exists_nat_gt ‖z‖
  have hcoord (j : Fin 2) : |z j| ≤ (R : ℝ) := by
    have h : ‖z j‖ ≤ ‖z‖ := PiLp.norm_apply_le z j
    rw [Real.norm_eq_abs] at h
    exact h.trans hR.le
  obtain ⟨M,hM,hShell⟩ := euclideanPrecisionComplexity_linear_shell A 2 R
  obtain ⟨c,hDrop⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  refine ⟨M+(c : ℝ)+1, by linarith [Nat.cast_nonneg (α := ℝ) c],?_⟩
  intro σ r
  have h := hShell z hcoord r
  have h' : (advisedPrecisionComplexityNat 2 A z r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)+(c : ℝ) := by
    exact_mod_cast hDrop σ z r
  have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ)+2 by
    have := Nat.cast_nonneg (α := ℝ) r; linarith) (show 0 ≤ (c : ℝ)+1 by positivity)
  nlinarith only [h,h',hm]

theorem localCapSeed_program (A : Set ℕ) (z : PlanePoint) (r : ℕ) (σ : BitString) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      ∃ p : BitString, p.length = advisedPrecisionComplexityNat 2 A z r σ ∧
        produces (optimalOraclePrefix A) p σ (natBits (euclideanCanonicalIndex 2 i)) := by
  obtain ⟨i,hi,hmin⟩ := attained_advised_point 2 A z r σ
  let w := natBits (euclideanCanonicalIndex 2 i)
  obtain ⟨p,hp,hlen⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite A w σ)
  have hlen' : p.length = oraclePrefixComplexityNat A w σ := by
    apply ENat.natCast_inj.mp
    exact hlen.trans (oraclePrefixComplexity_coe A w σ).symm
  exact ⟨i,hi,p,hlen'.trans hmin.symm,hp⟩

theorem localDecode_index_center (d k : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d k))) = (euclideanPresentation d).ι k := by
  rw [← euclideanCanonicalIndex_center d k]
  apply PiLp.ext
  intro j
  simp [rationalEuclideanPoint_apply,euclideanPresentation,rationalEuclideanVectorDecode,
    natBits,decodeBits_natBits]
  rfl

theorem localGrid_precision_index (z : PlanePoint) (r : ℕ) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      natBits (euclideanCanonicalIndex 2 i) =
        rationalEuclideanVectorCode 2 (realDyadicGrid z (r+dyadicGridShift 2)) := by
  let q := realDyadicGrid z (r+dyadicGridShift 2)
  let w := rationalEuclideanVectorCode 2 q
  let i := decodeBits w
  have hc : natBits (euclideanCanonicalIndex 2 i) = w := by
    change natBits (euclideanCanonicalIndex 2 (decodeBits (rationalEuclideanVectorCode 2 q))) =
      rationalEuclideanVectorCode 2 q
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode,natBits,decodeBits_natBits]
  refine ⟨i,?_,hc⟩
  rw [← localDecode_index_center, hc]
  dsimp only [w]
  rw [rationalEuclideanVectorDecode_code]
  exact Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)


end
end Kolmogorov.PointToSet
