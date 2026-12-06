/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionInformationComparison
import EffectiveDimension.Projections.ProjectionOmittedComparison
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-! # Finite-slope pointwise projection inequality -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

/-- Lutz–Stull's pointwise projection estimate for ambient dimension
at least two, with finite retained-coordinate direction information.
It uses each scale where noninterference holds, whether on a tail or
on a cofinal set. The linear error coefficient does not depend on the
source point or on the noninterference slack. -/
theorem lutzStull_projection_precision_lower {n : ℕ}
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin (2+n)))
    (he : ‖e‖ = 1) (hne : ∀ i, e i ≠ 0)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (hO : ∀ π : Equiv.Perm (Fin (2+n)), charOracle (pointOracle
      (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)) ≤ᵀ charOracle O)
    (η loss D : ℝ) (hη : 0 ≤ η) (hloss : 0 ≤ loss)
    (hgap : 0 < 1 - loss - η) (hD : 0 ≤ D)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation (2+n)) B z).1)
    (hSlope : ∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ),
      let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      (1 - loss) * (u : ℝ) - D ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
          (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ)) :
    ∃ (H : ℝ) (N : ℕ), 0 ≤ H ∧
      ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε → N ≤ r →
        (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation (2+n)) O z (dyadicRadius r) : ℝ) →
        η * (r : ℝ) - (1 + ((2+n : ℕ) : ℝ) / (1 - loss - η)) * (ε * (r : ℝ)) -
          (H * Real.logb 2 ((r : ℝ) + 2) + H) ≤
          (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ) := by
  let d := 2+n
  have hd : 0 < d := by dsimp [d]; omega
  let v := fun π : Equiv.Perm (Fin (2+n)) =>
    LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let x := fun π => sphereOmittedPair (v π)
  let y := fun π => sphereRetainedBlock (v π)
  have hOp (π : Equiv.Perm (Fin (2+n))) :
      charOracle (pointOracle (euclideanAppend (x π) (y π))) ≤ᵀ charOracle O := by
    dsimp only [x, y]
    rw [spherePair_append_retained]
    exact hO π
  have heu : ∑ i, (e i)^2 = 1 := by
    simpa only [he, one_pow, Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2+n) => ℝ) e).symm
  obtain ⟨G, U, hG, hcmp⟩ := projectionOmitted_grid_comparison B e z hne heu
  let j := euclideanPointIndex z 4
  let c := (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hc : dist (rationalEuclideanPoint c) z < 1/8 := by
    have hj := euclideanPointIndex_spec z 4
    change dist ((euclideanPresentation d).ι j) z < dyadicRadius 4 at hj
    rw [euclideanPresentation_center_rationalVector] at hj
    exact hj.trans (by norm_num [dyadicRadius])
  obtain ⟨m, hm⟩ := exists_nat_gt (‖rationalEuclideanPoint c‖ + 3)
  let M : ℚ := m
  have hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ) := by
    simpa only [M, Rat.cast_natCast] using hm.le
  obtain ⟨H, hH, hproj⟩ :=
    projection_precision_lower_of_grid_comparison hd (by decide : 0 < 2)
      B O hBO e z he heO x y hOp η loss D hη hloss hgap hD hηdim hSlope c M hc hM
      ⟨G,U,hG,fun w r k σ _hk hkr hu heq _hunit hsep _hi =>
        hcmp w r k σ hkr hu heq hsep⟩
  obtain ⟨a, ha⟩ := precisionComplexityNat_real_euclideanOne_equiv O
  have ht : Tendsto dyadicRadius atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmin : ∀ᶠ r : ℕ in atTop, dyadicRadius r ≤ 1/8 :=
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))).mono
      (fun _ h => le_of_lt h)
  have hprod : Tendsto (fun r : ℕ =>
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using ht.const_mul ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2)
  have hsmall : ∀ᶠ r : ℕ in atTop,
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 :=
    (hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono
      (fun _ h => le_of_lt h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin.and hsmall)
  refine ⟨H + (a : ℝ), N, add_nonneg hH (Nat.cast_nonneg a), ?_⟩
  intro ε r hε hNr hni
  have his := hproj ε r hε (hN r hNr).1 (hN r hNr).2 hni
  have htReal :
      (precisionComplexityNat (euclideanPresentation 1) O
          (euclideanOne (inner ℝ e z)) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast (ha (inner ℝ e z) r).2
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ)
  change _ ≤ (precisionComplexityNat (euclideanPresentation 1) O
    (euclideanOne (inner ℝ e z)) (dyadicRadius r) : ℝ) at his
  dsimp only [d] at his
  linarith only [his, htReal, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

end Kolmogorov.PointToSet
