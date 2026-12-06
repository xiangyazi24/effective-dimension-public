/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.MutualPrecisionComparison

/-! # Lutz–Lutz finite precision mutual comparison (Lemma 8) -/
namespace Kolmogorov.PointToSet

open scoped Computability

private def scaleMutualCode (d : ℕ) (t : ℚ) (s : BitString) : BitString :=
  rationalEuclideanVectorCode d (fun j => rationalEuclideanVectorDecode d s j * t)

private theorem scaleMutualCode_comp (d : ℕ) (t : ℚ) :
    Computable (scaleMutualCode d t) := by
  have hs : Computable (fun p : Fin d → ℚ => fun j => p j * t) := by
    apply computable_rational_coordinates
    intro j
    have heval : Computable (fun p : Fin d → ℚ => p j) :=
      Computable.fin_app.comp Computable.id (Computable.const j)
    exact computable₂_ratMul.comp heval (Computable.const t)
  have h := (rationalEuclideanVectorCode_computable d).comp
    (hs.comp (rationalEuclideanVectorDecode_computable d))
  exact h

/-- A padded grid for any fixed point has at most linear oracle complexity.
Rescale the point into the unit cube; the same dyadic numerator at the higher
precision transforms back by computable multiplication by a fixed power of two. -/
theorem oracle_paddedGrid_complexity_linear (A : Set ℕ) {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℕ,
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d))) : ℝ)
        + 1 ≤ M * ((r : ℝ) + 2) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖z‖ (show (1 : ℝ) < 2 by norm_num)
  let w := ((2 : ℝ) ^ k)⁻¹ • z
  have hwp (j : Fin d) : w j = z j * ((2 : ℝ) ^ k)⁻¹ := by
    change ((2 : ℝ) ^ k)⁻¹ * z j = _
    exact mul_comm _ _
  have hcube (j : Fin d) : w j ∈ Set.Icc (-1 : ℝ) 1 := by
    have hj : |z j| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) z j
    have hpos : 0 < (2 : ℝ) ^ k := by positivity
    have hj' : |z j| ≤ (2 : ℝ) ^ k := hj.trans hk.le
    have ha : |w j| ≤ 1 := by
      rw [hwp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      simpa only [div_eq_mul_inv, one_mul] using (div_le_iff₀ hpos).2 (by simpa only [one_mul] using hj')
    exact abs_le.mp ha
  have hgrid (s : ℕ) :
      scaleMutualCode d ((2 : ℚ) ^ k)
        (rationalEuclideanVectorCode d (realDyadicGrid w (s + k))) =
      rationalEuclideanVectorCode d (realDyadicGrid z s) := by
    unfold scaleMutualCode
    rw [rationalEuclideanVectorDecode_code]
    congr 1
    funext j
    simp only [realDyadicGrid, realDyadicFloor, hwp, pow_add]
    have hr : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hq : (2 : ℚ) ^ k ≠ 0 := by positivity
    have heq : z j * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ s * (2 : ℝ) ^ k) =
        z j * (2 : ℝ) ^ s := by
      field_simp
    rw [heq]
    field_simp
  obtain ⟨b, hb⟩ := oracle_output_map_le A (scaleMutualCode d ((2 : ℚ) ^ k))
    (scaleMutualCode_comp d _)
  obtain ⟨T, hT, ht⟩ := oracle_coarseGrid_complexity_linear_bounded A d
  refine ⟨T * ((dyadicGridShift d : ℝ) + k + 1) + b, by positivity, ?_⟩
  intro r
  let s := r + dyadicGridShift d
  let U := rationalEuclideanVectorCode d (realDyadicGrid w (s + k))
  let V := rationalEuclideanVectorCode d (realDyadicGrid z s)
  have hK : (oracleComplexity A V : ℝ) ≤ (oracleComplexity A U : ℝ) + b := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    have h := hb U []
    change oracleComplexity A (scaleMutualCode d ((2 : ℚ) ^ k) U) ≤
      oracleComplexity A U + b at h
    rw [show scaleMutualCode d ((2 : ℚ) ^ k) U = V from hgrid s] at h
    exact h
  have hlin := ht w hcube (s + k)
  change (oracleComplexity A U : ℝ) + 1 ≤ T * (((s + k : ℕ) : ℝ) + 2) at hlin
  rw [Nat.cast_add] at hlin
  change (oracleComplexity A V : ℝ) + 1 ≤ _
  have h₁ : 0 ≤ (dyadicGridShift d : ℝ) + k := by positivity
  have h₂ : 0 ≤ (r : ℝ) + 1 := by positivity
  have h₃ : 0 ≤ (b : ℝ) := by positivity
  have hshift : ((s : ℕ) : ℝ) = (r : ℝ) + (dyadicGridShift d : ℝ) := Nat.cast_add _ _
  rw [hshift] at hlin
  have ha := mul_nonneg hT.le (mul_nonneg h₁ h₂)
  have hb' := mul_nonneg h₃ h₂
  nlinarith only [hK, hlin, ha, hb']

/-- The printed signed information has logarithmic finite-precision error
relative to the unconditional minus conditional precision complexity. -/
theorem euclideanMutualInformation_precision_compare
    (A : Set ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ r : ℕ,
      |(euclideanMutualInformation m n A x y r : ℝ) -
        ((precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℝ) -
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ))| ≤
        28 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Mx, hMx, hx⟩ := oracle_paddedGrid_complexity_linear A x
  obtain ⟨My, hMy, hy⟩ := oracle_paddedGrid_complexity_linear A y
  exact euclideanMutualInformation_precision_compare_of_linear A m n hm hn
    x y Mx My hMx hMy hx hy

end Kolmogorov.PointToSet
