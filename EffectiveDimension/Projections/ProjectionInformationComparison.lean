/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FibreInformation
import EffectiveDimension.Projections.ProjectionCapComparison

/-! # Finite direction comparisons for scalar projection -/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- Compare the omitted-grid lower bound with its description by a
fibre competitor. All cap conditions are finite, and the same family
and uniform constants are used at every scale and every competitor.
The coefficient of the scale noninterference loss does not depend on
that loss or on the logarithmic constants. -/
theorem projection_precision_lower_of_grid_comparison
    {ι : Type*} [Fintype ι] {d m n : ℕ} (hd : 0 < d) (hm : 0 < m)
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (x : ι → EuclideanSpace ℝ (Fin m)) (y : ι → EuclideanSpace ℝ (Fin n))
    (hO : ∀ i, charOracle (pointOracle (euclideanAppend (x i) (y i))) ≤ᵀ charOracle O)
    (η loss D : ℝ) (hη : 0 ≤ η) (hloss : 0 ≤ loss) (hδ : 0 < 1 - loss - η) (hD : 0 ≤ D)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (hSlope : ∀ (i : ι) (u : ℕ), (1 - loss) * (u : ℝ) - D ≤
      (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode m (realDyadicGrid (x i) u))
        (rationalEuclideanVectorCode n (realDyadicGrid (y i) u)) : ℝ))
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ))
    (hgrid : ∃ (G : ℝ) (U : ℕ), 0 ≤ G ∧
      ∀ (w : EuclideanSpace ℝ (Fin d)) (r k : ℕ) (σ : BitString),
        1 ≤ k → k ≤ r → U ≤ r - k → inner ℝ e w = inner ℝ e z →
        dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        ∃ i : ι,
          let u := r - k
          let Y := rationalEuclideanVectorCode n (realDyadicGrid (y i) u)
          let X := rationalEuclideanVectorCode m (realDyadicGrid (x i) u)
          let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
          (oraclePrefixComplexityNat B X (pairCode (pairCode Y Z) σ) : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) +
              G * Real.logb 2 ((r : ℝ) + 2) + G) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let Q := (d : ℝ) / (1 - loss - η)
        0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - (H * L + H) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  obtain ⟨G, U, hG, hg⟩ := hgrid
  obtain ⟨C, hC, hInf⟩ := fibreDirection_information_family hm hd B O hBO x y z hO
  obtain ⟨H, hH, hproj⟩ :=
    projection_precision_lower_of_conditional hd B O hBO e z he heO η loss hη hδ hηdim c M hc hM
  let Q := (d : ℝ) / (1 - loss - η)
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hδ.le
  let F := G + C + D + (U : ℝ)
  have hU := Nat.cast_nonneg (α := ℝ) U
  have hF : 0 ≤ F := add_nonneg (add_nonneg (add_nonneg hG hC) hD) hU
  refine ⟨H + Q * F, add_nonneg hH (mul_nonneg hQ hF), ?_⟩
  intro ε r
  dsimp only
  intro hε hr hsmall hni
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hAnn (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hunit : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (F * L + F) ≤
          (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) := by
    by_cases hu : U ≤ r - k
    · obtain ⟨i, hcoded⟩ := hg w r k σ hk hkr hu heq hunit hlo hhi
      have hinf := hInf i η loss D ε (r-k) r hη hηdim (Nat.sub_le r k) hni (hSlope i (r-k))
      dsimp only [F]
      linarith only [hcoded, hinf, mul_nonneg hD hL, hU, mul_nonneg hU hL]
    · have hcast : ((r - k : ℕ) : ℝ) ≤ U := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hu))
      have hmargin := mul_nonneg hloss (Nat.cast_nonneg (α := ℝ) (r-k))
      have hlog := mul_nonneg hF hL
      have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
      have hpos := Nat.cast_nonneg (α := ℝ)
        (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ)
      dsimp only [F] at hlog ⊢
      linarith only [hcast, hmargin, hlog, hεr, hpos, hG, hC, hD]
  exact hproj F ε r hF hε hr hsmall hni hAnn

end Kolmogorov.PointToSet
