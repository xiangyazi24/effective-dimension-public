/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Precision
import EffectiveDimension.Line.AdvisedCap

/-!
# The cap oracle and base-oracle comparisons in the uniform model

`capOracle n hn A z η r` is the finite advice oracle of the threshold cap advice
`advisedCapAdvice n hn A z η r`. It is the oracle `D = D(A, n, r, z, η)` of the capping lemma
(Lutz–Stull, arXiv:1711.02124v2; Fiedler–Stull, arXiv:2411.16001v2, Lemma 7; Stull,
arXiv:2207.12501v2, Lemma 11).

For a fixed oracle `O`, the uniform precision complexities and the library's precision
complexities differ by a constant depending on `O` (and the dimensions) only
(`exists_uPrecisionComplexityNat_precisionComplexityNat_comparison`,
`exists_uConditionalPrecisionComplexityNat_comparison`).
-/

namespace Kolmogorov.PointToSet

/-- The capping oracle: the finite advice oracle of the threshold cap advice. -/
noncomputable def capOracle (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (η : ℝ) (r : ℕ) : Set ℕ :=
  finiteAdviceOracle (advisedCapAdvice n hn A z η r)

/-! ### Small helpers -/

/-- A one-sided bound on extended naturals with a finite right side passes to natural shadows. -/
theorem toNat_le_toNat_add_of_le_add_of_ne_top {a b : ENat} {C : ℕ} (hab : a ≤ b + C)
    (hb : b ≠ ⊤) : a.toNat ≤ b.toNat + C := by
  calc a.toNat ≤ (b + C).toNat :=
        ENat.toNat_le_toNat hab (WithTop.add_ne_top.mpr ⟨hb, ENat.natCast_ne_top C⟩)
    _ = b.toNat + C := by rw [ENat.toNat_add hb (ENat.natCast_ne_top C)]; simp

/-- The logarithmic scale `log₂(r+2)` is nonnegative. -/
theorem capLogScale_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  linarith

/-- `min a ·` is `1`-Lipschitz. -/
theorem abs_min_sub_min_le_abs (a b c : ℝ) : |min a b - min a c| ≤ |b - c| := by
  have h := abs_min_sub_min_le_max a b a c
  have hmax : max (0 : ℝ) |b - c| = |b - c| := max_eq_right (abs_nonneg (b - c))
  simpa only [sub_self, abs_zero, hmax] using h

/-! ### Precision complexity versus the advised complexity with empty advice -/

/-- The library's precision complexity is at most the advised precision complexity with empty
advice: the canonical index of an admissible center is an admissible index. -/
theorem precisionComplexity_le_advisedPrecisionComplexity_nil (n : ℕ) (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    precisionComplexity (euclideanPresentation n) O z (dyadicRadius t) ≤
      advisedPrecisionComplexity n O z t [] := by
  unfold precisionComplexity advisedPrecisionComplexity
  refine le_iInf₂ fun i hi => ?_
  have hi' : dist ((euclideanPresentation n).ι (euclideanCanonicalIndex n i)) z <
      dyadicRadius t := by
    rwa [euclideanCanonicalIndex_center]
  exact iInf₂_le_of_le (euclideanCanonicalIndex n i) hi'
    (by simp [oracleNatComplexity, oracleComplexity])

/-- Natural-shadow form of `precisionComplexity_le_advisedPrecisionComplexity_nil`. -/
theorem precisionComplexityNat_le_advisedPrecisionComplexityNat_nil (n : ℕ) (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius t) ≤
      advisedPrecisionComplexityNat n O z t [] :=
  ENat.toNat_le_toNat (precisionComplexity_le_advisedPrecisionComplexity_nil n O z t)
    (advisedPrecisionComplexity_finite n O z t [])

/-! ### Base-oracle comparisons -/

/-- The uniform precision complexity and the advised precision complexity with empty advice,
for one oracle, differ by at most a constant depending on the oracle. -/
theorem exists_uPrecisionComplexityNat_advised_nil_comparison (n : ℕ) (O : Set ℕ) :
    ∃ C : ℕ, ∀ (z : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      uPrecisionComplexityNat n O z t ≤ advisedPrecisionComplexityNat n O z t [] + C ∧
      advisedPrecisionComplexityNat n O z t [] ≤ uPrecisionComplexityNat n O z t + C := by
  obtain ⟨c, hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison O
  refine ⟨c, fun z t => ?_⟩
  have h₁ : uPrecisionComplexity n O z t ≤ advisedPrecisionComplexity n O z t [] + c :=
    iInf₂_le_iInf₂_add fun i _ => by exact_mod_cast (hc _ _).1
  have h₂ : advisedPrecisionComplexity n O z t [] ≤ uPrecisionComplexity n O z t + c :=
    iInf₂_le_iInf₂_add fun i _ => by exact_mod_cast (hc _ _).2
  exact ⟨toNat_le_toNat_add_of_le_add h₁ h₂, toNat_le_toNat_add_of_le_add h₂ h₁⟩

/-- **Base comparison, unconditional.** For a fixed oracle `O`, the uniform precision complexity
and the library's precision complexity differ by at most a constant depending on `O` and `n`
only. -/
theorem exists_uPrecisionComplexityNat_precisionComplexityNat_comparison (n : ℕ) (O : Set ℕ) :
    ∃ C : ℕ, ∀ (z : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      uPrecisionComplexityNat n O z t ≤
          precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius t) + C ∧
      precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius t) ≤
          uPrecisionComplexityNat n O z t + C := by
  obtain ⟨c₁, hc₁⟩ := exists_uPrecisionComplexityNat_advised_nil_comparison n O
  obtain ⟨c₂, hc₂⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n O
  refine ⟨c₁ + c₂, fun z t => ⟨?_, ?_⟩⟩
  · have h₁ := (hc₁ z t).1
    have h₂ := hc₂ [] z t
    omega
  · have h₁ := (hc₁ z t).2
    have h₂ := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n O z t
    omega

/-- **Base comparison, conditional.** For a fixed oracle `O`, the uniform conditional precision
complexity and the library's conditional precision complexity differ by at most a constant
depending on `O` (and the dimensions) only. -/
theorem exists_uConditionalPrecisionComplexityNat_comparison (m n : ℕ) (hm : 0 < m)
    (hn : 0 < n) (O : Set ℕ) :
    ∃ C : ℕ, ∀ (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      uConditionalPrecisionComplexityNat m n O y p t r ≤
          conditionalPrecisionComplexityNat m n hm hn O y p t r + C ∧
      conditionalPrecisionComplexityNat m n hm hn O y p t r ≤
          uConditionalPrecisionComplexityNat m n O y p t r + C := by
  obtain ⟨c, hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison O
  refine ⟨c, fun y p t r => ?_⟩
  have h₁ : uConditionalPrecisionComplexity m n O y p t r ≤
      conditionalPrecisionComplexity m n hm hn O y p t r + c :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast (hc _ _).1
  have h₂ : conditionalPrecisionComplexity m n hm hn O y p t r ≤
      uConditionalPrecisionComplexity m n O y p t r + c :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast (hc _ _).2
  exact ⟨toNat_le_toNat_add_of_le_add h₁ h₂, toNat_le_toNat_add_of_le_add h₂ h₁⟩

end Kolmogorov.PointToSet
