/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.FiniteAdvice
import EffectiveDimension.Line.AdvisedComplexity

/-!
# Uniform precision complexity and finite advice

`uPrecisionComplexityNat n O z t` is the least uniform complexity `uK O · []` of a rational
center within `2^{-t}` of `z`, with the same index set and the same canonical index encoding as
the library's `advisedPrecisionComplexityNat`. `uConditionalPrecisionComplexityNat` is the
uniform analogue of `advisedConditionalPrecisionComplexityNat`.

For a fixed base oracle `A`, the uniform complexities relative to `A ⊕ D_σ` and the library's
advised complexities relative to `A` with advice `σ` differ by a constant depending on `A` (and
the dimensions) but not on `σ`, the point or the precisions
(`exists_uPrecisionComplexityNat_advised_comparison`,
`exists_uConditionalPrecisionComplexityNat_advised_comparison`).
-/

namespace Kolmogorov.PointToSet

/-! ### Infima, suprema and natural shadows -/

/-- Two extended naturals that bound each other up to `C` have natural shadows within `C`. -/
theorem toNat_le_toNat_add_of_le_add {a b : ENat} {C : ℕ} (hab : a ≤ b + C) (hba : b ≤ a + C) :
    a.toNat ≤ b.toNat + C := by
  by_cases hb : b = ⊤
  · have ha : a = ⊤ := by
      by_contra ha
      rw [hb] at hba
      exact (WithTop.add_ne_top.mpr ⟨ha, ENat.natCast_ne_top C⟩) (top_le_iff.mp hba)
    simp [ha]
  · calc a.toNat ≤ (b + C).toNat :=
          ENat.toNat_le_toNat hab (WithTop.add_ne_top.mpr ⟨hb, ENat.natCast_ne_top C⟩)
      _ = b.toNat + C := by rw [ENat.toNat_add hb (ENat.natCast_ne_top C)]; simp

/-- A termwise bound up to `C` passes to bounded infima. -/
theorem iInf₂_le_iInf₂_add {P : ℕ → Prop} {f g : ℕ → ENat} {C : ℕ}
    (h : ∀ i, P i → f i ≤ g i + C) :
    ⨅ i, ⨅ (_ : P i), f i ≤ (⨅ i, ⨅ (_ : P i), g i) + C := by
  rw [ENat.iInf₂_add]
  exact iInf₂_mono h

/-- A termwise bound up to `C` passes to bounded suprema. -/
theorem iSup₂_le_iSup₂_add {P : ℕ → Prop} {f g : ℕ → ENat} {C : ℕ}
    (h : ∀ i, P i → f i ≤ g i + C) :
    ⨆ i, ⨆ (_ : P i), f i ≤ (⨆ i, ⨆ (_ : P i), g i) + C :=
  iSup₂_le fun i hi => (h i hi).trans (by gcongr; exact le_iSup₂ (f := fun i _ => g i) i hi)

/-! ### Uniform precision complexities -/

/-- The uniform precision complexity of a point at dyadic precision `t`, relative to `O`. -/
noncomputable def uPrecisionComplexity (n : ℕ) (O : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : ENat :=
  ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation n).ι i) z < dyadicRadius t),
    (uK O (natBits (euclideanCanonicalIndex n i)) [] : ENat)

/-- The natural shadow of the uniform precision complexity. -/
noncomputable def uPrecisionComplexityNat (n : ℕ) (O : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : ℕ :=
  (uPrecisionComplexity n O z t).toNat

/-- The uniform conditional precision complexity of `y` at precision `t` given `p` at
precision `r`, relative to `O`. -/
noncomputable def uConditionalPrecisionComplexity (m n : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ) : ENat :=
  ⨆ j : ℕ, ⨆ (_hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r),
    ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation m).ι i) y < dyadicRadius t),
      (uK O (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j)) :
        ENat)

/-- The natural shadow of the uniform conditional precision complexity. -/
noncomputable def uConditionalPrecisionComplexityNat (m n : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ) : ℕ :=
  (uConditionalPrecisionComplexity m n O y p t r).toNat

/-! ### Comparison with the advised complexities -/

/-- **Precision corollary.** For a fixed oracle `A` there is a constant `C`, depending on `A`
and `n` only, such that for every advice string `σ`, point `z` and precision `t`, the uniform
precision complexity relative to `A ⊕ D_σ` and the advised precision complexity relative to `A`
with advice `σ` differ by at most `C`. -/
theorem exists_uPrecisionComplexityNat_advised_comparison (n : ℕ) (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ : BitString) (z : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) z t ≤
          advisedPrecisionComplexityNat n A z t σ + C ∧
      advisedPrecisionComplexityNat n A z t σ ≤
          uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) z t + C := by
  obtain ⟨C, hC⟩ := exists_uK_join_oraclePrefixComplexityNat_advice A
  refine ⟨C, fun σ z t => ?_⟩
  have h₁ : uPrecisionComplexity n (oracleJoin A (finiteAdviceOracle σ)) z t ≤
      advisedPrecisionComplexity n A z t σ + C :=
    iInf₂_le_iInf₂_add fun i _ => by exact_mod_cast (hC σ _).1
  have h₂ : advisedPrecisionComplexity n A z t σ ≤
      uPrecisionComplexity n (oracleJoin A (finiteAdviceOracle σ)) z t + C :=
    iInf₂_le_iInf₂_add fun i _ => by exact_mod_cast (hC σ _).2
  exact ⟨toNat_le_toNat_add_of_le_add h₁ h₂, toNat_le_toNat_add_of_le_add h₂ h₁⟩

/-- The precision corollary as an absolute difference of integers. -/
theorem exists_uPrecisionComplexityNat_advised_abs_le (n : ℕ) (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ : BitString) (z : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      |(uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) z t : ℤ) -
        (advisedPrecisionComplexityNat n A z t σ : ℤ)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_uPrecisionComplexityNat_advised_comparison n A
  refine ⟨C, fun σ z t => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have := (hC σ z t).1; omega
  · have := (hC σ z t).2; omega

/-- **Conditional precision corollary.** For a fixed oracle `A` there is a constant `C`,
depending on `A`, `m` and `n` only, such that for every advice string `σ`, points `y`, `p`
and precisions `t`, `r`, the uniform conditional precision complexity relative to `A ⊕ D_σ` and
the advised conditional precision complexity relative to `A` with advice `σ` differ by at most
`C`. -/
theorem exists_uConditionalPrecisionComplexityNat_advised_comparison (m n : ℕ) (hm : 0 < m)
    (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ : BitString) (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n))
      (t r : ℕ),
      uConditionalPrecisionComplexityNat m n (oracleJoin A (finiteAdviceOracle σ)) y p t r ≤
          advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ + C ∧
      advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ ≤
          uConditionalPrecisionComplexityNat m n (oracleJoin A (finiteAdviceOracle σ)) y p t r +
            C := by
  obtain ⟨C, hC⟩ := exists_uK_join_oraclePrefixComplexityNat_pairCode A
  refine ⟨C, fun σ y p t r => ?_⟩
  have h₁ : uConditionalPrecisionComplexity m n (oracleJoin A (finiteAdviceOracle σ)) y p t r ≤
      advisedConditionalPrecisionComplexity m n hm hn A y p t r σ + C :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast (hC σ _ _).1
  have h₂ : advisedConditionalPrecisionComplexity m n hm hn A y p t r σ ≤
      uConditionalPrecisionComplexity m n (oracleJoin A (finiteAdviceOracle σ)) y p t r + C :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast (hC σ _ _).2
  exact ⟨toNat_le_toNat_add_of_le_add h₁ h₂, toNat_le_toNat_add_of_le_add h₂ h₁⟩

/-- The conditional precision corollary as an absolute difference of integers. -/
theorem exists_uConditionalPrecisionComplexityNat_advised_abs_le (m n : ℕ) (hm : 0 < m)
    (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ : BitString) (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n))
      (t r : ℕ),
      |(uConditionalPrecisionComplexityNat m n (oracleJoin A (finiteAdviceOracle σ)) y p t r :
          ℤ) - (advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ : ℤ)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_uConditionalPrecisionComplexityNat_advised_comparison m n hm hn A
  refine ⟨C, fun σ y p t r => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have := (hC σ y p t r).1; omega
  · have := (hC σ y p t r).2; omega

end Kolmogorov.PointToSet
