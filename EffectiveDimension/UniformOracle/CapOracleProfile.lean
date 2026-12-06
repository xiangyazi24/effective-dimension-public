/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Capping oracle, clauses (i) and (ii-a), in the uniform model

Clause (i) (profile) and clause (ii-a) (conditional preservation) of the capping lemma
(Lutz–Stull, arXiv:1711.02124v2; Fiedler–Stull, arXiv:2411.16001v2, Lemma 7; Stull,
arXiv:2207.12501v2, Lemma 11), with the oracle `D = capOracle n hn A z η r` and every complexity
in the uniform model. The constants are chosen before `η` and `r`, hence before `D`.
-/

namespace Kolmogorov.PointToSet

/-- **Capping oracle, clause (i), uniform model.** There is a constant `C`, depending only on
`n`, `A` and `z`, such that for every `η ≥ 0`, every `r` and every `t ≤ r`,
`|K^{A,D}_t(z) − min{ηr, K^A_t(z)}| ≤ C log₂(r+2) + C` with `D = capOracle n hn A z η r`. -/
theorem capOracle_profile (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ r t : ℕ, t ≤ r →
      |(uPrecisionComplexityNat n (oracleJoin A (capOracle n hn A z η r)) z t : ℝ) -
          min (η * r) (uPrecisionComplexityNat n A z t : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cp, hCp0, hProf⟩ := advisedCapAdvice_profile_uniform n hn A z
  obtain ⟨c₁, hc₁⟩ := exists_uPrecisionComplexityNat_advised_comparison n A
  obtain ⟨c₂, hc₂⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison n A
  refine ⟨Cp + c₁ + c₂, by positivity, fun η hη r t htr => ?_⟩
  set σ := advisedCapAdvice n hn A z η r with hσ
  have hD : capOracle n hn A z η r = finiteAdviceOracle σ := rfl
  rw [hD]
  set L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hP := (hProf η hη r).2 t htr
  rw [← hσ] at hP
  have h1a : (uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) z t : ℝ) ≤
      advisedPrecisionComplexityNat n A z t σ + c₁ := by exact_mod_cast (hc₁ σ z t).1
  have h1b : (advisedPrecisionComplexityNat n A z t σ : ℝ) ≤
      uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) z t + c₁ := by
    exact_mod_cast (hc₁ σ z t).2
  have h2a : (uPrecisionComplexityNat n A z t : ℝ) ≤
      precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius t) + c₂ := by
    exact_mod_cast (hc₂ z t).1
  have h2b : (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius t) : ℝ) ≤
      uPrecisionComplexityNat n A z t + c₂ := by exact_mod_cast (hc₂ z t).2
  have hmin := abs_min_sub_min_le_abs (η * r)
    (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius t) : ℝ)
    (uPrecisionComplexityNat n A z t : ℝ)
  have hmin' : |(precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius t) : ℝ) -
      (uPrecisionComplexityNat n A z t : ℝ)| ≤ c₂ :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hc : (0 : ℝ) ≤ (c₁ + c₂ : ℝ) * L := by positivity
  rw [abs_le] at hP hmin ⊢
  constructor <;> linarith [hmin']

/-- **Capping oracle, clause (ii-a), uniform model.** There is a constant `C`, depending only on
`m`, `n`, `A` and `z`, such that for every `η ≥ 0`, every point `y`, every output precision `s`
and every `r`, `|K^{A,D}_{s,r}(y | z) − K^A_{s,r}(y | z)| ≤ C log₂(r+2) + C` with
`D = capOracle n hn A z η r`. -/
theorem capOracle_conditional (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      ∀ (y : EuclideanSpace ℝ (Fin m)) (s r : ℕ),
        |(uConditionalPrecisionComplexityNat m n (oracleJoin A (capOracle n hn A z η r))
              y z s r : ℝ) -
            (uConditionalPrecisionComplexityNat m n A y z s r : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cc, hCc0, hPres⟩ := advisedCap_condition_preservation_uniform m n hm hn A z
  obtain ⟨c₃, hc₃⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat m n hm hn A
  obtain ⟨c₄, hc₄⟩ := exists_uConditionalPrecisionComplexityNat_advised_comparison m n hm hn A
  obtain ⟨c₅, hc₅⟩ := exists_uConditionalPrecisionComplexityNat_comparison m n hm hn A
  refine ⟨Cc + c₃ + c₄ + c₅, by positivity, fun η hη y s r => ?_⟩
  set σ := advisedCapAdvice n hn A z η r with hσ
  have hD : capOracle n hn A z η r = finiteAdviceOracle σ := rfl
  rw [hD]
  have hP := hPres η hη y s r
  rw [← hσ] at hP
  set L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have h3 : (advisedConditionalPrecisionComplexityNat m n hm hn A y z s r σ : ℝ) ≤
      conditionalPrecisionComplexityNat m n hm hn A y z s r + c₃ := by
    exact_mod_cast hc₃ σ y z s r
  have h4a : (uConditionalPrecisionComplexityNat m n (oracleJoin A (finiteAdviceOracle σ))
      y z s r : ℝ) ≤ advisedConditionalPrecisionComplexityNat m n hm hn A y z s r σ + c₄ := by
    exact_mod_cast (hc₄ σ y z s r).1
  have h4b : (advisedConditionalPrecisionComplexityNat m n hm hn A y z s r σ : ℝ) ≤
      uConditionalPrecisionComplexityNat m n (oracleJoin A (finiteAdviceOracle σ)) y z s r +
        c₄ := by
    exact_mod_cast (hc₄ σ y z s r).2
  have h5a : (uConditionalPrecisionComplexityNat m n A y z s r : ℝ) ≤
      conditionalPrecisionComplexityNat m n hm hn A y z s r + c₅ := by
    exact_mod_cast (hc₅ y z s r).1
  have h5b : (conditionalPrecisionComplexityNat m n hm hn A y z s r : ℝ) ≤
      uConditionalPrecisionComplexityNat m n A y z s r + c₅ := by
    exact_mod_cast (hc₅ y z s r).2
  have hc : (0 : ℝ) ≤ (Cc + c₃ + c₄ + c₅ : ℝ) * L := by positivity
  have hc' : (0 : ℝ) ≤ (c₃ + c₄ + c₅ : ℝ) * L := by positivity
  have hc'' : (0 : ℝ) ≤ Cc * L := by positivity
  rw [abs_le]
  constructor <;> linarith

end Kolmogorov.PointToSet
