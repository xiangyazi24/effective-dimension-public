/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Precision
import EffectiveDimension.Line.CompetingLines

/-!
# Failure of the signed removal cost

Fiedler–Stull (arXiv:2309.11701v1), Lemma 14, clauses (ii) and (iv).

At cap level one, with the base oracle empty and all three points
equal to the planar origin, the unconditional precision complexity
is bounded independently of precision. Conditional preservation
allows only a logarithmic difference between the two conditional
costs. The signed removal inequality would therefore bound the
precision by a constant plus a logarithmic term.

The refutation uses the same uniform oracle model on both sides;
it needs neither a comparison constant for the varying cap oracle
nor a lower bound on the conditional complexity of zero.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- A single exact rational center bounds the uniform precision
complexity of the origin at every dyadic precision. This is the
origin specialization used to refute the simultaneous signed
removal and preservation bounds in Fiedler–Stull
(arXiv:2309.11701v1), Lemma 14. -/
private theorem uniform_origin_precision_bounded :
    ∃ B : ℕ, ∀ r : ℕ,
      (uPrecisionComplexityNat 2 (∅ : Set ℕ) (0 : PlanePoint) r : ℝ) ≤
        (B : ℝ) := by
  let i : ℕ :=
    @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _)
      (0 : Fin 2 → ℚ)
  have hcenter : (euclideanPresentation 2).ι i = (0 : PlanePoint) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext j
    simp [euclideanPresentation, i]
  let B : ℕ :=
    uK (∅ : Set ℕ) (natBits (euclideanCanonicalIndex 2 i)) []
  refine ⟨B, fun r => ?_⟩
  have hnear : dist ((euclideanPresentation 2).ι i) (0 : PlanePoint) <
      dyadicRadius r := by
    rw [hcenter, dist_self]
    exact dyadicRadius_pos r
  have hcost : uPrecisionComplexity 2 (∅ : Set ℕ) (0 : PlanePoint) r ≤
      (B : ENat) := by
    unfold uPrecisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hnear le_rfl)
  have hnat : uPrecisionComplexityNat 2 (∅ : Set ℕ) (0 : PlanePoint) r ≤ B := by
    simpa only [uPrecisionComplexityNat, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hcost (ENat.natCast_ne_top B)
  exact_mod_cast hnat

/-- The conditional preservation and signed removal assertions of
Fiedler–Stull (arXiv:2309.11701v1), Lemma 14, cannot hold for one
oracle family with logarithmic constants uniform in precision.
Already the instances with empty base oracle, z = u = w = 0,
cap level one, and equal precisions contradict the bounded
unconditional precision complexity of the origin. In particular
the signed excess in clause (iv) cannot be used as a universal
cost on this domain. -/
theorem fs2309_lemma14_counterexample :
    ¬ ∃ (D : ℝ → ℕ → Set ℕ) (C₁ C₂ : ℝ),
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ r : ℕ,
        |(uConditionalPrecisionComplexityNat 2 2
            (oracleJoin ∅ (D 1 r)) (0 : PlanePoint) 0 r r : ℝ) -
          (uConditionalPrecisionComplexityNat 2 2
            ∅ (0 : PlanePoint) 0 r r : ℝ)| ≤
          C₁ * Real.logb 2 ((r : ℝ)+2) + C₁) ∧
      (∀ r : ℕ,
        (uConditionalPrecisionComplexityNat 2 2
          ∅ (0 : PlanePoint) 0 r r : ℝ) ≤
        (uConditionalPrecisionComplexityNat 2 2
          (oracleJoin ∅ (D 1 r)) (0 : PlanePoint) 0 r r : ℝ) +
        (uPrecisionComplexityNat 2 ∅ (0 : PlanePoint) r : ℝ) -
        (r : ℝ) + C₂ * Real.logb 2 ((r : ℝ)+2) + C₂) := by
  rintro ⟨D, C₁, C₂, hC₁, hC₂, hpreserve, hremove⟩
  obtain ⟨B, hB⟩ := uniform_origin_precision_bounded
  have hC : 0 ≤ C₁ + C₂ := add_nonneg hC₁ hC₂
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound |C₁ + C₂| (1 / 2)
      (by norm_num)
  let r : ℕ := R + 2 * B + 1
  have hrR : R ≤ r := by
    dsimp [r]
    omega
  have hrB : (2 : ℝ) * (B : ℝ) < (r : ℝ) := by
    have h : 2 * B < r := by
      dsimp [r]
      omega
    exact_mod_cast h
  have hlog := hR r hrR
  rw [abs_of_nonneg hC] at hlog
  have hlogExpanded :
      C₁ * Real.logb 2 ((r : ℝ)+2) + C₁ +
        (C₂ * Real.logb 2 ((r : ℝ)+2) + C₂) ≤ (1 / 2 : ℝ) * (r : ℝ) := by
    rw [add_mul] at hlog
    linarith only [hlog]
  have hlinear : (r : ℝ) ≤ (B : ℝ) +
      (C₁ * Real.logb 2 ((r : ℝ)+2) + C₁) +
      (C₂ * Real.logb 2 ((r : ℝ)+2) + C₂) := by
    have hpres := (abs_le.mp (hpreserve r)).2
    have hrem := hremove r
    have hzero := hB r
    linarith only [hpres, hrem, hzero]
  linarith only [hlinear, hlogExpanded, hrB]

end

end Kolmogorov.PointToSet
