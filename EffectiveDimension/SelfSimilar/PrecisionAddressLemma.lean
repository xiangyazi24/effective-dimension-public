/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressForward
import EffectiveDimension.SelfSimilar.PrecisionAddressReverse

/-!
# Precision and address codes: the uniform comparison

The joint precision complexity of a point and the prefix complexity of the pair
formed by its integer-part word and the first `n r` bits of any chosen interleaved
binary expansion of its fractional parts differ by at most one constant, which
depends only on the ambient dimension.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Lemma 4.4.

Strength relative to the printed statement: the printed joint precision complexity uses the
closed ball `|q - x| <= 2^-r`, this development uses the project's open ball
`|q - x| < 2^-r`. The closed-ball joint complexity is at most the open-ball one, so the upper
bound below implies the printed upper bound; the lower bound for the closed-ball quantity
needs the enumeration argument with a non-strict witness, which is a separate statement.
-/

namespace Kolmogorov.PointToSet

/-- Uniform comparison of joint precision complexity with the address complexity.
One constant `c`, depending only on the dimension, bounds the absolute difference for every
point, every chosen interleaved binary expansion of its fractional parts, and every precision.
This is the project's (strict-ball) form of Lutz--Mayordomo, Lemma 4.4. -/
theorem jointPrecisionComplexity_sub_address_le (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (E : EuclideanBinaryAddress n x) (r : ℕ),
      |(jointPrecisionComplexityNat n x r : ℤ) -
          (euclideanPrecisionAddressComplexity hn E r : ℤ)| ≤ c := by
  obtain ⟨c₁, h₁⟩ := jointPrecisionComplexityNat_le_euclideanPrecisionAddressComplexity n
  obtain ⟨c₂, h₂⟩ := euclideanPrecisionAddressComplexity_le_jointPrecision n hn
  refine ⟨max c₁ c₂, fun x E r => ?_⟩
  have a := h₁ x hn E r
  have b := h₂ x E r
  rw [abs_le]
  have hc₁ : (c₁ : ℤ) ≤ (max c₁ c₂ : ℕ) := by exact_mod_cast le_max_left c₁ c₂
  have hc₂ : (c₂ : ℤ) ≤ (max c₁ c₂ : ℕ) := by exact_mod_cast le_max_right c₁ c₂
  constructor
  · have : (euclideanPrecisionAddressComplexity hn E r : ℤ) ≤
        (jointPrecisionComplexityNat n x r : ℤ) + c₂ := by exact_mod_cast b
    linarith
  · have : (jointPrecisionComplexityNat n x r : ℤ) ≤
        (euclideanPrecisionAddressComplexity hn E r : ℤ) + c₁ := by exact_mod_cast a
    linarith

end Kolmogorov.PointToSet
