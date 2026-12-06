/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullPinnedLemma2

/-!
# Dimension-independent Euclidean precision refinement

Lutz–Stull, arXiv:1612.00143, Lemma 2, citing the refinement bound of Case and
Lutz. The same bound appears as Lemma 2 in Stull, arXiv:2207.12501.
-/

namespace Kolmogorov.PointToSet

/-- The Case–Lutz refinement bound, as stated by Lutz–Stull, arXiv:1612.00143,
Lemma 2. A single constant works for every dimension, point and precision. -/
theorem lutzStull_lemma2 (A : Set ℕ) :
    ∃ c : ℕ, ∀ (n r s : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) ≤
          precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius (r + s)) ∧
      (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius (r + s)) : ℝ) ≤
          precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) +
            oracleNatComplexity A r + n * s +
            ((oracleNatComplexity A s : ℝ) +
              2 * Real.logb 2 ((⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ : ℝ) + s + 3) +
              ((⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ : ℝ) + 3) * n +
              oracleNatComplexity A n + 2 * Real.logb 2 n) + c :=
  stull_pinned_lemma2 A

end Kolmogorov.PointToSet
