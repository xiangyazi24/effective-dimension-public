/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStull2408Preliminaries

/-!
# Fiedler–Stull (arXiv:2309.11701), Lemmas 8, 9, and 13

The two point chain rules, coarse-scale retention, and the finite-precision
information of approximate projection-fibre competitors.
-/

namespace Kolmogorov.PointToSet

/-- Lutz–Stull point chain rules (Lemma 8), relative to any base oracle. -/
theorem fiedlerStull2309_lemma8 (A : Set ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      |(conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
        (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ)| ≤
        18 * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖y‖ + 2) + 1) + c) ∧
    (∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r s : ℕ), s ≤ r →
      |(conditionalPrecisionComplexityNat m m hm hm A x x r s : ℝ) +
        (precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius s) : ℝ) -
        (precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℝ)| ≤
        c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖x‖ + 2) + 1) + c) :=
  fiedlerStull2408_lemma7 A m n hm hn

/-- Retention and mixed-precision conditional information (Lemma 9). -/
theorem fiedlerStull2309_lemma9
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ∃ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
        (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - a * Real.logb 2 ((r : ℝ) + 2) →
      ∀ s ≤ r,
        (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius s) : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) ∧
        (conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) :=
  fiedlerStull2408_lemma8 m n hm hn x z a

/-- Approximate projection-fibre competitors (Lemma 13). The annular scale
is the ceiling of the negative binary logarithm of the separation. The
direction precision rounds up separately, including unit separation. -/
theorem fiedlerStull2309_lemma13 (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 → ∀ (r t : ℕ) (w : PlanePoint),
      t ≤ r → |projectionScalar e w - projectionScalar e x| < dyadicRadius r →
      ((t = 0 ∧ dist x w = 1) ∨
        (1 ≤ t ∧ dyadicRadius t ≤ dist x w ∧ dist x w < dyadicRadius (t - 1))) →
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x
          (if t = 0 then r else r - t + 1) r : ℝ) -
        C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) : ℝ) :=
  fiedlerStull2408_lemma12 A x

end Kolmogorov.PointToSet
