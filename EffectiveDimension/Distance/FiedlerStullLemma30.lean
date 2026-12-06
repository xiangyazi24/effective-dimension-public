/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Ordinary
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.UniformOracle.CapOracleBase

namespace Kolmogorov.PointToSet

noncomputable section

-- The named inner binder heq is required by the public contract and is
-- used in the proof, but does not occur in the remaining quantified type.
set_option linter.unusedVariables false in
/-- Fiedler–Stull, arXiv:2309.11701v1, Lemma 30, in the natural-precision
chord domain. The relative coarse complexity of the target and the
relative conditional complexity of the pin are bounded by the relative
fine complexity of the competing target, the ordinary projection
penalty, and a logarithmic error. No finite advice is required.

The separation is rounded by the dyadic chord bracket. The distinct
endpoints satisfy `2^(-r) ≤ dist y z < 1`; the outer unit-distance
boundary and separations outside this domain are not asserted here. -/
theorem fs2309_lemma30 (A : Set ℕ) (x y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ)
      (hyz : y ≠ z) (heq : dist x y = dist x z)
      (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
      let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
      let u := euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius t) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y (r-t) r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
        ∅ x u (r-t) (r-t) : ℝ) +
      C * Real.logb 2 ((r : ℝ)+2) + C := by
  obtain ⟨c, hc, hChord⟩ := pinnedLemma29_at_points_ordinary A x y
  obtain ⟨d, hd⟩ := ordinaryConditional_le_emptyAdvice
    2 2 (by decide) (by decide) A
  obtain ⟨e, he⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  refine ⟨c + (d : ℝ) + (e : ℝ), by positivity, ?_⟩
  intro z r hyz heq hsmall hr t u
  have hCircle :
      (advisedPrecisionComplexityNat 2 A y t [] : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y (r-t) r [] : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r [] : ℝ) +
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
        ∅ x u (r-t) (r-t) : ℝ) +
      c * Real.logb 2 ((r : ℝ)+2) + c :=
    hChord z [] r hyz heq hsmall hr
  have hY :
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius t) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A y t [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 A y t
  have hX :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y (r-t) r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y (r-t) r [] : ℝ) + (d : ℝ) := by
    exact_mod_cast hd x y (r-t) r
  have hZ :
      (advisedPrecisionComplexityNat 2 A z r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) : ℝ) + (e : ℝ) := by
    exact_mod_cast he [] z r
  have hlog := capLogScale_nonneg r
  have hdlog := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog
  have helog := mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hlog
  rw [add_mul, add_mul]
  linarith only [hCircle, hY, hX, hZ, hdlog, helog]

end

end Kolmogorov.PointToSet
