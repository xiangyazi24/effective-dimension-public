/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageLimit
import EffectiveDimension.Distance.FiedlerStullProfileContract
import EffectiveDimension.Distance.FiedlerStullSaturatedCrossing

/-!
# The precision profile of the limit point

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. For the limit point `y` of the
nested marker stages and the integer precision profile `F r = K_r(y)`, every stage satisfies
the real-valued information inequalities (filler, marker value, marker jump, ceiling) with
one constant `E` and logarithmic terms in the stage number.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- The integer precision profile of a point. -/
def limitProfile (A : Set ℕ) (y : PlanePoint) (r : ℕ) : ℕ :=
  precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r)

/-- The profile at precision `r` is at most the complexity of any centre within `2^(-r)`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem limitProfile_le (A : Set ℕ) (y : PlanePoint) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius r) :
    limitProfile A y r ≤ oracleNatComplexity A i := by
  have h : precisionComplexity (euclideanPresentation 2) A y (dyadicRadius r) ≤
      (oracleNatComplexity A i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold limitProfile precisionComplexityNat
  simpa only [ENat.toNat_natCast] using
    ENat.toNat_le_toNat h (ENat.natCast_ne_top _)

/-- The profile at precision `r` is attained by a centre within `2^(-r)`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem exists_limitProfile_attained (A : Set ℕ) (y : PlanePoint) (r : ℕ) :
    ∃ i, dist ((euclideanPresentation 2).ι i) y < dyadicRadius r ∧
      limitProfile A y r = oracleNatComplexity A i := by
  obtain ⟨i, hi, he⟩ := staticPointDimensions_attained (euclideanPresentation 2) A y
    (dyadicRadius r) (dyadicRadius_pos' r)
  refine ⟨i, hi, ?_⟩
  unfold limitProfile precisionComplexityNat
  rw [he]; simp

/-- The profile is monotone. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem limitProfile_mono (A : Set ℕ) (y : PlanePoint) : Monotone (limitProfile A y) :=
  fun _ _ h => euclideanPrecisionComplexityNat_scale_monotone 2 A y _ _ h

end

end Kolmogorov.PointToSet
