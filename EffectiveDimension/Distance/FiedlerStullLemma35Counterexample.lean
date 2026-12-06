/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma35Deficit
import EffectiveDimension.Distance.FiedlerStullSparseRadius

/-!
# Counterexample to Fiedler–Stull (2309.11701), Lemma 35 (33)

The absolute complexity deficiency of a distance can tend to infinity
at logarithmic speed while both planar points have full effective
dimension and satisfy the radial and retention conditions. Good
all-yellow intervals starting at a fixed maximal precision can have
arbitrarily distant right endpoints.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Fiedler–Stull (2309.11701), Lemma 35, inequality (33), as printed.
The target maximality is relative to the pin oracle, whereas the profile
defining yellowness is relative to the base oracle. The threshold is on
the maximal precision, not the lower endpoint; the endpoints of the
good all-yellow interval are real. -/
def FS2309Lemma35Printed : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ (A B : Set ℕ) (x y : PlanePoint), x ≠ y →
    PinnedConditionC1 A x → PinnedConditionC1 A y →
    PinnedConditionC2 A x y →
    PinnedRetains A (oracleJoin (oracleJoin A (pointOracle x)) B) y →
    PinnedConditionC5 A (pinnedRadialDirection x y) y →
    (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      (staticPointDimensions (euclideanPresentation 2) A y).2 →
    let D := ((staticPointDimensions (euclideanPresentation 2) A y).2).toReal
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (D-ε)*r ≤ (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) y (dyadicRadius r):ℝ) →
      ∀ r₁ r₂ : ℝ, 1 ≤ r₁ → r₁ ≤ r → (r:ℝ) ≤ r₂ →
        FS2309GoodAllYellow (rinterpolate (pinnedDistancePrecisionProfile A y)) r₁ r₂ →
        r₂ - (3*D-D^2-2)/(2*D)*r - ε*r ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (oracleJoin (oracleJoin A (pointOracle x)) B)
            (euclideanOne (dist x y)) ((2:ℝ)^(-r₂)):ℝ)

private theorem realRadius_nat (r : ℕ) :
    (2:ℝ)^(-(r:ℝ)) = dyadicRadius r := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  simp [dyadicRadius, inv_pow]

/-- Fiedler–Stull (2309.11701), Lemma 35 (33) is false even when the
additional oracle is empty and both points have lower and upper
effective dimension two. For one fixed pair every sufficiently-large
threshold admits a violating all-yellow interval. -/
theorem fs2309_lemma35_counterexample : ¬ FS2309Lemma35Printed := by
  intro h
  obtain ⟨A,x,y,hpair,hmax,hdef⟩ := fs2309_sparseRadius_fullPair
  obtain ⟨hxy,hx,hy,hc2,_,hret,hc5⟩ := hpair
  have hx₁ : PinnedConditionC1 A x := by rw [PinnedConditionC1,hx]; norm_num
  have hy₁ : PinnedConditionC1 A y := by rw [PinnedConditionC1,hy]; norm_num
  have hdim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      (staticPointDimensions (euclideanPresentation 2) A y).2 := by rw [hx,hy]
  have hh := h (1/8) (by norm_num) A ∅ x y hxy hx₁ hy₁ hc2 hret hc5 hdim
  dsimp only at hh
  rw [hy] at hh
  norm_num at hh
  obtain ⟨R,hR⟩ := hh
  obtain ⟨r,r₂,hr,hrr₂,hall,hm,hfail⟩ :=
    fs2309_lemma35_deficit_obstruction A ∅ x y hy hmax hdef (1/8) (by norm_num) (max R 1)
  have hr₀ : (1:ℝ) ≤ r := by exact_mod_cast (le_of_max_le_right hr)
  have hrr₂' : (r:ℝ) ≤ r₂ := by exact_mod_cast hrr₂
  norm_num at hm
  have hresult := hR r (le_of_max_le_left hr) hm (r:ℝ) (r₂:ℝ) hr₀ le_rfl hrr₂' hall
  rw [realRadius_nat] at hresult
  linarith only [hresult,hfail]


end

end Kolmogorov.PointToSet
