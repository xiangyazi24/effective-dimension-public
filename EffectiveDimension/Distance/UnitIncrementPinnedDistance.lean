/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UnitIncrementProjection
import EffectiveDimension.Projections.RadialOracleRetention
import EffectiveDimension.Distance.FiedlerStullTheorem43
import EffectiveDimension.Euclidean.AlmostEveryFullDimension

/-!
# A unit-increment pin in Fiedler–Stull (2309.11701), Theorem 43

The profile hypothesis replaces the strict pin margin, rather than deducing
that margin from randomness. It admits every exactly regular pin of dimension
at least one, and permits upper dimension strictly above lower dimension.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

/-- Fiedler–Stull Theorem 43 with sublinear deficits in the pin's unit-rate
increments. Retention is stated for the larger join, as in printed (C3). -/
theorem fiedlerStullDistance_of_unitIncrements (A B : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hx : UnitIncrementProfile A x) {dy : ℝ} (hdy : 1 < dy) (hy : PinnedConditionC3 dy A y)
    (hc2 : PinnedConditionC2 A x y)
    (hret : OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y)
    (hc5 : PinnedConditionC5 A (pinnedRadialDirection x y) y) :
    (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
      (euclideanOne (dist x y))).1 = 1 := by
  let J := oracleJoin A (pointOracle x)
  let w := euclideanOne (dist x y)
  change (staticPointDimensions (euclideanPresentation 1) J w).1 = 1
  have hc4 : PinnedConditionC4 A x y := OracleRetention.mono_right (oracle_joins J B) hret
  let β : ℝ := (dy-1)/4
  have hβ : 0 < β := by dsimp [β]; linarith
  let C₀ : ℕ := ⌈2/β⌉₊
  have hC₀ : 2 ≤ β*C₀ := by
    have hceil := Nat.le_ceil (2/β)
    rw [div_le_iff₀ hβ] at hceil
    linarith
  have hCpos : 0 < C₀ := by
    by_contra! hb
    rw [Nat.eq_zero_of_le_zero hb] at hC₀
    norm_num at hC₀
  have hb : ENNReal.ofReal (1 + 2*β) < (staticPointDimensions (euclideanPresentation 2) A y).1 := by
    apply lt_of_lt_of_le _ hy
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < dy)]
    dsimp [β]; linarith
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y hb
  have hrec := fiedlerStull_conditional_full A x y hxy hc2 hc4 hc5 C₀
    (hx.projectionRow hCpos) β hβ hC₀ ⟨N,hN⟩
  obtain ⟨C,_,S,hS⟩ := hc4
  obtain ⟨c,_,hchain⟩ := precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) J
  apply le_antisymm
  · apply (show (staticPointDimensions (euclideanPresentation 1) J w).1 ≤
        (staticPointDimensions (euclideanPresentation 1) J w).2 from liminf_le_limsup).trans
    simpa using euclidean_upper_relative_dimension_le_ambient 1 J w
  · rw [← ENNReal.ofReal_one]
    apply pinnedDyadicLowerDimension_of_eventual
    intro ε hε
    obtain ⟨R₁,hR₁⟩ := hrec (ε/2) (by positivity)
    obtain ⟨R₂,hR₂⟩ := eventually_atTop.mp
      (projectionScale_log_error_eventually C (C+c) (show 0 < ε/2 by positivity))
    refine ⟨max S (max R₁ R₂), fun r hr => ?_⟩
    have h₁ := hR₁ r (by omega)
    have h₂ := hR₂ r (by omega)
    have hs := hS r (by omega)
    have hp := hchain y w r r
    dsimp only [w,J,pinnedDistancePrecisionProfile] at h₁ hp ⊢
    linarith only [h₁,h₂,hs,hp]

/-- The exact-regular boundary case of Fiedler–Stull Theorem 43, in
particular `dim = Dim = 1` at the pin, with no strict pin margin. -/
theorem fiedlerStullDistance_of_regularPin (A B : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {d dy : ℝ} (hd : 1 ≤ d)
    (hlo : (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d)
    (hup : (staticPointDimensions (euclideanPresentation 2) A x).2 = ENNReal.ofReal d)
    (hdy : 1 < dy) (hy : PinnedConditionC3 dy A y) (hc2 : PinnedConditionC2 A x y)
    (hret : OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y)
    (hc5 : PinnedConditionC5 A (pinnedRadialDirection x y) y) :
    (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
      (euclideanOne (dist x y))).1 = 1 :=
  fiedlerStullDistance_of_unitIncrements A B x y hxy
    (unitIncrementProfile_of_regular A x hd hlo hup) hdy hy hc2 hret hc5

end Kolmogorov.PointToSet
