/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import EffectiveDimension.Projections.FractionalYellowEstimate
import EffectiveDimension.Distance.FiedlerStullMixedDirectionRecovery
import EffectiveDimension.Distance.PinnedLemma31Elementary

/-! # Fiedler–Stull Proposition 38 with direction-uniform tolerance -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Repaired Proposition 38. A positive tolerance is chosen before the
oracle, point, log coefficient and varying direction. The proof uses balanced
approximately yellow blocks rather than the printed early-endpoint argument. -/
theorem fiedlerStullProposition38
    (C : ℕ) (hC : 0 < C) (slope : ℚ) (hsl : 0 < slope)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint) (Ddir d : ℝ), 0 ≤ Ddir →
      (slope : ℝ) ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d+γ) →
      ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ C*t → ‖v‖ = 1 →
        FractionalDirectionProfile A x Ddir (slope : ℝ) t v →
        stullProjectionConditionalInformation A x v r ≤
          pinnedDistancePrecisionProfile A x r - (slope : ℝ)*(r:ℝ) + ε*(r:ℝ) := by
  have hs : 0 < (slope : ℝ) := by exact_mod_cast hsl
  obtain ⟨γ,hγ,h38⟩ := fiedlerStull_projection_uniformTolerance_of_fractionalYellow
    C hC (σ := (slope : ℝ)) (ε := ε) (κ := 3+4/(slope : ℝ)) hs hε (by positivity)
  refine ⟨γ,hγ,?_⟩
  intro A x Ddir d hDdir hd hLow hUp
  exact h38 A x Ddir d hd hLow hUp (fun θ hθ =>
    fiedlerStull_fractionalYellowBound A x Ddir hDdir slope θ hsl hθ)

/-- A radial direction with a larger slope supplies the equal-scale
orthogonal recovery premise of Lemma 34 on sufficiently near-regular pins.
A constant quarter-turn cost is absorbed in the direction log coefficient. -/
theorem fiedlerStullOrthogonalRecovery_of_nearRegularPin
    (slope : ℚ) (hsl : 0 < slope) (σ : ℝ) (hσ : σ < (slope : ℝ)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x y : PlanePoint) (Ddir d : ℝ),
      0 ≤ Ddir → x ≠ y → (slope : ℝ) ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d+γ) →
      (∀ t : ℕ, FractionalDirectionProfile A x Ddir (slope : ℝ) t (pinnedRadialDirection x y)) →
      FiedlerStullOrthogonalRecovery A x y σ := by
  let ε := (slope : ℝ)-σ
  have hε : 0 < ε := sub_pos.mpr hσ
  obtain ⟨γ,hγ,h38⟩ := fiedlerStullProposition38 1 (by decide) slope hsl hε
  refine ⟨γ,hγ,?_⟩
  intro A x y Ddir d hDdir hxy hd hLow hUp hProfile
  let e := pinnedRadialDirection x y
  let v := planarRotation e
  let B := oracleJoin A (pointOracle x)
  obtain ⟨c,hQuarter⟩ := pinnedQuarterTurn_precision_compare B
  obtain ⟨R,hR⟩ := h38 A x (Ddir+3*(c:ℝ)) d (by positivity) hd hLow hUp
  have hv : ‖v‖ = 1 := by simpa only [v, planarRotation_norm] using pinnedRadialDirection_unit x y hxy
  refine ⟨0, by norm_num, R, ?_⟩
  intro r hr
  have hProfV : FractionalDirectionProfile A x (Ddir+3*(c:ℝ)) (slope : ℝ) r v := by
    intro u hu
    have ha := hProfile r u hu
    have hb := (hQuarter e u).2
    let L := Real.logb 2 ((u : ℝ)+2)
    have hL : 1 ≤ L := by
      dsimp only [L]
      rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by linarith only [Nat.cast_nonneg (α := ℝ) u])
    have hc := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*(c:ℝ) by positivity)
    change (slope : ℝ)*(u:ℝ) - (Ddir+3*(c:ℝ))*L ≤
      (precisionComplexityNat (euclideanPresentation 2) B v (dyadicRadius u) : ℝ)
    dsimp only [B, e, v, L] at *
    linarith only [ha,hb,hc]
  have hB := hR r r v hr (by simp) hv hProfV
  change stullProjectionConditionalInformation A x v r ≤
    pinnedDistancePrecisionProfile A x r - σ*(r:ℝ) + 0 * Real.logb 2 ((r:ℝ)+2)+0
  dsimp only [ε] at hB
  linarith only [hB]


/-- Effective dimension strictly above a slope gives a uniform log-profile
through every finite cutoff, with the earlier scales covered by a constant. -/
theorem fractionalDirectionProfile_of_dimension_gt
    (A : Set ℕ) (x v : PlanePoint) (slope : ℝ) (hsl : 0 ≤ slope)
    (hv : ENNReal.ofReal slope < (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v).1) :
    ∃ Ddir : ℝ, 0 ≤ Ddir ∧ ∀ t, FractionalDirectionProfile A x Ddir slope t v := by
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
    (oracleJoin A (pointOracle x)) v hv
  refine ⟨slope*(N:ℝ),by positivity,?_⟩
  intro t u _
  have hL : 1 ≤ Real.logb 2 ((u : ℝ)+2) := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) u])
  have hLN : slope*(N:ℝ) ≤ (slope*(N:ℝ))*Real.logb 2 ((u : ℝ)+2) := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL (show 0 ≤ slope*(N:ℝ) by positivity))
  by_cases hNu : N ≤ u
  · have hk := hN u hNu
    have hn : 0 ≤ slope*(N:ℝ) := by positivity
    linarith only [hk,hLN,hn]
  · have hsmall : slope*(u:ℝ) ≤ slope*(N:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hNu)) hsl
    have hK : 0 ≤ (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) := by positivity
    linarith only [hsmall,hLN,hK]

end Kolmogorov.PointToSet
