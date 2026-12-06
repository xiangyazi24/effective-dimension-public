/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FractionalFibreRecenteredCoding
import EffectiveDimension.Projections.FractionalDirectionLocal
import EffectiveDimension.Projections.FiedlerStullNearLinearProjection
import EffectiveDimension.Projections.UniformCanonicalComparison

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- Fiedler–Stull Lemma 14 in the canonical local code convention.
Fractional normal information, the recentered first hit, and finite-cap
removal give the local yellow estimate with a uniform threshold. -/
theorem fiedlerStull_fractionalYellowBound
    (A : Set ℕ) (x : PlanePoint) (Ddir : ℝ) (hDdir : 0 ≤ Ddir)
    (slope θ : ℚ) (hsl : 0 < slope) (hθ : 0 < θ) :
    FiedlerStullFractionalYellowBound A x Ddir (slope : ℝ) (θ : ℝ)
      ((3 + 4/(slope : ℝ)) * (θ : ℝ)) := by
  have hsr : (0 : ℝ) < (slope : ℝ) := by exact_mod_cast hsl
  have hθr : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  obtain ⟨E,_hE,hInterior⟩ :=
    fractionalDirection_yellow_competitor_min A x Ddir (slope : ℝ) hDdir
  obtain ⟨N₀,_,hSmall⟩ := fibreFirstHit_annular_error_threshold E (θ : ℝ) hθr
  obtain ⟨D,hD,N₁,_,hDecoder⟩ := fractionalFibreLocalCodeBound A x slope hsr θ hθ
  obtain ⟨N₂,_,hCapBudget⟩ := stullDirection_cap_budget_uniform A x θ hθ
  obtain ⟨C,hC,hRemoval⟩ := fibreCapWordRemoval_fourPrecision_uniform A x
  obtain ⟨J,hJ,hCanonical⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  refine ⟨D+C+J+1, by positivity, max N₀ (max N₁ N₂), ?_⟩
  intro a r t v hNa ha har hwidth hv hprof hcap hgrowth
  have hNr : max N₀ (max N₁ N₂) ≤ r := hNa.trans har.le
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (ha.trans har)
  let η : ℚ :=
    ((precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius a) : ℚ) +
      slope * ((r : ℚ)-(a : ℚ)) - 3*θ*(r : ℚ)) / (r : ℚ)
  have hηcast :
      (η : ℝ) = (pinnedDistancePrecisionProfile A x a +
        (slope : ℝ)*((r : ℝ)-(a : ℝ)) - 3*(θ : ℝ)*(r : ℝ))/(r : ℝ) := by
    simp [η, pinnedDistancePrecisionProfile]
  have hηR : 0 ≤ (η : ℝ) := by
    rw [hηcast]
    exact (div_pos hcap hrr).le
  have hη : 0 ≤ η := by exact_mod_cast hηR
  have hTarget : (η : ℝ) * (r : ℝ) = pinnedDistancePrecisionProfile A x a +
      (slope : ℝ)*((r : ℝ)-(a : ℝ)) - 3*(θ : ℝ)*(r : ℝ) := by
    rw [hηcast, div_mul_cancel₀ _ hrr.ne']
  have hComp : FractionalFibreCompetitorCondition A x v (slope : ℝ) η θ r a := by
    intro s has hsr3 w _ hlow hhigh hproj
    exact hInterior t r a s v w η θ (by omega) hsr3 (by omega) hηR hv hprof
      hproj hlow hhigh
      (by have h := hSmall r ((le_max_left _ _).trans hNr); have h0 := mul_nonneg hθr.le hrr.le; linarith only [h, h0])
      hTarget (by have := hgrowth s has (by omega); linarith)
  have hCap := hCapBudget η hη r (by omega) 
  let L := Real.logb 2 ((r : ℝ)+2)
  let σ := advisedCapAdvice 2 (by norm_num) A x (η : ℝ) r
  let B := (4*(θ : ℝ)/(slope : ℝ))*(r : ℝ) + D*L+D
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAdvised : (advisedFibreConditionalComplexityNat A x v r a σ : ℝ) ≤ B+1 := by
    apply fibreAdvisedConditionalComplexityNat_le_of_real_centres A x v r a σ B hB
    intro j hj k hk
    exact hDecoder η hη a r ha har.le (by omega) v hv hCap hComp j hj k hk
  have hUnadvised := hRemoval (η : ℝ) hηR v r a
  have hmax : max 0 ((precisionComplexityNat (euclideanPresentation 2) A x
      (dyadicRadius r) : ℝ) - (η : ℝ)*(r : ℝ)) =
      pinnedDistancePrecisionProfile A x r - (η : ℝ)*(r : ℝ) := by
    change max 0 (pinnedDistancePrecisionProfile A x r - (η : ℝ)*(r : ℝ)) = _
    apply max_eq_right
    have h := hgrowth r har.le le_rfl
    have hθr' := mul_nonneg hθr.le hrr.le
    linarith only [h,hTarget,hθr']
  rw [hmax] at hUnadvised
  have hCan := hCanonical x v r a har.le
  dsimp only [B,σ,L] at hAdvised
  rw [show (3 + 4/(slope : ℝ))*(θ : ℝ)*(r : ℝ) =
      3*(θ : ℝ)*(r : ℝ)+(4*(θ : ℝ)/(slope : ℝ))*(r : ℝ) by ring]
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) := hL
  linarith only [hAdvised,hUnadvised,hCan,hTarget,hlog]

end Kolmogorov.PointToSet
