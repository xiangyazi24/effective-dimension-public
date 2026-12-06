/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalLocal

/-! Fractional directional information for the capped planar fibre. -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A direction retains a prescribed fractional precision slope given the
source point oracle, through a finite cutoff. -/
def FractionalDirectionProfile
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (t : ℕ) (v : PlanePoint) : Prop :=
  ∀ u : ℕ, u ≤ t →
    slope * (u : ℝ) - C * Real.logb 2 ((u : ℝ) + 2) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)

/-- Transfer fractional direction complexity to a finite condition. -/
theorem fractionalDirection_finite_condition_information
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v : PlanePoint),
        s ≤ r → r - s ≤ t →
        FractionalDirectionProfile A x C slope t v →
        (slope * ((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A v x (r - s) r : ℝ) := by
  obtain ⟨D₀, hD₀, hCompare⟩ :=
    directionFiniteConditionJoinUniform A x
  refine ⟨D₀ + C, add_nonneg hD₀ hC, ?_⟩
  intro t r s v _hsr hCut hRandom
  have hRandomAt := hRandom (r - s) hCut
  have hCompareAt :=
    hCompare v (r - s) r (Nat.sub_le r s)
  have hLogMono :
      Real.logb 2 (((r - s : ℕ) : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hCast : ((r - s : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.sub_le r s
    linarith only [hCast]
  have hScaled :=
    mul_le_mul_of_nonneg_left hLogMono
      hC
  rw [add_mul]
  linarith only [hRandomAt, hCompareAt, hScaled, hC]

/-- Finite cap advice preserves the fractional directional lower bound. -/
theorem fractionalDirection_cap_finite_condition_information
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v : PlanePoint) (η : ℝ),
        0 ≤ η → s ≤ r → r - s ≤ t →
        FractionalDirectionProfile A x C slope t v →
        (slope * ((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A v x (r - s) r
            (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D₀, hD₀, hRaw⟩ :=
    fractionalDirection_finite_condition_information A x C slope hC
  obtain ⟨D₁, hD₁, hPreserve⟩ :=
    advisedCap_condition_preservation_uniform
      2 2 (by decide) (by decide) A x
  refine ⟨D₀ + D₁, add_nonneg hD₀ hD₁, ?_⟩
  intro t r s v η hη hsr hCut hRandom
  have hRawAt := hRaw t r s v hsr hCut hRandom
  have hPreserveAt := hPreserve η hη v (r - s) r
  rw [add_mul]
  linarith only [hRawAt, hPreserveAt]

/-- An exact-fibre competitor pays the capped source complexity and the
fractional remaining directional information, up to logarithmic error. -/
theorem fractionalDirection_annular_cap_lower
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v w : PlanePoint) (η : ℝ),
        0 ≤ η → ‖v‖ = 1 →
        FractionalDirectionProfile A x C slope t v →
        1 ≤ s → s + 3 ≤ r → r - s ≤ t →
        projectionScalar v w = projectionScalar v x →
        dyadicRadius s ≤ dist x w →
        dist x w < dyadicRadius (s - 1) →
        min (η * (r : ℝ))
            (pinnedDistancePrecisionProfile A x s) +
          slope * ((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D₀, hD₀, hNormal⟩ :=
    planar_normal_row_uniform A x
  obtain ⟨D₁, hD₁, hDirection⟩ :=
    fractionalDirection_cap_finite_condition_information A x C slope hC
  obtain ⟨D₂, hD₂, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) A x
  refine ⟨D₀ + D₁ + D₂,
    by linarith only [hD₀, hD₁, hD₂], ?_⟩
  intro t r s v w η hη hv hRandom hs hsr hCut hproj hlow hhigh
  let σ := advisedCapAdvice 2 (by norm_num) A x η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hsle : s ≤ r := by omega
  have hNormalAt :=
    hNormal v hv σ r s hs hsr w hproj hlow hhigh
  have hDirectionAt :=
    hDirection t r s v η hη hsle hCut hRandom
  have hCapAt :
      |(advisedPrecisionComplexityNat 2 A x s σ : ℝ) -
        min (η * (r : ℝ))
          (pinnedDistancePrecisionProfile A x s)| ≤
        D₂ * L + D₂ := by
    simpa only [σ, L, pinnedDistancePrecisionProfile]
      using (hCap η hη r).2 s hsle
  have hMinLower :
      min (η * (r : ℝ))
          (pinnedDistancePrecisionProfile A x s) ≤
        (advisedPrecisionComplexityNat 2 A x s σ : ℝ) +
          D₂ * L + D₂ := by
    have hAbs := (abs_le.mp hCapAt).1
    linarith only [hAbs]
  change min (η * (r : ℝ))
      (pinnedDistancePrecisionProfile A x s) +
      slope * ((r - s : ℕ) : ℝ) -
      (D₀ + D₁ + D₂) * L - (D₀ + D₁ + D₂) ≤
      (advisedPrecisionComplexityNat 2 A w r σ : ℝ)
  rw [add_mul, add_mul]
  linarith only [hNormalAt, hDirectionAt, hMinLower]


/-- On a fractional yellow interval, every exact-fibre point outside
the terminal short annuli pays the full first-hit rejection threshold.
The cap target is a total precision cost, not a conditional cost. -/
theorem fractionalDirection_yellow_reject_far
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r a s : ℕ) (v w : PlanePoint) (η θ : ℝ),
        a ≤ s → 1 ≤ s → s + 3 ≤ r → r - s ≤ t →
        0 ≤ η → ‖v‖ = 1 → FractionalDirectionProfile A x C slope t v →
        projectionScalar v w = projectionScalar v x →
        dyadicRadius s ≤ dist x w → dist x w < dyadicRadius (s - 1) →
        D * Real.logb 2 ((r : ℝ) + 2) + D ≤ θ * (r : ℝ) →
        3 * θ * (r : ℝ) ≤ slope * ((r - s : ℕ) : ℝ) →
        η * (r : ℝ) = pinnedDistancePrecisionProfile A x a +
          slope * ((r : ℝ) - (a : ℝ)) - 3 * θ * (r : ℝ) →
        pinnedDistancePrecisionProfile A x a + slope * ((s : ℝ) - (a : ℝ)) -
          θ * (r : ℝ) ≤ pinnedDistancePrecisionProfile A x s →
        η * (r : ℝ) + θ * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w r
            (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D, hD, hAnnular⟩ := fractionalDirection_annular_cap_lower A x C slope hC
  refine ⟨D, hD, ?_⟩
  intro t r a s v w η θ _ hs hsr hCut hη hv hProfile hproj hlo hhi hSmall hFar hCap hGrowth
  have h := hAnnular t r s v w η hη hv hProfile hs hsr hCut hproj hlo hhi
  have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
  rw [hcast] at h hFar
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rcases min_choice (η * (r : ℝ)) (pinnedDistancePrecisionProfile A x s) with hp | hp
  · rw [hp] at h
    linarith only [h, hSmall, hFar, mul_nonneg hD hL, hD]
  · rw [hp] at h
    linarith only [h, hSmall, hCap, hGrowth]


/-- The capped fractional fibre lower bound has the precise minimum
required by Fiedler–Stull's local enumeration lemma, on interior
annuli. The second arm records the loss of directional precision near
the terminal scale rather than replacing the slope by one. -/
theorem fractionalDirection_yellow_competitor_min
    (A : Set ℕ) (x : PlanePoint) (C slope : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r a s : ℕ) (v w : PlanePoint) (η θ : ℝ),
        1 ≤ s → s + 3 ≤ r → r - s ≤ t →
        0 ≤ η → ‖v‖ = 1 → FractionalDirectionProfile A x C slope t v →
        projectionScalar v w = projectionScalar v x →
        dyadicRadius s ≤ dist x w → dist x w < dyadicRadius (s - 1) →
        D * Real.logb 2 ((r : ℝ) + 2) + D ≤ θ * (r : ℝ) →
        η * (r : ℝ) = pinnedDistancePrecisionProfile A x a +
          slope * ((r : ℝ) - (a : ℝ)) - 3 * θ * (r : ℝ) →
        pinnedDistancePrecisionProfile A x a + slope * ((s : ℝ) - (a : ℝ)) -
          θ * (r : ℝ) ≤ pinnedDistancePrecisionProfile A x s →
        η * (r : ℝ) +
            min (θ * (r : ℝ)) (slope * ((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A w r
            (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D, hD, hAnnular⟩ := fractionalDirection_annular_cap_lower A x C slope hC
  refine ⟨D, hD, ?_⟩
  intro t r a s v w η θ hs hsr hCut hη hv hProfile hproj hlo hhi hSmall hCap hGrowth
  have h := hAnnular t r s v w η hη hv hProfile hs hsr hCut hproj hlo hhi
  have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
  rw [hcast] at h ⊢
  rcases min_choice (η * (r : ℝ)) (pinnedDistancePrecisionProfile A x s) with hp | hp
  · rw [hp] at h
    have hm := min_le_right (θ * (r : ℝ)) (slope * ((r : ℝ) - (s : ℝ)) - θ * (r : ℝ))
    linarith only [h, hSmall, hm]
  · rw [hp] at h
    have hm := min_le_left (θ * (r : ℝ)) (slope * ((r : ℝ) - (s : ℝ)) - θ * (r : ℝ))
    linarith only [h, hSmall, hCap, hGrowth, hm]

end Kolmogorov.PointToSet

