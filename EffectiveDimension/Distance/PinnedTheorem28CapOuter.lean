/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapSeparation
import EffectiveDimension.Distance.PinnedTheorem28CapNearby

namespace Kolmogorov.PointToSet

noncomputable section

/-- The outstanding competitor estimate excludes the near zone already
handled by the same-advice dyadic refinement. Each competitor remains
on the exact circle and inside the open coarse ball. -/
def Pinned28CapOuterSeparation (d : ℝ) (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → ∀ ε : ℚ, 0 < ε → ε < 1 / 40 → ∃ N : ℕ,
    ∀ r t : ℕ, N ≤ r → t + 1 < r →
      (d / 4) * (r : ℝ) - pinned28Log c₀ r ≤ (t : ℝ) →
      pinned28PointK A y t ≤ (d / 2) * (r : ℝ) →
      (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) →
      ∀ z : PlanePoint, z ≠ y → dist z y < stullRadius t →
        dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
        (¬ ∃ s : ℕ, s ≤ r ∧ (r : ℝ) - s ≤ (ε : ℝ) * (r : ℝ) / 4 ∧
          dist z y ≤ dyadicRadius s) →
        let η := pinned28CapParameter d ε r
        let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
        (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
          ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ)

/-- C3 and C4 supply all cap data, and C3 supplies the near-zone
competitors. Thus only the specified outer-zone lower bound remains
to produce the original decoder certificate. -/
theorem pinned28CapCertificate_of_outerSeparation
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y)
    (hOuter : Pinned28CapOuterSeparation d A x y) :
    Pinned28CapCertificate d A x y := by
  have h3 := h.1.2.2.2.1
  have h4 := h.1.2.2.2.2
  apply pinned28CapCertificate_of_separation d A x y hd h3 h4
  intro c₀ hc₀ ε hε hεsmall
  obtain ⟨N₁, h₁⟩ := hOuter c₀ hc₀ ε hε hεsmall
  obtain ⟨N₂, h₂⟩ := pinned28CapSeparation_of_nearby d A y hd h3 ε hε hεsmall
  refine ⟨max N₁ N₂, ?_⟩
  intro r t hr ht hscale h0 h1
  dsimp only [StullCircleSeparation]
  intro z hzy hb heq hdepth
  by_cases hn : ∃ s : ℕ, s ≤ r ∧ (r : ℝ) - s ≤ (ε : ℝ) * (r : ℝ) / 4 ∧
      dist z y ≤ dyadicRadius s
  · obtain ⟨s, hsr, hs, hz⟩ := hn
    exact h₂ r s ((le_max_right _ _).trans hr) hsr hs z hzy hz
  · exact h₁ r t ((le_max_left _ _).trans hr) ht hscale h0 h1 z hzy hb heq hdepth hn

end

end Kolmogorov.PointToSet
