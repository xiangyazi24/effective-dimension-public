/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialThinRelation
import EffectiveDimension.Projections.RadialPinnedDirectionSubset

/-!
# Nonconcentrated direction subsets of a weighted relation

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. The incidence iteration
and the final cell selection give one pin at all admissible exponents.
-/

namespace Kolmogorov.PointToSet

/-- The finite, separated, signed-chart conclusion. The isometry acts before
dyadic selection so the counts use the actual direction coordinates. -/
theorem exists_radial_finite_directions {s t a ε : ℝ} (ha : 0 < a)
    (hs : 2*a ≤ s) (ht : 2*a ≤ t) (ha₁ : 2*a ≤ 1) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/100 ∧ 32*γ < ε/4 ∧
    ∃ κ : ℝ, 0 < κ ∧ 32*γ < κ ∧
    ∀ {C η : ℝ}, η ≤ γ →
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
      (f : PlanePoint → PlanePoint → ℝ) (neg : Bool) (F : PlanePoint ≃ₗᵢ[ℝ] PlanePoint),
      RadialDyadicWeightBound N X μ (C*FrostmanDyadic.side N^(-η)) s →
      RadialDyadicWeightBound N Y ν (C*FrostmanDyadic.side N^(-η)) t →
      RadialChartRelation X Y f →
      (∀ x ∈ X, ∀ y ∈ Y, 0 < f x y → if neg then y 0 < x 0 else x 0 < y 0) →
      (∀ x ∈ X, ∀ y ∈ Y, FrostmanDyadic.side N^γ ≤ ‖y-x‖) →
      RadialForwardFibreBound N X Y ν f κ a →
      2*FrostmanDyadic.side N^(5*γ) ≤ radialRelationMass X Y μ ν f →
      ∃ x ∈ X, ∃ S : Finset PlanePoint,
        S ⊆ (Y.erase x).image (fun y => F (pinnedRadialDirection x y)) ∧
        ∀ τ ≤ max 0 (renWangExponent s t-ε),
          IsDyadicBallNonconcentrated N τ (FrostmanDyadic.side N^(-ε)) S := by
  obtain ⟨γ,hγ,hγ₁,hγε,κ,hκ,hγκ,β,hβ,hβ₁,hβt,hstep⟩ :=
    exists_radial_thin_relation ha hs ht ha₁ hε
  refine ⟨γ,hγ,hγ₁,hγε,κ,hκ,hγκ,?_⟩
  intro C η hη
  filter_upwards [hstep (C := C) hη,
    eventually_exists_radialPinnedDirectionSubset_isometry hγ hγ₁ hγε] with N himp hdir
  intro X Y μ ν f neg F hX hY hf hori hsep hline hmass
  obtain ⟨g,hg,hm,hb⟩ := himp X Y μ ν f hX hY hf hsep hline hmass
  have hchart : RadialChartRelation X Y g :=
    ⟨fun x hx y hy => ⟨(hg x hx y hy).1, ((hg x hx y hy).2).trans (hf.1 x hx y hy).2⟩,
     fun x hx y hy hp => hf.2 x hx y hy (hp.trans_le (hg x hx y hy).2)⟩
  have hpins (x : PlanePoint) (hx : x ∈ X) : 0 ≤ μ x ∧ |x 0| ≤ 1 := by
    obtain ⟨hw,hx₀,hx₁,_⟩ := hX.1 x hx
    exact ⟨hw, (abs_of_nonneg hx₀).trans_le hx₁.le⟩
  obtain ⟨x,hx,S,hS,_,hNC⟩ := hdir X Y μ ν g F neg β (ha.le.trans hβ) hβ₁
    hpins (fun y hy => (hY.1 y hy).1) hX.2.1 hY.2.1 hchart
    (fun x hx y hy hp => hori x hx y hy (hp.trans_le (hg x hx y hy).2)) hm hb
  exact ⟨x,hx,S,hS,fun τ hτ => hNC τ (hτ.trans (max_le (ha.le.trans hβ) hβt.le))⟩

end Kolmogorov.PointToSet
