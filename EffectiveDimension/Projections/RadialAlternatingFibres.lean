/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFibreTransposition
import EffectiveDimension.Projections.RadialExponentIteration

/-!
# Alternating forward and reverse radial incidence bounds

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. The joining line
has the same parameter on interchanging its endpoints. After two
applications of the incidence estimate, the forward bound has the
improved exponent and the pair density has lost at most twice the
single-step mass.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

private theorem radialChartSlope_comm (x y : PlanePoint) :
    radialChartSlope false y x = radialChartSlope false x y := by
  unfold radialChartSlope
  rw [← neg_sub ((radialChartPoint false y) 1), ← neg_sub ((radialChartPoint false y) 0),
    neg_div_neg_eq]

private theorem radialJoiningLineLabel_comm {x y : PlanePoint} (h : y 0 ≠ x 0) (k : ℕ) :
    radialJoiningLineLabel k y x = radialJoiningLineLabel k x y := by
  have hh := radialChart_joining false x y h
  unfold radialJoiningLineLabel radialJoiningParameters
  rw [radialChartSlope_comm]
  have he : radialChartIntercept false y (radialChartSlope false x y) =
      radialChartIntercept false x (radialChartSlope false x y) := by
    dsimp only [radialChartIntercept]
    unfold radialChartIntercept at hh
    linarith only [hh]
  rw [he]

private theorem radialChartRelation_transpose_sub {X Y : Finset PlanePoint}
    {f g : PlanePoint → PlanePoint → ℝ} (hf : RadialChartRelation X Y f)
    (hg : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ g y x ∧ g y x ≤ f x y) :
    RadialChartRelation Y X g := by
  refine ⟨fun y hy x hx => ⟨(hg x hx y hy).1, ((hg x hx y hy).2).trans (hf.1 x hx y hy).2⟩, ?_⟩
  intro y hy x hx hp
  obtain ⟨hne,hs⟩ := hf.2 x hx y hy (hp.trans_le (hg x hx y hy).2)
  exact ⟨hne.symm, radialChartSlope_comm x y ▸ hs⟩

private theorem radialRelationMass_transpose (X Y : Finset PlanePoint)
    (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ) :
    radialRelationMass Y X ν μ (fun y x => f x y) = radialRelationMass X Y μ ν f := by
  unfold radialRelationMass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (ν y)]

/-- One application of the incidence estimate with the weighted relation
returned in the transposed coordinates, ready for a second application. -/
def RadialFibreImprovement (N : ℕ) (C η γ b α β κ κ' : ℝ) : Prop :=
  ∀ (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ),
    RadialDyadicWeightBound N X μ (C*FrostmanDyadic.side N ^ (-η)) b →
    (∀ y ∈ Y, 0 ≤ ν y ∧ y ∈ oswUnitSq) → (∑ y ∈ Y, ν y) ≤ 1 →
    RadialChartRelation X Y f →
    (∀ x ∈ X, ∀ y ∈ Y, FrostmanDyadic.side N ^ γ ≤ ‖y-x‖) →
    RadialForwardFibreBound N X Y ν f κ α →
    ∃ g : PlanePoint → PlanePoint → ℝ,
      (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ g y x ∧ g y x ≤ f x y) ∧
      radialRelationMass X Y μ ν f - ((N:ℝ)+1)*FrostmanDyadic.side N^(6*γ) ≤
        radialRelationMass Y X ν μ g ∧
      RadialForwardFibreBound N Y X μ g κ' β

/-- Quantitative availability of a single alternating improvement. -/
theorem exists_radial_fibre_improvement {α b e : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hb : 0 ≤ b) (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {κ κ' γ η C : ℝ}, 0 < γ → γ < 1/100 → η ≤ κ →
      κ+32*γ ≤ ρ*κ' → 32*γ < κ' →
      ∀ᶠ N : ℕ in Filter.atTop, RadialFibreImprovement N C η γ b α (renWangExponent α b-e) κ κ' := by
  obtain ⟨ρ,hρ,h⟩ := radial_all_scale_fibre_transposition hα hα₁ hb he
  refine ⟨ρ,hρ,?_⟩
  intro κ κ' γ η C hγ hγ₁ hη hκ hκ'
  filter_upwards [h (C := C) hγ hγ₁ hη hκ hκ'] with N hN
  intro X Y μ ν f hX hY hν hf hsep hline
  obtain ⟨g,hg,hmass,hr⟩ := hN X Y μ ν f hX.1 hX.2.1 hY hν hf.1 hf.2 hsep hX.2.2 hline
  refine ⟨fun y x => g x y,hg, hmass.trans_eq (radialRelationMass_transpose X Y μ ν g).symm,?_⟩
  intro y hy k hk L
  refine le_trans (le_of_eq ?_) (hr k hk y hy L)
  unfold radialReverseFibreMass radialLineFibreMass
  refine sum_congr rfl fun x hx => ?_
  by_cases hzero : g x y = 0
  · simp [hzero]
  · have hp := lt_of_le_of_ne (hg x hx y hy).1 (Ne.symm hzero)
    rw [radialJoiningLineLabel_comm (hf.2 x hx y hy (hp.trans_le (hg x hx y hy).2)).1]

/-- Iterating a specified pair of improvements preserves the chart and
loses at most two single-step bounds per pair. -/
theorem iterate_radial_fibre_improvements {N J : ℕ} {C η γ s t : ℝ} (V W K H : ℕ → ℝ)
    (hsteps : ∀ i < J, RadialFibreImprovement N C η γ s (V i) (W i) (K i) (H i) ∧
      RadialFibreImprovement N C η γ t (W i) (V (i+1)) (H i) (K (i+1)))
    (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (hX : RadialDyadicWeightBound N X μ (C*FrostmanDyadic.side N^(-η)) s)
    (hY : RadialDyadicWeightBound N Y ν (C*FrostmanDyadic.side N^(-η)) t)
    (hf : RadialChartRelation X Y f)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, FrostmanDyadic.side N^γ ≤ ‖y-x‖)
    (hline : RadialForwardFibreBound N X Y ν f (K 0) (V 0)) :
    ∃ g : PlanePoint → PlanePoint → ℝ,
      (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ g x y ∧ g x y ≤ f x y) ∧
      radialRelationMass X Y μ ν f - (2*(J:ℝ))*(((N:ℝ)+1)*FrostmanDyadic.side N^(6*γ)) ≤
        radialRelationMass X Y μ ν g ∧ RadialForwardFibreBound N X Y ν g (K J) (V J) := by
  induction J with
  | zero =>
    exact ⟨f, fun x hx y hy => ⟨(hf.1 x hx y hy).1,le_rfl⟩, by simp, hline⟩
  | succ j ih =>
    obtain ⟨g,hg,hm,hb⟩ := ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
    have hgchart : RadialChartRelation X Y g :=
      ⟨fun x hx y hy => ⟨(hg x hx y hy).1, ((hg x hx y hy).2).trans (hf.1 x hx y hy).2⟩,
       fun x hx y hy hp => hf.2 x hx y hy (hp.trans_le (hg x hx y hy).2)⟩
    obtain ⟨h₁,h₂⟩ := hsteps j (Nat.lt_succ_self j)
    obtain ⟨g',hg',hm',hb'⟩ := h₁ X Y μ ν g hX hY.1 hY.2.1 hgchart hsep hb
    have hs' : ∀ y ∈ Y, ∀ x ∈ X, FrostmanDyadic.side N^γ ≤ ‖x-y‖ := by
      intro y hy x hx
      rw [norm_sub_rev]
      exact hsep x hx y hy
    obtain ⟨g'',hg'',hm'',hb''⟩ := h₂ Y X ν μ g' hY hX.1 hX.2.1
      (radialChartRelation_transpose_sub hgchart hg') hs' hb'
    refine ⟨g'',fun x hx y hy => ⟨(hg'' y hy x hx).1,
      ((hg'' y hy x hx).2).trans (((hg' x hx y hy).2).trans (hg x hx y hy).2)⟩,?_,hb''⟩
    push_cast
    linarith only [hm,hm',hm'']

end

end Kolmogorov.PointToSet
