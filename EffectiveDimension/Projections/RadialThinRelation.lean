/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialAlternatingFibres

/-!
# Weighted relations with the improved radial exponent

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. A finite sequence of
paired incidence estimates improves a positive seed exponent. Its losses
and scale threshold are uniform in the finite point sets and weights.
-/

namespace Kolmogorov.PointToSet

noncomputable section

private theorem exists_radial_common_loss (f g : ℕ → ℝ) (hf : ∀ i, 0 < f i)
    (hg : ∀ i, 0 < g i) (J : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i < J, r ≤ f i ∧ r ≤ g i := by
  induction J with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ j ih =>
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨min r (min (f j) (g j)),lt_min hr (lt_min (hf j) (hg j)),?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | rfl
    · exact ⟨(min_le_left ..).trans (h i hij).1,(min_le_left ..).trans (h i hij).2⟩
    · exact ⟨(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩

private theorem eventually_radial_total_deletion (J : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in Filter.atTop, 2*(J:ℝ)*(((N:ℝ)+1)*FrostmanDyadic.side N^(6*γ)) ≤
      FrostmanDyadic.side N^(5*γ) := by
  filter_upwards [rw_eventually_poly_le (4*J) γ hγ 1,Filter.eventually_ge_atTop 1] with N h hN
  rw [pow_one] at h
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : 2*(J:ℝ)*((N:ℝ)+1) ≤ 4*J*N := by
    have := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg J)
    linarith only [this]
  rw [← mul_assoc, side_rpow_eq_two_rpow, side_rpow_eq_two_rpow]
  refine (mul_le_mul_of_nonneg_right (hc.trans h) (Real.rpow_nonneg (by norm_num) _)).trans ?_
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linarith

/-- A separated relation with a positive seed for its forward fibres
has a subrelation of mass at least δ^(5γ) and exponent within ε of the target. -/
theorem exists_radial_thin_relation {s t a ε : ℝ} (ha : 0 < a)
    (hs : 2*a ≤ s) (ht : 2*a ≤ t) (ha₁ : 2*a ≤ 1) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/100 ∧ 32*γ < ε/4 ∧
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ 32*γ < κ₀ ∧
    ∃ β : ℝ, a ≤ β ∧ β ≤ 1 ∧ renWangExponent s t - ε < β ∧
    ∀ {C η : ℝ}, η ≤ γ →
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
      (f : PlanePoint → PlanePoint → ℝ),
      RadialDyadicWeightBound N X μ (C*FrostmanDyadic.side N^(-η)) s →
      RadialDyadicWeightBound N Y ν (C*FrostmanDyadic.side N^(-η)) t →
      RadialChartRelation X Y f →
      (∀ x ∈ X, ∀ y ∈ Y, FrostmanDyadic.side N^γ ≤ ‖y-x‖) →
      RadialForwardFibreBound N X Y ν f κ₀ a →
      2*FrostmanDyadic.side N^(5*γ) ≤ radialRelationMass X Y μ ν f →
      ∃ g : PlanePoint → PlanePoint → ℝ,
        (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ g x y ∧ g x y ≤ f x y) ∧
        FrostmanDyadic.side N^(5*γ) ≤ radialRelationMass X Y μ ν g ∧
        RadialForwardFibreBound N X Y ν g (ε/4) β := by
  obtain ⟨e,he,_,_,J,_,hJ,hbounds⟩ := exists_radialExponentIterate ha hs ht ha₁ hε
  let V := radialExponentIterate s t a e
  let W (j : ℕ) := renWangExponent (V j) s - e
  have hs₀ : 0 ≤ s := by linarith only [ha,hs]
  have ht₀ : 0 ≤ t := by linarith only [ha,ht]
  choose r hr hA using fun j => exists_radial_fibre_improvement
    (ha.trans_le (hbounds j).1.1) (hbounds j).1.2 hs₀ he
  choose r' hr' hB using fun j => exists_radial_fibre_improvement
    (ha.trans_le (hbounds j).2.1) (hbounds j).2.2 ht₀ he
  obtain ⟨ρ,hρ,hle⟩ := exists_radial_common_loss r r' hr hr' J
  obtain ⟨κ,γ,hγ,hγ₁,hend,hpos,hstep⟩ := exists_radial_incidence_losses (2*J) hρ
    (show 0 < ε/4 by positivity)
  have hlast : 32*γ < ε/4 := hend ▸ (hpos (2*J)).2.2
  refine ⟨γ,hγ,hγ₁,hlast,κ 0,(hpos 0).1,(hpos 0).2.2,V J,
    (hbounds J).1.1,(hbounds J).1.2,hJ,?_⟩
  intro C η hη
  let K (j : ℕ) := κ (2*j)
  let H (j : ℕ) := κ (2*j+1)
  have hsmall (i : ℕ) : η ≤ κ i := by linarith only [hη,hγ,(hpos i).2.2]
  have allSteps : ∀ᶠ N : ℕ in Filter.atTop, ∀ j : Fin J,
      RadialFibreImprovement N C η γ s (V j) (W j) (K j) (H j) ∧
      RadialFibreImprovement N C η γ t (W j) (V (j.val+1)) (H j) (K (j.val+1)) := by
    apply Filter.eventually_all.mpr
    intro j
    have hj := hle j j.isLt
    have h₁ := (hstep (2*j.val) (by omega)).trans
      (mul_le_mul_of_nonneg_right hj.1 (hpos (2*j.val+1)).1.le)
    have h₂ := (hstep (2*j.val+1) (by omega)).trans
      (mul_le_mul_of_nonneg_right hj.2 (hpos (2*j.val+1+1)).1.le)
    have hid : 2*j.val+1+1 = 2*(j.val+1) := by omega
    rw [hid] at h₂
    exact (hA j hγ hγ₁ (hsmall _) h₁ (hpos _).2.2).and
      (hB j hγ hγ₁ (hsmall _) h₂ (hpos _).2.2)
  filter_upwards [allSteps,eventually_radial_total_deletion J hγ] with N hN hloss
  intro X Y μ ν f hX hY hf hsep hseed hmass
  obtain ⟨g,hg,hm,hfibre⟩ := iterate_radial_fibre_improvements V W K H
    (fun j hj => hN ⟨j,hj⟩) X Y μ ν f hX hY hf hsep hseed
  exact ⟨g,hg,by linarith only [hloss,hm,hmass],by simpa only [K,hend] using hfibre⟩

end

end Kolmogorov.PointToSet
