/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialGeometricTransposition
import EffectiveDimension.Projections.RadialIncidenceScales

/-!
# Transposing thin radial fibres at every dyadic level

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. In one normalized
slope chart, a weighted relation with thin forward fibres has a
subrelation with thin reverse fibres simultaneously at every level.
The estimate keeps track of the original mass of the discarded pairs.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

private theorem radial_fine_level {κ' γ β : ℝ} (hγ : 0 < γ) (hκ : 32 * γ < κ')
    (hβ : β ≤ 1) (k₀ : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ,
      FrostmanDyadic.side N ^ (-κ') * FrostmanDyadic.side k ^ β < 1 →
      k₀ ≤ k ∧ 32 * FrostmanDyadic.side k ≤ FrostmanDyadic.side N ^ γ := by
  have hκ' : 0 < κ' := by linarith only [hγ, hκ]
  obtain ⟨M,hM⟩ := exists_nat_ge (max ((k₀:ℝ) / κ') (5 / γ))
  filter_upwards [Filter.eventually_ge_atTop M] with N hN
  intro k hH
  have hk := radial_scale_gt_of_threshold_lt_one hβ hH
  have hMN : (M:ℝ) ≤ N := by exact_mod_cast hN
  have hk₀ := (div_le_iff₀ hκ').mp ((le_max_left ..).trans (hM.trans hMN))
  have hfive := (div_le_iff₀ hγ).mp ((le_max_right ..).trans (hM.trans hMN))
  have h := mul_le_mul_of_nonneg_right hκ.le (Nat.cast_nonneg N)
  constructor
  · exact_mod_cast (show (k₀:ℝ) ≤ k by linarith only [hk, hk₀])
  · rw [show (32:ℝ) = (2:ℝ)^(5:ℝ) by norm_num,
      show FrostmanDyadic.side k = FrostmanDyadic.side k ^ (1:ℝ) by rw [Real.rpow_one],
      side_rpow_eq_two_rpow, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    linarith only [hk, h, hfive]

private theorem radial_fibre_bin_range (N : ℕ) :
    1 < (2:ℝ)^(6*N+1) * FrostmanDyadic.side N^(6:ℝ) := by
  rw [← Real.rpow_natCast, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
  apply Real.one_lt_rpow one_lt_two
  push_cast
  ring_nf
  norm_num

/-- The reverse bound holds on every level, with total mass loss at
most `(N+1)δ^(6γ)`. The threshold for `N` is independent of both
supports, both weights and the relation. -/
theorem radial_all_scale_fibre_transposition {s t e : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {κ κ' γ η C : ℝ}, 0 < γ → γ < 1 / 100 → η ≤ κ →
      κ + 32 * γ ≤ ρ * κ' → 32 * γ < κ' →
      ∀ᶠ N : ℕ in Filter.atTop, ∀ (Xs Ys : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
        (f : PlanePoint → PlanePoint → ℝ),
        (∀ x ∈ Xs, 0 ≤ μ x ∧ x ∈ oswUnitSq) → (∑ x ∈ Xs, μ x) ≤ 1 →
        (∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq) → (∑ y ∈ Ys, ν y) ≤ 1 →
        (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1) →
        (∀ x ∈ Xs, ∀ y ∈ Ys, 0 < f x y →
          y 0 ≠ x 0 ∧ -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1) →
        (∀ x ∈ Xs, ∀ y ∈ Ys, FrostmanDyadic.side N ^ γ ≤ ‖y-x‖) →
        (∀ m ≤ N, ∀ Q : DyadicCellAddress,
          (∑ x ∈ Xs.filter (fun x => dyadicPointLabel m x = Q), μ x) ≤
            C * FrostmanDyadic.side N ^ (-η) * FrostmanDyadic.side m ^ t) →
        (∀ x ∈ Xs, ∀ m ≤ N, ∀ L : DyadicCellAddress,
          radialLineFibreMass Ys ν f (radialJoiningLineLabel m) x L ≤
            FrostmanDyadic.side N ^ (-κ) * FrostmanDyadic.side m ^ s) →
        ∃ g : PlanePoint → PlanePoint → ℝ,
          (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ g x y ∧ g x y ≤ f x y) ∧
          radialRelationMass Xs Ys μ ν f - ((N:ℝ)+1)*FrostmanDyadic.side N^(6*γ) ≤
            radialRelationMass Xs Ys μ ν g ∧
          ∀ m ≤ N, ∀ y ∈ Ys, ∀ L, radialReverseFibreMass Xs μ g (radialJoiningLineLabel m) y L ≤
            FrostmanDyadic.side N^(-κ') * FrostmanDyadic.side m^(renWangExponent s t-e) := by
  obtain ⟨ρ, hρ, k₀, hgeom⟩ := radial_geometric_bad_fibre_mass_le hs hs₁ ht he
  refine ⟨ρ,hρ,?_⟩
  intro κ κ' γ η C hγ hγ₁ hη hκ hgain
  let β := renWangExponent s t - e
  have hβ : β ≤ 1 := (sub_le_self _ he.le).trans (renWangExponent_le_one s t)
  filter_upwards [eventually_radial_incidence_margins (C := C) hρ hγ hη hκ hgain hβ,
    eventually_radial_incidence_loss hγ hγ₁, radial_fine_level hγ hgain hβ k₀]
    with N hmarg hcost hfine
  intro Xs Ys μ ν f hX hμ hY hν hf hchart hsep hpoint hline
  let δ := FrostmanDyadic.side N
  let H (k : ℕ) := δ^(-κ') * FrostmanDyadic.side k^β
  have hH (k : ℕ) : 0 ≤ H k := mul_nonneg (Real.rpow_nonneg (FrostmanDyadic.side_pos N).le _)
    (Real.rpow_nonneg (FrostmanDyadic.side_pos k).le _)
  have hbad (k : ℕ) (hk : k ≤ N) :
      radialBadFibreMass Xs Ys μ ν f (radialJoiningLineLabel k) (H k) ≤ δ^(6*γ) := by
    rcases le_or_gt 1 (H k) with hlarge | hsmall
    · rw [radialBadFibreMass_eq_zero_of_one_le Xs Ys μ ν f _ hlarge
        (fun x hx => (hX x hx).1) hμ (fun x hx y hy => (hf x hx y hy).2)]
      exact Real.rpow_nonneg (FrostmanDyadic.side_pos N).le _
    obtain ⟨hk₀,hd⟩ := hfine k hsmall
    obtain ⟨hA,hB,hg⟩ := hmarg k hsmall
    have hδ := FrostmanDyadic.side_pos N
    exact (hgeom k hk₀ Xs Ys μ ν f (6*N+1) (δ^(6:ℝ)) (δ^(8*γ)) (δ^(9*γ))
      (C*δ^(-η)) (δ^(-κ)) (H k) (δ^γ) (by omega)
      (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)
      (hH k) (radial_fibre_bin_range N) hX hμ hY hν hf hchart hd hsep
      (fun m hm => hpoint m (hm.trans hk)) (fun x hx m hm => hline x hx m (hm.trans hk))
      hA hB hg).trans (hcost k hk)
  obtain ⟨g,hg,hmass,hbound⟩ := exists_radialRelation_bounded_reverseFibres Xs Ys (range (N+1))
    μ ν f radialJoiningLineLabel H (fun x hx => (hX x hx).1) (fun y hy => (hY y hy).1)
    (fun x hx y hy => (hf x hx y hy).1) (fun k _ => hH k)
  refine ⟨g,hg,?_ ,fun m hm => hbound m (mem_range.mpr (by omega))⟩
  apply le_trans _ hmass
  apply sub_le_sub_left
  have h := sum_le_sum (s := range (N+1)) fun k hk => hbad k (by simpa using mem_range.mp hk)
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

end

end Kolmogorov.PointToSet
