/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFibreOverlap
import EffectiveDimension.Projections.RadialChartRelations
import EffectiveDimension.Projections.RadialRichLineTransposition

/-!
# Fine-scale transposition in a normalized slope chart

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. The dyadic labels of actual joining lines
give the normalized incidences and the overlap bound needed to control
the mass of pairs deleted at one scale.
-/

namespace Kolmogorov.PointToSet

open Finset

private theorem exists_positive_reverse_entry (Xs : Finset PlanePoint)
    (μ : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (k : ℕ) (y : PlanePoint) (L : DyadicCellAddress)
    (hpos : 0 < radialReverseFibreMass Xs μ f (radialJoiningLineLabel k) y L) :
    ∃ x ∈ Xs, radialJoiningLineLabel k x y = L ∧ 0 < f x y := by
  by_contra hout
  have hzero : radialReverseFibreMass Xs μ f (radialJoiningLineLabel k) y L ≤ 0 := by
    unfold radialReverseFibreMass radialLineFibreMass
    calc
      _ ≤ ∑ _x ∈ Xs, (0 : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        split_ifs with hlabel
        · have hfx : f x y ≤ 0 := le_of_not_gt fun hf => hout ⟨x, hx, hlabel, hf⟩
          simpa only [mul_zero] using mul_le_mul_of_nonneg_left hfx (hμ x hx)
        · exact le_rfl
      _ = 0 := sum_const_zero
  exact (not_le_of_gt hpos) hzero

/-- At a fine scale, control the actual deleted-pair mass of a weighted relation in the
unit chart. Point and forward-fibre bounds are given at each dyadic ancestor scale. -/
theorem radial_geometric_bad_fibre_mass_le {s t ε : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (Xs Ys : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
        (N : ℕ) (v relative a A B H d : ℝ),
      0 < N → 0 < v → 0 < relative → 0 < a → 0 ≤ H → 1 < (2 : ℝ) ^ N * v →
      (∀ x ∈ Xs, 0 ≤ μ x ∧ x ∈ oswUnitSq) → (∑ x ∈ Xs, μ x) ≤ 1 →
      (∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq) → (∑ y ∈ Ys, ν y) ≤ 1 →
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1) →
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 < f x y →
        y 0 ≠ x 0 ∧ -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1) →
      32 * FrostmanDyadic.side k ≤ d → (∀ x ∈ Xs, ∀ y ∈ Ys, d ≤ ‖y - x‖) →
      (∀ m ≤ k, ∀ Q : DyadicCellAddress,
        (∑ x ∈ Xs.filter (fun x => dyadicPointLabel m x = Q), μ x) ≤
          A * (FrostmanDyadic.side m) ^ t) →
      (∀ x ∈ Xs, ∀ m ≤ k, ∀ L : DyadicCellAddress,
        radialLineFibreMass Ys ν f (radialJoiningLineLabel m) x L ≤ B * (FrostmanDyadic.side m) ^ s) →
      2 * A ≤ (2 : ℝ) ^ (η * k) * a → 2 * B ≤ (2 : ℝ) ^ (η * k) * relative ^ 2 →
      2 < H * relative * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) →
      radialBadFibreMass Xs Ys μ ν f (radialJoiningLineLabel k) H ≤
        16 * (4 : ℝ) ^ k * v + relative * (18 * (64 / d + 1)) +
          (N : ℝ) * (relative + (4 : ℝ) ^ k * v + (N : ℝ) * a) := by
  obtain ⟨η, hη, k₀, hRW⟩ := radial_rich_reverse_mass_le hs hs₁ ht hε
  refine ⟨η, hη, k₀, ?_⟩
  intro k hk Xs Ys μ ν f N v relative a A B H d hN hv hrelative ha hH hmax
    hX hμ hY hν hf hchart hd hsep hpoint hline hA hB hgain
  classical
  let U := radialChartLineCells k
  let label := radialJoiningLineLabel k
  let targets := radialRichLineTargets Xs Ys μ f label H
  let inside (L : DyadicCellAddress) := Xs.filter fun x => x ∈ oswTube k (false, L)
  let E : DyadicCellAddress ↪ Bool × DyadicCellAddress :=
    ⟨fun L => (false, L), fun _ _ h => congrArg Prod.snd h⟩
  let O : ℝ := 18 * (64 / d + 1)
  have hμ₀ (x : PlanePoint) (hx : x ∈ Xs) : 0 ≤ μ x := (hX x hx).1
  have hν₀ (y : PlanePoint) (hy : y ∈ Ys) : 0 ≤ ν y := (hY y hy).1
  have hpositive (x : PlanePoint) (hx : x ∈ Xs) (y : PlanePoint) (hy : y ∈ Ys) (h : 0 < f x y) :=
    radial_joining_cell_endpoints k (hX x hx).2 (hY y hy).2 (hchart x hx y hy h)
  have hsupport : ∀ x ∈ Xs, ∀ y ∈ Ys, f x y ≠ 0 → label x y ∈ U := by
    intro x hx y hy hne
    exact (hpositive x hx y hy (lt_of_le_of_ne (hf x hx y hy).1 hne.symm)).1
  have hT : U.map E ⊆ oswTubeIdx k := by
    intro τ hτ
    obtain ⟨L, hL, rfl⟩ := mem_map.mp hτ
    exact mem_product.mpr ⟨mem_univ _, hL⟩
  have hTargets : ∀ τ ∈ U.map E, ∀ y ∈ targets τ.2, y ∈ Ys ∧ y ∈ oswTube k τ := by
    intro τ hτ y hy
    obtain ⟨L, _, rfl⟩ := mem_map.mp hτ
    have hy' : y ∈ Ys ∧ H < radialReverseFibreMass Xs μ f label y L := mem_filter.mp hy
    obtain ⟨x, hx, hl, hfpos⟩ := exists_positive_reverse_entry Xs μ f hμ₀ k y L (hH.trans_lt hy'.2)
    exact ⟨hy'.1, hl ▸ (hpositive x hx y hy'.1 hfpos).2.2.1⟩
  have hoverlap : (∑ L ∈ U, (∑ x ∈ inside L, μ x) * ∑ y ∈ targets L, ν y) ≤ O := by
    have hsum := radial_separated_tube_weight_sum Xs Ys μ ν hμ₀ hν₀ (U.map E) hT
      (fun τ => targets τ.2) hTargets hd hsep
    rw [Finset.sum_map] at hsum
    refine hsum.trans ?_
    have hν₀sum : 0 ≤ ∑ y ∈ Ys, ν y := sum_nonneg hν₀
    have hprob : (∑ x ∈ Xs, μ x) * (∑ y ∈ Ys, ν y) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hμ hν₀sum
      rw [one_mul] at h
      exact h.trans hν
    have hdpos : 0 < d := (mul_pos (by norm_num) (FrostmanDyadic.side_pos k)).trans_le hd
    have hO : 0 ≤ O := by unfold O; positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hprob hO
  have hthin : radialBadFibreMass Xs Ys μ ν f label H ≤ (U.card : ℝ) * v + relative * O +
      (N : ℝ) * (relative + ((Xs.image (dyadicPointLabel k)).card : ℝ) * v + (N : ℝ) * a) := by
    rw [radialBadFibreMass_eq_sum_rich_lines Xs Ys U μ ν f label H hsupport]
    refine hRW k hk Xs Ys U μ ν f label inside N v relative a A B H O hN hv hrelative ha hH hmax
      (fun x hx => ⟨hμ₀ x hx, label_unitCell k (hX x hx).2⟩) hμ hν₀ hν hf
      (fun _ _ => filter_subset _ _) ?_ ?_ ?_ hA hB hgain hoverlap
    · intro x hx y hy h
      have hinc := hpositive x hx y hy h
      exact ⟨mem_filter.mpr ⟨hx, hinc.2.1⟩, hinc.2.2.2.1, hinc.2.2.2.2⟩
    · intro m hm Q
      have hanc (x : PlanePoint) : dyadicAncestor m k (dyadicPointLabel k x) = dyadicPointLabel m x :=
        (dyadicPointCell_subset_ancestor m k hm (dyadicPointLabel k x) (show x ∈ _ from rfl)).symm
      simpa only [hanc] using hpoint m hm Q
    · intro x hx m hm L
      refine (radial_line_fibre_sum_le_coarse Ys ν f label (radialJoiningLineLabel m) x U m k L
        hν₀ (fun y hy => (hf x hx y hy).1) ?_).trans (hline x hx m hm L)
      intro y _ _
      exact radial_line_cell_ancestor hm (radialJoiningParameters false x y)
  have hUcard : (U.card : ℝ) = 16 * (4 : ℝ) ^ k := by
    exact_mod_cast card_radialChartLineCells k
  have hXcard : ((Xs.image (dyadicPointLabel k)).card : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast card_radial_unitPointLabels_le k Xs (fun x hx => (hX x hx).2)
  refine hthin.trans ?_
  rw [hUcard]
  gcongr

end Kolmogorov.PointToSet
