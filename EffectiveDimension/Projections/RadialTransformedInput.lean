/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialChartRelations
import EffectiveDimension.Projections.RadialWeightedTransport

/-!
# Transformed input for the finite radial projection argument

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. The weighted point and strip bounds are
transported to the separated signed chart before the incidence iteration.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Classical

/-- Weighted ball bound for every radius above the fine dyadic scale. -/
def RadialWeightedBallBound (N : ℕ) (Xs : Finset PlanePoint) (μ : PlanePoint → ℝ) (C b : ℝ) : Prop :=
  ∀ (v : PlanePoint) (r : ℝ), FrostmanDyadic.side N ≤ r →
    (∑ x ∈ Xs.filter (fun x => x ∈ Metric.ball v r), μ x) ≤ C * r ^ b

/-- Weighted strip bound for fibres of the relation at every radius above the fine scale. -/
def RadialWeightedStripBound (N : ℕ) (Xs Ys : Finset PlanePoint) (ν : PlanePoint → ℝ)
    (f : PlanePoint → PlanePoint → ℝ) (C σ : ℝ) : Prop :=
  ∀ x ∈ Xs, ∀ (e : PlanePoint) (r : ℝ), ‖e‖ = 1 → FrostmanDyadic.side N ≤ r →
    (∑ y ∈ Ys.filter (fun y => |planeCross (y - x) e| ≤ r), ν y * f x y) ≤ C * r ^ σ

theorem RadialWeightedBallBound.of_unit_radii {N : ℕ} {Xs : Finset PlanePoint}
    {μ : PlanePoint → ℝ} {C b : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hprob : (∑ x ∈ Xs, μ x) ≤ 1)
    (hball : ∀ (v : PlanePoint) (r : ℝ), FrostmanDyadic.side N ≤ r → r ≤ 1 →
      (∑ x ∈ Xs.filter (fun x => x ∈ Metric.ball v r), μ x) ≤ C * r ^ b) :
    RadialWeightedBallBound N Xs μ C b := by
  intro v r hδ
  by_cases hr : r ≤ 1
  · exact hball v r hδ hr
  · calc
      _ ≤ ∑ x ∈ Xs, μ x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hμ x hx
      _ ≤ 1 := hprob
      _ ≤ C * r ^ b := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (le_of_lt (not_le.mp hr)) hb)

private theorem radial_scale_pullback_radius (N : ℕ) {a r : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : FrostmanDyadic.side N ≤ r) :
    FrostmanDyadic.side N ≤ r / a :=
  (le_div_iff₀ ha).mpr ((mul_le_of_le_one_right (FrostmanDyadic.side_pos N).le ha₁).trans hr)

private theorem RadialWeightedBallBound.map_subset {N : ℕ} {Xs S : Finset PlanePoint}
    {μ : PlanePoint → ℝ} {C b : ℝ} (hball : RadialWeightedBallBound N Xs μ C b)
    (hS : S ⊆ Xs) (hμ : ∀ x ∈ Xs, 0 ≤ μ x)
    (e : PlanePoint ≃ PlanePoint) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdist : ∀ x y, dist (e x) (e y) = a * dist x y) :
    RadialWeightedBallBound N (S.map e.toEmbedding) (fun x => μ (e.symm x)) (C / a ^ b) b := by
  intro v r hr
  rw [radial_ball_weight_map_similarity e ha hdist]
  have hsub : S.filter (fun x => x ∈ Metric.ball (e.symm v) (r / a)) ⊆
      Xs.filter (fun x => x ∈ Metric.ball (e.symm v) (r / a)) := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hS hxS, hxB⟩
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hμ x (mem_filter.mp hx).1
    _ ≤ C * (r / a) ^ b := hball _ _ (radial_scale_pullback_radius N ha ha₁ hr)
    _ = _ := by
      rw [Real.div_rpow ((FrostmanDyadic.side_pos N).le.trans hr) ha.le]
      ring

private theorem RadialWeightedStripBound.map_subset {N : ℕ} {Xs Ys X' Y' : Finset PlanePoint}
    {ν : PlanePoint → ℝ} {f g : PlanePoint → PlanePoint → ℝ} {C σ : ℝ}
    (hstrip : RadialWeightedStripBound N Xs Ys ν f C σ)
    (hX : X' ⊆ Xs) (hY : Y' ⊆ Ys) (hν : ∀ y ∈ Ys, 0 ≤ ν y)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y)
    (hg : ∀ x ∈ X', ∀ y ∈ Y', g x y ≤ f x y)
    (e u : PlanePoint ≃ PlanePoint) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hnorm : ∀ v, ‖u v‖ = ‖v‖)
    (hcross : ∀ x y v, |planeCross (e y - e x) (u v)| = a * |planeCross (y - x) v|) :
    RadialWeightedStripBound N (X'.map e.toEmbedding) (Y'.map e.toEmbedding) (fun y => ν (e.symm y))
      (fun x y => g (e.symm x) (e.symm y)) (C / a ^ σ) σ := by
  intro x hx v r hv hr
  obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rw [radial_strip_weight_map_similarity e u ha hcross]
  let strip : PlanePoint → Prop := fun y => |planeCross (y - x') (u.symm v)| ≤ r / a
  have hsub : Y'.filter strip ⊆ Ys.filter strip := by
    intro y hy
    obtain ⟨hyY, hyS⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hY hyY, hyS⟩
  have hv' : ‖u.symm v‖ = 1 := by rw [← hnorm (u.symm v), Equiv.apply_symm_apply, hv]
  calc
    _ ≤ ∑ y ∈ Y'.filter strip, ν y * f x' y := sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hg x' hx' y (mem_filter.mp hy).1) (hν y (hY (mem_filter.mp hy).1))
    _ ≤ ∑ y ∈ Ys.filter strip, ν y * f x' y := sum_le_sum_of_subset_of_nonneg hsub fun y hy _ =>
      mul_nonneg (hν y (mem_filter.mp hy).1) (hf x' (hX hx') y (mem_filter.mp hy).1)
    _ ≤ C * (r / a) ^ σ := hstrip x' (hX hx') _ _ hv' (radial_scale_pullback_radius N ha ha₁ hr)
    _ = _ := by
      rw [Real.div_rpow ((FrostmanDyadic.side_pos N).le.trans hr) ha.le]
      ring

/-- Ball control implies normalized dyadic-cell control with the fixed factor `3^b`. -/
theorem RadialWeightedBallBound.dyadic {N : ℕ} {Xs : Finset PlanePoint} {μ : PlanePoint → ℝ}
    {C b : ℝ} (hball : RadialWeightedBallBound N Xs μ C b)
    (hX : ∀ x ∈ Xs, 0 ≤ μ x ∧ x ∈ oswUnitSq) (hμ : (∑ x ∈ Xs, μ x) ≤ 1) :
    RadialDyadicWeightBound N Xs μ (C * 3 ^ b) b := by
  refine ⟨hX, hμ, ?_⟩
  intro k hk Q
  let S := Xs.filter (fun x => dyadicPointLabel k x = Q)
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz⟩ := hS
    have hsub : S ⊆ Xs.filter (fun x => x ∈ Metric.ball z (3 * FrostmanDyadic.side k)) := by
      intro x hx
      obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxX, cell_subset_ball (mem_filter.mp hz).2 hxQ⟩
    calc
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => (hX x (mem_filter.mp hx).1).1
      _ ≤ C * (3 * FrostmanDyadic.side k) ^ b :=
        hball _ _ ((FrostmanDyadic.side_antitone hk).trans (by linarith [FrostmanDyadic.side_pos k]))
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (FrostmanDyadic.side_pos k).le]
        ring
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hS
    change (∑ x ∈ S, μ x) ≤ _
    rw [hzero, sum_empty]
    have hC : 0 ≤ C := by
      have hnonneg : 0 ≤ ∑ x ∈ Xs.filter (fun x => x ∈ Metric.ball (0 : PlanePoint) 1), μ x :=
        sum_nonneg fun x hx => (hX x (mem_filter.mp hx).1).1
      have hside := (FrostmanDyadic.side_antitone (Nat.zero_le N)).trans
        (show FrostmanDyadic.side 0 ≤ 1 by norm_num [FrostmanDyadic.side])
      simpa only [Real.one_rpow, mul_one] using hnonneg.trans (hball 0 1 hside)
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) b))
      (Real.rpow_nonneg (FrostmanDyadic.side_pos k).le b)

/-- Increase the constant in a dyadic weight bound. -/
theorem RadialDyadicWeightBound.mono_const {N : ℕ} {Xs : Finset PlanePoint} {μ : PlanePoint → ℝ}
    {C C' b : ℝ} (h : RadialDyadicWeightBound N Xs μ C b) (hC : C ≤ C') :
    RadialDyadicWeightBound N Xs μ C' b :=
  ⟨h.1, h.2.1, fun k hk Q => (h.2.2 k hk Q).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (FrostmanDyadic.side_pos k).le _))⟩

/-- Combine the radius change from the fixed contraction with another strip or ball radius. -/
theorem radial_half_scale_weight_factor (C R b : ℝ) (hR : 0 ≤ R) :
    C / (1 / 2 : ℝ)^b * R^b = C * (2 * R)^b := by
  calc
    _ = C * (R^b / (1 / 2 : ℝ)^b) := by ring
    _ = C * (R / (1 / 2 : ℝ))^b := by rw [Real.div_rpow hR (by norm_num)]
    _ = _ := by rw [show R / (1 / 2 : ℝ) = 2 * R by ring]

/-- A chart line cell through a pin is contained in an `8·2⁻ᵏ` strip through the pin. -/
theorem RadialWeightedStripBound.line_fibre {N : ℕ} {Xs Ys : Finset PlanePoint}
    {ν : PlanePoint → ℝ} {f : PlanePoint → PlanePoint → ℝ} {C σ : ℝ}
    (hstrip : RadialWeightedStripBound N Xs Ys ν f C σ)
    (hX : ∀ x ∈ Xs, x ∈ oswUnitSq) (hY : ∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq)
    (hchart : RadialChartRelation Xs Ys f) :
    ∀ x ∈ Xs, ∀ k ≤ N, ∀ L : DyadicCellAddress,
      radialLineFibreMass Ys ν f (radialJoiningLineLabel k) x L ≤
        (C * 8 ^ σ) * FrostmanDyadic.side k ^ σ := by
  intro x hx k hk L
  let e := chartDir false ((L.1 : ℝ) * FrostmanDyadic.side k)
  let r := 8 * FrostmanDyadic.side k
  have hr : FrostmanDyadic.side N ≤ r :=
    (FrostmanDyadic.side_antitone hk).trans (by dsimp [r]; linarith [FrostmanDyadic.side_pos k])
  have he : ‖e‖ = 1 := norm_chartDir _ _
  calc
    _ ≤ ∑ y ∈ Ys.filter (fun y => |planeCross (y - x) e| ≤ r), ν y * f x y := by
      unfold radialLineFibreMass
      rw [sum_filter]
      refine sum_le_sum fun y hy => ?_
      by_cases hL : radialJoiningLineLabel k x y = L
      · by_cases hzero : f x y = 0
        · simp [hzero]
        · have hpos : 0 < f x y :=
            lt_of_le_of_ne (hchart.1 x hx y hy).1 (fun h => hzero h.symm)
          obtain ⟨hxS,hyS⟩ := radialJoiningLineLabel_mem_strips k (hX x hx) (hY y hy).2
            (hchart.2 x hx y hy hpos)
          rw [hL] at hxS hyS
          have hyTube : y ∈ pinLineTube x e r := oswTube_subset_pinLineTube hxS hyS
          have hlarge : |planeCross (y - x) e| ≤ r := ((mem_pinLineTube_iff he x y r).mp hyTube).le
          rw [ite_eq_left hL, ite_eq_left hlarge]
      · rw [ite_eq_right hL]
        split_ifs
        · exact mul_nonneg (hY y hy).1 (hchart.1 x hx y hy).1
        · exact le_rfl
    _ ≤ C * r ^ σ := hstrip x hx e r he hr
    _ = _ := by
      unfold r
      rw [Real.mul_rpow (by norm_num) (FrostmanDyadic.side_pos k).le]
      ring

/-- An absorbed strip constant gives the precise forward-fibre seed used by the iteration. -/
theorem RadialWeightedStripBound.forwardFibreBound {N : ℕ} {Xs Ys : Finset PlanePoint}
    {ν : PlanePoint → ℝ} {f : PlanePoint → PlanePoint → ℝ} {C σ κ α : ℝ}
    (hstrip : RadialWeightedStripBound N Xs Ys ν f C σ)
    (hX : ∀ x ∈ Xs, x ∈ oswUnitSq) (hY : ∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq)
    (hchart : RadialChartRelation Xs Ys f) (hα : α ≤ σ)
    (hC : 0 ≤ C) (hconst : C * 8 ^ σ ≤ FrostmanDyadic.side N ^ (-κ)) :
    RadialForwardFibreBound N Xs Ys ν f κ α := by
  intro x hx k hk L
  have hside := (FrostmanDyadic.side_antitone (Nat.zero_le k)).trans
    (show FrostmanDyadic.side 0 ≤ 1 by norm_num [FrostmanDyadic.side])
  have hpow := Real.rpow_le_rpow_of_exponent_ge (FrostmanDyadic.side_pos k) hside hα
  have hconstant : 0 ≤ C * (8 : ℝ) ^ σ :=
    mul_nonneg hC (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) σ)
  calc
    _ ≤ (C * (8 : ℝ) ^ σ) * FrostmanDyadic.side k ^ σ :=
      hstrip.line_fibre hX hY hchart x hx k hk L
    _ ≤ (C * (8 : ℝ) ^ σ) * FrostmanDyadic.side k ^ α :=
      mul_le_mul_of_nonneg_left hpow hconstant
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (FrostmanDyadic.side_pos k).le α)

/-- The original direction is recovered by inverting only the signed linear
part of the chart. The initial contraction has no effect on directions. -/
theorem radial_transformed_direction (swap mirror : Bool) (x y : PlanePoint) :
    let e := radialInteriorEquiv.trans (radialUnitChartEquiv swap mirror)
    pinnedRadialDirection (e x) (e y) = radialUnitDirectionEquiv swap mirror (pinnedRadialDirection x y) := by
  intro e
  change pinnedRadialDirection (radialUnitChartEquiv swap mirror (radialInteriorEquiv x))
    (radialUnitChartEquiv swap mirror (radialInteriorEquiv y)) = _
  rw [radialUnitChartEquiv_direction, radialInteriorEquiv_direction]

/-- Pull a transformed pinned direction back to the original pair. -/
theorem radial_transformed_direction_symm (swap mirror : Bool) (x y : PlanePoint) :
    let e := radialInteriorEquiv.trans (radialUnitChartEquiv swap mirror)
    (radialUnitDirectionEquiv swap mirror).symm (pinnedRadialDirection x y) =
      pinnedRadialDirection (e.symm x) (e.symm y) := by
  intro e
  apply (radialUnitDirectionEquiv swap mirror).injective
  rw [Equiv.apply_symm_apply]
  have h : pinnedRadialDirection (e (e.symm x)) (e (e.symm y)) =
      radialUnitDirectionEquiv swap mirror (pinnedRadialDirection (e.symm x) (e.symm y)) :=
    radial_transformed_direction swap mirror (e.symm x) (e.symm y)
  simpa only [Equiv.apply_symm_apply] using h

/-- The sign of the horizontal displacement chooses the actual orientation
of the unit slope vector. -/
theorem radial_direction_of_horizontal_sign (neg : Bool) (x y : PlanePoint)
    (h : if neg then y 0 < x 0 else x 0 < y 0) :
    pinnedRadialDirection x y = if neg then -radialSlopeDirection (radialChartSlope false x y)
      else radialSlopeDirection (radialChartSlope false x y) := by
  cases neg with
  | false =>
    have hsign : x 0 < y 0 := h
    have hpos : 0 < (y - x) 0 := by
      rw [PiLp.sub_apply]
      exact sub_pos.mpr hsign
    exact radialSlopeDirection_normalize_pos (y - x) hpos
  | true =>
    have hsign : y 0 < x 0 := h
    have hneg : (y - x) 0 < 0 := by
      rw [PiLp.sub_apply]
      exact sub_neg.mpr hsign
    exact radialSlopeDirection_normalize_neg (y - x) hneg

/-- Normalize the actual finite input, keep separated supports and one signed chart,
and transport the point and strip bounds. Each transformed support point still has a
specified original representative under the inverse chart. -/
theorem exists_radial_transformed_weighted_input {N : ℕ} {s t σ CX CY Cstrip c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hd₁ : d ≤ 1) (hdδ : FrostmanDyadic.side N ≤ 4 * d)
    (hnear : CY / (1 / 2 : ℝ) ^ t * (4 * d) ^ t ≤ c / 2)
    (Xs Ys : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (hX : ∀ x ∈ Xs, 0 ≤ μ x ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1)
    (hY : ∀ y ∈ Ys, 0 ≤ ν y ∧ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1)
    (hμ : ∑ x ∈ Xs, μ x ≤ 1) (hν : ∑ y ∈ Ys, ν y ≤ 1)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1)
    (hmass : c ≤ radialRelationMass Xs Ys μ ν f)
    (hBX : RadialWeightedBallBound N Xs μ CX s) (hBY : RadialWeightedBallBound N Ys ν CY t)
    (hS : RadialWeightedStripBound N Xs Ys ν f Cstrip σ) :
    ∃ (swap mirror neg : Bool) (X Y : Finset PlanePoint)
      (μ' ν' : PlanePoint → ℝ) (g : PlanePoint → PlanePoint → ℝ),
      let e := radialInteriorEquiv.trans (radialUnitChartEquiv swap mirror)
      (∀ x ∈ X, e.symm x ∈ Xs) ∧ (∀ y ∈ Y, e.symm y ∈ Ys) ∧
      RadialDyadicWeightBound N X μ' (CX / (1 / 2 : ℝ)^s * 3^s) s ∧
      RadialDyadicWeightBound N Y ν' (CY / (1 / 2 : ℝ)^t * 3^t) t ∧
      RadialChartRelation X Y g ∧ (∀ x ∈ X, ∀ y ∈ Y, d ≤ ‖y - x‖) ∧
      (∀ x ∈ X, ∀ y ∈ Y, 0 < g x y → if neg then y 0 < x 0 else x 0 < y 0) ∧
      c * d^4 / 4096 ≤ radialRelationMass X Y μ' ν' g ∧
      RadialWeightedStripBound N X Y ν' g (Cstrip / (1 / 2 : ℝ)^σ) σ := by
  let X₀ := Xs.map radialInteriorEquiv.toEmbedding
  let Y₀ := Ys.map radialInteriorEquiv.toEmbedding
  let μ₀ (x : PlanePoint) := μ (radialInteriorEquiv.symm x)
  let ν₀ (y : PlanePoint) := ν (radialInteriorEquiv.symm y)
  let f₀ (x y : PlanePoint) := f (radialInteriorEquiv.symm x) (radialInteriorEquiv.symm y)
  have hx₀ (x : PlanePoint) (hx : x ∈ X₀) : radialInteriorEquiv.symm x ∈ Xs := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hz
  have hy₀ (y : PlanePoint) (hy : y ∈ Y₀) : radialInteriorEquiv.symm y ∈ Ys := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hz
  have hInterior (z : PlanePoint) (hz : 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1) :
      0 < radialInteriorEquiv z 0 ∧ radialInteriorEquiv z 0 < 1 ∧
        0 < radialInteriorEquiv z 1 ∧ radialInteriorEquiv z 1 < 1 := radialInteriorEquiv_mem_interior hz
  have hX₀i (x : PlanePoint) (hx : x ∈ X₀) : 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
    simpa only [Equiv.apply_symm_apply] using hInterior _ (hX _ (hx₀ x hx)).2
  have hY₀i (y : PlanePoint) (hy : y ∈ Y₀) : 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1 := by
    simpa only [Equiv.apply_symm_apply] using hInterior _ (hY _ (hy₀ y hy)).2
  have hX₀ (x : PlanePoint) (hx : x ∈ X₀) : 0 ≤ μ₀ x ∧ x ∈ oswUnitSq := by
    obtain ⟨h0, h0', h1, h1'⟩ := hX₀i x hx
    exact ⟨(hX _ (hx₀ x hx)).1, h0.le, h0', h1.le, h1'⟩
  have hY₀ (y : PlanePoint) (hy : y ∈ Y₀) : 0 ≤ ν₀ y ∧ y ∈ oswUnitSq := by
    obtain ⟨h0, h0', h1, h1'⟩ := hY₀i y hy
    exact ⟨(hY _ (hy₀ y hy)).1, h0.le, h0', h1.le, h1'⟩
  have hμ₀ : (∑ x ∈ X₀, μ₀ x) ≤ 1 := by
    simpa only [X₀, μ₀, sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hμ
  have hν₀ : (∑ y ∈ Y₀, ν₀ y) ≤ 1 := by
    simpa only [Y₀, ν₀, sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hν
  have hf₀ (x : PlanePoint) (hx : x ∈ X₀) (y : PlanePoint) (hy : y ∈ Y₀) :
      0 ≤ f₀ x y ∧ f₀ x y ≤ 1 := hf _ (hx₀ x hx) _ (hy₀ y hy)
  have hmass₀ : c ≤ radialRelationMass X₀ Y₀ μ₀ ν₀ f₀ :=
    hmass.trans_eq (radialRelationMass_map_equiv radialInteriorEquiv Xs Ys μ ν f).symm
  have hBX₀ := hBX.map_subset (subset_rfl : Xs ⊆ Xs) (fun x hx => (hX x hx).1)
    radialInteriorEquiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) radialInteriorEquiv_dist
  have hBY₀ := hBY.map_subset (subset_rfl : Ys ⊆ Ys) (fun y hy => (hY y hy).1)
    radialInteriorEquiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) radialInteriorEquiv_dist
  have hS₀ := hS.map_subset (subset_rfl : Xs ⊆ Xs) (subset_rfl : Ys ⊆ Ys)
    (fun y hy => (hY y hy).1) (fun x hx y hy => (hf x hx y hy).1) (fun _ _ _ _ => le_rfl)
    radialInteriorEquiv (Equiv.refl PlanePoint) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun _ => rfl) radialInteriorEquiv_cross
  obtain ⟨X', hX', Y', hY', swap, mirror, neg, g', hg', hgain⟩ :=
    exists_radial_separated_signed_restriction hd hd₁ hc X₀ Y₀ μ₀ ν₀ f₀ hX₀ hY₀ hμ₀ hf₀ hmass₀
      (fun x _ => (hBY₀ x (4 * d) hdδ).trans hnear)
  let e := radialUnitChartEquiv swap mirror
  let u := radialUnitDirectionEquiv swap mirror
  let X := X'.map e.toEmbedding
  let Y := Y'.map e.toEmbedding
  let μ' (x : PlanePoint) := μ₀ (e.symm x)
  let ν' (y : PlanePoint) := ν₀ (e.symm y)
  let g (x y : PlanePoint) := g' (e.symm x) (e.symm y)
  have hXpre (x : PlanePoint) (hx : x ∈ X) : e.symm x ∈ X' := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hz
  have hYpre (y : PlanePoint) (hy : y ∈ Y) : e.symm y ∈ Y' := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hz
  have hXunit (x : PlanePoint) (hx : x ∈ X) : 0 ≤ μ' x ∧ x ∈ oswUnitSq := by
    have hx' := hX' (hXpre x hx)
    refine ⟨(hX₀ _ hx').1, ?_⟩
    simpa only [← radialUnitChartEquiv_apply, Equiv.apply_symm_apply, e] using
      radialUnitChartPoint_mem_unitSq swap mirror (hX₀i _ hx')
  have hYunit (y : PlanePoint) (hy : y ∈ Y) : 0 ≤ ν' y ∧ y ∈ oswUnitSq := by
    have hy' := hY' (hYpre y hy)
    refine ⟨(hY₀ _ hy').1, ?_⟩
    simpa only [← radialUnitChartEquiv_apply, Equiv.apply_symm_apply, e] using
      radialUnitChartPoint_mem_unitSq swap mirror (hY₀i _ hy')
  have hμ' : (∑ x ∈ X, μ' x) ≤ 1 := by
    simp only [X, μ', sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact (sum_le_sum_of_subset_of_nonneg hX' fun x hx _ => (hX₀ x hx).1).trans hμ₀
  have hν' : (∑ y ∈ Y, ν' y) ≤ 1 := by
    simp only [Y, ν', sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact (sum_le_sum_of_subset_of_nonneg hY' fun y hy _ => (hY₀ y hy).1).trans hν₀
  have hedist (x y : PlanePoint) : dist (e x) (e y) = dist x y :=
    (radialUnitChartPoint_isometry swap mirror).dist_eq x y
  have hSim (x y : PlanePoint) : dist (e x) (e y) = (1 : ℝ) * dist x y := by rw [one_mul, hedist]
  have hBX' := hBX₀.map_subset hX' (fun x hx => (hX₀ x hx).1) e zero_lt_one le_rfl hSim
  have hBY' := hBY₀.map_subset hY' (fun y hy => (hY₀ y hy).1) e zero_lt_one le_rfl hSim
  have hcross (x y v : PlanePoint) : |planeCross (e y - e x) (u v)| = (1 : ℝ) * |planeCross (y - x) v| := by
    rw [← radialUnitDirectionEquiv_sub, one_mul]
    exact radialUnitDirectionEquiv_cross swap mirror (y - x) v
  have hS' := hS₀.map_subset hX' hY' (fun y hy => (hY₀ y hy).1) (fun x hx y hy => (hf₀ x hx y hy).1)
    (fun x hx y hy => (hg' x hx y hy).2.2.1) e u zero_lt_one le_rfl
      (radialUnitDirectionEquiv_norm swap mirror) hcross
  have hPair (x : PlanePoint) (hx : x ∈ X) (y : PlanePoint) (hy : y ∈ Y) (hp : 0 < g x y) :
      -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1 ∧
        (if neg then y 0 < x 0 else x 0 < y 0) := by
    have h := (hg' _ (hXpre x hx) _ (hYpre y hy)).2.2.2 hp
    simpa only [IsRadialUnitChartPair, ← radialUnitChartEquiv_apply, e, Equiv.apply_symm_apply] using h
  refine ⟨swap, mirror, neg, X, Y, μ', ν', g,
    fun x hx => hx₀ _ (hX' (hXpre x hx)), fun y hy => hy₀ _ (hY' (hYpre y hy)),
    ?_, ?_, ?_, ?_, (fun x hx y hy hp => (hPair x hx y hy hp).2.2), ?_, ?_⟩
  · simpa only [Real.one_rpow, div_one] using hBX'.dyadic hXunit hμ'
  · simpa only [Real.one_rpow, div_one] using hBY'.dyadic hYunit hν'
  · constructor
    · intro x hx y hy
      have hg := hg' _ (hXpre x hx) _ (hYpre y hy)
      exact ⟨hg.2.1, hg.2.2.1.trans (hf₀ _ (hX' (hXpre x hx)) _ (hY' (hYpre y hy))).2⟩
    · intro x hx y hy hp
      obtain ⟨hlo, hhi, hs⟩ := hPair x hx y hy hp
      refine ⟨?_, hlo, hhi⟩
      cases neg
      · exact (show x 0 < y 0 from hs).ne.symm
      · exact (show y 0 < x 0 from hs).ne
  · intro x hx y hy
    have horig := (hg' _ (hXpre x hx) _ (hYpre y hy)).1
    have hdist := hedist (e.symm y) (e.symm x)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, dist_eq_norm, dist_eq_norm] at hdist
    exact hdist.symm ▸ horig
  · exact hgain.trans_eq (radialRelationMass_map_equiv e X' Y' μ₀ ν₀ g').symm
  · simpa only [Real.one_rpow, div_one] using hS'

end Kolmogorov.PointToSet
