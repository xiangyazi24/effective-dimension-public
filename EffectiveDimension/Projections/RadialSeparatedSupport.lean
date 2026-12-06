/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Heavy
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Projections.RadialLineCellIncidence
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Projections.RadialMeasuredCells

/-!
# Separated support for a weighted radial relation

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. Delete pairs close to the diagonal, then
choose two small cells carrying a large share of the remaining mass.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Classical

/-- A near-diagonal loss budget of `c/2` leaves two cells whose supports
are separated by `d` and whose restricted relation retains at least `c·d^4/512`. -/
theorem exists_radial_separated_cell_restriction {d c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hc : 0 < c) (Xs Ys : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
    (f : PlanePoint → PlanePoint → ℝ)
    (hX : ∀ x ∈ Xs, 0 ≤ μ x ∧ x ∈ oswUnitSq) (hY : ∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq)
    (hμtotal : ∑ x ∈ Xs, μ x ≤ 1) (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1)
    (hMass : c ≤ radialRelationMass Xs Ys μ ν f)
    (hnear : ∀ x ∈ Xs, (∑ y ∈ Ys.filter (fun y => y ∈ Metric.ball x (4 * d)), ν y) ≤ c / 2) :
    ∃ X' ⊆ Xs, ∃ Y' ⊆ Ys, ∃ g : PlanePoint → PlanePoint → ℝ,
      (∀ x ∈ X', ∀ y ∈ Y', d ≤ ‖y - x‖ ∧ 0 ≤ g x y ∧ g x y ≤ f x y) ∧
      c * d^4 / 512 ≤ radialRelationMass X' Y' μ ν g := by
  classical
  let g := radialRelationSeparatedPart (4 * d) f
  have hcut := radialRelationSeparatedPart_mass_le Xs Ys μ ν f (4 * d)
    (fun x hx => (hX x hx).1) (fun y hy => (hY y hy).1) hμtotal (half_pos hc).le
    (fun x hx y hy => (hf x hx y hy).2) hnear
  have hcutmass : c / 2 ≤ radialRelationMass Xs Ys μ ν g := by linarith only [hMass, hcut]
  have hcutpos := (half_pos hc).trans_le hcutmass
  obtain ⟨m, hmlo, hmhi⟩ := exists_side_window (show 0 < d / 4 by positivity)
    (show d / 4 < 1 by linarith)
  have hside : FrostmanDyadic.side m ≤ d / 2 := by linarith
  have hfar (x y : PlanePoint) (hxy : 0 < g x y) : 4 * d ≤ dist x y := by
    by_contra h
    simp only [g, radialRelationSeparatedPart, h, ite_false, lt_irrefl] at hxy
  obtain ⟨Q, _, R, _, hsep, havg⟩ := exists_radialSeparatedCellBlock m Xs Ys μ ν g hside
    (fun x hx => (hX x hx).1) (fun y hy => (hY y hy).1) (fun x _ y _ => hfar x y) hcutpos
  let X' := Xs.filter fun x => dyadicPointLabel m x = Q
  let Y' := Ys.filter fun y => dyadicPointLabel m y = R
  let B := radialRelationMass X' Y' μ ν g
  have hB : 0 < B := by
    by_contra! hn
    have hprod : 0 ≤ ((Xs.image (dyadicPointLabel m)).card : ℝ) *
        ((Ys.image (dyadicPointLabel m)).card : ℝ) := by positivity
    exact (not_le_of_gt hcutpos) (havg.trans (mul_nonpos_of_nonneg_of_nonpos hprod hn))
  have hXcard : ((Xs.image (dyadicPointLabel m)).card : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast card_radial_unitPointLabels_le m Xs (fun x hx => (hX x hx).2)
  have hYcard : ((Ys.image (dyadicPointLabel m)).card : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast card_radial_unitPointLabels_le m Ys (fun y hy => (hY y hy).2)
  have h2 : (2 : ℝ) ^ m ≤ 4 / d := by
    have h := mul_le_mul_of_nonneg_right hmlo (show (0 : ℝ) ≤ 2 ^ m by positivity)
    rw [osSide_mul_two_pow] at h
    exact (le_div_iff₀ hd).mpr (by linarith only [h])
  have hRange : ((Xs.image (dyadicPointLabel m)).card : ℝ) *
      ((Ys.image (dyadicPointLabel m)).card : ℝ) ≤ (4 / d)^4 := by
    calc
      _ ≤ (4 : ℝ)^m * (4 : ℝ)^m := mul_le_mul hXcard hYcard (by positivity) (by positivity)
      _ = ((2 : ℝ)^m)^4 := by
        rw [← mul_pow, show (4 : ℝ) * 4 = 2^4 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        omega
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 4
  have hgain : c / 2 ≤ (4 / d)^4 * B :=
    (hcutmass.trans havg).trans (mul_le_mul_of_nonneg_right hRange hB.le)
  have htarget : c * d^4 / 512 ≤ B := by
    have hpositive : 0 < (4 / d)^4 := by positivity
    have hcancel : (4 / d)^4 * (c * d^4 / 512) = c / 2 := by
      rw [div_pow]
      field_simp [hd.ne']
      ring
    exact le_of_mul_le_mul_left (hcancel.trans_le hgain) hpositive
  refine ⟨X', filter_subset _ _, Y', filter_subset _ _, g, ?_, htarget⟩
  intro x hx y hy
  have hxy : d ≤ ‖y - x‖ := by simpa only [← dist_eq_norm, dist_comm y x] using hsep x hx y hy
  refine ⟨hxy, ?_⟩
  have hF := (hf x (mem_filter.mp hx).1 y (mem_filter.mp hy).1).1
  unfold g radialRelationSeparatedPart
  split_ifs
  · exact ⟨hF, le_rfl⟩
  · exact ⟨le_rfl, hF⟩

/-- A normalized slope chart can swap coordinates and reflect the second coordinate
around the centre of the unit square. -/
noncomputable def radialUnitChartPoint (swap mirror : Bool) (z : PlanePoint) : PlanePoint :=
  if mirror then lineParameters ((radialChartPoint swap z) 0) (1 - (radialChartPoint swap z) 1)
  else radialChartPoint swap z

@[simp] theorem radialUnitChartPoint_zero (swap mirror : Bool) (z : PlanePoint) :
    radialUnitChartPoint swap mirror z 0 = radialChartPoint swap z 0 := by
  cases mirror <;> simp [radialUnitChartPoint]

/-- Each normalized chart preserves distances. -/
theorem radialUnitChartPoint_isometry (swap mirror : Bool) : Isometry (radialUnitChartPoint swap mirror) := by
  have hswap : Isometry (radialChartPoint swap) :=
    Isometry.of_dist_eq (fun x y => radialChartPoint_dist swap y x)
  cases mirror with
  | false => exact hswap
  | true =>
    have hmirror : Isometry (fun z : PlanePoint => lineParameters (z 0) (1 - z 1)) := by
      apply Isometry.of_dist_eq
      intro x y
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [lineParameters_dist_sq, dist_eq_norm, plane_norm_sq]
      simp only [PiLp.sub_apply]
      ring
    exact hmirror.comp hswap

/-- A normalized chart is a bijection of the plane. Its inverse transports
weights and the retained relation to the transformed supports. -/
noncomputable def radialUnitChartEquiv (swap mirror : Bool) : PlanePoint ≃ PlanePoint := by
  refine Equiv.ofBijective (radialUnitChartPoint swap mirror)
    ⟨(radialUnitChartPoint_isometry swap mirror).injective, ?_⟩
  cases mirror with
  | false => exact (radialChartPoint_involutive swap).surjective
  | true =>
    have hm : Function.Involutive (fun z : PlanePoint => lineParameters (z 0) (1 - z 1)) := by
      intro z
      let z' := lineParameters (z 0) (1 - z 1)
      ext i
      fin_cases i
      · change lineParameters (z' 0) (1 - z' 1) (0 : Fin 2) = z 0
        simp only [z', lineParameters_zero]
      · change lineParameters (z' 0) (1 - z' 1) (1 : Fin 2) = z 1
        simp only [z', lineParameters_one, sub_sub_cancel]
    exact hm.surjective.comp (radialChartPoint_involutive swap).surjective

@[simp] theorem radialUnitChartEquiv_apply (swap mirror : Bool) (z : PlanePoint) :
    radialUnitChartEquiv swap mirror z = radialUnitChartPoint swap mirror z := rfl

/-- Transporting both finite supports and all their weights through a bijection
preserves the mass of the relation. -/
theorem radialRelationMass_map_equiv (e : PlanePoint ≃ PlanePoint) (Xs Ys : Finset PlanePoint)
    (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ) :
    radialRelationMass (Xs.map e.toEmbedding) (Ys.map e.toEmbedding)
      (fun x => μ (e.symm x)) (fun y => ν (e.symm y)) (fun x y => f (e.symm x) (e.symm y)) =
        radialRelationMass Xs Ys μ ν f := by
  simp only [radialRelationMass, sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

/-- The chart maps the interior of the square into the normalized half-open square. -/
theorem radialUnitChartPoint_mem_unitSq (swap mirror : Bool) {z : PlanePoint}
    (hz : 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1) :
    radialUnitChartPoint swap mirror z ∈ oswUnitSq := by
  have h : 0 < radialChartPoint swap z 0 ∧ radialChartPoint swap z 0 < 1 ∧
      0 < radialChartPoint swap z 1 ∧ radialChartPoint swap z 1 < 1 := by
    cases swap
    · exact hz
    · exact ⟨hz.2.2.1, hz.2.2.2, hz.1, hz.2.1⟩
  rcases h with ⟨h0, h0', h1, h1'⟩
  cases mirror
  · exact ⟨h0.le, h0', h1.le, h1'⟩
  · change 0 ≤ radialChartPoint swap z 0 ∧ radialChartPoint swap z 0 < 1 ∧
      0 ≤ 1 - radialChartPoint swap z 1 ∧ 1 - radialChartPoint swap z 1 < 1
    exact ⟨h0.le, h0', sub_nonneg.mpr h1'.le, sub_lt_self _ h1⟩

/-- A joining line lies in the half-open slope chart, with one horizontal orientation. -/
def IsRadialUnitChartPair (swap mirror neg : Bool) (x y : PlanePoint) : Prop :=
  let x' := radialUnitChartPoint swap mirror x
  let y' := radialUnitChartPoint swap mirror y
  let a := radialChartSlope false x' y';
  (-1 : ℝ) ≤ a ∧ a < 1 ∧ (if neg then y' 0 < x' 0 else x' 0 < y' 0)

private theorem exists_radialUnitChartPair {x y : PlanePoint} (hxy : y ≠ x) :
    ∃ swap mirror neg, IsRadialUnitChartPair swap mirror neg x y := by
  obtain ⟨swap, hne, habs⟩ := radialChartSlope_cover x y hxy
  have hmirror : radialChartSlope false (radialUnitChartPoint swap true x)
      (radialUnitChartPoint swap true y) = -radialChartSlope swap x y := by
    change ((1 - radialChartPoint swap y 1) - (1 - radialChartPoint swap x 1)) /
      (radialChartPoint swap y 0 - radialChartPoint swap x 0) =
        -((radialChartPoint swap y 1 - radialChartPoint swap x 1) /
          (radialChartPoint swap y 0 - radialChartPoint swap x 0))
    rw [show (1 - radialChartPoint swap y 1) - (1 - radialChartPoint swap x 1) =
      -(radialChartPoint swap y 1 - radialChartPoint swap x 1) by ring, neg_div]
  obtain ⟨mirror, ha⟩ : ∃ mirror, -1 ≤ radialChartSlope false
      (radialUnitChartPoint swap mirror x) (radialUnitChartPoint swap mirror y) ∧
      radialChartSlope false (radialUnitChartPoint swap mirror x) (radialUnitChartPoint swap mirror y) < 1 := by
    by_cases h : radialChartSlope swap x y < 1
    · exact ⟨false, (abs_le.mp habs).1, h⟩
    · have htop : radialChartSlope swap x y = 1 := le_antisymm (abs_le.mp habs).2 (le_of_not_gt h)
      refine ⟨true, ?_⟩
      rw [hmirror, htop]
      norm_num
  have hne' : radialUnitChartPoint swap mirror y 0 ≠ radialUnitChartPoint swap mirror x 0 := by
    simpa only [radialUnitChartPoint_zero] using hne
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨swap, mirror, true, ha.1, ha.2, h⟩
  · exact ⟨swap, mirror, false, ha.1, ha.2, h⟩

/-- Among eight choices of swap, reflection, and horizontal orientation, one
retains at least one eighth of the weighted relation. -/
theorem exists_radial_signed_chart_restriction (Xs Ys : Finset PlanePoint)
    (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hν : ∀ y ∈ Ys, 0 ≤ ν y)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y) (hsep : ∀ x ∈ Xs, ∀ y ∈ Ys, y ≠ x) :
    ∃ swap mirror neg, ∃ g : PlanePoint → PlanePoint → ℝ,
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ g x y ∧ g x y ≤ f x y ∧
        (0 < g x y → IsRadialUnitChartPair swap mirror neg x y)) ∧
      radialRelationMass Xs Ys μ ν f / 8 ≤ radialRelationMass Xs Ys μ ν g := by
  classical
  let I := Bool × Bool × Bool
  let keep (b : I) (x y : PlanePoint) :=
    if IsRadialUnitChartPair b.1 b.2.1 b.2.2 x y then f x y else 0
  let mass (b : I) := radialRelationMass Xs Ys μ ν (keep b)
  have hkeep (b : I) (x : PlanePoint) (hx : x ∈ Xs) (y : PlanePoint) (hy : y ∈ Ys) :
      0 ≤ keep b x y ∧ keep b x y ≤ f x y ∧
        (0 < keep b x y → IsRadialUnitChartPair b.1 b.2.1 b.2.2 x y) := by
    unfold keep
    split_ifs with h
    · exact ⟨hf x hx y hy, le_rfl, fun _ => h⟩
    · exact ⟨le_rfl, hf x hx y hy, fun hp => (lt_irrefl _ hp).elim⟩
  have hcover (x : PlanePoint) (hx : x ∈ Xs) (y : PlanePoint) (hy : y ∈ Ys) :
      f x y ≤ ∑ b : I, keep b x y := by
    obtain ⟨swap, mirror, neg, h⟩ := exists_radialUnitChartPair (hsep x hx y hy)
    have hsum := single_le_sum (s := (univ : Finset I))
      (fun b _ => (hkeep b x hx y hy).1) (mem_univ (swap, mirror, neg))
    simpa only [keep, h, ite_true] using hsum
  have htotal : radialRelationMass Xs Ys μ ν f ≤ ∑ b : I, mass b := by
    calc
      _ ≤ ∑ x ∈ Xs, ∑ y ∈ Ys, (μ x * ν y) * ∑ b : I, keep b x y :=
        sum_le_sum fun x hx => sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hcover x hx y hy) (mul_nonneg (hμ x hx) (hν y hy))
      _ = ∑ b : I, mass b := by
        simp only [mass, radialRelationMass, mul_sum]
        rw [sum_comm]
        calc
          (∑ y ∈ Ys, ∑ x ∈ Xs, ∑ b : I, (μ x * ν y) * keep b x y) =
              ∑ y ∈ Ys, ∑ b : I, ∑ x ∈ Xs, (μ x * ν y) * keep b x y :=
            sum_congr rfl fun _ _ => sum_comm
          _ = ∑ b : I, ∑ y ∈ Ys, ∑ x ∈ Xs, (μ x * ν y) * keep b x y := sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le (show (univ : Finset I).Nonempty from ⟨(false, false, false), mem_univ _⟩)
    (f := fun _ => radialRelationMass Xs Ys μ ν f / 8) (g := mass) (by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (univ : Finset I).card = 8 := by simp [I, Fintype.card_prod]
      rw [hcard]
      linarith only [htotal])
  exact ⟨b.1, b.2.1, b.2.2, keep b, hkeep b, hb⟩

/-- A separated pair of coarse cells and one signed slope chart retain at
least `c·d^4/4096` of the weighted relation. -/
theorem exists_radial_separated_signed_restriction {d c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hc : 0 < c) (Xs Ys : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
    (f : PlanePoint → PlanePoint → ℝ)
    (hX : ∀ x ∈ Xs, 0 ≤ μ x ∧ x ∈ oswUnitSq) (hY : ∀ y ∈ Ys, 0 ≤ ν y ∧ y ∈ oswUnitSq)
    (hμtotal : ∑ x ∈ Xs, μ x ≤ 1) (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1)
    (hMass : c ≤ radialRelationMass Xs Ys μ ν f)
    (hnear : ∀ x ∈ Xs, (∑ y ∈ Ys.filter (fun y => y ∈ Metric.ball x (4 * d)), ν y) ≤ c / 2) :
    ∃ X' ⊆ Xs, ∃ Y' ⊆ Ys, ∃ swap mirror neg, ∃ g : PlanePoint → PlanePoint → ℝ,
      (∀ x ∈ X', ∀ y ∈ Y', d ≤ ‖y - x‖ ∧ 0 ≤ g x y ∧ g x y ≤ f x y ∧
        (0 < g x y → IsRadialUnitChartPair swap mirror neg x y)) ∧
      c * d^4 / 4096 ≤ radialRelationMass X' Y' μ ν g := by
  obtain ⟨X', hX', Y', hY', f', hf', hblock⟩ := exists_radial_separated_cell_restriction
    hd hd₁ hc Xs Ys μ ν f hX hY hμtotal hf hMass hnear
  have hne (x : PlanePoint) (hx : x ∈ X') (y : PlanePoint) (hy : y ∈ Y') : y ≠ x := by
    intro he
    have hsep := (hf' x hx y hy).1
    simp only [he, sub_self, norm_zero] at hsep
    exact (not_le_of_gt hd) hsep
  obtain ⟨swap, mirror, neg, g, hg, hgain⟩ := exists_radial_signed_chart_restriction
    X' Y' μ ν f' (fun x hx => (hX x (hX' hx)).1) (fun y hy => (hY y (hY' hy)).1)
    (fun x hx y hy => (hf' x hx y hy).2.1) hne
  refine ⟨X', hX', Y', hY', swap, mirror, neg, g, ?_, ?_⟩
  · intro x hx y hy
    exact ⟨(hf' x hx y hy).1, (hg x hx y hy).1,
      (hg x hx y hy).2.1.trans (hf' x hx y hy).2.2, (hg x hx y hy).2.2⟩
  · calc
      c * d^4 / 4096 = (c * d^4 / 512) / 8 := by ring
      _ ≤ radialRelationMass X' Y' μ ν f' / 8 := div_le_div_of_nonneg_right hblock (by norm_num)
      _ ≤ radialRelationMass X' Y' μ ν g := hgain

end Kolmogorov.PointToSet
