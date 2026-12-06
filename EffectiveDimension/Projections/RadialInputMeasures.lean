/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DiscreteRadialProjectionAtScale
import EffectiveDimension.Projections.RadialMeasuredCells

/-!
# Occupied cells of bounded radial projection inputs

Csörnyei–Stull, arXiv:2508.18228v4, §2.1 and Theorem 5.3.
The equal-mass condition supplies a finite set of actual representatives.
Their ball masses obey the input counting estimate with the same constant.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A bounded planar set meets finitely many cells in the ambient grid. -/
theorem finite_radial_labels_of_bounded {P : Set PlanePoint} (hP : Bornology.IsBounded P)
    (n : ℕ) : (dyadicPointLabel n '' P).Finite := by
  obtain ⟨B,hB⟩ := hP.exists_norm_le
  let δ := FrostmanDyadic.side n
  let I := Finset.Icc ⌊-B/δ⌋ ⌊B/δ⌋
  refine ((I ×ˢ I).finite_toSet).subset ?_
  rintro _ ⟨p,hp,rfl⟩
  have h (j : Fin 2) : FrostmanDyadic.coord n p j ∈ I := by
    have hcoord : |p j| ≤ B := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p j).trans (hB p hp)
    have hh := abs_le.mp hcoord
    have hδ := (FrostmanDyadic.side_pos n).le
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hh.1 hδ),
        Int.floor_mono (div_le_div_of_nonneg_right hh.2 hδ)⟩
  exact Finset.mem_product.mpr ⟨h 0,h 1⟩

/-- Construct the measured cell family directly from the laws of the
printed statement. No measurability assumption on the point set is needed. -/
def RadialMeasuredCells.ofUniform {n : ℕ} {P : Set PlanePoint} {μ : Measure PlanePoint}
    (hP : Bornology.IsBounded P) (hne : P.Nonempty) (hμ : IsUniformOnRadialCells n P μ) :
    RadialMeasuredCells n P μ := by
  classical
  let hfin := finite_radial_labels_of_bounded hP n
  have hc : radialCellCount n P = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  refine ⟨hfin.toFinset,?_,fun x hx => hfin.mem_toFinset.mpr ⟨x,hx,rfl⟩,
    fun Q hQ => hfin.mem_toFinset.mp hQ,?_⟩
  · obtain ⟨p,hp⟩ := hne
    exact ⟨dyadicPointLabel n p,hfin.mem_toFinset.mpr ⟨p,hp,rfl⟩⟩
  · intro Q hQ
    rw [hμ.2 Q,ite_eq_left (hfin.mem_toFinset.mp hQ),hc]

open Classical in
/-- The representative law inherits all the ball inequalities in (5). -/
theorem RadialMeasuredCells.ball_bound {n : ℕ} {P : Set PlanePoint} {μ : Measure PlanePoint}
    (M : RadialMeasuredCells n P μ) {s C : ℝ} (hP : RadialCellNonconcentration n s C P)
    (v : PlanePoint) (r : ℝ) (hr : FrostmanDyadic.side n ≤ r) (hr₁ : r ≤ 1) :
    (∑ _x ∈ M.representatives.filter (fun x => x ∈ Metric.ball v r), M.weight) ≤ C*r^s := by
  classical
  have hlabels : (M.labels : Set DyadicCellAddress) = dyadicPointLabel n '' P := by
    ext Q
    exact ⟨fun h => M.meets Q h,fun ⟨p,hp,he⟩ => he ▸ M.covers p hp⟩
  have hball : (M.cellsInBall v r : Set DyadicCellAddress) =
      dyadicPointLabel n '' (P ∩ Metric.ball v r) := by
    ext Q
    change Q ∈ M.labels.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,p,hp,he⟩
      exact ⟨p,hp,he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨he ▸ M.covers p hp.1, p,hp,he⟩
  apply M.representative_ballMass_le
  simpa only [radialCellCount,← hlabels,← hball,Set.ncard_coe_finset] using
    hP.2.2 v r hr hr₁

end

end Kolmogorov.PointToSet
