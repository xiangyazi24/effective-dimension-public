/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DiscreteRadialSeparation
import EffectiveDimension.Projections.DiscreteRadialProjectionAtScale

/-!
# The scale and domain of the discrete radial projection assertion

Csörnyei–Stull, arXiv:2508.18228v4, §2.1 and Theorem 5.3. The
ambient dyadic grid counts both the input cells and the direction
cells. On the whole plane the assertion fails even with equal atomic
cell masses, full product mass and exponent one in the rectangle bound.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- If the representatives occupy distinct cells, their uniform atomic law
assigns each occupied cell exactly its required mass. -/
theorem isUniformOnRadialCells_representatives {n : ℕ} {X : Finset PlanePoint} (hne : X.Nonempty)
    (hcard : dyadicPointCount n X = X.card) : IsUniformOnRadialCells n X (dyadicRepresentativeMeasure X) := by
  classical
  refine ⟨dyadicRepresentativeMeasure_isProbability hne,?_⟩
  intro Q
  rw [dyadicRepresentativeMeasure_apply X (A := dyadicPointCell n Q)
    (FrostmanDyadic.measurableSet_cell n Q),
    radialCellCount_finset, hcard]
  have hinj : Set.InjOn (dyadicPointLabel n) X := Finset.card_image_iff.mp hcard
  by_cases hQ : Q ∈ dyadicPointLabel n '' (X : Set PlanePoint)
  · obtain ⟨p,hp,hpQ⟩ := hQ
    have hQ' : Q ∈ dyadicPointLabel n '' (X : Set PlanePoint) := ⟨p,hp,hpQ⟩
    have hf : (X.filter fun z => z ∈ dyadicPointCell n Q) = {p} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hz => hinj hz.1 hp (hz.2.trans hpQ.symm), fun h => h ▸ ⟨hp,hpQ⟩⟩
    rw [ite_eq_left hQ', dyadicRepresentativeCount, hf,
      Finset.card_singleton, Nat.cast_one, one_div]
  · have hf : (X.filter fun z => z ∈ dyadicPointCell n Q) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun z hz hl => hQ ⟨z,hz,hl⟩
    simp [hQ,dyadicRepresentativeCount,hf]

/-- Every positive dyadic depth contradicts the unnormalized
Theorem 5.3 when its output exponent is larger than its loss. -/
theorem not_discreteRadialProjectionAtScale_univ {n : ℕ} (hn : 0 < n) {η ε τ : ℝ}
    (hη : 0 ≤ η) (hετ : ε < τ) : ¬ DiscreteRadialProjectionAtScale univ n 1 1 1 1 ε η τ := by
  intro h
  obtain ⟨X,Y,_,hX,hY,hXc,hYc,_,_,hE,hprod,hstrip,hfail⟩ :=
    exists_dyadic_radial_separation_probability_counterexample n hn hη hετ
  obtain ⟨x,hx,W,hW,hNC⟩ := h X Y (subset_univ _) (subset_univ _)
    ((radialCellNonconcentration_finset ..).mpr hX) ((radialCellNonconcentration_finset ..).mpr hY)
    _ _ (isUniformOnRadialCells_representatives hX.1 hXc)
    (isUniformOnRadialCells_representatives hY.1 hYc) _ hE (by simp [hprod]) (by
      intro x a e l r he hr _ hxR
      refine (measure_mono (μ := dyadicRepresentativeMeasure Y)
        (show {y | (x,y) ∈ (X:Set PlanePoint) ×ˢ (Y:Set PlanePoint) ∧ y ∈ radialRectangle a e l r} ⊆
          {y | (x,y) ∈ (X:Set PlanePoint) ×ˢ (Y:Set PlanePoint) ∧ |planeCross (y-x) e| ≤ r}
          from fun y hy => ⟨hy.1,radialRectangle_subset_strip hxR hy.2⟩)).trans ?_
      simpa only [Real.rpow_one] using hstrip x e he r hr)
  obtain ⟨S,hS,hbad⟩ := hfail x hx W (hW.trans (Set.image_mono Set.sdiff_subset))
  rw [← hS] at hNC
  exact hbad ((radialCellNonconcentration_finset ..).mp hNC)

/-- No fixed constant in the printed `O(ε)` restores the whole-plane
assertion. The examples work at every positive depth and every choice of η. -/
theorem not_discreteRadialProjection_global_loss {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η > (0:ℝ), ∀ n : ℕ, 0 < n →
      ¬ DiscreteRadialProjectionAtScale univ n 1 1 1 1 ε η (1-C*ε) := by
  let ε := (2*(C+1))⁻¹
  have hp : 0 < 2*(C+1) := by linarith
  have hmul : 2*(C+1)*ε = 1 := mul_inv_cancel₀ hp.ne'
  exact ⟨ε, inv_pos.mpr hp, fun _ hη _ hn => not_discreteRadialProjectionAtScale_univ hn hη.le
    (by linarith only [hmul])⟩

end

end Kolmogorov.PointToSet
