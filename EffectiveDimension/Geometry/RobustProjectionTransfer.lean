/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionIndex
import EffectiveDimension.Geometry.RobustProjectionEnergy

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: Lemma 2.7 pulled back to the plane

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. Lemma 2.7
(repaired, `exists_cell_piece`) is applied to the projection `L_♯ μ_P` of the normalised measure on a cell set
under a linear form `L`. Its output `S` (a union of `δ`-cells of the line with Lebesgue non-concentration)
is pulled back to the squares `meetCells δ L S P` whose image meets `S`: these keep a fraction
`≥ 1/(4J)` of the squares (`J = bandCount δ R`), and `|S| ≤ 2 N_δ(L(E))` because every cell of `S` carries
mass, hence meets `L(E)`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

theorem cellMeasure_cellUnion2 (hδ : 0 < δ) {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P) (hP : P.Nonempty) :
    cellMeasure δ P (cellUnion2 δ Q) = ENNReal.ofReal (Q.card / P.card) := by
  rw [cellMeasure_apply, inter_eq_left.2 (cellUnion2_mono hQP), volume_cellUnion2 hδ,
    volume_cellUnion2 hδ]
  have hp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- Cells meeting a set: at most twice its `δ`-cell count. -/
theorem card_le_two_mul_deltaCount (hδ : 0 < δ) {S : Finset ℤ} {X : Set ℝ}
    (hX : (deltaCells δ X).Finite) (h : ∀ k ∈ S, ∃ u ∈ X, u ∈ cellIcc δ k) :
    (S.card : ℝ) ≤ 2 * deltaCount δ X := by
  classical
  choose! u huX huk using h
  set f : ℤ → ℤ := fun k => ⌊u k / δ⌋
  have hf : ∀ k ∈ S, f k = k ∨ f k = k + 1 := by
    intro k hk
    have h1 := huk k hk
    simp only [cellIcc, mem_Icc] at h1
    have a1 : (k : ℝ) ≤ u k / δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : u k / δ ≤ k + 1 := by rw [div_le_iff₀ hδ]; linarith
    have b1 : k ≤ f k := Int.le_floor.2 a1
    have b2 : f k ≤ k + 1 := by
      have : f k < k + 1 + 1 := Int.floor_lt.2 (by push_cast; linarith)
      omega
    omega
  have hfib : ∀ i ∈ S.image f, (S.filter fun k => f k = i).card ≤ 2 := by
    intro i _
    calc (S.filter fun k => f k = i).card ≤ ({i, i - 1} : Finset ℤ).card := by
          apply Finset.card_le_card
          intro k hk
          obtain ⟨hkS, hki⟩ := Finset.mem_filter.1 hk
          rcases hf k hkS with h | h <;> simp <;> omega
      _ ≤ 2 := Finset.card_le_two
  have h1 := Finset.card_le_mul_card_image S 2 hfib
  have h2 : (S.image f).card ≤ deltaCount δ X := by
    unfold deltaCount
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ hX
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨u k, huX k hk, rfl⟩
  have : S.card ≤ 2 * deltaCount δ X := h1.trans (by omega)
  exact_mod_cast this

/-- **One application of Lemma 2.7 in the plane.** -/
theorem exists_line_piece (hδ : 0 < δ) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (c : ℝ × ℝ)
    {s K R : ℝ} (hs : 0 < s) (hK : 0 < K)
    (hE : metricEnergy ((cellMeasure δ P).map (linForm c)) s ≤ ENNReal.ofReal K)
    (hR : ∀ z ∈ cellUnion2 δ P, |linForm c z| ≤ R) :
    ∃ S : Finset ℤ, S.Nonempty ∧
      (S.card : ℝ) ≤ 2 * deltaCount δ (linForm c '' cellUnion2 δ P) ∧
      (P.card : ℝ) ≤ 4 * bandCount δ R * (meetCells δ (linForm c) S P).card ∧
      ∀ y ∈ cellUnion δ S, ∀ r : ℝ, δ / 2 ≤ r →
        volume (cellUnion δ S ∩ ball y r) ≤
          ENNReal.ofReal (8 * bandCount δ R * goodBallConst s K * 5 ^ (s / 2) * r ^ (s / 2)) *
            volume (cellUnion δ S) := by
  have hprob := isProbabilityMeasure_cellMeasure' hδ hP
  have hm : Measurable (linForm c) := (continuous_linForm c).measurable
  have hprob' : IsProbabilityMeasure ((cellMeasure δ P).map (linForm c)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hprob
  have hsupp : ((cellMeasure δ P).map (linForm c)) (Icc (-R) R)ᶜ = 0 := by
    rw [Measure.map_apply hm measurableSet_Icc.compl]
    refine measure_mono_null ?_ (cellMeasure_compl δ P)
    intro z hz hzP
    exact hz (abs_le.1 (hR z hzP))
  obtain ⟨S, hSne, hpos, hmass, hnc⟩ := exists_cell_piece _ hs hK hE hδ hsupp
  refine ⟨S, hSne, ?_, ?_, hnc⟩
  · have hK' : IsCompact (linForm c '' cellUnion2 δ P) :=
      (isCompact_cellUnion2 δ P).image (continuous_linForm c)
    refine card_le_two_mul_deltaCount hδ (deltaCells_finite_of_bounded hδ hK'.isBounded) ?_
    intro k hk
    have h := hpos k hk
    have hmeas : MeasurableSet (cellIcc δ k) := measurableSet_Icc
    rw [Measure.map_apply hm hmeas] at h
    by_contra hcon
    push Not at hcon
    have : linForm c ⁻¹' cellIcc δ k ⊆ (cellUnion2 δ P)ᶜ := fun z hz hzP =>
      hcon _ ⟨z, hzP, rfl⟩ hz
    exact absurd (measure_mono_null this (cellMeasure_compl δ P)) h.ne'
  · have hsub : linForm c ⁻¹' cellUnion δ S ⊆
        cellUnion2 δ (meetCells δ (linForm c) S P) ∪ (cellUnion2 δ P)ᶜ := by
      intro z hz
      by_cases hzP : z ∈ cellUnion2 δ P
      · exact Or.inl (preimage_inter_subset_meetCells _ S P ⟨hz, hzP⟩)
      · exact Or.inr hzP
    have h1 : ENNReal.ofReal (1 / (4 * bandCount δ R)) ≤
        ENNReal.ofReal ((meetCells δ (linForm c) S P).card / P.card) := by
      calc ENNReal.ofReal (1 / (4 * bandCount δ R))
          ≤ ((cellMeasure δ P).map (linForm c)) (cellUnion δ S) := hmass
        _ = cellMeasure δ P (linForm c ⁻¹' cellUnion δ S) :=
            Measure.map_apply hm (isCompact_cellUnion δ S).measurableSet
        _ ≤ cellMeasure δ P (cellUnion2 δ (meetCells δ (linForm c) S P)) +
              cellMeasure δ P (cellUnion2 δ P)ᶜ := (measure_mono hsub).trans (measure_union_le _ _)
        _ = _ := by rw [cellMeasure_compl, add_zero,
              cellMeasure_cellUnion2 hδ (meetCells_subset _ _ _ _) hP]
    have hp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    have hJ : (0 : ℝ) < bandCount δ R := by
      have : 0 < bandCount δ R := Nat.succ_pos _
      exact_mod_cast this
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    rw [div_le_div_iff₀ (by positivity) hp] at h2
    linarith

end Kolmogorov.PointToSet
