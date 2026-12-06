/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.AnalyticCompactFrostman
import EffectiveDimension.Distance.PinnedFrostmanRetention
import EffectiveDimension.Distance.PinnedMeasureGridOracle
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-! # Compact Frostman pieces and a common oracle for weakly regular pins -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal NNReal Computability

/-- Inputs to the radial selection step: compact pin and target sets carrying
Frostman measures at independently chosen exponents, with a common oracle
giving a pin dimension window, target effective compactness, and target
information retention relative to every pin. -/
structure FiedlerStullWeakPinPieces
    (X Y : Set PlanePoint) (tX tY : ℝ≥0) where
  /-- The compact set of candidate pins. -/
  pins : Set PlanePoint
  /-- The compact piece of the target set. -/
  targets : Set PlanePoint
  /-- Every candidate pin is in the original pin set. -/
  pins_subset : pins ⊆ X
  /-- The compact target piece is in the original target set. -/
  targets_subset : targets ⊆ Y
  /-- Compactness of the pin piece. -/
  pins_compact : IsCompact pins
  /-- Compactness of the target piece. -/
  targets_compact : IsCompact targets
  /-- A Frostman witness at the chosen pin exponent. -/
  pinWitness : FrostmanMeasureWitness pins tX
  /-- A Frostman witness at the chosen target exponent. -/
  targetWitness : FrostmanMeasureWitness targets tY
  /-- The common effective compactness, packing, and retention oracle. -/
  oracle : Set ℕ
  /-- The compact target piece admits cover requests in the common oracle. -/
  targets_effective : EffectivelyCompactIn 2 oracle targets
  /-- Almost every candidate pin has effective dimensions in the stated window. -/
  pinWindow : ∀ᵐ x ∂pinWitness.measure, x ∈ pins ∧
    (tX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) oracle x).1 ∧
    (staticPointDimensions (euclideanPresentation 2) oracle x).2 ≤ metricPackingDimension X
  /-- For each pin, almost every target has the lower dimension and retention bounds. -/
  targetInformation : ∀ x : PlanePoint, ∀ᵐ y ∂targetWitness.measure,
    y ∈ targets ∧
    (tY : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) oracle y).1 ∧
    PinnedConditionC4 oracle x y

/-- The effective dimension gap of almost every pin is bounded by the gap
between the pin-set packing dimension and the chosen pin Frostman exponent. -/
theorem FiedlerStullWeakPinPieces.ae_pin_gap
    {X Y : Set PlanePoint} {tX tY : ℝ≥0}
    (P : FiedlerStullWeakPinPieces X Y tX tY) :
    ∀ᵐ x ∂P.pinWitness.measure,
      (staticPointDimensions (euclideanPresentation 2) P.oracle x).2 -
        (staticPointDimensions (euclideanPresentation 2) P.oracle x).1 ≤
      metricPackingDimension X - (tX : ℝ≥0∞) := by
  filter_upwards [P.pinWindow] with x hx
  exact tsub_le_tsub hx.2.2 hx.2.1

/-- Analytic pin and target sets admit compact Frostman pieces at any two
positive subcritical exponents, together with the common oracle used before
radial selection. Weak regularity is not needed for this construction;
it makes the pin dimension window narrow by letting the pin exponent
approach the pin-set Hausdorff dimension. -/
theorem exists_fiedlerStullWeakPinPieces
    {X Y : Set PlanePoint} (hX : AnalyticSet X) (hY : AnalyticSet Y)
    {tX tY : ℝ≥0} (tXpos : 0 < tX) (tYpos : 0 < tY)
    (hXt : (tX : ℝ≥0∞) < dimH X) (hYt : (tY : ℝ≥0∞) < dimH Y) :
    Nonempty (FiedlerStullWeakPinPieces X Y tX tY) := by
  obtain ⟨K, hKX, hK, _, ⟨μ⟩⟩ := exists_compact_frostman_of_analytic hX tXpos hXt
  obtain ⟨L, hLY, hL, _, ⟨ν⟩⟩ := exists_compact_frostman_of_analytic hY tYpos hYt
  obtain ⟨P, hP⟩ := packingAchievingOracle (euclideanPresentation 2) X
  obtain ⟨Q, hQ⟩ := isCompact_exists_effectivelyCompactIn hL
  let _ : IsFiniteMeasure ν.measure := ν.finite
  obtain ⟨B, hBj, hB⟩ :=
    pinnedFiniteMeasureRetention_of_probabilityMeasure pinnedProbabilityMeasureRetention
      ν.measure (oracleJoin P Q)
  have hPB : charOracle P ≤ᵀ charOracle B := (oracle_joins P Q).trans hBj
  have hQB : charOracle Q ≤ᵀ charOracle B := (oracle_joins_right P Q).trans hBj
  have hpack := packingAchievingOracle_stable (euclideanPresentation 2) X P B hP hPB
  refine ⟨⟨K,L,hKX,hLY,hK,hL,μ,ν,B,hQ.monoOracle hQB,?_,?_⟩⟩
  · have hmem : ∀ᵐ x ∂μ.measure, x ∈ K := ae_iff.mpr μ.supported
    have hlow : ∀ᵐ x ∂μ.measure, PinnedConditionC3 (tX : ℝ) B x :=
      pinnedConditionC3_ae_of_frostman μ.growth (by simp) B
    filter_upwards [hmem,hlow] with x hx hl
    refine ⟨hx, ?_, (le_iSup_of_le x (le_iSup (fun _ : x ∈ X => _) (hKX hx))).trans hpack⟩
    simpa [PinnedConditionC3] using hl
  · intro x
    have hmem : ∀ᵐ y ∂ν.measure, y ∈ L := ae_iff.mpr ν.supported
    have hlow : ∀ᵐ y ∂ν.measure, PinnedConditionC3 (tY : ℝ) B y :=
      pinnedConditionC3_ae_of_frostman ν.growth (by simp) B
    filter_upwards [hmem,hlow,hB x] with y hy hl hr
    exact ⟨hy, by simpa [PinnedConditionC3] using hl, hr⟩


/-- Under weak regularity, one can choose the pin Frostman exponent above a
prescribed threshold and make the effective dimension gap smaller than any
positive tolerance. The target exponent is independent of this choice. -/
theorem exists_fiedlerStullWeakPinPieces_small_gap
    {X Y : Set PlanePoint} (hX : AnalyticSet X) (hY : AnalyticSet Y)
    (hreg : metricPackingDimension X = dimH X) {a δ : ℝ≥0∞}
    (ha : a < dimH X) (hδ : 0 < δ)
    {tY : ℝ≥0} (hYpos : 0 < tY) (hYt : (tY : ℝ≥0∞) < dimH Y) :
    ∃ (tX : ℝ≥0) (P : FiedlerStullWeakPinPieces X Y tX tY),
      a < (tX : ℝ≥0∞) ∧ (tX : ℝ≥0∞) < dimH X ∧
      ∀ᵐ x ∂P.pinWitness.measure,
        (staticPointDimensions (euclideanPresentation 2) P.oracle x).2 -
          (staticPointDimensions (euclideanPresentation 2) P.oracle x).1 < δ := by
  have hfin : dimH X < ⊤ := by
    refine (dimH_mono (Set.subset_univ X)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank]
    exact ENNReal.natCast_lt_top _
  have hsub : dimH X - δ < dimH X :=
    ENNReal.sub_lt_self hfin.ne (bot_le.trans_lt ha).ne' hδ.ne'
  obtain ⟨b, hb, hbd⟩ := exists_between (max_lt ha hsub)
  have hbfin : b ≠ ⊤ := (hbd.trans hfin).ne
  have hbc := ENNReal.coe_toNNReal hbfin
  have hbpos : 0 < b.toNNReal :=
    ENNReal.toNNReal_pos ((bot_le : 0 ≤ max a (dimH X - δ)).trans_lt hb).ne' hbfin
  obtain ⟨P⟩ := exists_fiedlerStullWeakPinPieces hX hY hbpos hYpos
    (hbc.symm ▸ hbd) hYt
  refine ⟨b.toNNReal, P, ?_, ?_, ?_⟩
  · exact hbc.symm ▸ (le_max_left _ _).trans_lt hb
  · exact hbc.symm ▸ hbd
  have hsmall : dimH X - b < δ := by
    by_cases hδd : δ ≤ dimH X
    · have hδfin : δ ≠ ⊤ := (hδd.trans_lt hfin).ne
      have hc := (ENNReal.sub_lt_iff_lt_right hδfin hδd).mp
        ((le_max_right _ _).trans_lt hb)
      exact ENNReal.sub_lt_of_lt_add hbd.le (by simpa [add_comm] using hc)
    · exact (tsub_le_self : dimH X - b ≤ dimH X).trans_lt (lt_of_not_ge hδd)
  filter_upwards [P.ae_pin_gap] with x hx
  exact hx.trans_lt (by simpa only [hreg, hbc] using hsmall)

end Kolmogorov.PointToSet
