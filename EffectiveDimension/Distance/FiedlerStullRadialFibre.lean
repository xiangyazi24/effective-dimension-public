/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullWeakPinPieces
import EffectiveDimension.Distance.PinnedRadialMeasure
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import Mathlib.MeasureTheory.Measure.Prod

/-! # Effective directions in positive Frostman fibres
Fiedler–Stull, arXiv:2408.00889v2, Lemma 33 and Theorem 40.
This module takes the thin-tube radial estimate as an input.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal NNReal

/-- A Frostman radial pushforward rules out low effective dimensions for
almost every target, relative to the exact pin oracle joined with the base
oracle. The low-dimension sublevel need not be proved measurable:
take a zero-mass measurable hull before pulling it back. Fiedler–Stull,
arXiv:2408.00889v2, Lemma 33. -/
theorem ae_radialDirection_dimension_gt_of_frostman
    {ν : Measure PlanePoint} (A : Set ℕ) (x : PlanePoint)
    {σ : ℝ≥0∞} {τ : ℝ≥0} {C : ℝ} (hστ : σ < (τ : ℝ≥0∞))
    (hf : FrostmanBallBound (radialPushforward ν x) τ C) :
    ∀ᵐ y ∂ν, σ < (staticPointDimensions (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y)).1 := by
  let B := oracleJoin A (pointOracle x)
  let S : Set PlanePoint :=
    {e | (staticPointDimensions (euclideanPresentation 2) B e).1 ≤ σ}
  have hHD : dimH S ≤ σ :=
    (hausdorffLeSupPointDimension (euclideanPresentation 2) S B).trans
      (iSup_le fun e => iSup_le fun he => he)
  let μ := radialPushforward ν x
  have hS : μ S = 0 := hf.measure_zero_of_dimH_lt (hHD.trans_lt hστ)
  let U := toMeasurable μ S
  have hUn : μ U = 0 := by simpa only [U, measure_toMeasurable] using hS
  have hUp : ν (pinnedRadialDirection x ⁻¹' U) = 0 := by
    rw [← radialPushforward_apply (measurableSet_toMeasurable μ S)]
    exact hUn
  have hae : ∀ᵐ y ∂ν, y ∉ pinnedRadialDirection x ⁻¹' U :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hUp)
  filter_upwards [hae] with y hy
  exact lt_of_not_ge (fun h => hy (subset_toMeasurable μ S h))

/-- A positive-mass measurable fibre with Frostman radial pushforward supplies
a target that satisfies any prescribed original-measure almost-everywhere
information properties and also has direction above the subcritical exponent.
Fiedler–Stull, arXiv:2408.00889v2, Lemma 33. -/
theorem exists_target_in_radialFrostman_fibre
    {ν : Measure PlanePoint} (A : Set ℕ) (x : PlanePoint)
    (G : Set PlanePoint) (hG : 0 < ν G)
    {σ : ℝ≥0∞} {τ : ℝ≥0} {C : ℝ} (hστ : σ < (τ : ℝ≥0∞))
    (hf : FrostmanBallBound (radialPushforward (ν.restrict G) x) τ C)
    {Good : PlanePoint → Prop} (hGood : ∀ᵐ y ∂ν, Good y) :
    ∃ y ∈ G, Good y ∧ σ < (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y)).1 := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae hG.ne' ?_
  filter_upwards [ae_restrict_of_ae hGood,
    ae_radialDirection_dimension_gt_of_frostman A x hστ hf] with y hy hd
  exact ⟨hy, hd⟩

/-- Given positive pin mass with positive Frostman radial fibres, the common
oracle of the compact pieces gives one actual pin/target pair with the
near-regular pin window, target dimension, noninterference and directional
dimension. The radial-fibre existence itself is not asserted here.
Fiedler–Stull, arXiv:2408.00889v2, Lemma 33 and Theorem 40. -/
theorem FiedlerStullWeakPinPieces.exists_pair_of_radialFrostman_fibres
    {X Y : Set PlanePoint} {tX tY : ℝ≥0}
    (P : FiedlerStullWeakPinPieces X Y tX tY)
    {σ : ℝ≥0∞} {τ : ℝ≥0} (hστ : σ < (τ : ℝ≥0∞))
    (F : Set PlanePoint) (hF : 0 < P.pinWitness.measure F)
    (hf : ∀ x ∈ F, ∃ (G : Set PlanePoint) (C : ℝ),
      0 < P.targetWitness.measure G ∧
      FrostmanBallBound (radialPushforward (P.targetWitness.measure.restrict G) x) τ C) :
    ∃ x ∈ P.pins, ∃ y ∈ P.targets,
      x ≠ y ∧
      (tX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) P.oracle x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) P.oracle x).2 ≤ metricPackingDimension X ∧
      (tY : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) P.oracle y).1 ∧
      PinnedConditionC4 P.oracle x y ∧
      σ < (staticPointDimensions (euclideanPresentation 2)
        (oracleJoin P.oracle (pointOracle x)) (pinnedRadialDirection x y)).1 := by
  obtain ⟨x,hx,hxp,hxl,hxu⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hF.ne' (ae_restrict_of_ae P.pinWindow)
  obtain ⟨G,C,hG,hfG⟩ := hf x hx
  have hneq : ∀ᵐ y ∂P.targetWitness.measure, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using P.targetWitness.measure_singleton_eq_zero x
  have hgood := (hneq.and (P.targetInformation x))
  obtain ⟨y,_,⟨hne,hyp,hyl,hyi⟩,he⟩ :=
    exists_target_in_radialFrostman_fibre P.oracle x G hG hστ hfG hgood
  exact ⟨x,hxp,y,hyp,hne,hxl,hxu,hyl,hyi,he⟩

/-- The compact target piece provides the bounded-distance hypothesis for
converting a tube estimate on its restricted fibre to a radial Frostman
bound. Together with pair selection, this is the Fubini-fibre endpoint
after the geometric thin-tube input of Fiedler–Stull, arXiv:2408.00889v2,
Lemma 33 and Theorem 40. -/
theorem FiedlerStullWeakPinPieces.radialFrostman_of_tube
    {X Y : Set PlanePoint} {tX tY : ℝ≥0} (P : FiedlerStullWeakPinPieces X Y tX tY)
    (x : PlanePoint) (G : Set PlanePoint) {τ : ℝ≥0} {C : ℝ}
    (hτ : 0 < τ) (hC : 0 < C)
    (htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (P.targetWitness.measure.restrict G) (pinLineTube x e q) ≤
        ENNReal.ofReal (C * q ^ (τ : ℝ))) :
    ∃ C' : ℝ, FrostmanBallBound
      (radialPushforward (P.targetWitness.measure.restrict G) x) τ C' := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp
    P.targets_compact.isBounded
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hmem : ∀ᵐ y ∂P.targetWitness.measure, y ∈ P.targets :=
    ae_iff.mpr P.targetWitness.supported
  have hneq : ∀ᵐ y ∂P.targetWitness.measure, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using P.targetWitness.measure_singleton_eq_zero x
  have hbound : ∀ᵐ y ∂P.targetWitness.measure.restrict G, x ≠ y ∧ dist y x ≤ max 1 M := by
    apply ae_restrict_of_ae
    filter_upwards [hmem,hneq] with y hy hne
    exact ⟨hne, (Metric.mem_closedBall.mp (hM hy)).trans (le_max_right _ _)⟩
  exact ⟨_, radialPushforward_frostman_of_pinLineTube _ x hτ hC hMpos hbound htube⟩

/-- A measurable relation of positive product measure has positive pin
measure of fibres of positive target measure. This is the Fubini step
in Fiedler–Stull, arXiv:2408.00889v2, Lemma 33. -/
theorem pin_fibreMass_pos_of_prod_pos
    (μ ν : Measure PlanePoint) [SFinite ν]
    (G : Set (PlanePoint × PlanePoint)) (hG : MeasurableSet G)
    (hm : 0 < μ.prod ν G) :
    0 < μ {x | 0 < ν (Prod.mk x ⁻¹' G)} := by
  by_contra! hn
  have hz := le_antisymm hn zero_le
  have hae : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' G) = 0 := by
    have h : ∀ᵐ x ∂μ, ¬ 0 < ν (Prod.mk x ⁻¹' G) :=
      ae_iff.mpr (by simpa only [not_not] using hz)
    filter_upwards [h] with x hx
    exact le_antisymm (le_of_not_gt hx) zero_le
  rw [Measure.prod_apply hG, lintegral_congr_ae hae, lintegral_zero] at hm
  exact (lt_irrefl _ hm)

/-- A positive product relation with the tube bound on its sections supplies
a pin and target with the effective conditions of Lemma 33. This theorem is
the reduction from a thin-tube input, not a claim that the input always exists.
Fiedler–Stull, arXiv:2408.00889v2, Lemma 33 and Theorem 40. -/
theorem FiedlerStullWeakPinPieces.exists_pair_of_thinTubes
    {X Y : Set PlanePoint} {tX tY : ℝ≥0} (P : FiedlerStullWeakPinPieces X Y tX tY)
    {σ : ℝ≥0∞} {τ : ℝ≥0} {C : ℝ}
    (hστ : σ < (τ : ℝ≥0∞)) (hC : 0 < C)
    (G : Set (PlanePoint × PlanePoint)) (hG : MeasurableSet G)
    (hsub : G ⊆ P.pins ×ˢ P.targets)
    (hm : 0 < P.pinWitness.measure.prod P.targetWitness.measure G)
    (htube : ∀ x ∈ P.pins, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (P.targetWitness.measure.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e q) ≤
        ENNReal.ofReal (C * q ^ (τ : ℝ))) :
    ∃ x ∈ P.pins, ∃ y ∈ P.targets,
      x ≠ y ∧
      (tX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) P.oracle x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) P.oracle x).2 ≤ metricPackingDimension X ∧
      (tY : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) P.oracle y).1 ∧
      PinnedConditionC4 P.oracle x y ∧
      σ < (staticPointDimensions (euclideanPresentation 2)
        (oracleJoin P.oracle (pointOracle x)) (pinnedRadialDirection x y)).1 := by
  let _ : IsFiniteMeasure P.targetWitness.measure := P.targetWitness.finite
  have hτ : 0 < τ := by
    by_contra! h
    have h0 : τ = 0 := le_antisymm h zero_le
    simp [h0] at hστ
  let F : Set PlanePoint := {x | 0 < P.targetWitness.measure (Prod.mk x ⁻¹' G)}
  have hF : 0 < P.pinWitness.measure F :=
    pin_fibreMass_pos_of_prod_pos _ _ G hG hm
  apply P.exists_pair_of_radialFrostman_fibres hστ F hF
  intro x hx
  have hxG : 0 < P.targetWitness.measure (Prod.mk x ⁻¹' G) := hx
  have hxpin : x ∈ P.pins := by
    obtain ⟨y,hy⟩ := MeasureTheory.nonempty_of_measure_ne_zero hxG.ne'
    exact (hsub hy).1
  obtain ⟨C',hfr⟩ := P.radialFrostman_of_tube x (Prod.mk x ⁻¹' G) hτ hC
    (htube x hxpin)
  exact ⟨_, C', hxG, hfr⟩

end Kolmogorov.PointToSet
