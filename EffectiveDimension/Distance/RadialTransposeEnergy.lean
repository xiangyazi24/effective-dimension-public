/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialCollisionEnergy
import EffectiveDimension.Distance.RadialPotentialCutoff

/-! # Transposing a radial energy estimate through a measurable relation -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

private noncomputable def transposeKernel (β : ℝ) (x y z : PlanePoint) : ℝ≥0∞ :=
  (ENNReal.ofReal (dist (pinnedRadialDirection x y) (pinnedRadialDirection x z)))^(-β)

private theorem transposeKernel_right_measurable (β : ℝ) :
    Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) =>
      transposeKernel β p.1 p.2.1 p.2.2) := by
  have hy := joint_radialDirection_measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) => (p.1,p.2.1)))
  have hz := joint_radialDirection_measurable.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) => (p.1,p.2.2)))
  exact (hy.dist hz).ennreal_ofReal.pow_const (-β)

private theorem transposeKernel_tonelli
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → Y → ℝ≥0∞)
    (hL : Measurable (fun p : (X × Y) × Y => K p.1.1 p.1.2 p.2))
    (hR : Measurable (fun p : X × (Y × Y) => K p.1 p.2.1 p.2.2)) :
    (∫⁻ p : X × Y, ∫⁻ z, K p.1 p.2 z ∂ν ∂(μ.prod ν)) =
      ∫⁻ yz : Y × Y, ∫⁻ x, K x yz.1 yz.2 ∂μ ∂(ν.prod ν) := by
  have hP : Measurable (fun p : X × Y => ∫⁻ z, K p.1 p.2 z ∂ν) :=
    hL.lintegral_prod_right'
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, K x y z ∂ν ∂ν ∂μ := lintegral_prod _ hP.aemeasurable
    _ = ∫⁻ x, ∫⁻ yz : Y × Y, K x yz.1 yz.2 ∂(ν.prod ν) ∂μ := by
      apply lintegral_congr
      intro x
      have hm : Measurable (fun yz : Y × Y => K x yz.1 yz.2) :=
        hR.comp (measurable_prodMk_left (x := x))
      exact (lintegral_prod _ hm.aemeasurable).symm
    _ = _ := lintegral_lintegral_swap (f := fun (x : X) (yz : Y × Y) => K x yz.1 yz.2) hR.aemeasurable

private theorem transposeKernel_left_measurable (β : ℝ) :
    Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint =>
      transposeKernel β p.1.1 p.1.2 p.2) := by
  have hy := joint_radialDirection_measurable.comp
    (measurable_fst : Measurable (Prod.fst : (PlanePoint × PlanePoint) × PlanePoint → _))
  have hz := joint_radialDirection_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint => (p.1.1,p.2)))
  exact (hy.dist hz).ennreal_ofReal.pow_const (-β)

private theorem transposeFibre_tonelli (μ ν : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (β : ℝ)
    {S : Set (PlanePoint × PlanePoint)} (hS : MeasurableSet S) :
    (∫⁻ p : PlanePoint × PlanePoint, radialSeedPotential ν β p.1 p.2 ∂(μ.prod ν).restrict S) =
      ∫⁻ yz : PlanePoint × PlanePoint, ∫⁻ x, transposeKernel β x yz.1 yz.2
        ∂μ.restrict ((fun x => (x, yz.1)) ⁻¹' S) ∂(ν.prod ν) := by
  rw [← lintegral_indicator hS]
  let K (x y z : PlanePoint) := S.indicator (fun _ => transposeKernel β x y z) (x,y)
  have hkL : Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint => K p.1.1 p.1.2 p.2) :=
    transposeKernel_left_measurable β |>.indicator (hS.preimage measurable_fst)
  have hkR : Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) => K p.1 p.2.1 p.2.2) :=
    transposeKernel_right_measurable β |>.indicator
      (hS.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  calc
    _ = ∫⁻ p : PlanePoint × PlanePoint, ∫⁻ z, K p.1 p.2 z ∂ν ∂(μ.prod ν) := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ S <;> simp [K, hp, radialSeedPotential, transposeKernel]
    _ = ∫⁻ yz : PlanePoint × PlanePoint, ∫⁻ x, K x yz.1 yz.2 ∂μ ∂(ν.prod ν) :=
      transposeKernel_tonelli μ ν K hkL hkR
    _ = _ := by
      apply lintegral_congr
      intro yz
      rw [← lintegral_indicator (hS.preimage (measurable_prodMk_right (y := yz.1)))]
      rfl

/-- A reverse secant tube bound on the pin fibres of a Borel relation, together
with finite target secant energy, bounds the average forward angular potential
restricted to that relation. The potential itself integrates the full target
measure. This is the secant-energy transposition of reverse thin tubes. -/
theorem radialSeedPotential_restrict_finite_of_reverseTube
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {L C α β : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hβ : 0 < β) (hβα : β < α)
    {S : Set (PlanePoint × PlanePoint)} (hS : MeasurableSet S)
    (hPair : ∀ᵐ yz : PlanePoint × PlanePoint ∂(ν.prod ν),
      yz.1 ≠ yz.2 ∧ (∀ᵐ x ∂μ,
        (x ≠ yz.1 ∧ x ≠ yz.2) ∧ (dist yz.1 x ≤ L ∧ dist yz.2 x ≤ L)) ∧
      ∀ r : ℝ, 0 < r →
        (μ.restrict ((fun x => (x, yz.1)) ⁻¹' S))
          (pinLineTube yz.1 (pinnedRadialDirection yz.1 yz.2) r) ≤ ENNReal.ofReal (C*r^α))
    (hνenergy : (∫⁻ yz : PlanePoint × PlanePoint,
      (ENNReal.ofReal (dist yz.2 yz.1))^(-β) ∂(ν.prod ν)) < ⊤) :
    (∫⁻ p : PlanePoint × PlanePoint,
      radialSeedPotential ν β p.1 p.2 ∂(μ.prod ν).restrict S) < ⊤ := by
  let D := (ENNReal.ofReal C * ENNReal.ofReal ((1/2 : ℝ)^(-β))) *
      (1-ENNReal.ofReal ((1/2 : ℝ)^(α-β)))⁻¹
  let B := μ univ + D
  have hB : B < ⊤ := (radialCollision_angularEnergyBound μ hL hC hβ hβα).1
  let F := ENNReal.ofReal ((L*L)^β) * B
  have hF : F < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB
  have hUpper : ∀ᵐ yz : PlanePoint × PlanePoint ∂(ν.prod ν),
      (∫⁻ x, transposeKernel β x yz.1 yz.2
        ∂μ.restrict ((fun x => (x, yz.1)) ⁻¹' S)) ≤
        F * (ENNReal.ofReal (dist yz.2 yz.1))^(-β) := by
    filter_upwards [hPair] with yz hy
    let ρ := μ.restrict ((fun x => (x, yz.1)) ⁻¹' S)
    have hYa : ∀ᵐ x ∂ρ, (x ≠ yz.1 ∧ x ≠ yz.2) ∧ (dist yz.1 x ≤ L ∧ dist yz.2 x ≤ L) :=
      ae_restrict_of_ae hy.2.1
    have hPin := (radialCollision_angularEnergyBound ρ hL hC hβ hβα).2
      yz.1 yz.2 hy.1 hYa hy.2.2
    have hBρ : ρ univ + D ≤ B := add_le_add (Measure.restrict_le_self _) le_rfl
    have hz : 0 < dist yz.2 yz.1 := dist_pos.mpr hy.1.symm
    have hL2 : 0 < L*L := mul_pos hL hL
    refine hPin.trans ((mul_le_mul' le_rfl hBρ).trans_eq ?_)
    have heq : ((dist yz.2 yz.1)/(L*L))^(-β) =
        (L*L)^β * (dist yz.2 yz.1)^(-β) := by
      rw [Real.div_rpow hz.le hL2.le, Real.rpow_neg hL2.le, div_inv_eq_mul, mul_comm]
    rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg hL2.le _), ← ENNReal.ofReal_rpow_of_pos hz]
    change (ENNReal.ofReal ((L*L)^β) * (ENNReal.ofReal (dist yz.2 yz.1))^(-β))*B =
      (ENNReal.ofReal ((L*L)^β)*B)*(ENNReal.ofReal (dist yz.2 yz.1))^(-β)
    ac_rfl
  rw [transposeFibre_tonelli μ ν β hS]
  refine (lintegral_mono_ae hUpper).trans_lt ?_
  have hsec : Measurable (fun yz : PlanePoint × PlanePoint =>
      (ENNReal.ofReal (dist yz.2 yz.1))^(-β)) :=
    (measurable_snd.dist measurable_fst).ennreal_ofReal.pow_const (-β)
  rw [lintegral_const_mul F hsec]
  exact ENNReal.mul_lt_top hF hνenergy

end Kolmogorov.PointToSet
