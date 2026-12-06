/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialCollisionEnergy
import EffectiveDimension.Distance.RadialPotentialCutoff

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

private theorem seedRadialJoint_measurable :
    Measurable (fun p : PlanePoint × PlanePoint => pinnedRadialDirection p.1 p.2) := by
  have h : Measurable (fun p : PlanePoint × PlanePoint => p.2 - p.1) :=
    measurable_snd.sub measurable_fst
  exact h.norm.inv.smul h

private noncomputable def seedAngularKernel (β : ℝ) (x y z : PlanePoint) : ℝ≥0∞ :=
  (ENNReal.ofReal (dist (pinnedRadialDirection x y) (pinnedRadialDirection x z)))^(-β)

private theorem seedAngularKernel_right_measurable (β : ℝ) :
    Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) =>
      seedAngularKernel β p.1 p.2.1 p.2.2) := by
  have hy := seedRadialJoint_measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) => (p.1,p.2.1)))
  have hz := seedRadialJoint_measurable.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) => (p.1,p.2.2)))
  exact (hy.dist hz).ennreal_ofReal.pow_const (-β)

private theorem tripleEnergy_tonelli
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

private theorem seedAngularKernel_left_measurable (β : ℝ) :
    Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint =>
      seedAngularKernel β p.1.1 p.1.2 p.2) := by
  have hy := seedRadialJoint_measurable.comp
    (measurable_fst : Measurable (Prod.fst : (PlanePoint × PlanePoint) × PlanePoint → _))
  have hz := seedRadialJoint_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint => (p.1.1,p.2)))
  exact (hy.dist hz).ennreal_ofReal.pow_const (-β)

private theorem seedPotential_tonelli (μ ν : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (β : ℝ) :
    (∫⁻ p : PlanePoint × PlanePoint, radialSeedPotential ν β p.1 p.2 ∂(μ.prod ν)) =
      ∫⁻ yz : PlanePoint × PlanePoint, ∫⁻ x, seedAngularKernel β x yz.1 yz.2 ∂μ ∂(ν.prod ν) :=
  tripleEnergy_tonelli μ ν (seedAngularKernel β)
    (seedAngularKernel_left_measurable β) (seedAngularKernel_right_measurable β)

/-- Tonelli transfers the integrated angular collision estimate into
finiteness of the average radial potential. The target only needs finite
secant energy at the chosen exponent. -/
theorem radialSeedPotential_averaged_finite_of_secantEnergy
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {L C α β : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hβ : 0 < β) (hβα : β < α)
    (hPair : ∀ᵐ yz : PlanePoint × PlanePoint ∂(ν.prod ν),
      yz.1 ≠ yz.2 ∧ (∀ᵐ x ∂μ,
        (x ≠ yz.1 ∧ x ≠ yz.2) ∧ (dist yz.1 x ≤ L ∧ dist yz.2 x ≤ L)) ∧
      ∀ r : ℝ, 0 < r →
        μ (pinLineTube yz.1 (pinnedRadialDirection yz.1 yz.2) r) ≤ ENNReal.ofReal (C*r^α))
    (hνenergy : (∫⁻ yz : PlanePoint × PlanePoint,
      (ENNReal.ofReal (dist yz.2 yz.1))^(-β) ∂(ν.prod ν)) < ⊤) :
    (∫⁻ p : PlanePoint × PlanePoint, radialSeedPotential ν β p.1 p.2 ∂(μ.prod ν)) < ⊤ := by
  let B := μ univ + (ENNReal.ofReal C * ENNReal.ofReal ((1/2 : ℝ)^(-β))) *
      (1-ENNReal.ofReal ((1/2 : ℝ)^(α-β)))⁻¹
  obtain ⟨hB,hInt⟩ := radialCollision_angularEnergyBound μ hL hC hβ hβα
  let F := ENNReal.ofReal ((L*L)^β) * B
  have hF : F < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB
  have hUpper : ∀ᵐ yz : PlanePoint × PlanePoint ∂(ν.prod ν),
      (∫⁻ x, seedAngularKernel β x yz.1 yz.2 ∂μ) ≤
        F * (ENNReal.ofReal (dist yz.2 yz.1))^(-β) := by
    filter_upwards [hPair] with yz hy
    have hz : 0 < dist yz.2 yz.1 := dist_pos.mpr hy.1.symm
    have hL2 : 0 < L*L := mul_pos hL hL
    refine (hInt yz.1 yz.2 hy.1 hy.2.1 hy.2.2).trans_eq ?_
    have heq : ((dist yz.2 yz.1)/(L*L))^(-β) =
        (L*L)^β * (dist yz.2 yz.1)^(-β) := by
      rw [Real.div_rpow hz.le hL2.le, Real.rpow_neg hL2.le, div_inv_eq_mul, mul_comm]
    rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg hL2.le _), ← ENNReal.ofReal_rpow_of_pos hz]
    change (ENNReal.ofReal ((L*L)^β) * (ENNReal.ofReal (dist yz.2 yz.1))^(-β))*B =
        (ENNReal.ofReal ((L*L)^β)*B)*(ENNReal.ofReal (dist yz.2 yz.1))^(-β)
    ac_rfl
  rw [seedPotential_tonelli μ ν β]
  refine (lintegral_mono_ae hUpper).trans_lt ?_
  have hKsec : Measurable (fun yz : PlanePoint × PlanePoint =>
      (ENNReal.ofReal (dist yz.2 yz.1))^(-β)) :=
    (measurable_snd.dist measurable_fst).ennreal_ofReal.pow_const (-β)
  rw [lintegral_const_mul F hKsec]
  exact ENNReal.mul_lt_top hF hνenergy

end Kolmogorov.PointToSet
