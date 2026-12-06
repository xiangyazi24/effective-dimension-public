/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialTransposeEnergy
import EffectiveDimension.Distance.RadialRelationPotentialCutoff
import EffectiveDimension.Distance.OrponenFrostmanEnergy

/-! # Forward thin tubes from a reverse thin-tube relation -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- On bounded separated planar supports, a reverse α thin-tube relation
contains positive-mass forward β thin-tube relations for every positive β
below α and below the target Frostman exponent. The retained product mass
may exceed any prescribed strict lower threshold of the original relation.
No forward thin-tube or angular-energy premise is required. -/
theorem exists_forwardThinTubes_of_reverseThinTubes
    {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q : ℝ≥0} {Cν α β L g : ℝ}
    (hν : FrostmanBallBound ν q Cν) (hβ : 0 < β)
    (hβα : β < α) (hβq : β < (q:ℝ))
    (hL : 0 < L) (hg : 0 < g)
    (X Y : Set PlanePoint) (hY : MeasurableSet Y)
    (hsX : μ Xᶜ = 0) (hsY : ν Yᶜ = 0)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, g ≤ dist y x ∧ dist y x ≤ L)
    (S : Set (PlanePoint × PlanePoint)) (hS : MeasurableSet S) (hsub : S ⊆ X ×ˢ Y)
    {m K : ℝ≥0∞} (hm : m < (μ.prod ν) S) (hK : K < ⊤)
    (hrev : ∀ y ∈ Y, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      (μ.restrict ((fun x => (x,y)) ⁻¹' S)) (pinLineTube y e r) ≤ K * (ENNReal.ofReal r)^α) :
    ∃ (G : Set (PlanePoint × PlanePoint)) (K' : ℝ≥0∞),
      MeasurableSet G ∧ G ⊆ S ∧ m < (μ.prod ν) G ∧ K' < ⊤ ∧
      ∀ x ∈ X, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K' * (ENNReal.ofReal r)^β := by
  have hAE_X : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr hsX
  have hAE_Y : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr hsY
  have hPair : ∀ᵐ yz : PlanePoint × PlanePoint ∂(ν.prod ν),
      yz.1 ∈ Y ∧ yz.2 ∈ Y ∧ yz.1 ≠ yz.2 := by
    have hN : MeasurableSet {yz : PlanePoint × PlanePoint | yz.1 ≠ yz.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet.compl
    have hM : MeasurableSet {yz : PlanePoint × PlanePoint | yz.1 ∈ Y ∧ yz.2 ∈ Y ∧ yz.1 ≠ yz.2} :=
      (hY.preimage measurable_fst).inter ((hY.preimage measurable_snd).inter hN)
    apply (Measure.ae_prod_iff_ae_ae hM).2
    filter_upwards [hAE_Y] with y hy
    have hz : ∀ᵐ z ∂ν, y ≠ z := by
      rw [ae_iff]
      have heq : {z : PlanePoint | ¬ y ≠ z} = {y} := by ext z; simp [eq_comm]
      rw [heq]
      exact hν.measure_singleton_eq_zero y
    filter_upwards [hAE_Y,hz] with z hyz hne
    exact ⟨hy,hyz,hne⟩
  have hE : (∫⁻ x : PlanePoint × PlanePoint, radialSeedPotential ν β x.1 x.2
      ∂(μ.prod ν).restrict S) < ⊤ := by
    apply radialSeedPotential_restrict_finite_of_reverseTube μ ν hL ENNReal.toReal_nonneg
      hβ hβα hS
    · filter_upwards [hPair] with yz hy
      refine ⟨hy.2.2,?_,?_⟩
      · filter_upwards [hAE_X] with x hx
        have h₁ := hgap x hx yz.1 hy.1
        have h₂ := hgap x hx yz.2 hy.2.1
        exact ⟨⟨(dist_pos.mp (hg.trans_le h₁.1)).symm,(dist_pos.mp (hg.trans_le h₂.1)).symm⟩,
          h₁.2,h₂.2⟩
      · intro r hr
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK.ne,
          ← ENNReal.ofReal_rpow_of_pos hr]
        exact hrev yz.1 hy.1 _ (pinnedRadialDirection_unit _ _ hy.2.2) r hr
    · simpa only [dist_eq_norm, norm_sub_rev] using hν.pair_energy_lt_top hβ hβq
  obtain ⟨G,K',hG,hGs,hGm,hK',hf⟩ :=
    exists_pinLineTube_cutoff_of_restrictedRadialEnergy μ ν β hβ S hS hE hm hg
      (fun z hz => (hgap z.1 (hsub hz).1 z.2 (hsub hz).2).1)
  exact ⟨G,K',hG,hGs,hGm,hK',fun x _ e he r hr => hf x e r he hr⟩

end Kolmogorov.PointToSet
