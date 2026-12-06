/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialAveragedEnergy
import EffectiveDimension.Distance.RadialSeedTube
import EffectiveDimension.Distance.FrostmanTubeStrip
import EffectiveDimension.Distance.OrponenFrostmanEnergy

/-! # An elementary thin-tube seed for high-dimensional pin measures -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private theorem oswStrip_all_widths
    {μ : Measure PlanePoint} [IsFiniteMeasure μ] {p : ℝ≥0} {C R : ℝ}
    (hμ : FrostmanBallBound μ p C) (hp : 1 < (p:ℝ))
    (hR : 0 ≤ R) (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    ∃ S : ℝ, 0 < S ∧ μ univ ≤ ENNReal.ofReal S ∧ ∀ (x e : PlanePoint), ‖e‖ = 1 →
      ∀ r : ℝ, 0 < r → μ (pinLineTube x e r) ≤ ENNReal.ofReal (S*r^((p:ℝ)-1)) := by
  let A := (2*R+7)*(C*2^(p:ℝ))
  have hC := hμ.constant_pos
  have hA : 0 < A := by dsimp [A]; positivity
  let S := A+(μ univ).toReal
  have hS : 0 < S := hA.trans_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hmass : μ univ ≤ ENNReal.ofReal S := by
    rw [← ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [S]
    linarith only [hA]
  refine ⟨S,hS,hmass,?_⟩
  intro x e he r hr
  by_cases hr₁ : r ≤ 1
  · refine (hμ.pinLineTube_le hR hbounded x e he hr hr₁).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) (Real.rpow_nonneg hr.le _))
  · have hrp : 1 ≤ r^((p:ℝ)-1) := Real.one_le_rpow (le_of_not_ge hr₁) (by linarith)
    have heq := ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne
    calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (μ univ).toReal := heq.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hAS : (μ univ).toReal ≤ S := by dsimp [S]; linarith only [hA]
        exact hAS.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrp hS.le))

/-- If the pin Frostman exponent exceeds one, every β below both the
excess pin exponent and the target Frostman exponent gives reciprocal
thin tubes on bounded separated supports. The relation can have mass
above any prescribed strict fraction of the product mass. This is a
positive seed only, not the sharp exponent bootstrap of OSW Lemma 2.8. -/
theorem exists_reciprocalThinTube_seed_of_highPin
    {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ≥0} {Cμ Cν β R L g : ℝ}
    (hμ : FrostmanBallBound μ p Cμ) (hν : FrostmanBallBound ν q Cν)
    (hβ : 0 < β) (hβp : β < (p:ℝ)-1) (hβq : β < (q:ℝ))
    (hR : 0 ≤ R) (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hL : 0 < L) (hg : 0 < g)
    (X Y : Set PlanePoint) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hsX : μ Xᶜ = 0) (hsY : ν Yᶜ = 0)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, g ≤ dist y x ∧ dist y x ≤ L)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) (X ×ˢ Y)) :
    ∃ (G : Set (PlanePoint × PlanePoint)) (K₁ K₂ : ℝ≥0∞),
      MeasurableSet G ∧ G ⊆ X ×ˢ Y ∧ m < (μ.prod ν) G ∧ K₁ < ⊤ ∧ K₂ < ⊤ ∧
      (∀ x ∈ X, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K₁ * (ENNReal.ofReal r)^β) ∧
      (∀ (y e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        μ (pinLineTube y e r) ≤ K₂ * (ENNReal.ofReal r)^β) := by
  have hp : (1:ℝ) < (p:ℝ) := by linarith
  obtain ⟨S,hS,hSr,hStrip⟩ := oswStrip_all_widths hμ hp hR hbounded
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
  have hE : (∫⁻ x : PlanePoint × PlanePoint, radialSeedPotential ν β x.1 x.2 ∂(μ.prod ν)) < ⊤ := by
    apply radialSeedPotential_averaged_finite_of_secantEnergy μ ν hL hS.le hβ hβp
    · filter_upwards [hPair] with yz hy
      refine ⟨hy.2.2,?_, hStrip yz.1 (pinnedRadialDirection yz.1 yz.2)
        (pinnedRadialDirection_unit _ _ hy.2.2)⟩
      filter_upwards [hAE_X] with x hx
      have h₁ := hgap x hx yz.1 hy.1
      have h₂ := hgap x hx yz.2 hy.2.1
      exact ⟨⟨(dist_pos.mp (hg.trans_le h₁.1)).symm,(dist_pos.mp (hg.trans_le h₂.1)).symm⟩,
        h₁.2,h₂.2⟩
    · simpa only [dist_eq_norm, norm_sub_rev] using hν.pair_energy_lt_top hβ hβq
  obtain ⟨H,G,hG,hsub,hGmass,hball⟩ :=
    exists_radialPotential_cutoff_of_averagedEnergy μ ν β hβ X Y hX hY hE hm
  let K₁ : ℝ≥0∞ := 2*(H:ℝ≥0∞) * (ENNReal.ofReal (4/g))^β
  let K₂ : ℝ≥0∞ := ENNReal.ofReal S
  have hfg : 0 < 4/g := by positivity
  have hK₁ : K₁ < ⊤ := by
    dsimp [K₁]
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.rpow_lt_top_of_nonneg hβ.le ENNReal.ofReal_ne_top)
  refine ⟨G,K₁,K₂,hG,hsub,hGmass,hK₁,ENNReal.ofReal_lt_top,?_,?_⟩
  · intro x hx e he r hr
    let F := Prod.mk x ⁻¹' G
    have hF : MeasurableSet F := hG.preimage measurable_prodMk_left
    have hsF : ∀ᵐ y ∂(ν.restrict F), g ≤ dist y x := by
      filter_upwards [ae_restrict_mem hF] with y hy
      exact (hgap x hx y (hsub hy).2).1
    have h := pinLineTube_measure_le_of_radialBall (ν.restrict F) x e he hr hg hsF (hball x)
    have hRewrite : 4*(r/g) = (4/g)*r := by ring
    rw [hRewrite, ENNReal.ofReal_mul hfg.le] at h
    have hpow : (ENNReal.ofReal (4/g)*ENNReal.ofReal r)^β =
       (ENNReal.ofReal (4/g))^β * (ENNReal.ofReal r)^β := by
      rw [← ENNReal.ofReal_mul hfg.le, ENNReal.ofReal_rpow_of_pos (mul_pos hfg hr),
        ENNReal.ofReal_rpow_of_pos hfg, ENNReal.ofReal_rpow_of_pos hr,
        Real.mul_rpow hfg.le hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg hfg.le _)]
    rw [hpow, ← mul_assoc] at h
    exact h
  · intro y e he r hr
    rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul hS.le]
    by_cases hr₁ : r ≤ 1
    · refine (hStrip y e he r hr).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβp.le) hS.le
    · have hrp : 1 ≤ r^β := Real.one_le_rpow (le_of_not_ge hr₁) hβ.le
      exact (measure_mono (subset_univ _)).trans (hSr.trans (ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrp hS.le)))

end Kolmogorov.PointToSet
