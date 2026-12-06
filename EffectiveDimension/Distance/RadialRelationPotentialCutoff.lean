/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPotentialCutoff
import EffectiveDimension.Distance.RadialSeedTube

/-! # Radial energy cutoffs on restricted product relations -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private theorem relationRadialSeedPotential_measurable
    (ν : Measure PlanePoint) [SFinite ν] (β : ℝ) :
    Measurable (fun p : PlanePoint × PlanePoint => radialSeedPotential ν β p.1 p.2) := by
  have h1 := joint_radialDirection_measurable.comp
    (measurable_fst : Measurable (Prod.fst : (PlanePoint × PlanePoint) × PlanePoint → _))
  have h2 := joint_radialDirection_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint => (p.1.1,p.2)))
  exact ((h1.dist h2).ennreal_ofReal.pow_const (-β)).lintegral_prod_right'

private theorem relationRadialPotential_controls_ball
    (ν : Measure PlanePoint) (β : ℝ) (hβ : 0 < β)
    (x y c : PlanePoint) {r : ℝ} (hr : 0 < r)
    (hy : pinnedRadialDirection x y ∈ ball c r) :
    ν (pinnedRadialDirection x ⁻¹' ball c r) ≤
      radialSeedPotential ν β x y * (ENNReal.ofReal (2*r)) ^ β := by
  let U : Set PlanePoint := pinnedRadialDirection x ⁻¹' ball c r
  let b := (ENNReal.ofReal (2*r)) ^ β
  have hbase : 0 < ENNReal.ofReal (2*r) := ENNReal.ofReal_pos.mpr (by positivity)
  have hb0 : b ≠ 0 := (ENNReal.rpow_pos hbase ENNReal.ofReal_ne_top).ne'
  have hbt : b ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hβ.le ENNReal.ofReal_ne_top).ne
  have hU : MeasurableSet U := pinnedRadialDirection_measurable x isOpen_ball.measurableSet
  have hm : b⁻¹ * ν U ≤ radialSeedPotential ν β x y := by
    rw [← lintegral_indicator_const hU]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      have hnear : dist (pinnedRadialDirection x y) (pinnedRadialDirection x z) < 2*r := by
        have h1 := mem_ball.mp hy
        have hzm : pinnedRadialDirection x z ∈ ball c r := hz
        have h2 := mem_ball.mp hzm
        have hh := dist_triangle (pinnedRadialDirection x y) c (pinnedRadialDirection x z)
        rw [dist_comm c (pinnedRadialDirection x z)] at hh
        linarith
      change b⁻¹ ≤ (ENNReal.ofReal (dist (pinnedRadialDirection x y) (pinnedRadialDirection x z))) ^ (-β)
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr <|
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnear.le) hβ.le
    · rw [indicator_of_notMem hz]
      exact bot_le
  calc
    ν U = (b⁻¹ * ν U) * b := by
      rw [mul_comm b⁻¹, mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, mul_one]
    _ ≤ _ := mul_le_mul' hm le_rfl

/-- Finite averaged radial energy on a measurable relation gives a
relation with uniformly Frostman-distributed radial fibres. The retained
product mass can be any strict lower threshold of the original product
piece. This is the potential-cutoff step of the energy seed in
Orponen–Shmerkin–Wang, arXiv:2209.00348, Lemma 2.22. -/
theorem exists_radialPotential_cutoff_of_restrictedEnergy
    (μ ν : Measure PlanePoint) [SFinite ν] (β : ℝ) (hβ : 0 < β)
    (S : Set (PlanePoint × PlanePoint)) (hS : MeasurableSet S)
    (hE : (∫⁻ p : PlanePoint × PlanePoint,
      radialSeedPotential ν β p.1 p.2 ∂((μ.prod ν).restrict S)) < ⊤)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) S) :
    ∃ (H : ℕ) (G : Set (PlanePoint × PlanePoint)),
      MeasurableSet G ∧ G ⊆ S ∧ m < (μ.prod ν) G ∧
      ∀ (x c : PlanePoint) (r : ℝ), 0 < r →
        radialPushforward (ν.restrict (Prod.mk x ⁻¹' G)) x (ball c r) ≤
          (H : ℝ≥0∞) * (ENNReal.ofReal (2*r)) ^ β := by
  let P := μ.prod ν
  let V (p : PlanePoint × PlanePoint) := radialSeedPotential ν β p.1 p.2
  let G (n : ℕ) : Set (PlanePoint × PlanePoint) :=
    S ∩ {p | V p ≤ (n : ℝ≥0∞)}
  have hV : Measurable V := relationRadialSeedPotential_measurable ν β
  have hG (n : ℕ) : MeasurableSet (G n) :=
    hS.inter (measurableSet_le hV measurable_const)
  have hmono : Monotone G := by
    intro i j hij p hp
    refine ⟨hp.1,?_⟩
    change V p ≤ (j : ℝ≥0∞)
    exact (show V p ≤ (i : ℝ≥0∞) from hp.2).trans (by exact_mod_cast hij)
  have hfin : ∀ᵐ p ∂(P.restrict S), V p < ⊤ := ae_lt_top hV hE.ne
  have hle : P S ≤ P (⋃ n, G n) := by
    have hfull : (P.restrict S) Set.univ ≤ (P.restrict S) (⋃ n, G n) := by
      apply measure_mono_ae
      filter_upwards [hfin, ae_restrict_mem hS] with p hp hxy _
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hp.ne
      exact mem_iUnion.mpr ⟨n,hxy,hn.le⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hfull
    exact hfull.trans (Measure.restrict_le_self _)
  rw [hmono.measure_iUnion] at hle
  obtain ⟨H,hH⟩ := lt_iSup_iff.mp (hm.trans_le hle)
  refine ⟨H,G H,hG H,inter_subset_left,hH,?_⟩
  intro x c r hr
  let F : Set PlanePoint := Prod.mk x ⁻¹' G H
  let U : Set PlanePoint := pinnedRadialDirection x ⁻¹' ball c r
  rw [radialPushforward_apply isOpen_ball.measurableSet,
    Measure.restrict_apply (pinnedRadialDirection_measurable x isOpen_ball.measurableSet)]
  change ν (U ∩ F) ≤ _
  by_cases hex : (U ∩ F).Nonempty
  · obtain ⟨y,hy⟩ := hex
    have hpot : radialSeedPotential ν β x y ≤ (H : ℝ≥0∞) := hy.2.2
    exact ((measure_mono inter_subset_left).trans
      (relationRadialPotential_controls_ball ν β hβ x y c hr hy.1)).trans
      (mul_le_mul' hpot le_rfl)
  · rw [not_nonempty_iff_eq_empty.mp hex, measure_empty]
    exact bot_le

/-- Finite radial potential on a measurable relation allows retaining any strictly
smaller product mass with a uniform forward centered tube estimate.
The separation assumption is only imposed on the original relation. -/
theorem exists_pinLineTube_cutoff_of_restrictedRadialEnergy
    (μ ν : Measure PlanePoint) [SFinite ν] (β : ℝ) (hβ : 0 < β)
    (S : Set (PlanePoint × PlanePoint)) (hS : MeasurableSet S)
    (hE : (∫⁻ p : PlanePoint × PlanePoint,
      radialSeedPotential ν β p.1 p.2 ∂((μ.prod ν).restrict S)) < ⊤)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) S) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ S, g ≤ dist p.2 p.1) :
    ∃ (G : Set (PlanePoint × PlanePoint)) (K : ℝ≥0∞),
      MeasurableSet G ∧ G ⊆ S ∧ m < (μ.prod ν) G ∧ K < ⊤ ∧
      ∀ (x e : PlanePoint) (r : ℝ), ‖e‖ = 1 → 0 < r →
        ν.restrict (Prod.mk x ⁻¹' G) (pinLineTube x e r) ≤
          K * (ENNReal.ofReal r) ^ β := by
  obtain ⟨H,G,hG,hsub,hGmass,hball⟩ :=
    exists_radialPotential_cutoff_of_restrictedEnergy μ ν β hβ S hS hE hm
  let K : ℝ≥0∞ := 2*(H:ℝ≥0∞) * (ENNReal.ofReal (4/g))^β
  have hfg : 0 < 4/g := by positivity
  have hK : K < ⊤ := by
    dsimp [K]
    exact ENNReal.mul_lt_top (by finiteness)
      (ENNReal.rpow_lt_top_of_nonneg hβ.le ENNReal.ofReal_ne_top)
  refine ⟨G,K,hG,hsub,hGmass,hK,?_⟩
  intro x e r he hr
  let F := Prod.mk x ⁻¹' G
  have hF : MeasurableSet F := hG.preimage measurable_prodMk_left
  have hsF : ∀ᵐ y ∂(ν.restrict F), g ≤ dist y x := by
    filter_upwards [ae_restrict_mem hF] with y hy
    exact hgap (x,y) (hsub hy)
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

end Kolmogorov.PointToSet
