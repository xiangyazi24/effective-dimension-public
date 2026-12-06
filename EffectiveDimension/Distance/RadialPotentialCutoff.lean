/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Uniform measurable thinning from finite radial energy
The Kaufman-energy seed for Orponen–Shmerkin–Wang,
arXiv:2209.00348, §2, especially Lemma 2.22. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The angular local β-potential of y seen from x, integrating the
full target measure. At a direction collision the kernel is infinite.
Orponen–Shmerkin–Wang, arXiv:2209.00348, Lemma 2.22. -/
noncomputable def radialSeedPotential (ν : Measure PlanePoint)
    (β : ℝ) (x y : PlanePoint) : ℝ≥0∞ :=
  ∫⁻ z, (ENNReal.ofReal
    (dist (pinnedRadialDirection x y) (pinnedRadialDirection x z))) ^ (-β) ∂ν

/-- Radial direction is jointly Borel in the pin and target, including
the diagonal value. Orponen–Shmerkin–Wang, arXiv:2209.00348, §2. -/
theorem joint_radialDirection_measurable :
    Measurable (fun p : PlanePoint × PlanePoint => pinnedRadialDirection p.1 p.2) := by
  have h : Measurable (fun p : PlanePoint × PlanePoint => p.2 - p.1) :=
    measurable_snd.sub measurable_fst
  exact h.norm.inv.smul h

private theorem radialSeedPotential_measurable
    (ν : Measure PlanePoint) [SFinite ν] (β : ℝ) :
    Measurable (fun p : PlanePoint × PlanePoint => radialSeedPotential ν β p.1 p.2) := by
  have h1 := joint_radialDirection_measurable.comp
    (measurable_fst : Measurable (Prod.fst : (PlanePoint × PlanePoint) × PlanePoint → _))
  have h2 := joint_radialDirection_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun p : (PlanePoint × PlanePoint) × PlanePoint => (p.1.1,p.2)))
  exact ((h1.dist h2).ennreal_ofReal.pow_const (-β)).lintegral_prod_right'

private theorem radialPotential_controls_ball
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

/-- Finite averaged radial energy gives a single measurable positive-mass
relation with uniformly Frostman-distributed radial fibres. The retained
product mass can be any strict lower threshold of the original product
piece. This is the potential-cutoff step of the energy seed in
Orponen–Shmerkin–Wang, arXiv:2209.00348, Lemma 2.22. -/
theorem exists_radialPotential_cutoff_of_averagedEnergy
    (μ ν : Measure PlanePoint) [SFinite ν] (β : ℝ) (hβ : 0 < β)
    (X Y : Set PlanePoint) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hE : (∫⁻ p : PlanePoint × PlanePoint,
      radialSeedPotential ν β p.1 p.2 ∂(μ.prod ν)) < ⊤)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) (X ×ˢ Y)) :
    ∃ (H : ℕ) (G : Set (PlanePoint × PlanePoint)),
      MeasurableSet G ∧ G ⊆ X ×ˢ Y ∧ m < (μ.prod ν) G ∧
      ∀ (x c : PlanePoint) (r : ℝ), 0 < r →
        radialPushforward (ν.restrict (Prod.mk x ⁻¹' G)) x (ball c r) ≤
          (H : ℝ≥0∞) * (ENNReal.ofReal (2*r)) ^ β := by
  let P := μ.prod ν
  let V (p : PlanePoint × PlanePoint) := radialSeedPotential ν β p.1 p.2
  let G (n : ℕ) : Set (PlanePoint × PlanePoint) :=
    (X ×ˢ Y) ∩ {p | V p ≤ (n : ℝ≥0∞)}
  have hV : Measurable V := radialSeedPotential_measurable ν β
  have hG (n : ℕ) : MeasurableSet (G n) :=
    (hX.prod hY).inter (measurableSet_le hV measurable_const)
  have hmono : Monotone G := by
    intro i j hij p hp
    refine ⟨hp.1,?_⟩
    change V p ≤ (j : ℝ≥0∞)
    exact (show V p ≤ (i : ℝ≥0∞) from hp.2).trans (by exact_mod_cast hij)
  have hfin : ∀ᵐ p ∂P, V p < ⊤ := ae_lt_top hV hE.ne
  have hle : P (X ×ˢ Y) ≤ P (⋃ n, G n) := by
    apply measure_mono_ae
    filter_upwards [hfin] with p hp hxy
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hp.ne
    exact mem_iUnion.mpr ⟨n,hxy,hn.le⟩
  rw [hmono.measure_iUnion] at hle
  obtain ⟨H,hH⟩ := lt_iSup_iff.mp (hm.trans_le hle)
  refine ⟨H,G H,hG H,inter_subset_left,hH,?_⟩
  intro x c r hr
  let S : Set PlanePoint := Prod.mk x ⁻¹' G H
  let U : Set PlanePoint := pinnedRadialDirection x ⁻¹' ball c r
  rw [radialPushforward_apply isOpen_ball.measurableSet,
    Measure.restrict_apply (pinnedRadialDirection_measurable x isOpen_ball.measurableSet)]
  change ν (U ∩ S) ≤ _
  by_cases hex : (U ∩ S).Nonempty
  · obtain ⟨y,hy⟩ := hex
    have hpot : radialSeedPotential ν β x y ≤ (H : ℝ≥0∞) := hy.2.2
    exact ((measure_mono inter_subset_left).trans
      (radialPotential_controls_ball ν β hβ x y c hr hy.1)).trans
      (mul_le_mul' hpot le_rfl)
  · rw [not_nonempty_iff_eq_empty.mp hex, measure_empty]
    exact bot_le

end Kolmogorov.PointToSet
