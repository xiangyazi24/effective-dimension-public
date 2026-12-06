/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullCantorMeasure
import EffectiveDimension.Distance.FrostmanEnergy
import EffectiveDimension.Projections.RadialLineCharts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# A Cantor-slope sector

Counterexample to the all-exterior-pins assertion in Fiedler–Stull,
arXiv:2309.11701v1, Theorem 37 (p. 28). The sector is parametrized
by (u,v) ↦ (u,uv), with 1 ≤ u ≤ 2 and v in the quarter-scale
Cantor attractor. A single product probability gives the critical
three-halves Frostman estimate.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The compact Cantor-slope sector for the exterior-pin
counterexample to Fiedler–Stull (2309.11701v1), Theorem 37. -/
def fs2309RadialCantorSector : Set PlanePoint :=
  {z | 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ euclideanOne (z 1 / z 0) ∈ halfCantorSet}

private theorem sector_one_eta (v : RealPoint) :
    euclideanOne (v 0) = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  rfl

private theorem sector_plane_eta (z : PlanePoint) :
    lineParameters (z 0) (z 1) = z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact lineParameters_zero (z 0) (z 1)
  · exact lineParameters_one (z 0) (z 1)

private theorem sector_coord_dist {n : ℕ}
    (p q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |p i - q i| ≤ dist p q := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (p - q) i)

private theorem sector_plane_dist_le (p q : PlanePoint) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  have hs : dist p q ^ 2 =
      |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  apply (sq_le_sq₀ dist_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  nlinarith only [hs, mul_nonneg (abs_nonneg (p 0 - q 0))
    (abs_nonneg (p 1 - q 1))]

private theorem sector_one_dist (p q : RealPoint) :
    dist p q = |p 0 - q 0| := by
  calc
    dist p q = dist (euclideanOne (p 0)) (euclideanOne (q 0)) := by
      rw [sector_one_eta p, sector_one_eta q]
    _ = _ := by rw [euclideanOne_dist, Real.dist_eq]

private def sectorSource : Set (ℝ × RealPoint) :=
  Icc (1 : ℝ) 2 ×ˢ halfCantorSet

private def sectorMap (p : ℝ × RealPoint) : PlanePoint :=
  lineParameters p.1 (p.1 * p.2 0)

private theorem sectorMap_continuous : Continuous sectorMap := by
  have hv : Continuous
      (fun p : ℝ × RealPoint => (![p.1, p.1 * p.2 0] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : ℝ × RealPoint => p.1)
      exact continuous_fst
    · change Continuous (fun p : ℝ × RealPoint => p.1 * p.2 0)
      exact continuous_fst.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
          continuous_snd)
  have heq : sectorMap = (fun p : ℝ × RealPoint =>
      WithLp.toLp 2 (![p.1, p.1 * p.2 0] : Fin 2 → ℝ)) := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i
    · change lineParameters p.1 (p.1 * p.2 0) 0 = p.1
      exact lineParameters_zero _ _
    · change lineParameters p.1 (p.1 * p.2 0) 1 = p.1 * p.2 0
      exact lineParameters_one _ _
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hv

private theorem sectorMap_image :
    sectorMap '' sectorSource = fs2309RadialCantorSector := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hu : p.1 ∈ Icc (1 : ℝ) 2 := hp.1
    have hne : p.1 ≠ 0 := by linarith only [hu.1]
    have hratio : p.1 * p.2 0 / p.1 = p.2 0 := by
      field_simp [hne]
    change 1 ≤ sectorMap p 0 ∧ sectorMap p 0 ≤ 2 ∧
      euclideanOne (sectorMap p 1 / sectorMap p 0) ∈ halfCantorSet
    simp only [sectorMap, lineParameters_zero, lineParameters_one,
      hratio, sector_one_eta]
    exact ⟨hu.1, hu.2, hp.2⟩
  · intro hz
    change 1 ≤ z 0 ∧ z 0 ≤ 2 ∧
      euclideanOne (z 1 / z 0) ∈ halfCantorSet at hz
    have hne : z 0 ≠ 0 := by linarith only [hz.1]
    refine ⟨(z 0, euclideanOne (z 1 / z 0)),
      ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change lineParameters (z 0) (z 0 * (z 1 / z 0)) 0 = z 0
      exact lineParameters_zero _ _
    · change lineParameters (z 0) (z 0 * (z 1 / z 0)) 1 = z 1
      rw [lineParameters_one]
      field_simp [hne]

private def sectorRectangle : Set PlanePoint :=
  {z | 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ euclideanOne (z 1) ∈ halfCantorSet}

private def sectorPlaneMap (p : PlanePoint) : PlanePoint :=
  lineParameters (p 0) (p 0 * p 1)

private theorem sectorRectangle_subset :
    sectorRectangle ⊆
      euclideanProductSet 1 1 (Set.univ : Set RealPoint) halfCantorSet := by
  intro p hp
  change 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ euclideanOne (p 1) ∈ halfCantorSet at hp
  exact ⟨euclideanOne (p 0), Set.mem_univ _, euclideanOne (p 1), hp.2.2,
    (sector_plane_eta p).symm⟩

private theorem sector_subset_plane_image :
    fs2309RadialCantorSector ⊆ sectorPlaneMap '' sectorRectangle := by
  intro z hz
  change 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ euclideanOne (z 1 / z 0) ∈ halfCantorSet at hz
  have hne : z 0 ≠ 0 := by linarith only [hz.1]
  refine ⟨lineParameters (z 0) (z 1 / z 0), ?_, ?_⟩
  · change 1 ≤ lineParameters (z 0) (z 1 / z 0) 0 ∧
      lineParameters (z 0) (z 1 / z 0) 0 ≤ 2 ∧
      euclideanOne (lineParameters (z 0) (z 1 / z 0) 1) ∈ halfCantorSet
    simpa only [lineParameters_zero, lineParameters_one] using hz
  · simp only [sectorPlaneMap, lineParameters_zero, lineParameters_one]
    have h : z 0 * (z 1 / z 0) = z 1 := by field_simp [hne]
    rw [h]
    exact sector_plane_eta z

private theorem sectorPlaneMap_lipschitz
    (hunit : ∀ v ∈ halfCantorSet, 0 ≤ v 0 ∧ v 0 ≤ 1) :
    LipschitzOnWith 4 sectorPlaneMap sectorRectangle := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  change 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ euclideanOne (p 1) ∈ halfCantorSet at hp
  change 1 ≤ q 0 ∧ q 0 ≤ 2 ∧ euclideanOne (q 1) ∈ halfCantorSet at hq
  have hqv : 0 ≤ q 1 ∧ q 1 ≤ 1 := by
    simpa [euclideanOne] using hunit (euclideanOne (q 1)) hq.2.2
  have hpabs : |p 0| ≤ 2 := abs_le.mpr ⟨by linarith only [hp.1], hp.2.1⟩
  have hqabs : |q 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hqv.1], hqv.2⟩
  have h0 := sector_coord_dist p q 0
  have h1 := sector_coord_dist p q 1
  have hprod : |p 0 * p 1 - q 0 * q 1| ≤ 3 * dist p q := by
    calc
      _ = |p 0 * (p 1 - q 1) + q 1 * (p 0 - q 0)| := by
        congr 1
        ring
      _ ≤ |p 0 * (p 1 - q 1)| + |q 1 * (p 0 - q 0)| := abs_add_le _ _
      _ = |p 0| * |p 1 - q 1| + |q 1| * |p 0 - q 0| := by
        rw [abs_mul, abs_mul]
      _ ≤ 2 * dist p q + 1 * dist p q :=
        add_le_add (mul_le_mul hpabs h1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hqabs h0 (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hmap : dist (sectorPlaneMap p) (sectorPlaneMap q) ≤
      |p 0 - q 0| + |p 0 * p 1 - q 0 * q 1| := by
    simpa only [sectorPlaneMap, lineParameters_zero, lineParameters_one] using
      (sector_plane_dist_le (sectorPlaneMap p) (sectorPlaneMap q))
  calc
    dist (sectorPlaneMap p) (sectorPlaneMap q) ≤
        |p 0 - q 0| + |p 0 * p 1 - q 0 * q 1| := hmap
    _ ≤ dist p q + 3 * dist p q := add_le_add h0 hprod
    _ = 4 * dist p q := by ring

private theorem sector_dimension_upper
    (hunit : ∀ v ∈ halfCantorSet, 0 ≤ v 0 ∧ v 0 ≤ 1) :
    dimH fs2309RadialCantorSector ≤ ENNReal.ofReal (3/2 : ℝ) := by
  have hdim : dimH (Set.univ : Set RealPoint) = 1 := by
    rw [Real.dimH_univ_eq_finrank]
    simp [RealPoint]
  calc
    dimH fs2309RadialCantorSector ≤ dimH (sectorPlaneMap '' sectorRectangle) :=
      dimH_mono sector_subset_plane_image
    _ ≤ dimH sectorRectangle := (sectorPlaneMap_lipschitz hunit).dimH_image_le
    _ ≤ dimH (euclideanProductSet 1 1 (Set.univ : Set RealPoint) halfCantorSet) :=
      dimH_mono sectorRectangle_subset
    _ ≤ dimH (Set.univ : Set RealPoint) + metricPackingDimension halfCantorSet :=
      euclideanProduct_dimension_hausdorff_upper 1 1 (by decide) (by decide)
        Set.univ halfCantorSet
    _ = ENNReal.ofReal (3/2 : ℝ) := by
      rw [hdim, halfCantorSet_metricPackingDimension, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1/2)]
      norm_num

private theorem sector_inverse_bounds
    (hunit : ∀ v ∈ halfCantorSet, 0 ≤ v 0 ∧ v 0 ≤ 1)
    (p q : ℝ × RealPoint) (hp : p ∈ sectorSource) (hq : q ∈ sectorSource) :
    dist p.1 q.1 ≤ dist (sectorMap p) (sectorMap q) ∧
      dist p.2 q.2 ≤ 2 * dist (sectorMap p) (sectorMap q) := by
  have hp1 : 1 ≤ p.1 := hp.1.1
  have hv : |q.2 0| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hunit q.2 hq.2
    exact abs_le.mpr ⟨by linarith only [h0], h1⟩
  have h0 : |p.1 - q.1| ≤ dist (sectorMap p) (sectorMap q) := by
    simpa only [sectorMap, lineParameters_zero] using
      (sector_coord_dist (sectorMap p) (sectorMap q) 0)
  have h1 : |p.1 * p.2 0 - q.1 * q.2 0| ≤
      dist (sectorMap p) (sectorMap q) := by
    simpa only [sectorMap, lineParameters_one] using
      (sector_coord_dist (sectorMap p) (sectorMap q) 1)
  refine ⟨by simpa only [Real.dist_eq] using h0, ?_⟩
  have hm : |q.2 0| * |q.1 - p.1| ≤ dist (sectorMap p) (sectorMap q) := by
    rw [abs_sub_comm q.1 p.1]
    calc
      _ ≤ 1 * |p.1 - q.1| :=
        mul_le_mul_of_nonneg_right hv (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using h0
  have hpPos : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp1
  have hprod : p.1 * |p.2 0 - q.2 0| ≤
      2 * dist (sectorMap p) (sectorMap q) := by
    calc
      _ = |p.1 * (p.2 0 - q.2 0)| := by
        rw [abs_mul, abs_of_pos hpPos]
      _ = |(p.1 * p.2 0 - q.1 * q.2 0) +
          q.2 0 * (q.1 - p.1)| := by
        congr 1
        ring
      _ ≤ |p.1 * p.2 0 - q.1 * q.2 0| +
          |q.2 0 * (q.1 - p.1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        linarith only [h1, hm]
  rw [sector_one_dist]
  calc
    |p.2 0 - q.2 0| = 1 * |p.2 0 - q.2 0| := by ring
    _ ≤ p.1 * |p.2 0 - q.2 0| :=
      mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    _ ≤ 2 * dist (sectorMap p) (sectorMap q) := hprod

private theorem sector_ball_rectangle
    (hunit : ∀ v ∈ halfCantorSet, 0 ≤ v 0 ∧ v 0 ≤ 1)
    (z : PlanePoint) (r : ℝ) (p : ℝ × RealPoint)
    (hp : p ∈ sectorSource) (hball : sectorMap p ∈ Metric.ball z r) :
    sectorMap ⁻¹' Metric.ball z r ⊆
      (Metric.ball p.1 (2*r) ×ˢ Metric.ball p.2 (4*r)) ∪ sectorSourceᶜ := by
  intro q hq
  by_cases hqS : q ∈ sectorSource
  · left
    have hqB : dist (sectorMap q) z < r := hq
    have hpB : dist z (sectorMap p) < r := by
      rw [dist_comm]
      exact hball
    have hd : dist (sectorMap q) (sectorMap p) < 2*r := by
      have htri := dist_triangle (sectorMap q) z (sectorMap p)
      linarith only [htri, hqB, hpB]
    obtain ⟨h0, h1⟩ := sector_inverse_bounds hunit q p hqS hp
    exact ⟨Metric.mem_ball.mpr (by linarith only [h0, hd]),
      Metric.mem_ball.mpr (by linarith only [h1, hd])⟩
  · exact Or.inr hqS

private theorem sector_radial_null :
    Measure.hausdorffMeasure 1 (pinnedRadialDirection 0 '' fs2309RadialCantorSector) = 0 := by
  let g : RealPoint → PlanePoint := fun v => radialSlopeDirection (v 0)
  have hg : LipschitzWith 2 g := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [Real.dist_eq, sector_one_dist] using
      (radialSlopeDirection_lipschitz.dist_le_mul (v 0) (w 0))
  have hsub : pinnedRadialDirection 0 '' fs2309RadialCantorSector ⊆
      g '' halfCantorSet := by
    rintro w ⟨z, hz, rfl⟩
    change 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ euclideanOne (z 1 / z 0) ∈ halfCantorSet at hz
    refine ⟨euclideanOne (z 1 / z 0), hz.2.2, ?_⟩
    change radialSlopeDirection (z 1 / z 0) = pinnedRadialDirection 0 z
    rw [pinnedRadialDirection, sub_zero]
    exact (radialSlopeDirection_normalize_pos z (by linarith only [hz.1])).symm
  have hd := (dimH_mono hsub).trans (hg.dimH_image_le halfCantorSet)
  rw [halfCantorSet_dimH] at hd
  apply hausdorffMeasure_of_dimH_lt (d := 1)
  refine hd.trans_lt ?_
  change ENNReal.ofReal (1/2 : ℝ) < (1 : ℝ≥0∞)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

private theorem sector_product_ball_bound
    (ν : Measure RealPoint) (C : ℝ) [IsFiniteMeasure ν]
    (hν : ∀ v : RealPoint, ∀ r : ℝ, 0 < r →
      ν (Metric.ball v r) ≤ ENNReal.ofReal (C * r ^ (1/2 : ℝ)))
    (p : ℝ × RealPoint) (r : ℝ) (hr : 0 < r) :
    ((volume.restrict (Icc (1 : ℝ) 2)).prod ν)
        (Metric.ball p.1 (2*r) ×ˢ Metric.ball p.2 (4*r)) ≤
      ENNReal.ofReal (8*C * r ^ (3/2 : ℝ)) := by
  have hm : (volume.restrict (Icc (1 : ℝ) 2)) (Metric.ball p.1 (2*r)) ≤
      ENNReal.ofReal (4*r) := by
    calc
      _ ≤ volume (Metric.ball p.1 (2*r)) := Measure.restrict_le_self _
      _ = _ := by rw [Real.volume_ball]; congr 1; ring
  have hfour : (4 : ℝ) ^ (1/2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  have hp : (4*r) ^ (1/2 : ℝ) = 2 * r ^ (1/2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le, hfour]
  have hrpow : r ^ (3/2 : ℝ) = r * r ^ (1/2 : ℝ) := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hr,
      Real.rpow_one]
  rw [Measure.prod_prod]
  calc
    _ ≤ ENNReal.ofReal (4*r) * ENNReal.ofReal (C * (4*r) ^ (1/2 : ℝ)) :=
      mul_le_mul' hm (hν p.2 (4*r) (by positivity))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*r), hp, hrpow]
      congr 1
      ring

/-- Fiedler–Stull (arXiv:2309.11701v1), Theorem 37, p. 28:
a compact Borel planar set of Hausdorff dimension three halves
carries one probability with finite energy at every strictly
subcritical exponent greater than one, yet its radial projection
from the origin, which is outside the support,
has zero one-dimensional Hausdorff measure. Thus exteriority
alone does not guarantee positive arc length. -/
theorem fs2309_theorem37_counterexample :
    let Y := fs2309RadialCantorSector
    IsCompact Y ∧ MeasurableSet Y ∧ dimH Y = ENNReal.ofReal (3/2 : ℝ) ∧
    ∃ μ : Measure PlanePoint,
      IsProbabilityMeasure μ ∧ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Yᶜ = 0 ∧
      (∀ t : ℝ, 1 < t → t < (dimH Y).toReal → rieszEnergy μ t < ⊤) ∧
      (0 : PlanePoint) ∉ μ.support ∧
      Measure.hausdorffMeasure 1 (pinnedRadialDirection 0 '' Y) = 0 := by
  classical
  intro Y
  obtain ⟨hCantor, hunit, ν, C, hνprob, hνcompl, hC, hνball⟩ :=
    fs2309_halfCantor_critical_measure
  have hsource : IsCompact sectorSource := isCompact_Icc.prod hCantor
  have hYcompact : IsCompact Y := by
    change IsCompact fs2309RadialCantorSector
    rw [← sectorMap_image]
    exact hsource.image sectorMap_continuous
  have hYmeas : MeasurableSet Y := hYcompact.isClosed.measurableSet
  let m : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
  have hmprob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    dsimp only [m]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have hmI : m (Icc (1 : ℝ) 2) = 1 := by
    dsimp only [m]
    rw [Measure.restrict_apply isClosed_Icc.measurableSet, Set.inter_self,
      Real.volume_Icc]
    norm_num
  let ρ : Measure (ℝ × RealPoint) := m.prod ν
  have hρprob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    dsimp only [ρ]
    rw [← univ_prod_univ, Measure.prod_prod,
      hmprob.measure_univ, hνprob.measure_univ]
    norm_num
  have hνC : ν halfCantorSet = 1 := by
    have hsum : ν halfCantorSet + ν halfCantorSetᶜ = ν univ :=
      measure_add_measure_compl hCantor.isClosed.measurableSet
    rw [hνprob.measure_univ, hνcompl, add_zero] at hsum
    exact hsum
  have hρS : ρ sectorSource = 1 := by
    change (m.prod ν) (Icc (1 : ℝ) 2 ×ˢ halfCantorSet) = 1
    rw [Measure.prod_prod, hmI, hνC]
    norm_num
  have hρcompl : ρ sectorSourceᶜ = 0 := by
    have hfinite : ρ sectorSource ≠ ⊤ := by
      rw [hρS]
      exact ENNReal.one_ne_top
    rw [measure_compl hsource.isClosed.measurableSet hfinite,
      hρprob.measure_univ, hρS]
    simp
  let μ : Measure PlanePoint := ρ.map sectorMap
  have hmeas := sectorMap_continuous.measurable
  have hμprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact hρprob.measure_univ
  have hμcompl : μ Yᶜ = 0 := by
    change ρ.map sectorMap Yᶜ = 0
    rw [Measure.map_apply hmeas hYmeas.compl]
    apply measure_mono_null _ hρcompl
    intro p hp hpS
    apply hp
    change sectorMap p ∈ fs2309RadialCantorSector
    rw [← sectorMap_image]
    exact ⟨p, hpS, rfl⟩
  have hνfinite : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hνprob.measure_univ]
    exact ENNReal.one_lt_top
  have hμfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμprob.measure_univ]
    exact ENNReal.one_lt_top
  have hμne : μ ≠ 0 := by
    intro hzero
    have h := hμprob.measure_univ
    rw [hzero] at h
    simp at h
  let s : ℝ≥0 := ⟨3/2, by norm_num⟩
  have hsR : (s : ℝ) = 3/2 := rfl
  have hsE : (s : ℝ≥0∞) = ENNReal.ofReal (3/2 : ℝ) := by
    rw [← hsR]
    simp
  have hFrost : FrostmanBallBound μ s (8*C) := by
    refine ⟨?_, by positivity, ?_⟩
    · change (0 : ℝ≥0) < (3/2 : ℝ≥0)
      norm_num
    · intro z r hr
      change μ (Metric.ball z r) ≤ ENNReal.ofReal (8*C * r ^ (3/2 : ℝ))
      change ρ.map sectorMap (Metric.ball z r) ≤ _
      rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet]
      by_cases hex : ∃ p ∈ sectorSource, sectorMap p ∈ Metric.ball z r
      · obtain ⟨p, hp, hpB⟩ := hex
        calc
          _ ≤ ρ ((Metric.ball p.1 (2*r) ×ˢ Metric.ball p.2 (4*r)) ∪
              sectorSourceᶜ) := measure_mono (sector_ball_rectangle hunit z r p hp hpB)
          _ ≤ ρ (Metric.ball p.1 (2*r) ×ˢ Metric.ball p.2 (4*r)) +
              ρ sectorSourceᶜ := measure_union_le _ _
          _ = ρ (Metric.ball p.1 (2*r) ×ˢ Metric.ball p.2 (4*r)) := by
            rw [hρcompl, add_zero]
          _ ≤ _ := @sector_product_ball_bound ν C hνfinite hνball p r hr
      · have hnull : ρ (sectorMap ⁻¹' Metric.ball z r) = 0 := by
          apply measure_mono_null _ hρcompl
          intro p hp hpS
          exact hex ⟨p, hpS, hp⟩
        rw [hnull]
        exact bot_le
  have hμY : μ Y = 1 := by
    have hsum : μ Y + μ Yᶜ = μ univ := measure_add_measure_compl hYmeas
    rw [hμprob.measure_univ, hμcompl, add_zero] at hsum
    exact hsum
  have hYdim : dimH Y = ENNReal.ofReal (3/2 : ℝ) := by
    apply le_antisymm (sector_dimension_upper hunit)
    by_contra! h
    have hn : dimH Y < (s : ℝ≥0∞) := by rwa [hsE]
    have hnull := hFrost.measure_zero_of_dimH_lt hn
    rw [hnull] at hμY
    norm_num at hμY
  have hsupport : μ.support ⊆ Y :=
    Measure.support_subset_of_isClosed hYcompact.isClosed (mem_ae_iff.mpr hμcompl)
  have horigin : (0 : PlanePoint) ∉ μ.support := by
    intro h
    have hz : (0 : PlanePoint) ∈ fs2309RadialCantorSector := hsupport h
    have h1 : (1 : ℝ) ≤ (0 : PlanePoint) 0 := hz.1
    change (1 : ℝ) ≤ 0 at h1
    norm_num at h1
  refine ⟨hYcompact, hYmeas, hYdim, μ, hμprob, hμfinite,
    hμne, hμcompl, ?_, horigin, sector_radial_null⟩
  intro t ht htd
  rw [hYdim, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3/2)] at htd
  exact @FrostmanBallBound.rieszEnergy_lt_top μ s (8*C) hFrost hμfinite t
    (by linarith only [ht]) (by simpa [hsR] using htd)

end

end Kolmogorov.PointToSet
