/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionEnergy
import EffectiveDimension.Distance.OSProp37Plane

/-!
# Orponen–Shmerkin, Proposition 3.9: the dyadic cell hypothesis

The paper counts half-open dyadic squares meeting Euclidean balls.
The normalized cell measures use closed squares in the product of two lines.
These conventions give the same measure, and the counting hypothesis implies
the volume bound for product-metric balls with a fixed factor of four.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- Orponen–Shmerkin, Proposition 3.9: the union of the half-open dyadic squares. -/
def os39HalfOpenUnion (δ : ℝ) (P : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  ⋃ a ∈ P, cellIco2 δ a

/-- Orponen–Shmerkin, Proposition 3.9: the counting condition of Definition 2.3
for a finite family of dyadic squares, in Euclidean balls. -/
noncomputable def OS39DeltaSet (δ s C : ℝ) (P : Finset (ℤ × ℤ)) : Prop := by
  classical
  exact ∀ x : PlanePoint, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
    ((P.filter fun a =>
      (cellIco2 δ a ∩ (fun z : ℝ × ℝ => pt2 z.1 z.2) ⁻¹' ball x r).Nonempty).card : ℝ)
      ≤ C * r ^ s * P.card

/-- Orponen–Shmerkin, Proposition 3.9: the half-open union is contained
in the closed union. -/
theorem os39_halfOpen_subset (δ : ℝ) (P : Finset (ℤ × ℤ)) :
    os39HalfOpenUnion δ P ⊆ cellUnion2 δ P :=
  iUnion₂_mono fun a _ => cellIco2_subset_cell2 δ a

private theorem measurableSet_halfOpenUnion (δ : ℝ) (P : Finset (ℤ × ℤ)) :
    MeasurableSet (os39HalfOpenUnion δ P) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico.prod measurableSet_Ico

private theorem volume_halfOpenUnion {δ : ℝ} (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) :
    volume (os39HalfOpenUnion δ P) = ENNReal.ofReal (δ ^ 2 * P.card) := by
  rw [os39HalfOpenUnion, measure_biUnion_finset (pairwiseDisjoint_cellIco2 hδ P)
    fun a _ => measurableSet_Ico.prod measurableSet_Ico]
  simp only [volume_cellIco2 hδ.le, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]

/-- Orponen–Shmerkin, Proposition 3.9: the cell measure gives zero mass
to the complement of the union of the half-open squares. -/
theorem os39_cellMeasure_compl_halfOpenUnion {δ : ℝ} (hδ : 0 < δ)
    (P : Finset (ℤ × ℤ)) :
    cellMeasure δ P (os39HalfOpenUnion δ P)ᶜ = 0 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [cellMeasure, cellUnion2]
  · have := isProbabilityMeasure_cellMeasure' hδ hP
    have hmass : cellMeasure δ P (os39HalfOpenUnion δ P) = 1 := by
      rw [cellMeasure_apply, inter_eq_left.2 (os39_halfOpen_subset δ P),
        volume_halfOpenUnion hδ, ← volume_cellUnion2 hδ]
      exact ENNReal.inv_mul_cancel (volume_cellUnion2_pos hδ hP)
        (isCompact_cellUnion2 δ P).measure_lt_top.ne
    rw [prob_compl_eq_one_sub (measurableSet_halfOpenUnion δ P), hmass, tsub_self]

private theorem corner_mem_halfOpen {δ : ℝ} (hδ : 0 < δ) (a : ℤ × ℤ) :
    corner2 δ a ∈ cellIco2 δ a := by
  simp only [corner2, cellIco2, cellIco, mem_prod, mem_Ico]
  exact ⟨⟨le_rfl, by nlinarith⟩, ⟨le_rfl, by nlinarith⟩⟩

private theorem corner_mem_bigBall {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    {a : ℤ × ℤ} {x z : ℝ × ℝ}
    (hza : z ∈ cell2 δ a) (hz : z ∈ ball x r) :
    pt2 (corner2 δ a).1 (corner2 δ a).2 ∈ ball (pt2 x.1 x.2) (4 * r) := by
  have hr0 : 0 < r := hδ.trans_le hr
  simp only [cell2, cellIcc, mem_prod, mem_Icc] at hza
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
  have hx₀ : |(corner2 δ a).1 - x.1| ≤ 2 * r := by
    simp only [corner2]
    rw [abs_le]
    have hh := abs_lt.mp hz.1
    constructor <;> nlinarith [hza.1.1, hza.1.2, hh.1, hh.2]
  have hx₁ : |(corner2 δ a).2 - x.2| ≤ 2 * r := by
    simp only [corner2]
    rw [abs_le]
    have hh := abs_lt.mp hz.2
    constructor <;> nlinarith [hza.2.1, hza.2.2, hh.1, hh.2]
  have h₀ := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * r by positivity)).2 hx₀
  have h₁ := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * r by positivity)).2 hx₁
  rw [sq_abs] at h₀ h₁
  rw [mem_ball, dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ 4 * r by positivity)).mp
  rw [plane_norm_sq]
  simp only [PiLp.sub_apply, pt2_ofLp_zero, pt2_ofLp_one]
  nlinarith [sq_pos_of_pos hr0]

/-- Orponen–Shmerkin, Proposition 3.9: the exact dyadic-square count condition
implies the volume bound for product-metric balls with constant `4C`. -/
theorem os39_volume_ball_le {δ s C : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hC : 1 ≤ C) {P : Finset (ℤ × ℤ)}
    (hP : OS39DeltaSet δ s C P) (x : ℝ × ℝ) {r : ℝ} (hr : δ ≤ r) :
    volume (cellUnion2 δ P ∩ ball x r) ≤
      ENNReal.ofReal (4 * C * r ^ s) * volume (cellUnion2 δ P) := by
  classical
  have hr0 : 0 < r := hδ.trans_le hr
  have hC0 : 0 ≤ C := by linarith
  set F := P.filter (fun a => (cell2 δ a ∩ ball x r).Nonempty)
  have hsub : cellUnion2 δ P ∩ ball x r ⊆ cellUnion2 δ F := by
    rintro z ⟨hz, hzb⟩
    obtain ⟨a, ha, hza⟩ := mem_cellUnion2.mp hz
    exact mem_cellUnion2.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, z, hza, hzb⟩, hza⟩
  have hp4 : (4 * r) ^ s ≤ 4 * r ^ s := by
    rw [Real.mul_rpow (by norm_num) hr0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs1
  have hcount : (F.card : ℝ) ≤ 4 * C * r ^ s * P.card := by
    by_cases hr1 : 4 * r ≤ 1
    · let G := P.filter (fun a =>
        (cellIco2 δ a ∩ (fun z : ℝ × ℝ => pt2 z.1 z.2) ⁻¹'
          ball (pt2 x.1 x.2) (4 * r)).Nonempty)
      have hFG : F ⊆ G := by
        intro a ha
        obtain ⟨haP, z, hza, hzb⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨haP, corner2 δ a, corner_mem_halfOpen hδ a, ?_⟩
        exact corner_mem_bigBall hδ hr hza hzb
      have hcard : (F.card : ℝ) ≤ G.card := by
        exact_mod_cast Finset.card_le_card hFG
      have hG : (G.card : ℝ) ≤ C * (4 * r) ^ s * P.card :=
        hP (pt2 x.1 x.2) (4 * r) (by linarith) hr1
      calc (F.card : ℝ) ≤ G.card := hcard
        _ ≤ C * (4 * r) ^ s * P.card := hG
        _ ≤ C * (4 * r ^ s) * P.card := by gcongr
        _ = 4 * C * r ^ s * P.card := by ring
    · have h1 : 1 ≤ (4 * r) ^ s := Real.one_le_rpow (by linarith) hs
      have hfactor : 1 ≤ 4 * C * r ^ s := by
        have hh := h1.trans hp4
        calc (1 : ℝ) ≤ 4 * r ^ s := hh
          _ ≤ C * (4 * r ^ s) := by
            exact le_mul_of_one_le_left (by positivity) hC
          _ = _ := by ring
      have hcard : (F.card : ℝ) ≤ P.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact hcard.trans (le_mul_of_one_le_left (by positivity) hfactor)
  calc volume (cellUnion2 δ P ∩ ball x r) ≤ volume (cellUnion2 δ F) := measure_mono hsub
    _ = ENNReal.ofReal (δ ^ 2 * F.card) := volume_cellUnion2 hδ F
    _ ≤ ENNReal.ofReal (δ ^ 2 * (4 * C * r ^ s * P.card)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ = ENNReal.ofReal (4 * C * r ^ s) * volume (cellUnion2 δ P) := by
      rw [volume_cellUnion2 hδ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end Kolmogorov.PointToSet
