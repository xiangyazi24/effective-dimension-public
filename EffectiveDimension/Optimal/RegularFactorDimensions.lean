/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.OneDimensionalOptimalTransport
import EffectiveDimension.Dimension.PackingLipschitz
import EffectiveDimension.SelfSimilar.MoranFalconer
import EffectiveDimension.SelfSimilar.VariableRatioCylinders
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular Euclidean factors

The origin is a zero-dimensional regular factor. A two-map
self-similar attractor with contraction ratio one half has both
Hausdorff and packing dimension one and supplies the positive
regular factor in the product induction.

D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorem 22; Lutz–Mayordomo, Corollary 6.7.
-/

namespace Kolmogorov.PointToSet

open Filter TopologicalSpace
open Metric
open scoped Topology ENNReal NNReal

/-- The modified upper box dimension is at most the upper box
dimension. Falconer, Fractal Geometry, Section 3.3. -/
private theorem modifiedUpperBoxDimension_le_upperBoxDimension
    {X : Type*} [MetricSpace X] (Z : Set X) :
    modifiedUpperBoxDimension Z ≤ upperBoxDimension Z := by
  have hCover : Z ⊆ ⋃ _ : ℕ, Z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨0, hz⟩
  calc
    modifiedUpperBoxDimension Z ≤
        ⨆ _ : ℕ, upperBoxDimension Z := by
      unfold modifiedUpperBoxDimension
      exact iInf_le_of_le (fun _ : ℕ => Z)
        (iInf_le_of_le hCover le_rfl)
    _ = upperBoxDimension Z := by
      simp only [iSup_const]

/-- The upper box dimension of a singleton in a metric space is zero.
Falconer, Fractal Geometry, Section 3.3. -/
private theorem upperBoxDimension_singleton
    {X : Type*} [MetricSpace X] (x : X) :
    upperBoxDimension ({x} : Set X) = 0 := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  simp [Metric.externalCoveringNumber_singleton, pressureRate, pressureLog]
  have hev : ∀ᶠ n : ℕ in atTop,
      ((if n = 0 then (⊥ : EReal) else 0).toENNReal) = (0 : ℝ≥0∞) :=
    eventually_atTop.2 ⟨1, fun n hn =>
      by simp [Nat.one_le_iff_ne_zero.mp hn]⟩
  rw [limsup_congr hev, limsup_const]

/-- A singleton in a separable metric space has packing dimension zero.
Falconer, Fractal Geometry, Section 3.3. -/
private theorem metricPackingDimension_singleton_general
    {X : Type*} [MetricSpace X] [SeparableSpace X] (x : X) :
    metricPackingDimension ({x} : Set X) = 0 := by
  rw [packingEqModifiedUpperBox]
  exact le_antisymm
    ((modifiedUpperBoxDimension_le_upperBoxDimension ({x} : Set X)).trans
      (upperBoxDimension_singleton x).le) bot_le

/-- The origin in a finite-dimensional Euclidean space has Hausdorff
dimension zero. Stull, Theorem 22. -/
theorem dimH_singleton_zero_euclidean (n : ℕ) :
    dimH ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 := by
  simp

/-- The origin in a finite-dimensional Euclidean space has packing
dimension zero. Stull, Theorem 22. -/
theorem metricPackingDimension_singleton_euclidean (n : ℕ) :
    metricPackingDimension
      ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 := by
  simpa using
    (metricPackingDimension_singleton_general
      (0 : EuclideanSpace ℝ (Fin n)))

/-- The origin is regular for the Hausdorff/packing product theorem.
Stull, Theorem 22. -/
theorem singleton_euclidean_regular (n : ℕ) :
    dimH ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) =
      metricPackingDimension ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) := by
  rw [dimH_singleton_zero_euclidean,
    metricPackingDimension_singleton_euclidean]

noncomputable section

private def unitRegularOnePoint (t : ℝ) : VariableRatioSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => t)

private theorem unitRegularOneDist (x y : VariableRatioSpace 1) :
    dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq]
  simp

private def unitRegularShift (i : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (i.val : ℝ)

private def unitRegularStep (i : Fin 2) (x : VariableRatioSpace 1) :
    VariableRatioSpace 1 :=
  unitRegularOnePoint (x 0 / 2 + unitRegularShift i)

private theorem unitRegularStep_dist (i : Fin 2)
    (x y : VariableRatioSpace 1) :
    dist (unitRegularStep i x) (unitRegularStep i y) =
      (1 / 2 : ℝ) * dist x y := by
  calc
    dist (unitRegularStep i x) (unitRegularStep i y) =
        dist ((unitRegularStep i x) 0) ((unitRegularStep i y) 0) :=
      unitRegularOneDist _ _
    _ = (1 / 2 : ℝ) * dist (x 0) (y 0) := by
      rw [Real.dist_eq, Real.dist_eq]
      simp only [unitRegularStep, unitRegularOnePoint]
      have hsub :
          (x 0 / 2 + unitRegularShift i) -
              (y 0 / 2 + unitRegularShift i) =
            (x 0 - y 0) / 2 := by
        ring
      rw [hsub, abs_div]
      norm_num
      ring
    _ = (1 / 2 : ℝ) * dist x y := by
      rw [unitRegularOneDist]

private theorem unitRegularStep_surjective (i : Fin 2) :
    Function.Surjective (unitRegularStep i) := by
  intro y
  refine ⟨unitRegularOnePoint (2 * (y 0 - unitRegularShift i)), ?_⟩
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [unitRegularStep, unitRegularOnePoint]

/-- The two contraction ratios of the unit-interval self-similar
system are one half. Lutz–Mayordomo (2008), equation (1.1). -/
def unitRegularRatios : VariableRatioSystem 2 where
  card_ge_two := le_rfl
  ratio := fun _ => (1 / 2 : ℝ)
  ratio_pos := by intro i; norm_num
  ratio_lt_one := by intro i; norm_num

/-- The two onto similarities have ratio one half and translations
zero and one half. Lutz–Mayordomo (2008), Sections 3–4. -/
def unitRegularIFS : VariableRatioIFS 1 2 where
  ratios := unitRegularRatios
  step := unitRegularStep
  step_dist := by
    intro i x y
    exact unitRegularStep_dist i x y
  step_surjective := by
    intro i
    exact unitRegularStep_surjective i

/-- The open interval in the sole Euclidean coordinate.
Lutz–Mayordomo (2008), Section 3, open set condition. -/
def unitRegularOpenInterval : Set (VariableRatioSpace 1) :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-- The half-scale similarities satisfy the open set condition with
the open unit interval. Lutz–Mayordomo (2008), Section 3. -/
theorem unitRegularIFS_openSetCondition :
    VariableRatioOSC unitRegularIFS unitRegularOpenInterval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨unitRegularOnePoint (1 / 2), ?_⟩
    norm_num [unitRegularOpenInterval, unitRegularOnePoint]
  · change IsOpen
      ((fun x : VariableRatioSpace 1 => x 0) ⁻¹' Set.Ioo (0 : ℝ) 1)
    have hcoord : Continuous
        (fun x : VariableRatioSpace 1 => x (0 : Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).preimage hcoord
  · have hsub :
        unitRegularOpenInterval ⊆
          Metric.closedBall (0 : VariableRatioSpace 1) 1 := by
      intro x hx
      change 0 < x 0 ∧ x 0 < 1 at hx
      rw [Metric.mem_closedBall, unitRegularOneDist]
      simpa [Real.dist_eq, abs_of_nonneg hx.1.le] using hx.2.le
    exact Metric.isBounded_closedBall.subset hsub
  · intro i z hz
    rcases hz with ⟨x, hx, rfl⟩
    change 0 < x 0 / 2 + unitRegularShift i ∧
      x 0 / 2 + unitRegularShift i < 1
    change 0 < x 0 ∧ x 0 < 1 at hx
    fin_cases i <;> simp [unitRegularShift] <;>
      constructor <;> nlinarith [hx.1, hx.2]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    change 0 < x 0 ∧ x 0 < 1 at hx
    change 0 < y 0 ∧ y 0 < 1 at hy
    have h := congrArg (fun v : VariableRatioSpace 1 => v 0) hxy
    simp [unitRegularIFS, unitRegularStep, unitRegularOnePoint] at h
    have hcoord :
        x 0 / 2 + unitRegularShift i =
          y 0 / 2 + unitRegularShift j := h.symm
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · norm_num [unitRegularShift] at hcoord
      linarith [hx.2, hy.1]
    · norm_num [unitRegularShift] at hcoord
      linarith [hx.1, hy.2]
    · exact hij rfl

/-- The half-scale system has similarity dimension one. Its Moran
equation is 2 * (1/2)^1 = 1. Lutz–Mayordomo (2008), equation (1.1). -/
theorem unitRegularSimilarityDimension :
    IsSimilarityDimension unitRegularRatios 1 := by
  constructor
  · norm_num
  · unfold similarityPowerSum
    rw [Fin.sum_univ_succ]
    norm_num [unitRegularRatios, Real.rpow_one]

/-- The one-dimensional unit-interval attractor, as the range of its
symbolic coding map. Lutz–Mayordomo (2008), Theorem 4.6. -/
def unitRegularSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (variableCodingMap unitRegularIFS)

/-- The unit-interval attractor is nonempty.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem unitRegularSet_nonempty : unitRegularSet.Nonempty := by
  refine ⟨variableCodingMap unitRegularIFS (fun _ => (0 : Fin 2)), ?_⟩
  exact ⟨fun _ => (0 : Fin 2), rfl⟩

/-- The unit-interval attractor has Hausdorff dimension one.
Lutz–Mayordomo (2008), Corollary 6.7, Moran–Falconer theorem. -/
theorem unitRegularSet_dimH :
    dimH unitRegularSet = ENNReal.ofReal 1 := by
  have h := variableRatioAttractor_moranFalconer
    (n := 1) (k := 2) (by decide)
    unitRegularIFS unitRegularIFS_openSetCondition
    (1 : ℝ) unitRegularSimilarityDimension
  simpa only [unitRegularSet] using h.1

/-- The unit-interval attractor has metric packing dimension one.
Lutz–Mayordomo (2008), Corollary 6.7, Moran–Falconer theorem. -/
theorem unitRegularSet_metricPackingDimension :
    metricPackingDimension unitRegularSet = ENNReal.ofReal 1 := by
  have h := variableRatioAttractor_moranFalconer
    (n := 1) (k := 2) (by decide)
    unitRegularIFS unitRegularIFS_openSetCondition
    (1 : ℝ) unitRegularSimilarityDimension
  simpa only [unitRegularSet] using h.2

/-- The unit-interval attractor is regular for the
Hausdorff/packing product theorem. Stull, Lemma 21. -/
theorem unitRegularSet_regular :
    dimH unitRegularSet = metricPackingDimension unitRegularSet := by
  rw [unitRegularSet_dimH, unitRegularSet_metricPackingDimension]

end

end Kolmogorov.PointToSet
