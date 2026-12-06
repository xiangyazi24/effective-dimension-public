/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionIndependenceMeasure
import EffectiveDimension.Projections.ZeroDimensionalSphere
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Logarithmic independence of spherical directions

Lutz--Stull, "Projection Theorems Using Effective Dimension", Theorem 4.4,
attributed to Calude--Zimand.

**Scope:** The combination theorem retains the sphere-grid estimate, an
almost-everywhere all-scale lower complexity estimate relative to the
fixed point, and quadratic exceptional-set bounds. The latter two are
not supplied at this strength by the imported project, so this result
is conditional and weaker than the printed Theorem 4.4.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Computability

/-- Both finite-precision noninterference inequalities hold with one
nonnegative constant valid at all scales.
Lutz--Stull, Theorem 4.4. -/
def IsSphericalDirectionIndependent (n : ℕ)
    (z e : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
    (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
      (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C ∧
    (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
      (directionPrecisionComplexity n (pointOracle z) e r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- The binary ceiling logarithm has less than one unit of rounding
overhead, giving the real logarithmic form of the loss.
Lutz--Stull, Theorem 4.4. -/
theorem directionLogBudget_le_realLog (r : ℕ) :
    (directionLogBudget r : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 2) + 2 := by
  have hpos : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hceiling :
      (Nat.clog 2 (r + 2) : ℝ) =
        (⌈Real.logb 2 ((r : ℝ) + 2)⌉₊ : ℝ) := by
    exact_mod_cast (Real.natCeil_logb_natCast 2 (r + 2)).symm
  have hlt : (Nat.clog 2 (r + 2) : ℝ) <
      Real.logb 2 ((r : ℝ) + 2) + 1 := by
    rw [hceiling]
    exact Nat.ceil_lt_add_one hpos
  dsimp only [directionLogBudget]
  push_cast
  linarith

/-- The sphere-grid upper bound and an all-scale relative lower bound
yield the second finite-precision noninterference estimate. A lower
effective-dimension bound alone is not enough for this argument.
Lutz--Stull, Theorem 4.4. -/
theorem directionConditionedComplexity_ae_of_grid
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (C : ℝ) (hC : 0 ≤ C)
    (hgrid : ∀ e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ r : ℕ,
      (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C)
    (hlower : ∀ᵐ e ∂directionSurfaceMeasure n,
      ∃ D : ℝ, ∀ r : ℕ,
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) ≤
          (directionPrecisionComplexity n (pointOracle z) e r : ℝ) + D) :
    ∀ᵐ e ∂directionSurfaceMeasure n, ∃ D : ℝ,
      0 ≤ D ∧ ∀ r : ℕ,
      (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
        (directionPrecisionComplexity n (pointOracle z) e r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + D := by
  have hs : ∀ᵐ e ∂directionSurfaceMeasure n,
      e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    change ∀ᵐ e ∂
      (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ≥0) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1),
      e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    exact self_mem_ae_restrict Metric.isClosed_sphere.measurableSet
  filter_upwards [hs, hlower] with e he ⟨D, hD⟩
  refine ⟨C + |D|, by linarith [abs_nonneg D], ?_⟩
  intro r
  have hupper := hgrid e he r
  have hlow := hD r
  linarith only [hupper, hlow, le_abs_self D]

/-- Two logarithmic noninterference estimates combine into one
all-scale independence conclusion, conditional on grid, relative
randomness and quadratic bad-event hypotheses.
Lutz--Stull, Theorem 4.4. -/
theorem sphericalDirectionIndependence_ae_of_massAndGrid
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (C : ℝ) (hC : 0 ≤ C)
    (hgrid : ∀ e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ r : ℕ,
      (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C)
    (hlower : ∀ᵐ e ∂directionSurfaceMeasure n,
      ∃ D : ℝ, ∀ r : ℕ,
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) ≤
          (directionPrecisionComplexity n (pointOracle z) e r : ℝ) + D)
    (hbad : ∀ r : ℕ,
      directionSurfaceMeasure n (directionPrecisionBadEvent n z r) ≤
        (((r + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) :
    ∀ᵐ e ∂directionSurfaceMeasure n,
      IsSphericalDirectionIndependent n z e := by
  have hfirst :=
    directionPrecisionComplexity_ae_of_quadraticBad
      n z (directionSurfaceMeasure n) hbad
  have hsecond :=
    directionConditionedComplexity_ae_of_grid n z C hC hgrid hlower
  filter_upwards [hfirst, hsecond] with e ⟨c, hc⟩ ⟨D, hD, hsecond'⟩
  have hB : 0 ≤ C + D + (c : ℝ) + 4 := by positivity
  refine ⟨C + D + (c : ℝ) + 4, hB, ?_⟩
  intro r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hbudget := directionLogBudget_le_realLog r
  have hfirstNat := hc r
  have hfirstReal :
      (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
        (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
          (directionLogBudget r : ℝ) + (c : ℝ) := by
    exact_mod_cast hfirstNat
  have hsecondReal := hsecond' r
  constructor
  · have hscale : 2 * Real.logb 2 ((r : ℝ) + 2) ≤
        (C + D + (c : ℝ) + 4) *
          Real.logb 2 ((r : ℝ) + 2) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      linarith
    linarith only [hfirstReal, hbudget, hscale, hC, hD,
      Nat.cast_nonneg (α := ℝ) c]
  · have hscale : C * Real.logb 2 ((r : ℝ) + 2) ≤
        (C + D + (c : ℝ) + 4) *
          Real.logb 2 ((r : ℝ) + 2) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      linarith
    linarith only [hsecondReal, hscale, hC, hD,
      Nat.cast_nonneg (α := ℝ) c]

/-- In dimension zero the unit sphere is empty and the independence
conclusion holds vacuously for every fixed point.
Lutz--Stull, Theorem 4.4. -/
theorem sphericalDirectionIndependence_zero
    (z : EuclideanSpace ℝ (Fin 0)) :
    ∀ᵐ e ∂directionSurfaceMeasure 0,
      IsSphericalDirectionIndependent 0 z e := by
  simpa only [directionSurfaceMeasure, Nat.zero_sub, Nat.cast_zero] using
    (euclidean_ae_zero_unitSphere
      (μ := (Measure.hausdorffMeasure (0 : ℝ≥0) :
        Measure (EuclideanSpace ℝ (Fin 0))))
      (P := IsSphericalDirectionIndependent 0 z))

end Kolmogorov.PointToSet
