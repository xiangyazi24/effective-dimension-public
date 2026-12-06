/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTubeRadial

/-! Coordinate swap and its action on the planar Frostman and tube estimates. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped NNReal

/-- Interchange the two Euclidean coordinates without changing distance. -/
noncomputable def oswCoordinateSwap : PlanePoint ≃ₗᵢ[ℝ] PlanePoint :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

@[simp] theorem oswCoordinateSwap_zero (x : PlanePoint) :
    (oswCoordinateSwap x).ofLp 0 = x.ofLp 1 := by
  change x.ofLp ((Equiv.swap (0 : Fin 2) 1).symm 0) = _
  simp

@[simp] theorem oswCoordinateSwap_one (x : PlanePoint) :
    (oswCoordinateSwap x).ofLp 1 = x.ofLp 0 := by
  change x.ofLp ((Equiv.swap (0 : Fin 2) 1).symm 1) = _
  simp

@[simp] theorem oswCoordinateSwap_symm :
    oswCoordinateSwap.symm = oswCoordinateSwap := by
  simp [oswCoordinateSwap, LinearIsometryEquiv.piLpCongrLeft_symm]

/-- Swapping the two plane coordinates twice is the identity. -/
theorem oswCoordinateSwap_involutive :
    Function.Involutive (oswCoordinateSwap : PlanePoint → PlanePoint) := by
  intro x
  simpa only [oswCoordinateSwap_symm] using oswCoordinateSwap.symm_apply_apply x

/-- The coordinate swap of the plane is an isometry. -/
theorem isometry_oswCoordinateSwap : Isometry (oswCoordinateSwap : PlanePoint → PlanePoint) :=
  oswCoordinateSwap.isometry

/-- A planar linear isometric equivalence preserves the Frostman exponent
and the bound constant upon pushing the measure forward. -/
theorem FrostmanBallBound.map_linearIsometryEquiv
    {μ : Measure PlanePoint} {s : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ s C) (T : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) :
    FrostmanBallBound (Measure.map T μ) s C := by
  refine ⟨h.exponent_pos, h.constant_pos, ?_⟩
  intro z r hr
  rw [Measure.map_apply T.continuous.measurable isOpen_ball.measurableSet]
  have heq : T ⁻¹' ball z r = ball (T.symm z) r := by
    ext y
    change dist (T y) z < r ↔ dist y (T.symm z) < r
    conv_lhs => rw [← T.apply_symm_apply z, T.isometry.dist_eq]
  rw [heq]
  exact h.bound _ _ hr

/-- Tubes transport exactly, with no loss and no change of the open radius. -/
theorem preimage_pinLineTube_linearIsometryEquiv
    (T : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) (x e : PlanePoint) (r : ℝ) :
    T ⁻¹' pinLineTube (T x) (T e) r = pinLineTube x e r := by
  ext y
  change (∃ t : ℝ, dist (T y) (T x+t • T e) < r) ↔
    (∃ t : ℝ, dist y (x+t • e) < r)
  have hd (t : ℝ) : dist (T y) (T x+t • T e) = dist y (x+t • e) := by
    rw [← T.map_smul, ← T.map_add, T.isometry.dist_eq]
  simp only [hd]

/-- The tube around a line through a pin is measurable. -/
theorem measurableSet_pinLineTube (x e : PlanePoint) (r : ℝ) :
    MeasurableSet (pinLineTube x e r) := by
  have h : pinLineTube x e r = ⋃ t : ℝ, ball (x+t • e) r := by
    ext y
    simp [pinLineTube, mem_ball]
  rw [h]
  exact (isOpen_iUnion fun _ => isOpen_ball).measurableSet

/-- An exact tube-mass identity under the same pushforward. -/
theorem map_apply_pinLineTube_linearIsometryEquiv
    (μ : Measure PlanePoint) (T : PlanePoint ≃ₗᵢ[ℝ] PlanePoint)
    (x e : PlanePoint) (r : ℝ) :
    Measure.map T μ (pinLineTube (T x) (T e) r) = μ (pinLineTube x e r) := by
  rw [Measure.map_apply T.continuous.measurable (measurableSet_pinLineTube _ _ _),
    preimage_pinLineTube_linearIsometryEquiv]

end Kolmogorov.PointToSet
