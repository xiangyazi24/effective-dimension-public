/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27Unif
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Empty-set obstruction to Orponen–Shmerkin–Wang, Theorem 2.7

Definitions 2.5–2.6 and the closed-ball convention of Section 1.6
give a zero covering number for the empty set, which satisfies the
normalized nonconcentration condition without any nonemptiness premise.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open scoped ENNReal

/-- The affine lines of Orponen–Shmerkin–Wang, Definition 2.6:
a one-dimensional direction and the perpendicular offset of the line. -/
structure OSWAffineLine where
  direction : Submodule ℝ PlanePoint
  dim_direction : Module.finrank ℝ direction = 1
  offset : PlanePoint
  offset_perp : offset ∈ direction.orthogonal

/-- The distance of Orponen–Shmerkin–Wang, Definition 2.6, using
the operator norm of the ambient orthogonal projections. -/
def oswLineDist (L M : OSWAffineLine) : ℝ :=
  ‖L.direction.starProjection - M.direction.starProjection‖ + ‖L.offset - M.offset‖

/-- The closed δ-neighborhood of the affine line, as in
Orponen–Shmerkin–Wang, Section 1.6 and Definition 2.6. -/
def oswMetricTube (δ : ℝ) (L : OSWAffineLine) : Set PlanePoint :=
  {x | ‖x - L.offset - L.direction.starProjection (x - L.offset)‖ ≤ δ}

/-- The closed-ball covering number of Orponen–Shmerkin–Wang,
Section 1.6, for an ambient distance function (in particular
the Euclidean and affine-line distances). -/
def oswClosedCoveringNumber {A : Type*} (d : A → A → ℝ)
    (δ : ℝ) (S : Set A) : ℝ≥0∞ :=
  ⨅ F : Finset A, ⨅ (_ : S ⊆ ⋃ c ∈ F, {y | d c y ≤ δ}), (F.card : ℝ≥0∞)

/-- The empty set has covering number zero in the sense of
Orponen–Shmerkin–Wang, Section 1.6. -/
@[simp] theorem oswClosedCoveringNumber_empty {A : Type*} (d : A → A → ℝ) (δ : ℝ) :
    oswClosedCoveringNumber d δ ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  unfold oswClosedCoveringNumber
  exact iInf_le_of_le (∅ : Finset A) (iInf_le_of_le (Set.empty_subset _) (by simp))

/-- The printed normalized nonconcentration condition of
Orponen–Shmerkin–Wang, Definition 2.5, with no nonemptiness assumption. -/
def OSWMetricDeltaSet {A : Type*} (d : A → A → ℝ) (δ s C : ℝ) (S : Set A) : Prop :=
  0 < δ ∧ 0 ≤ s ∧ 0 < C ∧ ∀ x : A, ∀ r : ℝ, δ ≤ r →
    oswClosedCoveringNumber d δ (S ∩ {y | d x y ≤ r}) ≤
      ENNReal.ofReal (C * r ^ s) * oswClosedCoveringNumber d δ S

/-- Orponen–Shmerkin–Wang, Definition 2.5, allows the empty set
for every admissible parameter triple. -/
theorem oswMetricDeltaSet_empty {A : Type*} (d : A → A → ℝ)
    {δ s C : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hC : 0 < C) :
    OSWMetricDeltaSet d δ s C ∅ := by
  refine ⟨hδ, hs, hC, ?_⟩
  intro x r hr
  simp

/-- The estimate in Orponen–Shmerkin–Wang, Theorem 2.7, for
given exponents and cutoff. Each family of δ-tubes is identified
with its set of underlying affine lines; `T` is the ambient family. -/
def OSWThm27Estimate (T : ℝ → Set OSWAffineLine) (s t ε δ₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Set PlanePoint) (Tx : PlanePoint → Set OSWAffineLine),
      X ⊆ Metric.closedBall 0 1 →
      OSWMetricDeltaSet dist δ t (δ ^ (-ε)) X →
      (∀ x ∈ X, Tx x ⊆ T δ ∧
        OSWMetricDeltaSet oswLineDist δ s (δ ^ (-ε)) (Tx x) ∧
        ∀ L ∈ Tx x, x ∈ oswMetricTube δ L) →
      ENNReal.ofReal (δ ^ (-(2 * s + ε))) ≤
        oswClosedCoveringNumber oswLineDist δ (⋃ x ∈ X, Tx x)

/-- Orponen–Shmerkin–Wang, Theorem 2.7, as printed, including
uniformity of ε on every compact subset of the admissible exponent region. -/
def OSWTheorem27Printed (T : ℝ → Set OSWAffineLine) : Prop :=
  (∀ s t : ℝ, 0 < s → s < 1 → s < t → t < 2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27Estimate T s t ε δ₀) ∧
  (∀ K : Set (ℝ × ℝ), IsCompact K →
    K ⊆ {q | 0 < q.1 ∧ q.1 < 1 ∧ q.1 < q.2 ∧ q.2 < 2} →
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K,
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27Estimate T q.1 q.2 ε δ₀)

/-- Orponen–Shmerkin–Wang, Theorem 2.7: the empty point set
contradicts the estimate at any positive scale cutoff, for any
ambient tube family and any nonnegative point exponent. -/
theorem osw_thm_27_empty_instance (T : ℝ → Set OSWAffineLine)
    {s t ε δ₀ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 < δ₀) :
    ¬ OSWThm27Estimate T s t ε δ₀ := by
  intro h
  have hnc := oswMetricDeltaSet_empty (dist : PlanePoint → PlanePoint → ℝ)
    (δ := δ₀) (s := t) (C := δ₀ ^ (-ε)) hδ₀ ht (Real.rpow_pos_of_pos hδ₀ _)
  have hbad := h δ₀ hδ₀ le_rfl ∅ (fun _ => ∅) (Set.empty_subset _) hnc (by simp)
  have hpos : 0 < ENNReal.ofReal (δ₀ ^ (-(2 * s + ε))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ₀ _)
  simpa using (not_le_of_gt hpos) (by simpa using hbad)

/-- Orponen–Shmerkin–Wang, Theorem 2.7, is false as printed:
Definition 2.5 permits an empty set of points. The failure is
independent of the ambient family of tubes. -/
theorem osw_thm_27_printed_false (T : ℝ → Set OSWAffineLine) :
    ¬ OSWTheorem27Printed T := by
  intro h
  obtain ⟨ε, _, δ₀, hδ₀, hest⟩ :=
    h.1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact osw_thm_27_empty_instance T (by norm_num) hδ₀ hest

end

end Kolmogorov.PointToSet
