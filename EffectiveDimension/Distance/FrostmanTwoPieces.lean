/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Basic

/-!
# Two separated Frostman pieces

The restriction and separation steps in Stull, "Pinned distance
sets using effective dimension", Lemma 30. A Frostman measure can
be restricted to a closed set of positive measure without changing
its exponent or ball-growth constant. A nonzero atomless finite
measure has two distinct support points; closed balls around those
points give two separated compact pieces.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- Restricting a Frostman witness to a closed set of positive
measure preserves its exponent and ball-growth constant. The new
support is contained in the intersection with the old support set.
Stull, Lemma 30. -/
noncomputable def FrostmanMeasureWitness.restrict
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t)
    (S : Set PlanePoint) (hS : IsClosed S)
    (hμS : w.measure S ≠ 0) :
    FrostmanMeasureWitness (K ∩ S) t := by
  letI : IsFiniteMeasure w.measure := w.finite
  refine
    { measure := w.measure.restrict S
      finite := inferInstance
      nonzero := ?_
      supported := ?_
      constant := w.constant
      growth := ?_ }
  · intro hzero
    apply hμS
    exact (Measure.restrict_eq_zero).mp hzero
  · rw [Measure.restrict_apply' hS.measurableSet]
    have hsubset : (K ∩ S)ᶜ ∩ S ⊆ Kᶜ := by
      intro x hx
      change x ∉ K
      intro hxK
      exact hx.1 ⟨hxK, hx.2⟩
    exact measure_mono_null hsubset w.supported
  · refine
      { exponent_pos := w.growth.exponent_pos
        constant_pos := w.growth.constant_pos
        bound := ?_ }
    intro x r hr
    calc
      (w.measure.restrict S) (Metric.ball x r) ≤
          w.measure (Metric.ball x r) :=
        Measure.le_iff'.1 Measure.restrict_le_self _
      _ ≤ ENNReal.ofReal (w.constant * r ^ (t : ℝ)) :=
        w.growth.bound x r hr

/-- A support point has positive measure in every open ball about
it, and hence in the corresponding closed ball. Stull, Lemma 30. -/
private theorem FrostmanMeasureWitness.measure_closedBall_pos_of_mem_support
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) (p : PlanePoint)
    (hp : p ∈ w.measure.support) {r : ℝ} (hr : 0 < r) :
    0 < w.measure (Metric.closedBall p r) := by
  have hball : 0 < w.measure (Metric.ball p r) :=
    (MeasureTheory.Measure.mem_support_iff_forall p).mp hp
      (Metric.ball p r) (Metric.ball_mem_nhds p hr)
  have hsubset : Metric.ball p r ⊆ Metric.closedBall p r := by
    intro x hx
    exact Metric.mem_closedBall.mpr
      (le_of_lt (Metric.mem_ball.mp hx))
  exact lt_of_lt_of_le hball (measure_mono hsubset)

/-- A finite nonzero Frostman measure with positive exponent has
two distinct points in its support. Atomlessness rules out a
singleton support, while the support is conull in the planar
Euclidean space. Stull, Lemma 30. -/
private theorem FrostmanMeasureWitness.exists_two_support_points
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) :
    ∃ p q : PlanePoint,
      p ∈ w.measure.support ∧ q ∈ w.measure.support ∧ p ≠ q := by
  let : IsFiniteMeasure w.measure := w.finite
  by_contra h
  have hsub : w.measure.support.Subsingleton := by
    intro p hp q hq
    by_contra hpq
    exact h ⟨p, q, hp, hq, hpq⟩
  obtain ⟨p, hp⟩ :=
    MeasureTheory.Measure.nonempty_support w.nonzero
  have hsubset :
      ({p}ᶜ : Set PlanePoint) ⊆ w.measure.supportᶜ := by
    intro x hx hxSupport
    exact hx (hsub hxSupport hp)
  have hcompl : w.measure ({p}ᶜ) = 0 :=
    measure_mono_null hsubset
      (MeasureTheory.Measure.measure_compl_support (μ := w.measure))
  have hsingle : w.measure ({p} : Set PlanePoint) = 0 :=
    w.measure_singleton_eq_zero p
  have huniv : w.measure Set.univ = 0 := by
    calc
      w.measure Set.univ =
          w.measure ({p} : Set PlanePoint) + w.measure ({p}ᶜ) :=
        (measure_add_measure_compl (measurableSet_singleton p)).symm
      _ = 0 := by rw [hsingle, hcompl]; simp
  have hpos : 0 < w.measure Set.univ :=
    MeasureTheory.Measure.measure_univ_pos.mpr w.nonzero
  exact (ne_of_gt hpos) huniv

/-- Every compact planar Frostman support of positive exponent
contains two compact pieces at positive distance, each carrying a
Frostman witness with the same exponent. The two pieces are
restrictions of the original measure to closed balls about distinct
support points. Stull, Lemma 30. -/
theorem FrostmanMeasureWitness.exists_two_separated
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) (hK : IsCompact K) :
    ∃ K₁ K₂ : Set PlanePoint,
      IsCompact K₁ ∧ IsCompact K₂ ∧
      K₁ ⊆ K ∧ K₂ ⊆ K ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ a ∈ K₁, ∀ b ∈ K₂, δ ≤ dist a b) ∧
        Disjoint K₁ K₂ ∧
        Nonempty (FrostmanMeasureWitness K₁ t) ∧
        Nonempty (FrostmanMeasureWitness K₂ t) := by
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    w.exists_two_support_points
  have hd : 0 < dist p q := dist_pos.mpr hpq
  let R : ℝ := dist p q / 3
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hRdef : R = dist p q / 3 := rfl
  have hSp : 0 < w.measure (Metric.closedBall p R) :=
    w.measure_closedBall_pos_of_mem_support p hp hR
  have hSq : 0 < w.measure (Metric.closedBall q R) :=
    w.measure_closedBall_pos_of_mem_support q hq hR
  let K₁ : Set PlanePoint := K ∩ Metric.closedBall p R
  let K₂ : Set PlanePoint := K ∩ Metric.closedBall q R
  have hK₁compact : IsCompact K₁ := by
    apply hK.of_isClosed_subset
    · exact hK.isClosed.inter Metric.isClosed_closedBall
    · exact Set.inter_subset_left
  have hK₂compact : IsCompact K₂ := by
    apply hK.of_isClosed_subset
    · exact hK.isClosed.inter Metric.isClosed_closedBall
    · exact Set.inter_subset_left
  have hK₁sub : K₁ ⊆ K := Set.inter_subset_left
  have hK₂sub : K₂ ⊆ K := Set.inter_subset_left
  have hw₁ : FrostmanMeasureWitness K₁ t := by
    dsimp [K₁]
    exact w.restrict (Metric.closedBall p R)
      Metric.isClosed_closedBall hSp.ne'
  have hw₂ : FrostmanMeasureWitness K₂ t := by
    dsimp [K₂]
    exact w.restrict (Metric.closedBall q R)
      Metric.isClosed_closedBall hSq.ne'
  have hsep : ∀ a ∈ K₁, ∀ b ∈ K₂, R ≤ dist a b := by
    intro a ha b hb
    change a ∈ K ∩ Metric.closedBall p R at ha
    change b ∈ K ∩ Metric.closedBall q R at hb
    have hpa : dist p a ≤ R := by
      simpa [dist_comm] using (Metric.mem_closedBall.mp ha.2)
    have hbq : dist b q ≤ R :=
      Metric.mem_closedBall.mp hb.2
    have htri : dist p q ≤ dist p a + dist a b + dist b q :=
      dist_triangle4 p a b q
    linarith only [hpa, hbq, htri, hRdef]
  have hdisj : Disjoint K₁ K₂ := by
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    have hxsep := hsep x hx₁ x hx₂
    have hxle : R ≤ 0 := by simpa using hxsep
    exact (not_le_of_gt hR) hxle
  exact ⟨K₁, K₂, hK₁compact, hK₂compact, hK₁sub, hK₂sub,
    R, hR, hsep, hdisj, ⟨hw₁⟩, ⟨hw₂⟩⟩

/-- For exponent t greater than one, a compact planar Frostman
support contains two disjoint compact subsets at positive distance,
each supporting a t-Frostman witness. This is the two-piece
reduction used in Stull, Lemma 30. -/
theorem FrostmanMeasureWitness.exists_two_disjoint_of_one_lt
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) (hK : IsCompact K)
    (_ht : 1 < t) :
    ∃ K₁ K₂ : Set PlanePoint,
      IsCompact K₁ ∧ IsCompact K₂ ∧
      K₁ ⊆ K ∧ K₂ ⊆ K ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ a ∈ K₁, ∀ b ∈ K₂, δ ≤ dist a b) ∧
        Disjoint K₁ K₂ ∧
        Nonempty (FrostmanMeasureWitness K₁ t) ∧
        Nonempty (FrostmanMeasureWitness K₂ t) :=
  w.exists_two_separated hK

end

end Kolmogorov.PointToSet
