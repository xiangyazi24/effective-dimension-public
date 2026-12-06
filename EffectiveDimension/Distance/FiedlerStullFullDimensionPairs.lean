/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullHausdorffWitness
import EffectiveDimension.Distance.FiedlerStullPinnedPackingSqrtTwo
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A fixed pin with full-dimensional targets in every open ball

Fiedler–Stull, arXiv:2309.11701, Lemma 39 and the hypotheses of
Lemmas 22 and 27, Theorem 32 and Corollary 33. An equivalent finite
measure supplies a common retention oracle for planar volume.
A countable family of compact balls supplies critical Frostman witnesses.
One positive-volume compact ball suffices to choose a pin outside all
the corresponding exceptional sets.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- Restricted planar volume is a nonzero critical Frostman measure
on any closed ball of positive radius, as needed in Fiedler–Stull
(2309.11701), Lemma 39. -/
private def closedBallFrostman (c : PlanePoint) (ρ : ℝ) (hρ : 0 < ρ) :
    FrostmanMeasureWitness (Metric.closedBall c ρ) 2 where
  measure := (volume : Measure PlanePoint).restrict (Metric.closedBall c ρ)
  finite := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  nonzero := by
    intro hzero
    have hmass : (volume : Measure PlanePoint) (Metric.closedBall c ρ) = 0 :=
      Measure.restrict_eq_zero.mp hzero
    rw [EuclideanSpace.volume_closedBall_fin_two] at hmass
    exact (mul_ne_zero
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne') hmass
  supported := by
    rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
    simp
  constant := Real.pi
  growth := by
    refine ⟨by norm_num, Real.pi_pos, ?_⟩
    intro x r hr
    calc
      _ ≤ (volume : Measure PlanePoint) (Metric.ball x r) :=
        Measure.restrict_apply_le _ _
      _ = (ENNReal.ofReal r) ^ 2 * ENNReal.ofReal Real.pi :=
        EuclideanSpace.volume_ball_fin_two x r
      _ = ENNReal.ofReal (Real.pi * r ^ ((2 : ℝ≥0) : ℝ)) := by
        rw [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, Real.rpow_two,
          ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr.le]
        exact mul_comm _ _

/-- A lower effective dimension of two forces both relative dimensions
of a planar point to equal two by the ambient upper bound; this is the
full-dimensional specialization of the dimension hypotheses in
Fiedler–Stull (2309.11701), Theorem 32. -/
private theorem planarDimensions_eq_two (A : Set ℕ) (y : PlanePoint)
    (hy : (2 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A y).1) :
    staticPointDimensions (euclideanPresentation 2) A y = (2, 2) := by
  have hlu := euclidean_lower_relative_dimension_le_upper 2 A y
  have hu : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ (2 : ℝ≥0∞) :=
    euclidean_upper_relative_dimension_le_ambient 2 A y
  exact Prod.ext (le_antisymm (hlu.trans hu) hy) (le_antisymm hu (hy.trans hlu))

/-- Fiedler–Stull (2309.11701), the conditions of §4 and the
hypotheses of Lemmas 22 and 27 and Theorem 32: distinct planar points
of full lower and upper effective dimension satisfying the direction
and retention conditions, with the additional oracle empty. -/
def FS2309FullPair (A : Set ℕ) (x y : PlanePoint) : Prop :=
  x ≠ y ∧
  staticPointDimensions (euclideanPresentation 2) A x = (2,2) ∧
  staticPointDimensions (euclideanPresentation 2) A y = (2,2) ∧
  PinnedConditionC2 A x y ∧
  PinnedConditionC4 A x y ∧
  PinnedRetains A (oracleJoin (oracleJoin A (pointOracle x)) ∅) y ∧
  PinnedConditionC5 A (pinnedRadialDirection x y) y

/-- Fiedler–Stull (2309.11701), Lemma 39 at exponent two:
one base oracle and one full-dimensional pin have full-dimensional
targets satisfying the effective radial and retention conditions in
every nonempty open ball. Neither the base oracle nor the pin needs
to vary with the target ball. -/
theorem fs2309_fullPair_every_ball :
    ∃ (A : Set ℕ) (x : PlanePoint),
      ∀ (z : PlanePoint) (h : ℝ), 0 < h →
        ∃ y ∈ Metric.ball z h, FS2309FullPair A x y := by
  classical
  obtain ⟨μ, hμ, hvolμ, -⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (volume : Measure PlanePoint)
  let : IsFiniteMeasure μ := hμ
  obtain ⟨A, -, hret⟩ := pinnedRetains_ae_all μ (∅ : Set ℕ)
  let c : ℕ → PlanePoint := TopologicalSpace.denseSeq PlanePoint
  let ρ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := by
    dsimp only [ρ]
    positivity
  let K (i : ℕ × ℕ) : Set PlanePoint := Metric.closedBall (c i.1) (ρ i.2)
  let m (i : ℕ × ℕ) : FrostmanMeasureWitness (K i) 2 :=
    closedBallFrostman (c i.1) (ρ i.2) (hρ i.2)
  have hmvol (i : ℕ × ℕ) : (m i).measure ≪ (volume : Measure PlanePoint) := by
    change (volume : Measure PlanePoint).restrict (K i) ≪ volume
    exact Measure.absolutelyContinuous_restrict
  have hmret (i : ℕ × ℕ) :
      ∀ J : Set ℕ, ∀ᵐ y ∂(m i).measure, OracleRetention A J y := by
    intro J
    exact ((hmvol i).trans hvolμ).ae_le (hret J)
  have hlocal (i : ℕ × ℕ) :=
    fiedlerStull2309_lemma39_of_retainingFrostman (Y := K i)
      (s := 2) (dx := 3 / 2)
      (isCompact_closedBall (c i.1) (ρ i.2))
      (by norm_num) (by norm_num) (by norm_num) (m i) A (hmret i)
  choose G hG hW using hlocal
  have hstrict : ENNReal.ofReal (3 / 2 : ℝ) < (2 : ℝ≥0∞) := by
    have ht := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2
      (by norm_num : (3 / 2 : ℝ) < 2)
    simpa using ht
  let p : ℕ × ℕ := (0, 0)
  have hnull (i : ℕ × ℕ) : (m p).measure (G i) = 0 := by
    apply (m p).measure_zero_of_dimH_lt
    simpa using (hG i).trans_lt hstrict
  have havoid : ∀ᵐ x ∂(m p).measure, ∀ i : ℕ × ℕ, x ∉ G i :=
    ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (hnull i)
  have hfull : ∀ᵐ x ∂(m p).measure,
      staticPointDimensions (euclideanPresentation 2) A x = (2, 2) := by
    have hfullVolume : ∀ᵐ x ∂(volume : Measure PlanePoint),
        staticPointDimensions (euclideanPresentation 2) A x = (2, 2) := by
      simpa only [Nat.cast_ofNat] using euclidean_ae_full_relative_dimensions 2 A
    exact (hmvol p).ae_le hfullVolume
  let : NeBot (ae (m p).measure) := ae_neBot.mpr (m p).nonzero
  obtain ⟨x, hxfull, hxavoid⟩ := (hfull.and havoid).exists
  refine ⟨A, x, fun z h hh => ?_⟩
  have hh₂ : 0 < h / 2 := by positivity
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq PlanePoint).exists_dist_lt z hh₂
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hh₂
  let i : ℕ × ℕ := (j, n)
  obtain ⟨y, hy, hxy, -, hydim, hc2, hyret, hc5⟩ := hW i x (hxavoid i) ∅
  have hyn : dist y (c j) ≤ ρ n := Metric.mem_closedBall.mp hy
  have hjn : dist (c j) z < h / 2 := by
    rw [dist_comm]
    exact hj
  have hρn : ρ n < h / 2 := hn
  have hyball : y ∈ Metric.ball z h := by
    apply Metric.mem_ball.mpr
    calc
      dist y z ≤ dist y (c j) + dist (c j) z := dist_triangle _ _ _
      _ < h := by linarith
  have hylower : (2 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A y).1 := by
    simpa [PinnedConditionC3] using hydim
  have hc4 : PinnedConditionC4 A x y :=
    OracleRetention.mono_right (oracle_joins (oracleJoin A (pointOracle x)) ∅) hyret
  exact ⟨y, hyball, hxy, hxfull, planarDimensions_eq_two A y hylower,
    hc2, hc4, hyret, hc5⟩

end

end Kolmogorov.PointToSet
