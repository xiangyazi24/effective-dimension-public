/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gauged Hausdorff measure and weighted ideal-ball covers

The little-o condition for a gauge family makes the zero-measure
parameter set upward closed and determines the critical index.
A countable cover weighted by actual diameters can be replaced
by strict balls about presentation points with dyadic rational
radii and a prescribed summable perturbation of the weights.

Lutz, Lutz, and Mayordomo, *Extending the Reach of the
Point-to-Set Principle*, Information and Computation 294
(2023), Theorem 4.1, achieving-oracle covering argument.
-/

namespace Kolmogorov.PointToSet

open Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- Finiteness at one parameter forces zero gauged Hausdorff
measure at every strictly larger parameter.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, gauge ordering. -/
theorem gaugedHausdorffMeasure_zero_of_finite_lower
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) {s t : PositiveGaugeIndex}
    (hst : s.1 < t.1) (E : Set X)
    (hfinite : gaugedHausdorffMeasure φ s E ≠ ⊤) :
    gaugedHausdorffMeasure φ t E = 0 :=
  (gaugedHausdorffMeasure_zero_or_top φ hst E).resolve_right hfinite

/-- Every zero-measure parameter bounds the critical gauged
Hausdorff dimension from above, including for the empty set.
Lutz–Lutz–Mayordomo (2023), Section 2, critical index. -/
theorem gaugedHausdorffDimension_le_of_zero
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) (E : Set X) (s : PositiveGaugeIndex)
    (hs : gaugedHausdorffMeasure φ s E = 0) :
    gaugedHausdorffDimension φ E ≤ ENNReal.ofReal s.1 := by
  by_cases hE : E = ∅
  · subst E
    simp
  · simp only [gaugedHausdorffDimension, ite_eq_right hE]
    exact iInf_le_of_le s (iInf_le_of_le hs le_rfl)

/-- Every parameter strictly above the critical gauged dimension
has zero gauged Hausdorff measure. No monotonicity in the parameter
is assumed beyond the cross-parameter little-o condition.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, critical index. -/
theorem gaugedHausdorffMeasure_zero_of_dimension_lt
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) (E : Set X) (t : PositiveGaugeIndex)
    (ht : gaugedHausdorffDimension φ E < ENNReal.ofReal t.1) :
    gaugedHausdorffMeasure φ t E = 0 := by
  by_cases hE : E = ∅
  · subst E
    exact measure_empty
  · by_contra hnonzero
    have hbound :
        ENNReal.ofReal t.1 ≤ gaugedHausdorffDimension φ E := by
      simp only [gaugedHausdorffDimension, ite_eq_right hE]
      apply le_iInf
      intro s
      apply le_iInf
      intro hs
      have hts : t.1 ≤ s.1 := by
        by_contra hnot
        have hst : s.1 < t.1 := lt_of_not_ge hnot
        exact hnonzero
          (gaugedHausdorffMeasure_zero_mono φ hst E hs)
      exact ENNReal.ofReal_le_ofReal hts
    exact (not_le_of_gt ht) hbound

/-- A dyadic rational radius is an integer multiple of an
inverse power of two; unlike the sequence of pure powers
of two, these radii are dense in every real interval.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, ideal-ball coding. -/
def IsDyadicRationalRadius (q : ℚ) : Prop :=
  ∃ m : ℤ, ∃ k : ℕ, q = (m : ℚ) * ((2 : ℚ)⁻¹) ^ k

private theorem exists_dyadic_rational_between
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ, IsDyadicRationalRadius q ∧
      a < (q : ℝ) ∧ (q : ℝ) < b := by
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one
      (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℝ) < 1)
  let t : ℝ := (1 / 2 : ℝ) ^ k
  have ht : 0 < t := by dsimp [t]; positivity
  let m : ℤ := ⌊a / t⌋ + 1
  have hmlo : a / t < (m : ℝ) := by
    simpa only [m, Int.cast_add, Int.cast_one] using
      (Int.lt_floor_add_one (a / t))
  have hmhi : (m : ℝ) ≤ a / t + 1 := by
    have hf := Int.floor_le (a / t)
    dsimp only [m]
    push_cast
    linarith only [hf]
  let q : ℚ := (m : ℚ) * ((2 : ℚ)⁻¹) ^ k
  have hcast : (q : ℝ) = (m : ℝ) * t := by
    simp [q, t, one_div]
  have hqlo : a < (q : ℝ) := by
    rw [hcast]
    exact (div_lt_iff₀ ht).mp hmlo
  have hqhi : (q : ℝ) < b := by
    have hmul : (m : ℝ) * t ≤ a + t := by
      calc
        (m : ℝ) * t ≤ (a / t + 1) * t :=
          mul_le_mul_of_nonneg_right hmhi ht.le
        _ = a + t := by field_simp [ht.ne']
    rw [hcast]
    have htk : t < b - a := hk
    linarith only [hmul, htk]
  exact ⟨q, ⟨m, k, rfl⟩, hqlo, hqhi⟩

private theorem gauge_weight_ideal_ball
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (g : Gauge) (U : Set X)
    (hU : U.Nonempty) (η ε : ℝ)
    (hη : 0 < η) (hε : 0 < ε)
    (hdiam : Metric.ediam U ≤ ENNReal.ofReal (η / 4)) :
    ∃ (a : ℕ) (q : ℚ),
      IsDyadicRationalRadius q ∧ 0 < (q : ℝ) ∧
      (q : ℝ) < η / 2 ∧
      U ⊆ Metric.ball (P.ι a) (q : ℝ) ∧
      g.weight (ENNReal.ofReal (q : ℝ)) <
        g.weight (Metric.ediam U) + ENNReal.ofReal ε := by
  have hfinite : Metric.ediam U ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hdiam
  let d : ℝ := (Metric.ediam U).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdreal : d ≤ η / 4 := by
    have h := ENNReal.toReal_mono
      (by simp : ENNReal.ofReal (η / 4) ≠ ⊤) hdiam
    change d ≤ (ENNReal.ofReal (η / 4)).toReal at h
    simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ η / 4)] using h
  have hdiameq : ENNReal.ofReal d = Metric.ediam U := by
    dsimp only [d]
    exact ENNReal.ofReal_toReal hfinite
  have hweightfinite : g.weight (Metric.ediam U) ≠ ⊤ := by
    by_cases hz : Metric.ediam U = 0
    · rw [hz, g.zero]
      exact ENNReal.zero_ne_top
    · have hp : 0 < Metric.ediam U := pos_iff_ne_zero.mpr hz
      exact (g.pos_finite _ hp (lt_top_iff_ne_top.mpr hfinite)).2.ne
  have hweightlt :
      g.weight (Metric.ediam U) <
        g.weight (Metric.ediam U) + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hweightfinite
      (ENNReal.ofReal_pos.mpr hε).ne'
  have hcont :
      ContinuousAt g.weight (Metric.ediam U) :=
    g.continuous_finite.continuousAt
      (isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hfinite))
  have hcontReal :
      ContinuousAt g.weight (ENNReal.ofReal d) := by
    rw [hdiameq]
    exact hcont
  have hrealcont :
      Tendsto (fun v : ℝ => g.weight (ENNReal.ofReal v))
        (𝓝 d) (𝓝 (g.weight (Metric.ediam U))) := by
    have hcomp :
        Tendsto (fun v : ℝ => g.weight (ENNReal.ofReal v))
          (𝓝 d) (𝓝 (g.weight (ENNReal.ofReal d))) := by
      simpa only [Function.comp_def] using
        hcontReal.tendsto.comp (ENNReal.continuous_ofReal.tendsto d)
    simpa only [hdiameq] using hcomp
  have hevent :
      ∀ᶠ v : ℝ in 𝓝 d,
        g.weight (ENNReal.ofReal v) <
          g.weight (Metric.ediam U) + ENNReal.ofReal ε :=
    hrealcont.eventually (Iio_mem_nhds hweightlt)
  obtain ⟨τ, hτ, hnear⟩ := Metric.mem_nhds_iff.mp hevent
  have hroom : 0 < η / 2 - d := by linarith only [hdreal, hη]
  have hgap : 0 < min τ (η / 2 - d) := lt_min hτ hroom
  obtain ⟨q, hdyadic, hqlo, hqhi⟩ :=
    exists_dyadic_rational_between hd0
      (lt_add_of_pos_right d (half_pos hgap))
  have hqsmall : (q : ℝ) < η / 2 := by
    have hmin := min_le_right τ (η / 2 - d)
    linarith only [hqhi, hmin, hroom]
  have hqnear : dist d (q : ℝ) < τ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hqlo] :
      d - (q : ℝ) < 0)]
    have hmin := min_le_left τ (η / 2 - d)
    linarith only [hqhi, hmin, hτ]
  have hweight :
      g.weight (ENNReal.ofReal (q : ℝ)) <
        g.weight (Metric.ediam U) + ENNReal.ofReal ε :=
    hnear (Metric.mem_ball.mpr (by
      simpa only [dist_comm] using hqnear))
  obtain ⟨x, hx⟩ := hU
  obtain ⟨a, ha⟩ :=
    P.dense.exists_dist_lt x (sub_pos.mpr hqlo)
  refine ⟨a, q, hdyadic, lt_of_le_of_lt hd0 hqlo,
    hqsmall, ?_, hweight⟩
  intro y hy
  apply Metric.mem_ball.mpr
  have hyx : dist y x ≤ d := by
    change dist y x ≤ (Metric.ediam U).toReal
    exact Metric.dist_le_diam_of_mem' hfinite hy hx
  calc
    dist y (P.ι a) ≤ dist y x + dist x (P.ι a) :=
      dist_triangle _ _ _
    _ < d + ((q : ℝ) - d) :=
      add_lt_add_of_le_of_lt hyx ha
    _ = (q : ℝ) := by ring

/-- An arbitrary countable cover by nonempty sets of small actual
diameter admits a cover by strict open balls centered at ideal
presentation points, with dyadic rational radii and a prescribed
summable positive error in their gauge weights. The ball radius is
controlled separately from its actual diameter.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, equations (4.2)–(4.4). -/
theorem gaugeWeightedCover_idealBalls
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (g : Gauge)
    (E : Set X) (U : ℕ → Set X)
    (hU : ∀ i, (U i).Nonempty)
    (hcover : E ⊆ ⋃ i, U i)
    (η : ℝ) (hη : 0 < η)
    (hdiam : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal (η / 4))
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (centers : ℕ → ℕ) (radii : ℕ → ℚ),
      (∀ i, IsDyadicRationalRadius (radii i)) ∧
      (∀ i, 0 < (radii i : ℝ) ∧ (radii i : ℝ) < η / 2) ∧
      E ⊆ ⋃ i, Metric.ball (P.ι (centers i)) (radii i : ℝ) ∧
      (∀ i,
        g.weight (ENNReal.ofReal (radii i : ℝ)) <
          g.weight (Metric.ediam (U i)) + ENNReal.ofReal (ε i)) ∧
      (∑' i, g.weight (ENNReal.ofReal (radii i : ℝ))) ≤
        (∑' i, g.weight (Metric.ediam (U i))) +
          ∑' i, ENNReal.ofReal (ε i) := by
  have hlocal : ∀ i, ∃ (a : ℕ) (q : ℚ),
      IsDyadicRationalRadius q ∧ 0 < (q : ℝ) ∧
      (q : ℝ) < η / 2 ∧
      U i ⊆ Metric.ball (P.ι a) (q : ℝ) ∧
      g.weight (ENNReal.ofReal (q : ℝ)) <
        g.weight (Metric.ediam (U i)) + ENNReal.ofReal (ε i) :=
    fun i => gauge_weight_ideal_ball P g (U i) (hU i)
      η (ε i) hη (hε i) (hdiam i)
  choose centers radii hs using hlocal
  refine ⟨centers, radii, (fun i => (hs i).1),
    (fun i => ⟨(hs i).2.1, (hs i).2.2.1⟩), ?_,
    (fun i => (hs i).2.2.2.2), ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr
      ⟨i, (hs i).2.2.2.1 hi⟩
  · calc
      (∑' i, g.weight (ENNReal.ofReal (radii i : ℝ))) ≤
          ∑' i, (g.weight (Metric.ediam (U i)) +
            ENNReal.ofReal (ε i)) :=
        ENNReal.tsum_le_tsum (fun i => ((hs i).2.2.2.2).le)
      _ = (∑' i, g.weight (Metric.ediam (U i))) +
          ∑' i, ENNReal.ofReal (ε i) :=
        ENNReal.tsum_add

private theorem gaugedCover_geometric_budget (j r : ℕ) :
    (∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + r + i + 7)) =
      (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) := by
  have hterm (i : ℕ) :
      (2⁻¹ : ℝ≥0∞) ^ (j + r + i + 7) =
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 7) *
          (2⁻¹ : ℝ≥0∞) ^ i := by
    rw [show j + r + i + 7 = j + r + 7 + i by omega,
      pow_add]
  simp_rw [hterm, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric_two]
  rw [show j + r + 7 = (j + r + 6) + 1 by omega, pow_succ]
  calc
    (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) * (2⁻¹ : ℝ≥0∞) * 2 =
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) *
          ((2⁻¹ : ℝ≥0∞) * 2) := by ring
    _ = (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) := by
      rw [ENNReal.inv_mul_cancel
        (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), mul_one]

/-- A weighted countable diameter cover of mass smaller than
\(2^{-(j+r+6)}\) yields a strict dyadic-rational ideal-ball cover
of total radius-gauge weight smaller than \(2^{-(j+r+5)}\).
The statement compares the gauge evaluated at each original
actual diameter with the gauge evaluated at each chosen radius;
it does not equate those quantities.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, (4.2)–(4.4). -/
theorem gaugeWeightedCover_idealBalls_budget
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (g : Gauge)
    (E : Set X) (U : ℕ → Set X)
    (hU : ∀ i, (U i).Nonempty)
    (hcover : E ⊆ ⋃ i, U i)
    (η : ℝ) (hη : 0 < η)
    (hdiam : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal (η / 4))
    (j r : ℕ)
    (hcost : (∑' i, g.weight (Metric.ediam (U i))) <
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 6)) :
    ∃ (centers : ℕ → ℕ) (radii : ℕ → ℚ),
      (∀ i, IsDyadicRationalRadius (radii i)) ∧
      (∀ i, 0 < (radii i : ℝ) ∧ (radii i : ℝ) < η / 2) ∧
      E ⊆ ⋃ i, Metric.ball (P.ι (centers i)) (radii i : ℝ) ∧
      (∑' i, g.weight (ENNReal.ofReal (radii i : ℝ))) <
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 5) := by
  let ε : ℕ → ℝ :=
    fun i => ((2⁻¹ : ℝ≥0∞) ^ (j + r + i + 7)).toReal
  have hε : ∀ i, 0 < ε i := by
    intro i
    dsimp only [ε]
    exact ENNReal.toReal_pos (by simp) (by simp)
  obtain ⟨centers, radii, hdyadic, hpos, hcoverBalls,
      _hweight, hmass⟩ :=
    gaugeWeightedCover_idealBalls P g E U hU hcover
      η hη hdiam ε hε
  refine ⟨centers, radii, hdyadic, hpos, hcoverBalls, ?_⟩
  have hεcast (i : ℕ) :
      ENNReal.ofReal (ε i) =
        (2⁻¹ : ℝ≥0∞) ^ (j + r + i + 7) := by
    dsimp only [ε]
    exact ENNReal.ofReal_toReal (by simp)
  have hbudget :
      (∑' i, ENNReal.ofReal (ε i)) =
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) := by
    simp_rw [hεcast]
    exact gaugedCover_geometric_budget j r
  have hsum :
      (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) +
          (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) =
        (2⁻¹ : ℝ≥0∞) ^ (j + r + 5) := by
    rw [show j + r + 6 = (j + r + 5) + 1 by omega, pow_succ]
    have hhalf : (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) = 1 :=
      ENNReal.inv_two_add_inv_two
    calc
      ((2⁻¹ : ℝ≥0∞) ^ (j + r + 5) * (2⁻¹ : ℝ≥0∞)) +
          ((2⁻¹ : ℝ≥0∞) ^ (j + r + 5) * (2⁻¹ : ℝ≥0∞)) =
            (2⁻¹ : ℝ≥0∞) ^ (j + r + 5) *
              ((2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞)) := by ring
      _ = (2⁻¹ : ℝ≥0∞) ^ (j + r + 5) := by
        rw [hhalf, mul_one]
  calc
    (∑' i, g.weight (ENNReal.ofReal (radii i : ℝ))) ≤
        (∑' i, g.weight (Metric.ediam (U i))) +
          ∑' i, ENNReal.ofReal (ε i) := hmass
    _ < (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) +
          (2⁻¹ : ℝ≥0∞) ^ (j + r + 6) := by
        rw [hbudget]
        exact ENNReal.add_lt_add_right (by simp) hcost
    _ = (2⁻¹ : ℝ≥0∞) ^ (j + r + 5) := hsum

end

end Kolmogorov.PointToSet
