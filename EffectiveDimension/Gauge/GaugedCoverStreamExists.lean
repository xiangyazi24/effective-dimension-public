/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPointToSetLower
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Summable prefix requests from gauged Hausdorff covers

A zero gauged Hausdorff measure gives, at every prescribed diameter
scale, countable covers of arbitrarily small total gauge weight.
Replacing their pieces by strict balls about presentation points,
and assigning prefix lengths from the individual radius weights,
produces one summable request stream.

The construction uses the countable dense presentation and the
continuity and positivity axioms of each gauge. It is a prefix-Kraft
argument for the stream contract; it does not require a paper
precision family or a radius-doubling comparison.

References: Lutz--Lutz--Mayordomo (2023), Theorem 4.1,
equations (4.2)--(4.6), and the Kraft--Chaitin coding argument.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A countable enumeration of all positive rational gauge indices.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, rational parameters. -/
private noncomputable def rationalGaugeIndex (j : ℕ) : PositiveGaugeIndex := by
  let q : ℚ := (Encodable.decode (α := ℚ) j).getD 1
  by_cases hq : 0 < q
  · exact ⟨(q : ℝ), by exact_mod_cast hq⟩
  · exact ⟨1, by norm_num⟩

/-- Every positive rational gauge index occurs in the enumeration.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, rational parameters. -/
private theorem rationalGaugeIndex_surjective
    (s : PositiveGaugeIndex)
    (hs : ∃ q : ℚ, (q : ℝ) = s.1) :
    ∃ j : ℕ, rationalGaugeIndex j = s := by
  obtain ⟨q, hq⟩ := hs
  have hqpos : 0 < q := by
    have h : (0 : ℝ) < (q : ℝ) := by simpa [hq] using s.2
    exact_mod_cast h
  refine ⟨Encodable.encode q, ?_⟩
  simp [rationalGaugeIndex, hqpos, hq]

/-- A zero gauged Hausdorff measure supplies a countable cover
at any fixed diameter scale and with any positive total cost.
Empty pieces are replaced by a singleton from the nonempty set.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, equation (4.2). -/
private theorem exists_gauged_countable_cover
    (φ : GaugeFamily) (E : Set X) (s : PositiveGaugeIndex)
    (hzero : gaugedHausdorffMeasure φ s E = 0)
    (hE : E.Nonempty)
    (η : ℝ) (hη : 0 < η)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ U : ℕ → Set X,
      (∀ i, (U i).Nonempty) ∧
      E ⊆ ⋃ i, U i ∧
      (∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal η) ∧
      (∑' i, (φ.gaugeAt s).weight (Metric.ediam (U i)) < ε) := by
  classical
  have hformula := hzero
  simp only [gaugedHausdorffMeasure, MeasureTheory.Measure.mkMetric_apply] at hformula
  have hfixed :
      (⨅ U : ℕ → Set X,
        ⨅ (_ : E ⊆ ⋃ i, U i),
        ⨅ (_ : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal η),
          ∑' i, ⨆ (_ : (U i).Nonempty),
            (φ.gaugeAt s).weight (Metric.ediam (U i))) = 0 := by
    apply le_antisymm
    · calc
        (⨅ U : ℕ → Set X,
          ⨅ (_ : E ⊆ ⋃ i, U i),
          ⨅ (_ : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal η),
            ∑' i, ⨆ (_ : (U i).Nonempty),
              (φ.gaugeAt s).weight (Metric.ediam (U i))) ≤
          (⨆ ρ : ℝ≥0∞, ⨆ (_ : 0 < ρ),
            ⨅ U : ℕ → Set X,
            ⨅ (_ : E ⊆ ⋃ i, U i),
            ⨅ (_ : ∀ i, Metric.ediam (U i) ≤ ρ),
              ∑' i, ⨆ (_ : (U i).Nonempty),
                (φ.gaugeAt s).weight (Metric.ediam (U i))) :=
          le_iSup_of_le (ENNReal.ofReal η)
            (le_iSup_of_le (ENNReal.ofReal_pos.mpr hη) le_rfl)
        _ = 0 := hformula
    · exact bot_le
  have hsmall :
      (⨅ U : ℕ → Set X,
        ⨅ (_ : E ⊆ ⋃ i, U i),
        ⨅ (_ : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal η),
          ∑' i, ⨆ (_ : (U i).Nonempty),
            (φ.gaugeAt s).weight (Metric.ediam (U i))) < ε := by
    rw [hfixed]
    exact hε
  simp only [iInf_lt_iff, exists_prop] at hsmall
  obtain ⟨U, hcover, hdiam, hcost⟩ := hsmall
  obtain ⟨x₀, hx₀⟩ := hE
  let V : ℕ → Set X :=
    fun i => if hi : (U i).Nonempty then U i else {x₀}
  have hVnonempty : ∀ i, (V i).Nonempty := by
    intro i
    by_cases hi : (U i).Nonempty
    · simp [V, hi]
    · simp [V, hi]
  have hVcover : E ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    by_cases hUi : (U i).Nonempty
    · simpa [V, hUi] using hi
    · exact False.elim (hUi ⟨x, hi⟩)
  have hVdiam : ∀ i, Metric.ediam (V i) ≤ ENNReal.ofReal η := by
    intro i
    by_cases hUi : (U i).Nonempty
    · simpa [V, hUi] using hdiam i
    · simp [V, hUi]
  have hterm (i : ℕ) :
      (⨆ (_ : (U i).Nonempty),
        (φ.gaugeAt s).weight (Metric.ediam (U i))) =
        (φ.gaugeAt s).weight (Metric.ediam (V i)) := by
    by_cases hUi : (U i).Nonempty
    · simp [V, hUi]
    · simp [V, hUi, (φ.gaugeAt s).zero]
  refine ⟨V, hVnonempty, hVcover, hVdiam, ?_⟩
  simpa only [hterm] using hcost

/-- A positive gauge weight eventually exceeds the dyadic thresholds
at a fixed precision shift. This makes the maximal admissible
prefix length finite. Lutz--Lutz--Mayordomo (2023), Theorem 4.1,
Kraft coding. -/
private theorem exists_dyadic_failure
    (r : ℕ) {w : ℝ≥0∞} (hw : 0 < w) :
    ∃ n : ℕ, ¬ w ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + n) := by
  have hbase :
      Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n)
        atTop (𝓝 (0 : ℝ≥0∞)) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
  have hmul := ENNReal.Tendsto.const_mul hbase
    (Or.inr (by simp : (2 : ℝ≥0∞)⁻¹ ^ r ≠ ⊤))
  have hlim :
      Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (r + n))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    have heq :
        (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (r + n)) =
          fun n => (2 : ℝ≥0∞)⁻¹ ^ r * (2 : ℝ≥0∞)⁻¹ ^ n := by
      funext n
      rw [pow_add]
    rw [heq]
    simpa only [mul_zero] using hmul
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hw)).exists
  exact ⟨n, not_le_of_gt hn⟩

/-- Cancelling a dyadic prefix factor against the corresponding
inverse power. Lutz--Lutz--Mayordomo (2023), Theorem 4.1,
Kraft coding. -/
private theorem dyadic_cancel (m n : ℕ) :
    (2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞)⁻¹ ^ (m + n) =
      (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  rw [ENNReal.mul_inv_cancel
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp

/-- The largest admissible prefix length, up to the harmless
one-bit rounding margin. Its two inequalities control both the
gauge information mass and the Kraft request mass.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, Kraft coding. -/
private noncomputable def gaugedCodeLength
    (r : ℕ) (w : ℝ≥0∞) (hw : 0 < w) : ℕ :=
  Nat.find (exists_dyadic_failure r hw) - 1

/-- The dyadic length chosen from a positive gauge weight satisfies
the point-mass and Kraft estimates.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, Kraft coding. -/
private theorem gaugedCodeLength_spec
    (r : ℕ) {w : ℝ≥0∞} (hw : 0 < w)
    (hw₀ : w ≤ (2 : ℝ≥0∞)⁻¹ ^ r) :
    w ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + gaugedCodeLength r w hw) ∧
      (2 : ℝ≥0∞)⁻¹ ^ (gaugedCodeLength r w hw) ≤
        (2 : ℝ≥0∞) ^ (r + 1) * w := by
  classical
  let bad : ℕ → Prop :=
    fun k => ¬ w ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + k)
  have hbad : ∃ k, bad k := exists_dyadic_failure r hw
  let n : ℕ := Nat.find hbad
  have hnotzero : ¬ bad 0 := by
    simp [bad, hw₀]
  have hnpos : 0 < n := by
    rw [show n = Nat.find hbad by rfl, Nat.find_pos hbad]
    exact hnotzero
  have hprev : ¬ bad (n - 1) :=
    Nat.find_min hbad (by omega)
  have hgood : w ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + (n - 1)) := by
    exact not_not.mp (by simpa [bad] using hprev)
  have hbadn : bad n := Nat.find_spec hbad
  have hstep : r + (n - 1) + 1 = r + n := by omega
  have hstrict :
      (2 : ℝ≥0∞)⁻¹ ^ (r + (n - 1) + 1) < w := by
    rw [hstep]
    exact lt_of_not_ge hbadn
  have hcancel :
      (2 : ℝ≥0∞) ^ (r + 1) *
        (2 : ℝ≥0∞)⁻¹ ^ (r + (n - 1) + 1) =
          (2 : ℝ≥0∞)⁻¹ ^ (n - 1) := by
    have hc := dyadic_cancel (r + 1) (n - 1)
    have hexp : (r + 1) + (n - 1) = r + (n - 1) + 1 := by omega
    simpa only [hexp] using hc
  have hkraft :
      (2 : ℝ≥0∞)⁻¹ ^ (n - 1) ≤
        (2 : ℝ≥0∞) ^ (r + 1) * w := by
    calc
      (2 : ℝ≥0∞)⁻¹ ^ (n - 1) =
          (2 : ℝ≥0∞) ^ (r + 1) *
            (2 : ℝ≥0∞)⁻¹ ^ (r + (n - 1) + 1) := hcancel.symm
      _ ≤ (2 : ℝ≥0∞) ^ (r + 1) * w :=
        mul_le_mul' le_rfl hstrict.le
  constructor
  · change w ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + (n - 1))
    exact hgood
  · change (2 : ℝ≥0∞)⁻¹ ^ (n - 1) ≤
      (2 : ℝ≥0∞) ^ (r + 1) * w
    exact hkraft

/-- One gauged cover stage stores ideal centers and radii together
with their individual prefix lengths. The mass bound is chosen
strong enough to sum over every rational parameter and precision.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, equations (4.2)--(4.6). -/
private structure GaugedCoverStage
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (s : PositiveGaugeIndex) (j r : ℕ) where
  center : ℕ → ℕ
  radius : ℕ → ℚ
  radius_pos : ∀ i, 0 < (radius i : ℝ)
  radius_small : ∀ i, (radius i : ℝ) < ((2 : ℝ)⁻¹) ^ r
  covers : E ⊆ ⋃ i, Metric.ball (P.ι (center i)) (radius i : ℝ)
  mass :
    (∑' i, (φ.gaugeAt s).weight (ENNReal.ofReal (radius i : ℝ))) <
      (2 : ℝ≥0∞)⁻¹ ^ (2 * r + j + 7)
  lengths : ℕ → ℕ
  product_bound : ∀ i,
    (2 : ℝ≥0∞) ^ (lengths i) *
      (φ.gaugeAt s).weight (ENNReal.ofReal (radius i : ℝ)) ≤
        (2 : ℝ≥0∞)⁻¹ ^ r
  kraft_bound : ∀ i,
    (2 : ℝ≥0∞)⁻¹ ^ (lengths i) ≤
      (2 : ℝ≥0∞) ^ (r + 1) *
        (φ.gaugeAt s).weight (ENNReal.ofReal (radius i : ℝ))

/-- A rational gauge parameter above the critical index and a
nonempty set admit one cover stage with the required mass.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, equations (4.2)--(4.6). -/
private theorem gaugedCoverStage_nonempty
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (s : PositiveGaugeIndex) (j r : ℕ)
    (hE : E.Nonempty)
    (hH : gaugedHausdorffDimension φ E < ENNReal.ofReal s.1) :
    Nonempty (GaugedCoverStage P φ E s j r) := by
  classical
  let η : ℝ := ((2 : ℝ)⁻¹) ^ r
  have hη : 0 < η := by dsimp [η]; positivity
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (2 * r + j + 8)
  have hε : 0 < ε := ENNReal.pow_pos (by simp) _
  obtain ⟨U, hU, hcover, hdiam, hcost⟩ :=
    exists_gauged_countable_cover φ E s
      (gaugedHausdorffMeasure_zero_of_dimension_lt φ E s hH)
      hE (η / 4) (by linarith [hη]) ε hε
  have hcostBudget :
      (∑' i, (φ.gaugeAt s).weight (Metric.ediam (U i))) <
        (2 : ℝ≥0∞)⁻¹ ^ ((j + r + 2) + r + 6) := by
    simpa only [show (j + r + 2) + r + 6 = 2 * r + j + 8 by omega]
      using hcost
  obtain ⟨centers, radii, hdyadic, hpos, hcoverBalls, hmass⟩ :=
    gaugeWeightedCover_idealBalls_budget P (φ.gaugeAt s) E U
      hU hcover η hη hdiam (j + r + 2) r hcostBudget
  have hmass' :
      (∑' i, (φ.gaugeAt s).weight (ENNReal.ofReal (radii i : ℝ))) <
        (2 : ℝ≥0∞)⁻¹ ^ (2 * r + j + 7) := by
    simpa only [show (j + r + 2) + r + 5 = 2 * r + j + 7 by omega]
      using hmass
  have hradius (i : ℕ) :
      0 < (radii i : ℝ) ∧
        (radii i : ℝ) < ((2 : ℝ)⁻¹) ^ r := by
    refine ⟨(hpos i).1, ?_⟩
    have hhalf : η / 2 < η := by linarith [hη]
    exact (hpos i).2.trans (by simp [η])
  let w : ℕ → ℝ≥0∞ :=
    fun i => (φ.gaugeAt s).weight (ENNReal.ofReal (radii i : ℝ))
  have hwpos (i : ℕ) : 0 < w i := by
    have hrad : 0 < ENNReal.ofReal (radii i : ℝ) :=
      ENNReal.ofReal_pos.mpr (hradius i).1
    have htop : ENNReal.ofReal (radii i : ℝ) < ⊤ := by simp
    exact ((φ.gaugeAt s).pos_finite _ hrad htop).1
  have hwsmall (i : ℕ) : w i < (2 : ℝ≥0∞)⁻¹ ^ (2 * r + j + 7) := by
    exact (ENNReal.le_tsum i).trans_lt hmass'
  have hw₀ (i : ℕ) : w i ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
    have hpow :
        (2 : ℝ≥0∞)⁻¹ ^ (2 * r + j + 7) ≤
          (2 : ℝ≥0∞)⁻¹ ^ r :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact hwsmall i |>.le.trans hpow
  let lengths : ℕ → ℕ :=
    fun i => gaugedCodeLength r (w i) (hwpos i)
  have hlength (i : ℕ) :
      w i ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + lengths i) ∧
        (2 : ℝ≥0∞)⁻¹ ^ (lengths i) ≤
          (2 : ℝ≥0∞) ^ (r + 1) * w i := by
    exact gaugedCodeLength_spec r (hwpos i) (hw₀ i)
  refine ⟨{
    center := centers
    radius := radii
    radius_pos := fun i => (hradius i).1
    radius_small := fun i => (hradius i).2
    covers := hcoverBalls
    mass := hmass'
    lengths := lengths
    product_bound := ?_
    kraft_bound := ?_
  }⟩
  · intro i
    calc
      (2 : ℝ≥0∞) ^ (lengths i) * w i ≤
          (2 : ℝ≥0∞) ^ (lengths i) *
            (2 : ℝ≥0∞)⁻¹ ^ (r + lengths i) :=
        mul_le_mul' le_rfl (hlength i).1
      _ = (2 : ℝ≥0∞)⁻¹ ^ r := by
        simpa [Nat.add_comm] using dyadic_cancel (lengths i) r
  · intro i
    exact (hlength i).2

/-- The cover stage for a rational parameter is empty precisely
when the set is empty or the parameter is not above the critical
Hausdorff index. Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
private noncomputable def gaugedCoverStageData
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (j r : ℕ) :
    Option (GaugedCoverStage P φ E (rationalGaugeIndex j) j r) := by
  classical
  exact if h : E.Nonempty ∧
      gaugedHausdorffDimension φ E <
        ENNReal.ofReal (rationalGaugeIndex j).1 then
    some (Classical.choice
      (gaugedCoverStage_nonempty P φ E (rationalGaugeIndex j) j r
        h.1 h.2))
  else none

/-- Kraft weight of all requests belonging to one rational
parameter and one precision stage.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, Kraft coding. -/
private noncomputable def gaugedCoverStageKraftWeight
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (j r i : ℕ) : ℝ≥0∞ :=
  (gaugedCoverStageData P φ E j r).elim 0
    (fun d => (2 : ℝ≥0∞)⁻¹ ^ (d.lengths i))

/-- The Kraft mass of one complete cover stage is bounded by a
summable geometric budget. Lutz--Lutz--Mayordomo (2023),
Theorem 4.1, Kraft coding. -/
private theorem gaugedCoverStage_mass_bound
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (s : PositiveGaugeIndex) (j r : ℕ)
    (d : GaugedCoverStage P φ E s j r) :
    (∑' i, (2 : ℝ≥0∞)⁻¹ ^ (d.lengths i)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6) := by
  let _ := (inferInstance : BorelSpace X)
  calc
    (∑' i, (2 : ℝ≥0∞)⁻¹ ^ (d.lengths i)) ≤
        ∑' i, (2 : ℝ≥0∞) ^ (r + 1) *
          (φ.gaugeAt s).weight (ENNReal.ofReal (d.radius i : ℝ)) :=
      ENNReal.tsum_le_tsum (fun i => d.kraft_bound i)
    _ = (2 : ℝ≥0∞) ^ (r + 1) *
        ∑' i, (φ.gaugeAt s).weight
          (ENNReal.ofReal (d.radius i : ℝ)) :=
      ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞) ^ (r + 1) *
        (2 : ℝ≥0∞)⁻¹ ^ (2 * r + j + 7) :=
      mul_le_mul' le_rfl d.mass.le
    _ = (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6) := by
      have hc := dyadic_cancel (r + 1) (r + j + 6)
      have hexp : (r + 1) + (r + j + 6) = 2 * r + j + 7 := by omega
      simpa only [hexp] using hc

/-- Every request in a rational cover stage has a prefix length
whose Kraft weight is bounded by the stage budget.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, Kraft coding. -/
private theorem gaugedCoverStageKraftWeight_le
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (j r i : ℕ) :
    gaugedCoverStageKraftWeight P φ E j r i ≤
      (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6) := by
  unfold gaugedCoverStageKraftWeight
  cases h : gaugedCoverStageData P φ E j r with
  | none =>
      simp
  | some d =>
      simp
      exact (ENNReal.le_tsum i).trans
        (gaugedCoverStage_mass_bound P φ E (rationalGaugeIndex j) j r d)

/-- A single optional request stream contains every center and
length from every rational cover stage.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, request enumeration. -/
private noncomputable def gaugedCoverRequests
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (n : ℕ) : Option (BitString × ℕ) :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (gaugedCoverStageData P φ E p.1 q.1).map
    (fun d => (natBits (d.center q.2), d.lengths q.2))

/-- The flattened request stream at a paired index is the requested
cover piece of the corresponding stage.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
private theorem gaugedCoverRequests_pair
    (P : Presentation X) (φ : GaugeFamily) (E : Set X) (j r k : ℕ) :
    gaugedCoverRequests P φ E (Nat.pair j (Nat.pair r k)) =
      (gaugedCoverStageData P φ E j r).map
        (fun d => (natBits (d.center k), d.lengths k)) := by
  unfold gaugedCoverRequests
  dsimp only
  generalize hp : Nat.unpair (Nat.pair j (Nat.pair r k)) = p
  rw [Nat.unpair_pair] at hp
  subst hp
  generalize hq : Nat.unpair (Nat.pair r k) = q
  rw [Nat.unpair_pair] at hq
  subst hq
  rfl

/-- Kraft mass of the flattened request stream is the sum of the
masses of all rational-parameter, precision, and cover-piece
requests. Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
private theorem gaugedCoverRequests_mass
    (P : Presentation X) (φ : GaugeFamily) (E : Set X) :
    oracleRequestMass (gaugedCoverRequests P φ E) =
      ∑' j, ∑' r, ∑' i,
        gaugedCoverStageKraftWeight P φ E j r i := by
  classical
  let f : ℕ × (ℕ × ℕ) → ℝ≥0∞ :=
    fun p => gaugedCoverStageKraftWeight P φ E p.1 p.2.1 p.2.2
  have hpoint (n : ℕ) :
      ((gaugedCoverRequests P φ E n).elim 0
        (fun p => (2 : ℝ≥0∞)⁻¹ ^ p.2)) =
          f ((Nat.unpair n).1, Nat.unpair (Nat.unpair n).2) := by
    dsimp [gaugedCoverRequests, f, gaugedCoverStageKraftWeight]
    cases h : gaugedCoverStageData P φ E
        (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1 with
    | none => simp
    | some d => simp
  calc
    oracleRequestMass (gaugedCoverRequests P φ E) =
        ∑' n, f ((Nat.unpair n).1, Nat.unpair (Nat.unpair n).2) := by
      unfold oracleRequestMass
      exact tsum_congr hpoint
    _ = ∑' p : ℕ × ℕ, f (p.1, Nat.unpair p.2) :=
      Nat.pairEquiv.symm.tsum_eq
        (fun p => f (p.1, Nat.unpair p.2))
    _ = ∑' j, ∑' k, f (j, Nat.unpair k) :=
      ENNReal.tsum_prod'
    _ = ∑' j, ∑' r, ∑' i, f (j, (r, i)) := by
      apply tsum_congr
      intro j
      calc
        (∑' k, f (j, Nat.unpair k)) =
            ∑' p : ℕ × ℕ, f (j, p) :=
          Nat.pairEquiv.symm.tsum_eq (fun p => f (j, p))
        _ = ∑' r, ∑' i, f (j, (r, i)) :=
          ENNReal.tsum_prod'

/-- The double geometric budget for all precision stages and
rational gauge parameters is one sixteenth.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, Kraft coding. -/
private theorem gaugedCover_double_geometric_sum :
    (∑' j : ℕ, ∑' r : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6)) =
        (1 / 16 : ℝ≥0∞) := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hinner (j : ℕ) :
      (∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6)) =
        (2 : ℝ≥0∞)⁻¹ ^ (j + 5) := by
    calc
      (∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6)) =
          ∑' r : ℕ,
            (2 : ℝ≥0∞)⁻¹ ^ (j + 6) *
              (2 : ℝ≥0∞)⁻¹ ^ r := by
                apply tsum_congr
                intro r
                rw [show r + j + 6 = (j + 6) + r by omega, pow_add]
      _ = (2 : ℝ≥0∞)⁻¹ ^ (j + 6) *
          ∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ r :=
        ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞)⁻¹ ^ (j + 6) * 2 := by
        rw [ENNReal.tsum_geometric_two]
      _ = (2 : ℝ≥0∞)⁻¹ ^ (j + 5) := by
        rw [show j + 6 = (j + 5) + 1 by omega, pow_succ]
        calc
          (2 : ℝ≥0∞)⁻¹ ^ (j + 5) * (2 : ℝ≥0∞)⁻¹ * 2 =
              (2 : ℝ≥0∞)⁻¹ ^ (j + 5) *
                ((2 : ℝ≥0∞)⁻¹ * 2) := by ac_rfl
          _ = (2 : ℝ≥0∞)⁻¹ ^ (j + 5) := by rw [hhalf, mul_one]
  calc
    (∑' j : ℕ, ∑' r : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6)) =
        ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 5) := by
          apply tsum_congr
          exact hinner
    _ = ∑' j : ℕ,
          (2 : ℝ≥0∞)⁻¹ ^ 5 * (2 : ℝ≥0∞)⁻¹ ^ j := by
          apply tsum_congr
          intro j
          rw [show j + 5 = 5 + j by omega, pow_add]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 5 *
          ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j :=
      ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞)⁻¹ ^ 5 * 2 := by
      rw [ENNReal.tsum_geometric_two]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 4 := by
      rw [show 5 = 4 + 1 by norm_num, pow_succ]
      calc
        (2 : ℝ≥0∞)⁻¹ ^ 4 * (2 : ℝ≥0∞)⁻¹ * 2 =
            (2 : ℝ≥0∞)⁻¹ ^ 4 *
              ((2 : ℝ≥0∞)⁻¹ * 2) := by ac_rfl
        _ = (2 : ℝ≥0∞)⁻¹ ^ 4 := by rw [hhalf, mul_one]
    _ = (1 / 16 : ℝ≥0∞) := by
      have h16 : (2 : ℝ≥0∞) ^ 4 = 16 := by norm_num
      rw [one_div, ← ENNReal.inv_pow, h16]

/-- One stream of prefix requests covers every point at every
rational gauge parameter above the gauged Hausdorff dimension.
The request mass is at most one eighth.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, achieving-oracle
covering and Kraft--Chaitin coding. -/
theorem summableGaugedCoverStream_exists
    (P : Presentation X) (φ : GaugeFamily) (E : Set X) :
    Nonempty (SummableGaugedCoverStream P φ E
      (gaugedHausdorffDimension φ E)) := by
  classical
  let requests := gaugedCoverRequests P φ E
  have hmass : oracleRequestMass requests ≤ (1 / 8 : ℝ≥0∞) := by
    rw [gaugedCoverRequests_mass]
    calc
      (∑' j : ℕ, ∑' r : ℕ, ∑' i : ℕ,
          gaugedCoverStageKraftWeight P φ E j r i) ≤
        ∑' j : ℕ, ∑' r : ℕ,
          (2 : ℝ≥0∞)⁻¹ ^ (r + j + 6) := by
            apply ENNReal.tsum_le_tsum
            intro j
            apply ENNReal.tsum_le_tsum
            intro r
            cases h : gaugedCoverStageData P φ E j r with
            | none =>
                simp [gaugedCoverStageKraftWeight, h]
            | some d =>
                simpa [gaugedCoverStageKraftWeight, h] using
                  (gaugedCoverStage_mass_bound
                    P φ E (rationalGaugeIndex j) j r d)
      _ = (1 / 16 : ℝ≥0∞) := gaugedCover_double_geometric_sum
      _ ≤ (1 / 8 : ℝ≥0∞) := by norm_num
  refine ⟨{
    requests := requests
    mass_le_eighth := hmass
    approximates := ?_
  }⟩
  intro s hsrat hsH x hx
  obtain ⟨j, hj⟩ := rationalGaugeIndex_surjective s hsrat
  have hE : E.Nonempty := ⟨x, hx⟩
  have hactive :
      E.Nonempty ∧
        gaugedHausdorffDimension φ E <
          ENNReal.ofReal (rationalGaugeIndex j).1 := by
    exact ⟨hE, by simpa only [hj] using hsH⟩
  have hdata :
      ∀ r : ℕ,
        ∃ d : GaugedCoverStage P φ E (rationalGaugeIndex j) j r,
          gaugedCoverStageData P φ E j r = some d := by
    intro r
    unfold gaugedCoverStageData
    rw [dite_eq_left hactive]
    exact ⟨_, rfl⟩
  choose d hd using hdata
  have hcoverAt (r : ℕ) :
      ∃ k : ℕ,
        x ∈ Metric.ball (P.ι ((d r).center k))
          ((d r).radius k : ℝ) := by
    exact Set.mem_iUnion.mp ((d r).covers hx)
  choose i hi using hcoverAt
  refine ⟨fun r => ((d r).radius (i r) : ℝ),
    fun r => (d r).center (i r),
    fun r => Nat.pair j (Nat.pair r (i r)),
    fun r => (d r).lengths (i r), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨(d r).radius_pos (i r),
      ((d r).radius_small (i r)).le⟩
  · intro r
    simpa only [dist_comm] using Metric.mem_ball.mp (hi r)
  · intro r
    rw [show requests = gaugedCoverRequests P φ E from rfl,
      gaugedCoverRequests_pair, hd r]
    rfl
  · intro r
    simpa [hj] using (d r).product_bound (i r)

/-- A summable gauged cover stream yields an achieving oracle for
the critical gauged Hausdorff dimension.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedHausdorff_achieving
    (P : Presentation X) (φ : GaugeFamily) (E : Set X) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, gaugedPointDimension P φ A x) ≤
        gaugedHausdorffDimension φ E := by
  obtain ⟨h⟩ := summableGaugedCoverStream_exists P φ E
  exact gaugedHausdorff_achieving_of_coverStream P φ E h

/-- A logarithmic gauge family has the same achieving bound.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1, logarithmic specialization. -/
theorem logarithmicHausdorff_achieving
    (P : Presentation X) (φ : GaugeFamily)
    (hlog : ∀ s : PositiveGaugeIndex,
      (φ.gaugeAt s).weight = logarithmicWeight s)
    (E : Set X) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, logarithmicPointDimension P A x) ≤
        gaugedHausdorffDimension φ E := by
  obtain ⟨h⟩ := summableGaugedCoverStream_exists P φ E
  exact logarithmicHausdorff_achieving_of_coverStream P φ hlog E h

end Kolmogorov.PointToSet
