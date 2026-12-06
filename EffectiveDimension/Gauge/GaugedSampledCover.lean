/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPointToSetLower

/-! Sampled low-information ideal-ball covers for the diameter-aware
Hausdorff direction of Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/

namespace Kolmogorov.PointToSet

open Filter Metric MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X]

noncomputable section

/-- An ideal ball is included at a sampled radius only when its centre's
prefix complexity satisfies the gauge mass threshold. -/
def gaugedSampleBall (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) (r : ℝ) (i : ℕ) : Set X := by
  classical
  exact if (2 : ℝ≥0∞) ^ oracleNatComplexity A i *
      (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤ 1 then
    Metric.eball (P.ι i) (ENNReal.ofReal r) else ∅

/-- Each selected ball has actual diameter bounded by twice its radius.
This also holds for unselected indices, represented by empty sets. -/
theorem gaugedSampleBall_ediam_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) (r : ℝ) (i : ℕ) :
    ediam (gaugedSampleBall P φ A s r i) ≤ ENNReal.ofReal (2*r) := by
  classical
  unfold gaugedSampleBall
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  split
  · exact Metric.ediam_eball_le
  · rw [ediam_empty]
    exact bot_le

/-- A point of sample mass at most one is covered by a selected ideal ball
at that radius. Positive radii ensure attainment of the precision cost. -/
theorem mem_gaugedSampleBall_of_mass_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) (x : X)
    (h : gaugedPointMass P φ A x s r ≤ 1) :
    ∃ i, x ∈ gaugedSampleBall P φ A s r i := by
  classical
  obtain ⟨i, hi, heq⟩ := staticPointDimensions_attained P A x r hr
  have hK : precisionComplexityNat P A x r = oracleNatComplexity A i := by
    unfold precisionComplexityNat
    rw [heq, ENat.toNat_natCast]
  unfold gaugedPointMass at h
  rw [hK] at h
  refine ⟨i,?_⟩
  rw [gaugedSampleBall, ite_eq_left h]
  change edist x (P.ι i) < ENNReal.ofReal r
  rw [edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hi

/-- Kraft counting bounds the total actual-diameter cost at one sampled
radius by the doubled target weight divided by the original sample weight. -/
theorem gaugedSampleBall_tsum_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s t : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    (∑' i, (φ.gaugeAt t).weight (ediam (gaugedSampleBall P φ A s r i))) ≤
      (φ.gaugeAt t).weight (ENNReal.ofReal (2*r)) /
        (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
  classical
  let a := (φ.gaugeAt s).weight (ENNReal.ofReal r)
  let b := (φ.gaugeAt t).weight (ENNReal.ofReal (2*r))
  obtain ⟨ha, hat⟩ := (φ.gaugeAt s).pos_finite (ENNReal.ofReal r)
    (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top
  have hterm (i : ℕ) : (φ.gaugeAt t).weight (ediam (gaugedSampleBall P φ A s r i)) ≤
      (b/a) * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
    by_cases h : (2 : ℝ≥0∞) ^ oracleNatComplexity A i * a ≤ 1
    · have hA : a ≤ (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
        rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, mul_comm]
        exact h
      calc
        _ ≤ b := (φ.gaugeAt t).mono (gaugedSampleBall_ediam_le P φ A s r i)
        _ = (b/a)*a := (ENNReal.div_mul_cancel ha.ne' hat.ne).symm
        _ ≤ _ := mul_le_mul' le_rfl hA
    · have he : gaugedSampleBall P φ A s r i = ∅ := by simp [gaugedSampleBall, a, h]
      rw [he, ediam_empty, (φ.gaugeAt t).zero]
      exact bot_le
  calc
    _ ≤ ∑' i, (b/a)*(2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
      ENNReal.tsum_le_tsum hterm
    _ = (b/a) * (∑' i, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i) := ENNReal.tsum_mul_left
    _ ≤ (b/a)*1 := mul_le_mul' le_rfl (oracle_kraft A)
    _ = _ := mul_one _

private theorem gauge_sample_ratio_tsum_ne_top (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) {s t : PositiveGaugeIndex} (hst : s.1 < t.1) :
    (∑' k, (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
      (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))) ≠ ⊤ := by
  have hs := hα s t hst
  have hEq (k : ℕ) :
      ENNReal.ofReal (((φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ)))).toReal /
          ((φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))).toReal) =
        (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
          (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ)) := by
    rw [← ENNReal.toReal_div]
    apply ENNReal.ofReal_toReal
    have hpos : 0 < (α.alpha s k : ℝ) := by exact_mod_cast α.alpha_pos s k
    have h₁ := (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_lt_top
    have h₂ := (φ.gaugeAt t).pos_finite _
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*(α.alpha s k : ℝ))) ENNReal.ofReal_lt_top
    exact ENNReal.div_ne_top h₂.2.ne h₁.1.ne'
  exact (tsum_congr hEq) ▸ hs.tsum_ofReal_ne_top

private theorem gauge_sample_tail_le (P : Presentation X) (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (A : Set ℕ) (s t : PositiveGaugeIndex) (n : ℕ) :
    (∑' p : ℕ × ℕ, (φ.gaugeAt t).weight
      (ediam (gaugedSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2))) ≤
      ∑' k : ℕ, (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))) /
        (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s (k+n) : ℝ)) := by
  let F (p : ℕ × ℕ) := (φ.gaugeAt t).weight
    (ediam (gaugedSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2))
  change (∑' p, F p) ≤ _
  rw [ENNReal.tsum_prod' (f := F)]
  refine ENNReal.tsum_le_tsum ?_
  intro k
  let q : ℝ := α.alpha s (k+n)
  have hk : 0 < q := Rat.cast_pos.mpr (α.alpha_pos s (k+n))
  change (∑' i : ℕ, (φ.gaugeAt t).weight (ediam (gaugedSampleBall P φ A s q i))) ≤
    (φ.gaugeAt t).weight (ENNReal.ofReal (2*q)) /
      (φ.gaugeAt s).weight (ENNReal.ofReal q)
  exact gaugedSampleBall_tsum_le (X := X) P φ A s t (r := q) hk

/-- Frequent sample mass at most one gives zero actual-diameter Hausdorff
measure at a larger gauge parameter whenever doubled-radius ratios are
summable (the diameter-aware correction to Theorem 4.1). -/
theorem gaugedHausdorffMeasure_zero_of_sampled_mass [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (h : ∀ x ∈ E, ∃ᶠ k : ℕ in atTop, gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1) :
    gaugedHausdorffMeasure φ t E = 0 := by
  let w (k : ℕ) :=
    (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
      (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))
  let U (n : ℕ) (p : ℕ × ℕ) :=
    gaugedSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2
  let r (n : ℕ) := ⨆ k : ℕ, ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))
  have hR : Tendsto (fun k : ℕ => ENNReal.ofReal (2*(α.alpha s k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal ((α.alpha_zero s).const_mul 2))
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim,?_⟩
    intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hR.eventually (gt_mem_nhds hc))
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (iSup_le fun k : ℕ => ?_).trans_lt hcb
    exact (hN (k+n) (hn.trans (Nat.le_add_left n k))).le
  have hdiam (n : ℕ) (p : ℕ × ℕ) : ediam (U n p) ≤ r n :=
    (gaugedSampleBall_ediam_le P φ A s _ _).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))) p.1)
  have hcover (n : ℕ) : E ⊆ ⋃ p, U n p := by
    intro x hx
    obtain ⟨k,hk,hn⟩ := ((h x hx).and_eventually (eventually_ge_atTop n)).exists
    obtain ⟨i,hi⟩ := mem_gaugedSampleBall_of_mass_le P φ A s
      (by exact_mod_cast α.alpha_pos s k) x hk
    refine Set.mem_iUnion.mpr ⟨(k-n,i),?_⟩
    simpa only [U, Nat.sub_add_cancel hn] using hi
  have hcost (n : ℕ) :
      (∑' p, (φ.gaugeAt t).weight (ediam (U n p))) ≤ ∑' k, w (k+n) :=
    gauge_sample_tail_le P φ α A s t n
  have htail : Tendsto (fun n : ℕ => ∑' k, w (k+n)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add w (gauge_sample_ratio_tsum_ne_top φ α hα hst)
  have hlim : Tendsto (fun n : ℕ => ∑' p, (φ.gaugeAt t).weight (ediam (U n p))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall (fun _ => bot_le)) (Eventually.of_forall hcost)
  apply le_antisymm ?_ bot_le
  exact (Measure.mkMetric_le_liminf_tsum E r hr U (Eventually.of_forall hdiam)
    (Eventually.of_forall hcover) _).trans_eq hlim.liminf_eq

end

end Kolmogorov.PointToSet
