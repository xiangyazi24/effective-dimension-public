/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedStrongPoint
import EffectiveDimension.Gauge.GaugedSampledCover

/-! Finite ideal-ball covers from upper gauged point information. -/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Strictly above the upper point dimension the sampled mass is eventually
at most one, even when the precision samples are not antitone. -/
theorem gaugedStrongPointMass_eventually_le_one (P : Presentation X)
    (φ : GaugeFamily) (α : PaperPrecisionFamily φ) (A : Set ℕ) (x : X)
    (s : PositiveGaugeIndex)
    (h : gaugedStrongPointDimension P φ A x < ENNReal.ofReal s.1) :
    ∀ᶠ r in atTop, gaugedPointMass P φ A x s (α.alpha s r : ℝ) ≤ 1 := by
  unfold gaugedStrongPointDimension at h
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp h
  obtain ⟨hz, hts⟩ := iInf_lt_iff.mp ht
  have hts' : t.1 < s.1 :=
    (ENNReal.ofReal_lt_ofReal_iff s.2).mp hts
  have he : ∀ᶠ q : ℝ in 𝓝[>] (0:ℝ), gaugedPointMass P φ A x t q < 1 := by
    apply eventually_lt_of_limsup_lt (hu := by isBoundedDefault)
    simpa only [hz] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hα₁ : Tendsto (fun k => (α.alpha s k : ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨α.alpha_zero s,
      Eventually.of_forall fun k => Set.mem_Ioi.mpr (Rat.cast_pos.mpr (α.alpha_pos s k))⟩
  have hα₂ : Tendsto (fun k => ENNReal.ofReal (α.alpha s k : ℝ)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (α.alpha_zero s)
  have hw := hα₂.eventually (φ.little_o t s hts' 1 zero_lt_one)
  filter_upwards [hα₁.eventually he, hw] with k hk hwk
  refine le_trans ?_ hk.le
  unfold gaugedPointMass
  exact mul_le_mul' le_rfl (by simpa only [ENNReal.coe_one, one_mul] using hwk)


/-- A uniform mass bound at a positive radius gives an open ideal-ball
cover with at most the reciprocal of the gauge weight many indices. -/
theorem gauged_mass_le_one_finite_ideal_cover (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (s : PositiveGaugeIndex)
    {r : ℝ} (hr : 0 < r) (E : Set X)
    (h : ∀ x ∈ E, gaugedPointMass P φ A x s r ≤ 1) :
    ∃ I : Finset ℕ, E ⊆ ⋃ i ∈ I, Metric.ball (P.ι i) r ∧
      (I.card : ℝ≥0∞) ≤ ((φ.gaugeAt s).weight (ENNReal.ofReal r))⁻¹ := by
  classical
  let w := (φ.gaugeAt s).weight (ENNReal.ofReal r)
  let S : Set ℕ := {i | (2 : ℝ≥0∞) ^ oracleNatComplexity A i * w ≤ 1}
  let f (i : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i
  have hw := (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr)
    ENNReal.ofReal_lt_top
  have hweight (i : ℕ) (hi : i ∈ S) : w ≤ f i := by
    rw [show f i = ((2 : ℝ≥0∞) ^ oracleNatComplexity A i)⁻¹ by
      simp [f, ENNReal.inv_pow],
      ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hi
  have hfin : S.Finite := by
    by_contra hinf
    let _ : Infinite S := Set.Infinite.to_subtype hinf
    have htop : (∑' _i : S, w) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hw.1.ne'
    have hh : (∑' _i : S, w) ≤ 1 :=
      (ENNReal.tsum_le_tsum fun i : S => hweight i i.property).trans
        ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective f).trans
          (oracle_kraft A))
    exact (not_le_of_gt ENNReal.one_lt_top) (htop ▸ hh)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_gaugedSampleBall_of_mass_le P φ A s hr x (h x hx)
    unfold gaugedSampleBall at hi
    split at hi
    next hsel =>
      have hm : i ∈ hfin.toFinset := by simpa [S] using hsel
      have hball : x ∈ Metric.ball (P.ι i) r := by
        rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hi
        exact hi
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hm, hball⟩⟩
    next _ => simp at hi
  · rw [ENNReal.le_inv_iff_mul_le]
    calc
      _ = ∑ _i ∈ hfin.toFinset, w := by simp [w]
      _ ≤ ∑ i ∈ hfin.toFinset, f i :=
        Finset.sum_le_sum fun i hi => hweight i (by simpa using hi)
      _ ≤ ∑' i, f i := ENNReal.sum_le_tsum _
      _ ≤ 1 := oracle_kraft A


/-- A set strictly below the upper point threshold is a countable union
of subsets with finite ideal-ball covers at every sample after their cutoff. -/
theorem gaugedStrongPoint_finite_ideal_covers (P : Presentation X)
    (φ : GaugeFamily) (α : PaperPrecisionFamily φ) (A : Set ℕ) (E : Set X)
    (s : PositiveGaugeIndex)
    (h : ∀ x ∈ E, gaugedStrongPointDimension P φ A x < ENNReal.ofReal s.1) :
    ∃ F : ℕ → Set X, E = ⋃ M, F M ∧
      ∀ M k, M ≤ k → ∃ I : Finset ℕ,
        F M ⊆ ⋃ i ∈ I, Metric.ball (P.ι i) (α.alpha s k : ℝ) ∧
          (I.card : ℝ≥0∞) ≤
            ((φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ)))⁻¹ := by
  let F (M : ℕ) : Set X := {x ∈ E | ∀ k ≥ M,
    gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1}
  refine ⟨F, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (gaugedStrongPointMass_eventually_le_one P φ α A x s (h x hx))
      exact Set.mem_iUnion.mpr ⟨M, hx, hM⟩
    · intro hx
      obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hx
      exact hM.1
  · intro M k hk
    exact gauged_mass_le_one_finite_ideal_cover P φ A s
      (Rat.cast_pos.mpr (α.alpha_pos s k)) (F M) (fun _ hx => hx.2 k hk)

end Kolmogorov.PointToSet
