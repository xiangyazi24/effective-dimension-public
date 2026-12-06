/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerExponentThresholds
import EffectiveDimension.OuterMeasure.CutlerProbabilityNets
/-!
# Upper local dimension from a geometric sequence of lower mass bounds

Monotonicity of mass makes geometric radius bounds sufficient when there is
positive slack in the exponent.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

/-- A power lower mass bound along all geometric radii yields the upper local
bound at any strictly larger exponent. -/
theorem cutlerUpperLocalDimension_le_of_geometric_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    {a s : ℝ≥0} (hs : a < s) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hq₁ : q < 1)
    (h : ∀ k : ℕ, ENNReal.ofReal (c * (q^k) ^ (a : ℝ)) ≤ μ (ball x (q^k))) :
    cutlerUpperLocalDimension μ x ≤ (s : ℝ≥0∞) := by
  apply cutlerUpperLocalDimension_le_of_eventually_rpow_le_mass
  have hd : 0 < (s : ℝ) - (a : ℝ) := sub_pos.mpr hs
  have hconst : 0 < c * q ^ (a : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hq _)
  have ht : Tendsto (fun r : ℝ => r ^ ((s : ℝ) - (a : ℝ))) (𝓝 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_const 0 ((s : ℝ) - (a : ℝ)) (.inr hd.le)
    simpa only [ContinuousAt, Real.zero_rpow hd.ne'] using hcont
  have hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ ((s : ℝ) - (a : ℝ)) ≤ c * q ^ (a : ℝ) :=
    (ht.eventually (eventually_lt_nhds hconst)).filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ hlt => hlt.le)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf, hpos, hsmall] with r hfr hr hr₁
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one hr hr₁.le hq hq₁
  have hrad : q*r ≤ q^(k+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hk₂ hq.le
  have hpow : r ^ (s : ℝ) ≤ c * (q^(k+1)) ^ (a : ℝ) := calc
    _ = r ^ ((s : ℝ)-(a : ℝ)) * r ^ (a : ℝ) := by
      rw [← Real.rpow_add hr, sub_add_cancel]
    _ ≤ (c * q ^ (a : ℝ)) * r ^ (a : ℝ) :=
      mul_le_mul_of_nonneg_right hfr (Real.rpow_nonneg hr.le _)
    _ = c * (q*r) ^ (a : ℝ) := by rw [Real.mul_rpow hq.le hr.le, mul_assoc]
    _ ≤ c * (q^(k+1)) ^ (a : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hq.le hr.le) hrad a.coe_nonneg) hc.le
  rw [ENNReal.ofReal_rpow_of_pos hr]
  exact (ENNReal.ofReal_le_ofReal hpow).trans
    ((h (k+1)).trans (measure_mono (ball_subset_ball hk₁.le)))

/-- Weighted geometric nets with an atomwise lower power bound give
a single closure-supported probability bounding the upper local dimension
of every point of the covered set. Each point may use its own family of nets. -/
theorem exists_cutlerUpperLocalDimension_le_of_weighted_nets {X I : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (F : I → Set X) (hF : E ⊆ ⋃ i, F i)
    {a s : ℝ≥0} (hs : a < s) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (n : I × ℕ → ℕ) (hn : ∀ j, 0 < n j)
    (x : (j : I × ℕ) → Fin (n j) → X) (hx : ∀ j k, x j k ∈ E)
    (hcov : ∀ i k y, y ∈ F i → ∃ j, y ∈ ball (x (i,k) j) (q^k))
    (v : I × ℕ → ℝ≥0∞) (h₀ : (∑' j, v j) ≠ 0) (h₁ : (∑' j, v j) ≤ 1)
    (hweight : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ENNReal.ofReal (c * (q^k) ^ (a : ℝ)) ≤ v (i,k) / (n (i,k) : ℝ≥0∞)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ (closure E) = 1 ∧
      ∀ y ∈ E, cutlerUpperLocalDimension μ y ≤ (s : ℝ≥0∞) := by
  obtain ⟨μ, hμ, hmass, hball⟩ := exists_cutlerProbability_of_finite_nets E n hn x hx v h₀ h₁
  let : IsProbabilityMeasure μ := hμ
  refine ⟨μ, hμ, hmass, ?_⟩
  intro y hy
  obtain ⟨i, hiy⟩ := Set.mem_iUnion.mp (hF hy)
  obtain ⟨c, hc, hcv⟩ := hweight i
  apply cutlerUpperLocalDimension_le_of_geometric_mass μ y hs hc hq hq₁
  intro k
  obtain ⟨j, hj⟩ := hcov i k y hiy
  exact (hcv k).trans (hball (i,k) j y (q^k) hj)

end Kolmogorov.PointToSet
