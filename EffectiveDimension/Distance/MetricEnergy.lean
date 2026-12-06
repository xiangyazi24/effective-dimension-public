/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative Riesz energy bounds in metric spaces

The kernel `y ↦ dist x y ^ (-t)` integrates against a measure with the ball bound
`μ (ball x r) ≤ C r ^ s` (`r > 0`) to at most `μ univ + C · energyConst t s` when `0 < t < s`.
Integrating over `x` gives the energy bound of O'Regan–Shmerkin–Wang (arXiv:2511.21656),
Lemma 2.6, in the measure form used in its Sections 3 and 4.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Kolmogorov.PointToSet

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- The Riesz `t`-energy of a measure on a metric space. -/
noncomputable def metricEnergy (μ : Measure α) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ∂μ

/-- The constant `2^t / (1 − 2^(t−s))` of the dyadic-annulus estimate. -/
noncomputable def energyConst (t s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ t) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (t - s)))⁻¹

theorem energyConst_lt_top {t s : ℝ} (hts : t < s) : energyConst t s < ⊤ := by
  have hq : (2 : ℝ) ^ (t - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqE : ENNReal.ofReal ((2 : ℝ) ^ (t - s)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hq
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hqE)

/-- Dyadic radii `2^(-n)`. -/
private noncomputable def rad (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

private theorem rad_pos (n : ℕ) : 0 < rad n := Real.rpow_pos_of_pos (by norm_num) _

private theorem rad_eq (n : ℕ) : rad n = (1 / 2 : ℝ) ^ n := by
  rw [rad, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

private theorem exists_annulus {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ n : ℕ, rad (n + 1) ≤ d ∧ d < rad n := by
  classical
  have hex : ∃ m : ℕ, rad m ≤ d := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, by rw [rad_eq]; exact hm.le⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, rad_eq, pow_zero] at this
    linarith
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    exact Nat.find_spec hex
  · exact lt_of_not_ge (Nat.find_min hex (by omega))

private theorem kernel_annulus {t d : ℝ} (ht : 0 ≤ t) (n : ℕ) (hd : rad (n + 1) ≤ d) :
    d ^ (-t) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) * t) := by
  calc d ^ (-t) ≤ rad (n + 1) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos (rad_pos _) hd (by linarith)
    _ = (2 : ℝ) ^ (((n : ℝ) + 1) * t) := by
        rw [rad, ← Real.rpow_mul (by norm_num)]
        push_cast; ring_nf

/-- The dyadic majorant of the kernel at `x`. -/
private noncomputable def majorant (t : ℝ) (x : α) (y : α) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * t)) *
    (ball x (rad n)).indicator (fun _ => (1 : ℝ≥0∞)) y

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
private theorem kernel_le_majorant {t : ℝ} (ht : 0 ≤ t) (x y : α) (hxy : 0 < dist x y) :
    (ENNReal.ofReal (dist x y)) ^ (-t) ≤ majorant t x y := by
  rw [ENNReal.ofReal_rpow_of_pos hxy]
  by_cases h1 : 1 ≤ dist x y
  · calc ENNReal.ofReal (dist x y ^ (-t)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
      _ = 1 := ENNReal.ofReal_one
      _ ≤ majorant t x y := le_self_add
  · obtain ⟨n, hlo, hhi⟩ := exists_annulus hxy (lt_of_not_ge h1)
    have hmem : y ∈ ball x (rad n) := by rw [mem_ball, dist_comm]; exact hhi
    calc ENNReal.ofReal (dist x y ^ (-t))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * t)) *
            (ball x (rad n)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          rw [indicator_of_mem hmem, mul_one]
          exact ENNReal.ofReal_le_ofReal (kernel_annulus ht n hlo)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((m : ℝ) + 1) * t)) *
            (ball x (rad m)).indicator (fun _ => (1 : ℝ≥0∞)) y :=
          ENNReal.le_tsum (f := fun m : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (((m : ℝ) + 1) * t)) *
            (ball x (rad m)).indicator (fun _ => (1 : ℝ≥0∞)) y) n
      _ ≤ majorant t x y := le_add_self

private theorem lintegral_majorant (μ : Measure α) (t : ℝ) (x : α) :
    ∫⁻ y, majorant t x y ∂μ = μ univ +
      ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * t)) * μ (ball x (rad n)) := by
  unfold majorant
  rw [lintegral_add_left measurable_const, lintegral_tsum
    (fun n => ((measurable_const.indicator measurableSet_ball).const_mul _).aemeasurable)]
  simp only [lintegral_const, one_mul]
  congr 1
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
    lintegral_indicator_const measurableSet_ball, one_mul]

private theorem term_eq {C t s : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * t)) * ENNReal.ofReal (C * rad n ^ s) =
      ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ) ^ t) *
        ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [rad, ← Real.rpow_mul h2, ← Real.rpow_natCast, ← Real.rpow_mul h2,
    show ((n : ℝ) + 1) * t = t + n * t by ring, Real.rpow_add (by norm_num)]
  have : (2 : ℝ) ^ ((t - s) * n) = (2 : ℝ) ^ ((n : ℝ) * t) * (2 : ℝ) ^ (-(n : ℝ) * s) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [this]; ring

omit [OpensMeasurableSpace α] in
/-- Ball bound at `x` ⇒ the point `x` (with its zero-distance class) is null. -/
theorem measure_closedBall_zero_of_ball_bound {μ : Measure α} {x : α} {C s : ℝ}
    (hs : 0 < s) (hb : ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    μ (closedBall x 0) = 0 := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * rad n ^ s)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hq : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul C
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [rad, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
  exact (measure_mono (closedBall_subset_ball (rad_pos n))).trans (hb _ (rad_pos n))

/-- **Pointwise dyadic energy bound.** -/
theorem lintegral_kernel_le {μ : Measure α} {x : α} {C t s : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hts : t < s) (hb : ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ≤
      μ univ + ENNReal.ofReal C * energyConst t s := by
  have hnull := measure_closedBall_zero_of_ball_bound (by linarith) hb
  have hae : ∀ᵐ y ∂μ, 0 < dist x y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [mem_ofPred_eq, not_lt] at hy
    rw [mem_closedBall, dist_comm]; exact hy
  calc ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ≤ ∫⁻ y, majorant t x y ∂μ :=
        lintegral_mono_ae (hae.mono fun y hy => kernel_le_majorant ht x y hy)
    _ = μ univ + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * t)) *
          μ (ball x (rad n)) := lintegral_majorant μ t x
    _ ≤ μ univ + ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ) ^ t) *
          ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
        rw [← term_eq hC n]
        gcongr
        exact hb _ (rad_pos n)
    _ = μ univ + ENNReal.ofReal C * energyConst t s := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, energyConst, mul_assoc]

/-- **O'Regan–Shmerkin–Wang, Lemma 2.6 (measure form).** If `μ`-almost every `x` satisfies
`μ (ball x r) ≤ C r^s` for all `r > 0`, then `I_t(μ) ≤ μ(univ) (μ(univ) + C · energyConst t s)`
for `0 ≤ t < s`. -/
theorem metricEnergy_le {μ : Measure α} {C t s : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hts : t < s)
    (hb : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    metricEnergy μ t ≤ μ univ * (μ univ + ENNReal.ofReal C * energyConst t s) := by
  calc metricEnergy μ t ≤ ∫⁻ _, (μ univ + ENNReal.ofReal C * energyConst t s) ∂μ :=
        lintegral_mono_ae (hb.mono fun x hx => lintegral_kernel_le hC ht hts hx)
    _ = _ := by rw [lintegral_const, mul_comm]

/-- Probability form: `I_t(μ) ≤ 1 + C · energyConst t s`. -/
theorem metricEnergy_le_of_prob {μ : Measure α} [IsProbabilityMeasure μ] {C t s : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hts : t < s)
    (hb : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    metricEnergy μ t ≤ 1 + ENNReal.ofReal C * energyConst t s := by
  simpa using metricEnergy_le hC ht hts hb

end Kolmogorov.PointToSet
