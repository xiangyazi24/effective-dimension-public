/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CountableOpenBallSelection
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension bound from frequent lower bounds on ball mass

The Hausdorff lower inequality in Cutler's weak duality reduces to
selecting disjoint balls from an arbitrarily fine mass-threshold family.
Neither measurability nor boundedness of the tested set is required.
-/

open scoped ENNReal NNReal Topology MeasureTheory

namespace Kolmogorov.PointToSet

open Metric Filter MeasureTheory TopologicalSpace

/-- Arbitrarily small balls with mass at least their radius to the power
`s`, centered at each point of `E`, give finite Hausdorff `s`-measure.
The selected fivefold-enlarged balls give the explicit diameter factor
`10 ^ s` times the total ambient mass. -/
theorem hausdorffMeasure_le_of_fine_ball_mass {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (E : Set X) (s : ℝ≥0)
    (hf : ∀ x ∈ E, ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    μH[(s : ℝ)] E ≤ (10 : ℝ≥0∞) ^ (s : ℝ) * μ Set.univ := by
  classical
  let R (n : ℕ) : ℝ := (1 / 2) ^ n
  let t (n : ℕ) : Set (X × ℝ) := {a | a.1 ∈ E ∧ 0 < a.2 ∧ a.2 ≤ R n ∧
    (ENNReal.ofReal a.2) ^ (s : ℝ) ≤ μ (ball a.1 a.2)}
  have hR (n : ℕ) : 0 < R n := by positivity
  have hex (n : ℕ) : ∃ u ⊆ t n, u.Countable ∧
      (∀ a ∈ t n, ∃ b ∈ u, ball a.1 a.2 ⊆ ball b.1 (5 * b.2)) ∧
      (∑' a : u, (ENNReal.ofReal a.1.2) ^ (s : ℝ)) ≤ μ Set.univ := by
    obtain ⟨u, hu, huc, _, hcover, hmass⟩ :=
      exists_countable_disjoint_fivefold_ball_cover_with_mass_bound
        μ (t n) Prod.fst Prod.snd (fun a => (ENNReal.ofReal a.2) ^ (s : ℝ))
        (R n) (fun _ ha => ha.2.1) (fun _ ha => ha.2.2.1) (fun _ ha => ha.2.2.2)
    exact ⟨u, hu, huc, hcover, hmass⟩
  choose u hut hc hcover hsum using hex
  let (n : ℕ) : Countable (u n) := (hc n).to_subtype
  let F (n : ℕ) (a : u n) : Set X := ball a.1.1 (5 * a.1.2)
  have hdiam (n : ℕ) (a : u n) : ediam (F n a) ≤ (10 : ℝ≥0∞) * ENNReal.ofReal a.1.2 := by
    have hpos : 0 < a.1.2 := (hut n a.property).2.1
    have hh : ediam (F n a) ≤ ENNReal.ofReal (10 * a.1.2) := by
      apply Metric.ediam_le_of_forall_dist_le
      intro x hx y hy
      have ha : dist x a.1.1 < 5 * a.1.2 := hx
      have hb : dist y a.1.1 < 5 * a.1.2 := hy
      exact (dist_triangle_right x y a.1.1).trans (by linarith)
    exact hh.trans_eq (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
  have hcap : ∀ n (a : u n), ediam (F n a) ≤ (10 : ℝ≥0∞) * ENNReal.ofReal (R n) :=
    fun n a => (hdiam n a).trans (by gcongr; exact (hut n a.property).2.2.1)
  have hE : ∀ n, E ⊆ ⋃ a : u n, F n a := by
    intro n x hx
    obtain ⟨r, hr, hle, hmass⟩ := hf x hx (R n) (hR n)
    obtain ⟨b, hb, hsub⟩ := hcover n (x, r) ⟨hx, hr, hle, hmass⟩
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hsub (mem_ball_self hr)⟩
  have hcost : ∀ n, (∑' a : u n, ediam (F n a) ^ (s : ℝ)) ≤
      (10 : ℝ≥0∞) ^ (s : ℝ) * μ Set.univ := by
    intro n
    calc
      (∑' a : u n, ediam (F n a) ^ (s : ℝ)) ≤
          ∑' a : u n, ((10 : ℝ≥0∞) * ENNReal.ofReal a.1.2) ^ (s : ℝ) :=
        ENNReal.tsum_le_tsum fun a => ENNReal.rpow_le_rpow (hdiam n a) s.coe_nonneg
      _ = (10 : ℝ≥0∞) ^ (s : ℝ) * (∑' a : u n, (ENNReal.ofReal a.1.2) ^ (s : ℝ)) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact hsum n
  have hlimR : Tendsto R atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm : Tendsto (fun n => ENNReal.ofReal (R n)) atTop (𝓝 0) := by
    have hcont : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcont.comp hlimR
  have hlim : Tendsto (fun n => (10 : ℝ≥0∞) * ENNReal.ofReal (R n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hm (Or.inr (by norm_num : (10 : ℝ≥0∞) ≠ ⊤))
  refine (Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) E _ hlim F
    (Eventually.of_forall hcap) (Eventually.of_forall hE)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hcost)

/-- The Hausdorff dimension is bounded by the fine ball-mass exponent
whenever the ambient measure is finite. This is the geometric
Hausdorff lower inequality for Cutler's duality. -/
theorem dimH_le_of_fine_ball_mass {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) (s : ℝ≥0)
    (hf : ∀ x ∈ E, ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    dimH E ≤ s := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  have hpow : (10 : ℝ≥0∞) ^ (s : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg (by norm_num)).ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hpow (measure_ne_top μ Set.univ))
    (hausdorffMeasure_le_of_fine_ball_mass μ E s hf)

/-- The classical local ball exponent, with infinity assigned to zero-mass
balls. For probability measures and radii between zero and one the logarithmic
ratio is nonnegative, so the nonnegative extended real codomain loses no information. -/
noncomputable def cutlerBallExponent {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  if μ (ball x r) = 0 then ⊤ else
    ENNReal.ofReal (Real.log (μ (ball x r)).toReal / Real.log r)

/-- For a positive-mass ball under a probability measure, the real value
of the extended exponent equals the classical logarithmic ratio. -/
theorem cutlerBallExponent_toReal {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hm : μ (ball x r) ≠ 0) :
    (cutlerBallExponent μ x r).toReal =
      Real.log (μ (ball x r)).toReal / Real.log r := by
  have h₁ : (μ (ball x r)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := μ))
  rw [cutlerBallExponent, ite_eq_right hm, ENNReal.toReal_ofReal]
  exact div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg h₁)
    (Real.log_neg hr₀ hr₁).le

/-- The lower classical local dimension is the liminf of the exponent
as positive radii tend to zero. -/
noncomputable def cutlerLowerLocalDimension {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (cutlerBallExponent μ x) (𝓝[>] (0 : ℝ))

/-- A strict bound on the local ratio implies the needed lower mass bound.
The zero-mass branch is excluded by the strict comparison. -/
theorem rpow_le_ball_mass_of_cutlerBallExponent_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {s : ℝ≥0}
    (h : cutlerBallExponent μ x r < s) : (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r) := by
  let m := μ (ball x r)
  change (if m = 0 then ⊤ else ENNReal.ofReal (Real.log m.toReal / Real.log r)) < _ at h
  have hne : m ≠ 0 := by
    intro hm
    rw [ite_eq_left hm] at h
    exact (not_lt_of_ge le_top) h
  have hfin : m ≠ ⊤ := measure_ne_top _ _
  have hm : 0 < m.toReal := ENNReal.toReal_pos hne hfin
  have hf : ENNReal.ofReal (Real.log m.toReal / Real.log r) < (s : ℝ≥0∞) := by
    simpa only [ite_eq_right hne] using h
  have hg : Real.log m.toReal / Real.log r < s := by
    by_contra! hh
    exact (not_le_of_gt hf) (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hh)
  have hlog : (s : ℝ) * Real.log r < Real.log m.toReal :=
    (div_lt_iff_of_neg (Real.log_neg hr₀ hr₁)).mp hg
  have hh : r ^ (s : ℝ) ≤ m.toReal := by
    apply le_of_lt
    have ht := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hm, mul_comm, ← Real.rpow_def_of_pos hr₀] at ht
  exact (ENNReal.ofReal_rpow_of_pos hr₀).trans_le
    ((ENNReal.ofReal_le_ofReal hh).trans_eq (ENNReal.ofReal_toReal hfin))

/-- The Hausdorff dimension of any set is bounded above by the supremum
of the lower classical local dimensions of any finite ambient measure.
No Borel hypothesis on the set, or support hypothesis on the measure,
is needed for this direction of Cutler's weak duality. -/
theorem dimH_le_iSup_cutlerLowerLocalDimension {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) :
    dimH E ≤ ⨆ x : E, cutlerLowerLocalDimension μ x := by
  by_contra! h
  obtain ⟨s, h₁, h₂⟩ := exists_between h
  have hs : s ≠ ⊤ := ne_top_of_lt h₂
  lift s to ℝ≥0 using hs
  have hh : dimH E ≤ (s : ℝ≥0∞) := by
    apply dimH_le_of_fine_ball_mass μ E s
    intro x hx δ hδ
    have hxlo : cutlerLowerLocalDimension μ x < (s : ℝ≥0∞) :=
      (le_iSup (fun x : E => cutlerLowerLocalDimension μ x) ⟨x, hx⟩).trans_lt h₁
    have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), cutlerBallExponent μ x r < (s : ℝ≥0∞) :=
      frequently_lt_of_liminf_lt (h := hxlo)
    have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min δ 1 :=
      (eventually_lt_nhds (lt_min hδ zero_lt_one)).filter_mono nhdsWithin_le_nhds
    have he := hpos.and hsmall
    obtain ⟨r, hmass, hr₀, hr⟩ := (hfreq.and_eventually he).exists
    exact ⟨r, hr₀, (hr.trans_le (min_le_left _ _)).le,
      rpow_le_ball_mass_of_cutlerBallExponent_lt μ x hr₀
        (hr.trans_le (min_le_right _ _)) hmass⟩
  exact (not_lt_of_ge hh) h₂

/-- The lower Hausdorff half of Cutler's weak duality, in its
closure-supported probability domain. The pointwise supremum is taken
over the original set, not its closure. -/
theorem dimH_le_iInf_iSup_cutlerLowerLocalDimension {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (E : Set X) :
    dimH E ≤ ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
      ⨆ x : E, cutlerLowerLocalDimension μ.1 x := by
  apply le_iInf
  intro μ
  let : IsProbabilityMeasure μ.1 := μ.property.1
  exact dimH_le_iSup_cutlerLowerLocalDimension μ.1 E

end Kolmogorov.PointToSet
