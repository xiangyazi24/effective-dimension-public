/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Candidate envelopes for the incidence argument

Measurable envelopes of the lines through points of a unit interval that are incident to a
rational output of a slope simulation, at dyadic slopes and dyadic error radii. The incidence
multiplicity of a point at precision `r` counts the slopes whose envelope contains the point.
It is measurable and integrable on the unit interval, and its integral is bounded by a
harmonic sum, `∫ N_r ≤ 64 (r + 1)` (`incidenceMultiplicity_integral_le`). Markov's inequality
and the Borel–Cantelli lemma then give, conditionally on such a mean bound, that the logarithm
of the multiplicity, and of the rank, is sublinear almost everywhere
(`incidenceLogSublinearOfMean`, `incidenceRankLogSublinearOfMean`); combined with the integral
bound this is `incidenceRankLogSublinear`.

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, Appendix, Claim 3.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

/-- The dyadic slope grid in Lutz–Lutz (2018), Appendix, Claim 3. -/
noncomputable def incidenceSlope (r i : ℕ) : ℝ :=
  (i : ℝ) / (2 : ℝ) ^ r

/-- The dyadic error radius in Lutz–Lutz (2018), Appendix, Claim 3. -/
noncomputable def incidenceRadius (r : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ r

/-- The interval containing points incident to an output of the slope simulation.
A missing rational output contributes the empty set.
Lutz–Lutz (2018), Appendix, Claim 3, envelope inequality. -/
def incidenceEnvelope (m b : ℝ) (r i : ℕ)
    (v : Option ℚ) : Set ℝ :=
  match v with
  | none => ∅
  | some q =>
      Icc (0 : ℝ) 1 ∩
        {x : ℝ |
          |(incidenceSlope r i - m) * x + ((q : ℝ) - b)| <
            8 * incidenceRadius r}

/-- The finite number of slope-grid intervals containing a point.
Only the indices from zero through two to the precision are counted.
Lutz–Lutz (2018), Appendix, Claim 3, multiplicity function. -/
noncomputable def incidenceMultiplicity (m b : ℝ)
    (v : ℕ → ℕ → Option ℚ) (r : ℕ) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range (2 ^ r + 1)).filter
    (fun i => x ∈ incidenceEnvelope m b r i (v r i))).card

/-- Every incidence interval is a Borel set, including absent outputs.
Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceEnvelope_measurable (m b : ℝ) (r i : ℕ)
    (v : Option ℚ) :
    MeasurableSet (incidenceEnvelope m b r i v) := by
  cases v with
  | none =>
      simp [incidenceEnvelope]
  | some q =>
      change MeasurableSet
        (Icc (0 : ℝ) 1 ∩
          {x : ℝ |
            |(incidenceSlope r i - m) * x + ((q : ℝ) - b)| <
              8 * incidenceRadius r})
      apply measurableSet_Icc.inter
      exact measurableSet_lt (by fun_prop) measurable_const

private theorem incidenceMultiplicity_as_sum
    (m b : ℝ) (v : ℕ → ℕ → Option ℚ) (r : ℕ) (x : ℝ) :
    (incidenceMultiplicity m b v r x : ℝ) =
      ∑ i ∈ Finset.range (2 ^ r + 1),
        (incidenceEnvelope m b r i (v r i)).indicator
          (fun _ : ℝ => (1 : ℝ)) x := by
  classical
  calc
    (incidenceMultiplicity m b v r x : ℝ) =
        ∑ i ∈ Finset.range (2 ^ r + 1),
          if x ∈ incidenceEnvelope m b r i (v r i)
          then (1 : ℝ) else 0 := by
            simp [incidenceMultiplicity, Finset.sum_boole]
    _ = ∑ i ∈ Finset.range (2 ^ r + 1),
          (incidenceEnvelope m b r i (v r i)).indicator
            (fun _ : ℝ => (1 : ℝ)) x := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : x ∈ incidenceEnvelope m b r i (v r i) <;>
            simp [Set.indicator, h]

/-- The incidence multiplicity is a measurable natural-valued function.
Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceMultiplicity_measurable (m b : ℝ)
    (v : ℕ → ℕ → Option ℚ) (r : ℕ) :
    Measurable (incidenceMultiplicity m b v r) := by
  classical
  have hsum :
      Measurable (fun x : ℝ =>
        ∑ i ∈ Finset.range (2 ^ r + 1),
          if x ∈ incidenceEnvelope m b r i (v r i)
          then (1 : ℕ) else 0) := by
    apply Finset.measurable_sum
    intro i hi
    exact Measurable.ite (incidenceEnvelope_measurable m b r i (v r i))
      measurable_const measurable_const
  have hfun : incidenceMultiplicity m b v r = fun x : ℝ =>
      ∑ i ∈ Finset.range (2 ^ r + 1),
        if x ∈ incidenceEnvelope m b r i (v r i) then (1 : ℕ) else 0 := by
    funext x
    simp [incidenceMultiplicity, Finset.sum_boole]
  rw [hfun]
  exact hsum

/-- Finite incidence multiplicities are integrable on the unit interval.
Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceMultiplicity_integrable (m b : ℝ)
    (v : ℕ → ℕ → Option ℚ) (r : ℕ) :
    IntegrableOn (fun x : ℝ => (incidenceMultiplicity m b v r x : ℝ))
      (Icc (0 : ℝ) 1) volume := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  have hunit (i : ℕ) :
      Integrable
        (fun x : ℝ =>
          (incidenceEnvelope m b r i (v r i)).indicator
            (fun _ : ℝ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator
      (incidenceEnvelope_measurable m b r i (v r i))
  have hsum : Integrable
      (fun x : ℝ =>
        ∑ i ∈ Finset.range (2 ^ r + 1),
          (incidenceEnvelope m b r i (v r i)).indicator
            (fun _ : ℝ => (1 : ℝ)) x) μ :=
    integrable_finsetSum _ (fun i _ => hunit i)
  change Integrable (fun x : ℝ => (incidenceMultiplicity m b v r x : ℝ)) μ
  exact hsum.congr (Filter.Eventually.of_forall
    (fun x => (incidenceMultiplicity_as_sum m b v r x).symm))

/-- The integral of the multiplicity is the sum of the measures of
the incidence intervals. Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceMultiplicity_integral_sum (m b : ℝ)
    (v : ℕ → ℕ → Option ℚ) (r : ℕ) :
    (∫ x in Icc (0 : ℝ) 1,
        (incidenceMultiplicity m b v r x : ℝ) ∂volume) =
      ∑ i ∈ Finset.range (2 ^ r + 1),
        (volume.restrict (Icc (0 : ℝ) 1)).real
          (incidenceEnvelope m b r i (v r i)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  have hunit (i : ℕ) :
      Integrable
        (fun x : ℝ =>
          (incidenceEnvelope m b r i (v r i)).indicator
            (fun _ : ℝ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator
      (incidenceEnvelope_measurable m b r i (v r i))
  change
    (∫ x, (incidenceMultiplicity m b v r x : ℝ) ∂μ) =
      ∑ i ∈ Finset.range (2 ^ r + 1),
        μ.real (incidenceEnvelope m b r i (v r i))
  simp_rw [incidenceMultiplicity_as_sum]
  rw [integral_finsetSum (Finset.range (2 ^ r + 1))
    (fun i _ => hunit i)]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_indicator_one
    (incidenceEnvelope_measurable m b r i (v r i))

/-- Every incidence interval has length at most one.
Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceEnvelope_measure_le_one (m b : ℝ)
    (r i : ℕ) (v : Option ℚ) :
    (volume : Measure ℝ).real (incidenceEnvelope m b r i v) ≤ 1 := by
  have hsub :
      incidenceEnvelope m b r i v ⊆ Icc (0 : ℝ) 1 := by
    cases v <;> simp [incidenceEnvelope]
  calc
    (volume : Measure ℝ).real (incidenceEnvelope m b r i v) ≤
        (volume : Measure ℝ).real (Icc (0 : ℝ) 1) :=
      measureReal_mono hsub (by simp [Real.volume_Icc])
    _ = 1 := by
      simp [measureReal_def, Real.volume_Icc]

/-- An interval with nonzero slope difference has length at most
sixteen dyadic radii divided by that difference.
Lutz–Lutz (2018), Appendix, Claim 3, interval-length estimate. -/
theorem incidenceEnvelope_measure_le_div (m b : ℝ)
    (r i : ℕ) (v : Option ℚ)
    (ha : incidenceSlope r i ≠ m) :
    (volume : Measure ℝ).real (incidenceEnvelope m b r i v) ≤
      16 * incidenceRadius r / |incidenceSlope r i - m| := by
  cases v with
  | none =>
      simp only [incidenceEnvelope, measureReal_empty]
      dsimp [incidenceRadius]
      positivity
  | some q =>
      let a : ℝ := incidenceSlope r i - m
      let c : ℝ := (b - (q : ℝ)) / a
      let t : ℝ := 8 * incidenceRadius r / |a|
      have ha' : a ≠ 0 := sub_ne_zero.mpr ha
      have hat : 0 < |a| := abs_pos.mpr ha'
      have ht : 0 < t := by
        dsimp [t, incidenceRadius]
        positivity
      have hsub :
          incidenceEnvelope m b r i (some q) ⊆ Ioo (c - t) (c + t) := by
        intro x hx
        have hx' :
            |a * x + ((q : ℝ) - b)| < 8 * incidenceRadius r := hx.2
        have heq : a * x + ((q : ℝ) - b) = a * (x - c) := by
          dsimp [c]
          field_simp
          ring
        rw [heq, abs_mul] at hx'
        have hdist : |x - c| < t := by
          apply (lt_div_iff₀ hat).2
          simpa only [mul_comm, t] using hx'
        change x ∈ Ioo (c - t) (c + t)
        have hh := abs_lt.mp hdist
        exact ⟨by linarith, by linarith⟩
      have hvol :
          (volume : Measure ℝ).real (Ioo (c - t) (c + t)) =
            16 * incidenceRadius r / |a| := by
        simp only [measureReal_def, Real.volume_Ioo]
        rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ c + t - (c - t))]
        dsimp [t]
        ring
      exact (measureReal_mono hsub (by simp [Real.volume_Ioo])).trans_eq hvol

private theorem tendsto_log_add_one_div_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrone : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem tendsto_logb_polynomial_div_zero :
    Tendsto (fun r : ℕ =>
      4 * Real.logb 2 ((r : ℝ) + 1) / (r : ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_log_add_one_div_zero.const_mul (4 / Real.log 2)
  have hzero :
      Tendsto (fun r : ℕ =>
        (4 / Real.log 2) *
          (Real.log ((r : ℝ) + 1) / (r : ℝ))) atTop (𝓝 0) := by
    simpa using h
  have heq :
      (fun r : ℕ => 4 * Real.logb 2 ((r : ℝ) + 1) / (r : ℝ)) =
      (fun r : ℕ => (4 / Real.log 2) *
        (Real.log ((r : ℝ) + 1) / (r : ℝ))) := by
    funext r
    simp only [Real.logb]
    ring
  rw [heq]
  exact hzero

/-- A nonnegative integer-valued measurable family whose means grow at
most linearly has logarithmic growth of order little-o of the scale almost
everywhere. Lutz–Lutz (2018), Appendix, Claim 3, Borel–Cantelli step. -/
theorem incidenceLogSublinearOfMean (μ : Measure ℝ)
    (N : ℕ → ℝ → ℕ)
    (hN : ∀ r, Measurable (N r))
    (hIntegrable : ∀ r,
      Integrable (fun x : ℝ => (N r x : ℝ)) μ)
    (hMean : ∀ r,
      (∫ x, (N r x : ℝ) ∂μ) ≤ 64 * ((r : ℝ) + 1)) :
    ∀ᵐ x ∂μ, Tendsto
      (fun r : ℕ =>
        Real.logb 2 ((N r x : ℝ) + 1) / (r : ℝ))
      atTop (𝓝 0) := by
  let E : ℕ → Set ℝ := fun r => {x | (r + 1) ^ 4 ≤ N r x}
  have hmeasure (r : ℕ) :
      μ (E r) ≤
        ENNReal.ofReal (64 / (((r : ℝ) + 1) ^ 3)) := by
    let t : ℕ := (r + 1) ^ 4
    have hmt : Measurable (fun x : ℝ => (N r x : ℝ≥0∞)) := by
      have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) :=
        measurable_of_countable _
      exact hcast.comp (hN r)
    have htzero : (t : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by positivity : t ≠ 0)
    have httop : (t : ℝ≥0∞) ≠ ⊤ := by simp
    have hlin :
        (∫⁻ x, (N r x : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal (∫ x, (N r x : ℝ) ∂μ) := by
      have h :=
        ofReal_integral_eq_lintegral_ofReal (hIntegrable r)
          (Filter.Eventually.of_forall
            (fun x : ℝ => (Nat.cast_nonneg (N r x) : (0 : ℝ) ≤ _)))
      simpa only [ENNReal.ofReal_natCast] using h.symm
    have hmarkov :=
      meas_ge_le_lintegral_div (μ := μ) hmt.aemeasurable htzero httop
    have htpos : 0 < ((r : ℝ) + 1) ^ 4 := by positivity
    have hset : E r = {x | (t : ℝ≥0∞) ≤ (N r x : ℝ≥0∞)} := by
      ext x
      simp only [E, Set.mem_ofPred_eq]
      exact (Nat.cast_le (α := ℝ≥0∞)).symm
    calc
      μ (E r) ≤
          (∫⁻ x, (N r x : ℝ≥0∞) ∂μ) / (t : ℝ≥0∞) := by
        rw [hset]
        exact hmarkov
      _ = ENNReal.ofReal (∫ x, (N r x : ℝ) ∂μ) /
            (t : ℝ≥0∞) := by rw [hlin]
      _ ≤ ENNReal.ofReal (64 * ((r : ℝ) + 1)) /
            (t : ℝ≥0∞) := by
        gcongr
        exact hMean r
      _ = ENNReal.ofReal (64 / (((r : ℝ) + 1) ^ 3)) := by
        change ENNReal.ofReal (64 * ((r : ℝ) + 1)) /
            (((r + 1) ^ 4 : ℕ) : ℝ≥0∞) = _
        rw [show (((r + 1) ^ 4 : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal (((r : ℝ) + 1) ^ 4) by
                rw [← ENNReal.ofReal_natCast]
                congr 1
                norm_num]
        rw [← ENNReal.ofReal_div_of_pos htpos]
        congr 1
        have hr : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hsummable :
      Summable (fun r : ℕ =>
        64 / (((r : ℝ) + 1) ^ 3)) := by
    have hp :
        Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3)) :=
      (Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)
    have hshift :
        Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 3)) := by
      convert (summable_nat_add_iff (f :=
        fun n : ℕ => 1 / ((n : ℝ) ^ 3)) 1).2 hp using 1
      funext n
      push_cast
      ring
    convert hshift.mul_left 64 using 1
    funext n
    ring
  have hsum : (∑' r, μ (E r)) ≠ ⊤ :=
    ne_top_of_le_ne_top hsummable.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hmeasure)
  have hae :
      ∀ᵐ x ∂μ, ∀ᶠ r in atTop, x ∉ E r :=
    ae_eventually_notMem hsum
  filter_upwards [hae] with x hx
  apply squeeze_zero'
    (g := fun r : ℕ =>
      4 * Real.logb 2 ((r : ℝ) + 1) / (r : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hpos :
        0 ≤ Real.logb 2 ((N r x : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by
        have hn : (0 : ℝ) ≤ (N r x : ℝ) := Nat.cast_nonneg _
        linarith)
    exact div_nonneg hpos hrpos.le
  · filter_upwards [hx, eventually_ge_atTop 1] with r hsmall hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hNbound : N r x + 1 ≤ (r + 1) ^ 4 := by
      have hlt : N r x < (r + 1) ^ 4 :=
        Nat.lt_of_not_ge hsmall
      omega
    have hlog :
        Real.logb 2 ((N r x : ℝ) + 1) ≤
          Real.logb 2 (((r : ℝ) + 1) ^ 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast hNbound)
    rw [Real.logb_pow] at hlog
    exact (div_le_div_of_nonneg_right hlog hrpos.le)
  · exact tendsto_logb_polynomial_div_zero

/-- A rank dominated on the unit interval by a measurable incidence
multiplicity has logarithmic growth little-o of the scale almost everywhere,
without a measurability requirement on the rank.
Lutz–Lutz (2018), Appendix, Claims 3–4. -/
theorem incidenceRankLogSublinearOfMean
    (N : ℕ → ℝ → ℕ) (rank : ℕ → ℝ → ℕ)
    (hN : ∀ r, Measurable (N r))
    (hIntegrable : ∀ r,
      IntegrableOn (fun x : ℝ => (N r x : ℝ))
        (Icc (0 : ℝ) 1) volume)
    (hMean : ∀ r,
      (∫ x in Icc (0 : ℝ) 1,
        (N r x : ℝ) ∂volume) ≤ 64 * ((r : ℝ) + 1))
    (hRank : ∀ r x, x ∈ Icc (0 : ℝ) 1 → rank r x ≤ N r x) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((rank r x : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hlog := incidenceLogSublinearOfMean μ N hN hIntegrable hMean
  filter_upwards [hlog, ae_restrict_mem measurableSet_Icc] with x hx hxI
  have hbound :
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((N r x : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) := by
    have hfactor :
        Tendsto (fun r : ℕ => (r : ℝ) / ((r : ℝ) + 1))
          atTop (𝓝 1) := by
      have hratio :
          Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ))
            atTop (𝓝 1) := by
        simpa using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      have hinv :
          Tendsto (fun r : ℕ => (1 + 1 / (r : ℝ))⁻¹)
            atTop (𝓝 (1 : ℝ)) := by
        simpa using (hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hrone : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hrzero, hrone]
    have h := hx.mul hfactor
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hrone : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun r => by
      have hlogpos :
          0 ≤ Real.logb 2 ((rank r x : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by
          have hn : (0 : ℝ) ≤ (rank r x : ℝ) := Nat.cast_nonneg _
          linarith)
      exact div_nonneg hlogpos (by positivity)
  · exact Filter.Eventually.of_forall fun r => by
      have hrange : (rank r x : ℝ) + 1 ≤ (N r x : ℝ) + 1 := by
        have hcast : (rank r x : ℝ) ≤ (N r x : ℝ) := by
          exact_mod_cast (hRank r x hxI)
        exact add_le_add hcast le_rfl
      have hlog :
          Real.logb 2 ((rank r x : ℝ) + 1) ≤
            Real.logb 2 ((N r x : ℝ) + 1) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hrange
      exact div_le_div_of_nonneg_right hlog (by positivity)
  · exact hbound

/-- A real point lies between two consecutive grid indices, with the cut
clipped to a finite grid. This permits slopes outside the unit interval.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceGrid_cut (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ∃ k : ℕ, k < n ∧
      (k = 0 ∨ (k : ℝ) ≤ t) ∧
      (k + 1 = n ∨ t < (k + 1 : ℕ)) := by
  by_cases hneg : t < 0
  · refine ⟨0, hn, Or.inl rfl, Or.inr ?_⟩
    norm_num
    linarith
  by_cases hhigh : (n : ℝ) ≤ t
  · refine ⟨n - 1, by omega, Or.inr ?_, Or.inl (by omega)⟩
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n 1
    exact hle.trans hhigh
  have ht : 0 ≤ t := le_of_not_gt hneg
  have htlt : t < (n : ℝ) := lt_of_not_ge hhigh
  have hk : Nat.floor t < n := by
    by_contra hc
    have hnk : n ≤ Nat.floor t := Nat.le_of_not_gt hc
    have hnk' : (n : ℝ) ≤ (Nat.floor t : ℝ) := by
      exact_mod_cast hnk
    have hfloor := Nat.floor_le ht
    linarith
  exact ⟨Nat.floor t, hk, Or.inr (Nat.floor_le ht),
    Or.inr (by exact_mod_cast Nat.lt_floor_add_one t)⟩

/-- Restricting Lebesgue measure to the unit interval does not change the
measure of an incidence envelope already contained in that interval.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceEnvelope_restrict_real
    (m b : ℝ) (r i : ℕ) (v : Option ℚ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real
        (incidenceEnvelope m b r i v) =
      (volume : Measure ℝ).real
        (incidenceEnvelope m b r i v) := by
  rw [measureReal_restrict_apply
    (incidenceEnvelope_measurable m b r i v)]
  have hsubset :
      incidenceEnvelope m b r i v ⊆ Icc (0 : ℝ) 1 := by
    cases v with
    | none => simp [incidenceEnvelope]
    | some q =>
        exact Set.inter_subset_left
  rw [Set.inter_eq_left.mpr hsubset]

/-- The slope-difference length estimate becomes the reciprocal distance
from the integer grid index to the rescaled slope.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceEnvelope_measure_le_index
    (m b : ℝ) (r i : ℕ) (v : Option ℚ)
    (hneq : (i : ℝ) ≠ (2 : ℝ) ^ r * m) :
    (volume : Measure ℝ).real (incidenceEnvelope m b r i v) ≤
      16 / |(i : ℝ) - (2 : ℝ) ^ r * m| := by
  have hpow : 0 < (2 : ℝ) ^ r := by positivity
  have hpowne : (2 : ℝ) ^ r ≠ 0 := hpow.ne'
  have hslopene : incidenceSlope r i ≠ m := by
    intro heq
    change (i : ℝ) / (2 : ℝ) ^ r = m at heq
    have heq' : (i : ℝ) = m * (2 : ℝ) ^ r :=
      (div_eq_iff hpowne).mp heq
    apply hneq
    simpa only [mul_comm] using heq'
  have hscale :
      incidenceSlope r i - m =
        ((i : ℝ) - (2 : ℝ) ^ r * m) / (2 : ℝ) ^ r := by
    unfold incidenceSlope
    field_simp [hpowne]
  have hden : |(i : ℝ) - (2 : ℝ) ^ r * m| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr hneq)
  calc
    (volume : Measure ℝ).real (incidenceEnvelope m b r i v) ≤
        16 * incidenceRadius r / |incidenceSlope r i - m| :=
      incidenceEnvelope_measure_le_div m b r i v hslopene
    _ = 16 / |(i : ℝ) - (2 : ℝ) ^ r * m| := by
      rw [hscale, abs_div, abs_of_pos hpow]
      simp only [incidenceRadius, inv_pow]
      field_simp [hpowne, hden]

/-- Each incidence interval is controlled by the reciprocal distance to
one of the two sides of a finite integer grid cut. The factor 32 absorbs
the shift from distance d to d+1, including the two neighboring indices.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceEnvelope_measure_harmonic_term
    (m b : ℝ) (r k i : ℕ) (v : Option ℚ)
    (hl : k = 0 ∨ (k : ℝ) ≤ (2 : ℝ) ^ r * m)
    (hr : k + 1 = 2 ^ r ∨
      (2 : ℝ) ^ r * m < (k + 1 : ℕ))
    (hi : i ≤ 2 ^ r) :
    (volume.restrict (Icc (0 : ℝ) 1)).real
        (incidenceEnvelope m b r i v) ≤
      if i ≤ k then
        32 / ((k + 1 - i : ℕ) : ℝ)
      else
        32 / ((i - k : ℕ) : ℝ) := by
  rw [incidenceEnvelope_restrict_real]
  let t : ℝ := (2 : ℝ) ^ r * m
  have hunit := incidenceEnvelope_measure_le_one m b r i v
  by_cases hleft : i ≤ k
  · rw [ite_eq_left hleft]
    by_cases heq : i = k
    · subst i
      have hd : (k + 1 - k : ℕ) = 1 := by omega
      calc
        (volume : Measure ℝ).real
            (incidenceEnvelope m b r k v) ≤ 1 := hunit
        _ ≤ 32 / ((k + 1 - k : ℕ) : ℝ) := by
          simp [hd]
    · have hik : i < k := by omega
      rcases hl with hkzero | hkt
      · omega
      · have hit : (i : ℝ) < t := by
          have hcast : (i : ℝ) < (k : ℝ) := by exact_mod_cast hik
          exact hcast.trans_le hkt
        have hwidth :=
          incidenceEnvelope_measure_le_index m b r i v
            (show (i : ℝ) ≠ (2 : ℝ) ^ r * m from hit.ne)
        have habs : |(i : ℝ) - t| = t - (i : ℝ) := by
          rw [abs_of_nonpos (by linarith : (i : ℝ) - t ≤ 0)]
          ring
        have hcast :
            ((k + 1 - i : ℕ) : ℝ) =
              (k : ℝ) + 1 - (i : ℝ) := by
          rw [Nat.cast_sub (by omega : i ≤ k + 1)]
          push_cast
          ring
        have hgap : (i : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hik)
        have hdpos : 0 < t - (i : ℝ) := by linarith
        have hkpos : 0 < (k : ℝ) + 1 - (i : ℝ) := by linarith
        calc
          (volume : Measure ℝ).real
              (incidenceEnvelope m b r i v) ≤
              16 / |(i : ℝ) - t| := hwidth
          _ = 16 / (t - (i : ℝ)) := by rw [habs]
          _ ≤ 32 / ((k + 1 - i : ℕ) : ℝ) := by
            rw [hcast]
            apply (div_le_div_iff₀ hdpos hkpos).2
            nlinarith [hgap, hkt]
  · rw [ite_eq_right hleft]
    have hki : k < i := by omega
    by_cases heq : i = k + 1
    · subst i
      have hd : (k + 1 - k : ℕ) = 1 := by omega
      calc
        (volume : Measure ℝ).real
            (incidenceEnvelope m b r (k + 1) v) ≤ 1 := hunit
        _ ≤ 32 / ((k + 1 - k : ℕ) : ℝ) := by
          simp [hd]
    · have hik : k + 1 < i := by omega
      rcases hr with hlast | hkt
      · omega
      · have hit : t < (i : ℝ) := by
          have hcast : (k + 1 : ℕ) < (i : ℝ) := by
            exact_mod_cast hik
          exact hkt.trans hcast
        have hwidth :=
          incidenceEnvelope_measure_le_index m b r i v
            (show (i : ℝ) ≠ (2 : ℝ) ^ r * m from hit.ne')
        have habs : |(i : ℝ) - t| = (i : ℝ) - t := by
          rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - t)]
        have hcast :
            ((i - k : ℕ) : ℝ) = (i : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ i)]
        have hgap : (k : ℝ) + 2 ≤ (i : ℝ) := by
          have hh : k + 2 ≤ i := by omega
          exact_mod_cast hh
        have hdpos : 0 < (i : ℝ) - t := by linarith
        have hkpos : 0 < (i : ℝ) - (k : ℝ) := by linarith
        calc
          (volume : Measure ℝ).real
              (incidenceEnvelope m b r i v) ≤
              16 / |(i : ℝ) - t| := hwidth
          _ = 16 / ((i : ℝ) - t) := by rw [habs]
          _ ≤ 32 / ((i - k : ℕ) : ℝ) := by
            rw [hcast]
            apply (div_le_div_iff₀ hdpos hkpos).2
            have ht : t = (2 : ℝ) ^ r * m := rfl
            have hkt' : (2 : ℝ) ^ r * m < (k : ℝ) + 1 := by
              exact_mod_cast hkt
            linarith [hgap, hkt', ht]

/-- Real-valued harmonic numbers are monotone in the index.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceHarmonic_mono {a b : ℕ} (hab : a ≤ b) :
    ((harmonic a : ℚ) : ℝ) ≤ ((harmonic b : ℚ) : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro i hi _
  positivity

/-- A finite sum of the rescaled reciprocal terms is 32 times the
corresponding harmonic number. Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceHarmonic_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (32 : ℝ) / ((i + 1 : ℕ) : ℝ)) =
      32 * ((harmonic n : ℚ) : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Finset.mul_sum, div_eq_mul_inv]

/-- A cut between consecutive integer grid points bounds the sum of the
two reciprocal-distance tails by 64 times the harmonic number of the grid.
Lutz–Lutz (2018), Appendix, Claim 3. -/
private theorem incidenceHarmonic_grid (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range (n + 1),
      if i ≤ k then
        (32 : ℝ) / ((k + 1 - i : ℕ) : ℝ)
      else
        32 / ((i - k : ℕ) : ℝ)) ≤
      64 * ((harmonic n : ℚ) : ℝ) := by
  let f : ℕ → ℝ := fun i =>
    if i ≤ k then
      (32 : ℝ) / ((k + 1 - i : ℕ) : ℝ)
    else 32 / ((i - k : ℕ) : ℝ)
  change (∑ i ∈ Finset.range (n + 1), f i) ≤ _
  have hleft :
      (∑ i ∈ Finset.range (k + 1), f i) =
        ∑ j ∈ Finset.range (k + 1),
          (32 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    have hle : k + 1 - 1 - j ≤ k := by omega
    have hd : k + 1 - (k + 1 - 1 - j) = j + 1 := by omega
    simp only [f, ite_eq_left hle, hd]
  have hright :
      (∑ i ∈ Finset.Ico (k + 1) (n + 1), f i) =
        ∑ j ∈ Finset.range (n - k),
          (32 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 - (k + 1) = n - k := by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro j hj
    have hnot : ¬ k + 1 + j ≤ k := by omega
    have hd : k + 1 + j - k = j + 1 := by omega
    simp only [f, ite_eq_right hnot, hd]
  have hsplit :
      (∑ i ∈ Finset.range (n + 1), f i) =
        (∑ j ∈ Finset.range (k + 1),
          (32 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
        (∑ j ∈ Finset.range (n - k),
          (32 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    calc
      (∑ i ∈ Finset.range (n + 1), f i) =
          (∑ i ∈ Finset.range (k + 1), f i) +
            (∑ i ∈ Finset.Ico (k + 1) (n + 1), f i) :=
        (Finset.sum_range_add_sum_Ico f (by omega : k + 1 ≤ n + 1)).symm
      _ = _ := by rw [hleft, hright]
  rw [hsplit, incidenceHarmonic_sum, incidenceHarmonic_sum]
  have hfirst : ((harmonic (k + 1) : ℚ) : ℝ) ≤
      ((harmonic n : ℚ) : ℝ) :=
    incidenceHarmonic_mono (by omega)
  have hsecond : ((harmonic (n - k) : ℚ) : ℝ) ≤
      ((harmonic n : ℚ) : ℝ) :=
    incidenceHarmonic_mono (Nat.sub_le n k)
  calc
    32 * ((harmonic (k + 1) : ℚ) : ℝ) +
        32 * ((harmonic (n - k) : ℚ) : ℝ) ≤
        32 * ((harmonic n : ℚ) : ℝ) +
          32 * ((harmonic n : ℚ) : ℝ) := by
      gcongr
    _ = 64 * ((harmonic n : ℚ) : ℝ) := by ring

/-- The dyadic slope-grid incidence multiplicity has mean at most
64(r+1), uniformly in the target slope, intercept, and optional rational
outputs. Lutz–Lutz (2018), Appendix, Claim 3. -/
theorem incidenceMultiplicity_integral_le
    (m b : ℝ) (v : ℕ → ℕ → Option ℚ) (r : ℕ) :
    (∫ x in Icc (0 : ℝ) 1,
        (incidenceMultiplicity m b v r x : ℝ) ∂volume) ≤
      64 * ((r : ℝ) + 1) := by
  let n : ℕ := 2 ^ r
  let t : ℝ := (n : ℝ) * m
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨k, hk, hl, hr⟩ := incidenceGrid_cut n hn t
  have hkt : k < 2 ^ r := by simpa only [n] using hk
  have hlt : k = 0 ∨ (k : ℝ) ≤ (2 : ℝ) ^ r * m := by
    simpa only [t, n, Nat.cast_pow, Nat.cast_ofNat] using hl
  have hrt : k + 1 = 2 ^ r ∨
      (2 : ℝ) ^ r * m < (k + 1 : ℕ) := by
    simpa only [t, n, Nat.cast_pow, Nat.cast_ofNat] using hr
  have hlogn : Real.log (n : ℝ) ≤ (r : ℝ) := by
    have hlogtwo : Real.log (2 : ℝ) ≤ 1 := by
      have hlogle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [show (n : ℝ) = (2 : ℝ) ^ r by simp [n], Real.log_pow]
    calc
      (r : ℝ) * Real.log 2 ≤ (r : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg r)
      _ = (r : ℝ) := by ring
  calc
    (∫ x in Icc (0 : ℝ) 1,
        (incidenceMultiplicity m b v r x : ℝ) ∂volume) =
        ∑ i ∈ Finset.range (n + 1),
          (volume.restrict (Icc (0 : ℝ) 1)).real
            (incidenceEnvelope m b r i (v r i)) := by
      simpa only [n] using incidenceMultiplicity_integral_sum m b v r
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          if i ≤ k then
            (32 : ℝ) / ((k + 1 - i : ℕ) : ℝ)
          else 32 / ((i - k : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 2 ^ r := by
        have h := Finset.mem_range.mp hi
        change i < 2 ^ r + 1 at h
        omega
      exact incidenceEnvelope_measure_harmonic_term
        m b r k i (v r i) hlt hrt hi'
    _ ≤ 64 * ((harmonic n : ℚ) : ℝ) :=
      incidenceHarmonic_grid n k hk
    _ ≤ 64 * (1 + Real.log (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (harmonic_le_one_add_log n) (by norm_num)
    _ ≤ 64 * ((r : ℝ) + 1) := by nlinarith

/-- A rank bounded on the unit interval by the dyadic incidence multiplicity
has logarithmic growth sublinear in the precision for almost every point.
Lutz–Lutz (2018), Appendix, Claims 3–4. -/
theorem incidenceRankLogSublinear
    (m b : ℝ) (v : ℕ → ℕ → Option ℚ)
    (rank : ℕ → ℝ → ℕ)
    (hRank : ∀ r x, x ∈ Icc (0 : ℝ) 1 →
      rank r x ≤ incidenceMultiplicity m b v r x) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((rank r x : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) := by
  exact incidenceRankLogSublinearOfMean
    (incidenceMultiplicity m b v) rank
    (incidenceMultiplicity_measurable m b v)
    (incidenceMultiplicity_integrable m b v)
    (incidenceMultiplicity_integral_le m b v)
    hRank

end Kolmogorov.PointToSet
