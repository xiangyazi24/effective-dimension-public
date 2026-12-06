/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedStrongPoint
import EffectiveDimension.Gauge.DecoratedTreePacking
import EffectiveDimension.Hyperspace.FactorialTheorem54

/-!
# Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i) is false as printed

Theorem 4.2(i) of Lutz, Lutz and Mayordomo, "Extending the reach of the point-to-set
principle" (arXiv:2004.07798v3), asserts the packing analogue of the achieving inequality
of Theorem 4.1. Assume that for all `s < t`

* `φ_t(2r) = O(φ_s(r))`, and
* `φ_s(r) = O(1 / log log (1/r))`.

Then for every `E` there should be an oracle `A` with `sup_{x ∈ E} Dim^{φ,A}(x) ≤ dim_P^φ(E)`.
Here packing uses disjoint open balls weighted by their actual diameters.

Counterexample: the factorial ultrametric product `F = ∏_j {0, …, b_j − 1}`, with `b_0 = 2`
and `b_j = 2^{j!}`, and the power gauges `θ_s(r) = r^s`.

* The power gauges satisfy both printed hypotheses and have a precision family
  (`powerGauge_cross_parameter_scale_eventually`, `powerGauge_loglog_eventually_le`,
  `powerGauge_hasPrecisionFamily`).
* The actual-diameter packing dimension of `F` is `0`
  (`factorialProduct_actualGaugePackingDimension_eq_zero`).
* For every presentation `P` and every oracle `A` there is a point `x` with
  `Dim^{θ,A}(x) ≥ 1` (`exists_factorial_point_strongDimension_ge_one`). Its digit `n` is
  chosen outside the `n`-th digits of all ideal points of oracle complexity `< n!`. Kraft's
  inequality leaves at most `2^{n! − 1} < 2^{n!}` such digits.

The point dimension is the repository's prefix-complexity form of Lutz–Lutz–Mayordomo (3.5).
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal

noncomputable section

/-! ## The factorial product has actual-diameter power-packing dimension zero -/

/-- Comparison of the gauged packing premeasure at `s` with the actual-diameter premeasure
at a smaller exponent `s₀`. -/
private theorem powerGaugePremeasure_le_actualDiameterPremeasure
    {X : Type*} [MetricSpace X] (U : Set X) (s : PositiveGaugeIndex) (s₀ : ℝ)
    (hs₀ : s₀ ≤ s.1) :
    actualGaugePackingPremeasure (powerGauge.gaugeAt s) U ≤
      actualDiameterPackingPremeasure U s₀ := by
  unfold actualDiameterPackingPremeasure
  refine le_iInf₂ fun δ hδ => ?_
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  refine (iInf₂_le (ENNReal.ofReal δ') (ENNReal.ofReal_pos.2 hδ')).trans ?_
  unfold actualGaugePackingContent actualDiameterPackingContent
  refine iSup₂_le fun F hF => ?_
  have hF' : IsDisjointMetricBallFamily U F ∧
      ∀ a ∈ F, Metric.ediam (Metric.ball a.1 a.2) ≤ ENNReal.ofReal δ :=
    ⟨⟨hF.1, fun p hp => ⟨(hF.2.1 p hp).1, (hF.2.1 p hp).2.1⟩, hF.2.2⟩,
      fun a ha => (hF.2.1 a ha).2.2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  refine le_trans ?_ (le_iSup₂_of_le F hF' le_rfl)
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hd : Metric.ediam (Metric.ball p.1.1 p.1.2) ≤ 1 :=
    (hF.2.1 p.1 p.2).2.2.trans
      ((ENNReal.ofReal_le_ofReal (min_le_right δ 1)).trans (by simp))
  change Metric.ediam (Metric.ball p.1.1 p.1.2) ^ s.1 ≤
    Metric.ediam (Metric.ball p.1.1 p.1.2) ^ s₀
  exact ENNReal.rpow_le_rpow_of_exponent_ge hd hs₀

/-- The actual-diameter power-gauged packing dimension (Lutz–Lutz–Mayordomo §2, with `θ_s(r) = r^s`) of the
factorial product is zero. -/
theorem factorialProduct_actualGaugePackingDimension_eq_zero :
    actualGaugePackingDimension powerGauge (Set.univ : Set FactorialProduct) = 0 := by
  have h0 := factorialProduct_powerPackingDimension_eq_zero
  change actualDiameterPackingDimension (Set.univ : Set FactorialProduct) = 0 at h0
  have hle : ∀ s : PositiveGaugeIndex,
      actualGaugePackingDimension powerGauge (Set.univ : Set FactorialProduct) ≤
        ENNReal.ofReal s.1 := by
    intro s
    have hlt : actualDiameterPackingDimension (Set.univ : Set FactorialProduct) <
        ENNReal.ofReal s.1 := by
      rw [h0]; exact ENNReal.ofReal_pos.2 s.2
    unfold actualDiameterPackingDimension at hlt
    obtain ⟨s₀, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hs₀0, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hzero, hlt⟩ := iInf_lt_iff.1 hlt
    have hs₀ : s₀ ≤ s.1 := ((ENNReal.ofReal_lt_ofReal_iff s.2).1 hlt).le
    have hout : actualGaugePackingOuterMeasure (powerGauge.gaugeAt s)
        (Set.univ : Set FactorialProduct) = 0 := by
      apply le_antisymm _ (zero_le)
      unfold actualDiameterPackingOuterMeasure at hzero
      unfold actualGaugePackingOuterMeasure
      refine le_of_forall_gt fun c hc => ?_
      rw [← hzero] at hc
      obtain ⟨Y, hc⟩ := iInf_lt_iff.1 hc
      obtain ⟨hY, hc⟩ := iInf_lt_iff.1 hc
      refine lt_of_le_of_lt (iInf₂_le Y hY) (lt_of_le_of_lt ?_ hc)
      exact ENNReal.tsum_le_tsum fun j =>
        powerGaugePremeasure_le_actualDiameterPremeasure (Y j) s s₀ hs₀
    unfold actualGaugePackingDimension
    exact iInf₂_le s hout
  apply le_antisymm _ (zero_le)
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨r, hr0, hrc⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < c := by
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨c.toReal / 2, by
        have : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
        positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hct]
      have : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
      linarith
  exact lt_of_le_of_lt (hle ⟨r, hr0⟩) hrc

/-! ## A point of upper dimension at least one, for every oracle -/

/-- Points closer than `factorialScale n` agree at coordinate `n`. -/
theorem factorialProduct_coord_eq_of_dist_lt (y x : FactorialProduct) (n : ℕ)
    (h : dist y x < factorialScale n) : y n = x n := by
  classical
  by_contra hne
  have hex : ∃ j, y j ≠ x j := ⟨n, hne⟩
  let j := Nat.find hex
  have hjn : j ≤ n := Nat.find_min' hex hne
  have hdiff : y j ≠ x j := Nat.find_spec hex
  have hagree : ∀ k < j, y k = x k := fun k hk => by
    by_contra h'
    exact Nat.find_min hex hk h'
  have hd := factorialProduct_first_difference y x j hagree hdiff
  have := factorialScale_antitone hjn
  linarith

/-- Kraft counting: some digit at coordinate `n` is avoided by every ideal point of oracle
complexity below `n!`. -/
theorem exists_factorial_digit_avoiding_low_complexity
    (P : Presentation FactorialProduct) (A : Set ℕ) (n : ℕ) (hn : n ≠ 0) :
    ∃ d : Fin (factorialBranching n), ∀ i : ℕ, P.ι i n = d →
      n.factorial ≤ oracleNatComplexity A i := by
  classical
  by_contra hcon
  push Not at hcon
  choose idx hidx hlow using hcon
  have hinj : Function.Injective idx := by
    intro d e hde
    rw [← hidx d, ← hidx e, hde]
  let S : Finset ℕ := Finset.univ.image idx
  have hcardS : S.card = factorialBranching n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ i ∈ S, oracleNatComplexity A i ≤ n.factorial - 1 := by
    intro i hi
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hi
    have := hlow d
    omega
  -- Kraft's inequality
  have hsum : ∑ i ∈ S, ((2 : ℝ≥0∞)⁻¹) ^ oracleNatComplexity A i ≤ 1 :=
    (ENNReal.sum_le_tsum S).trans (oracle_kraft A)
  have hterm : ∑ i ∈ S, ((2 : ℝ≥0∞)⁻¹) ^ (n.factorial - 1) ≤
      ∑ i ∈ S, ((2 : ℝ≥0∞)⁻¹) ^ oracleNatComplexity A i :=
    Finset.sum_le_sum fun i hi => pow_le_pow_right_of_le_one' (by norm_num) (hS i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hterm
  have hcard : (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n.factorial - 1))⁻¹ ≤ 1 := by
    rw [ENNReal.inv_pow]
    exact hterm.trans hsum
  rw [← div_eq_mul_inv] at hcard
  have hle : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n.factorial - 1) := by
    simpa using (ENNReal.div_le_iff (by positivity) (by simp)).mp hcard
  have hb : factorialBranching n = 2 ^ n.factorial := by
    simp [factorialBranching, hn]
  rw [hcardS, hb] at hle
  have hle' : 2 ^ n.factorial ≤ 2 ^ (n.factorial - 1) := by exact_mod_cast hle
  have hpos := Nat.factorial_pos n
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show n.factorial - 1 < n.factorial by omega)
  omega

/-- The factorial scales tend to zero from above. -/
theorem factorialScale_tendsto_nhdsGT :
    Tendsto factorialScale atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall factorialScale_pos⟩
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n.factorial) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [factorialScale, show n ≠ 0 by omega]

/-- **For every presentation and every oracle, some point of the factorial product has
upper power-gauged point dimension at least one.** -/
theorem exists_factorial_point_strongDimension_ge_one
    (P : Presentation FactorialProduct) (A : Set ℕ) :
    ∃ x : FactorialProduct, 1 ≤ gaugedStrongPointDimension P powerGauge A x := by
  classical
  have hdig : ∀ n : ℕ, ∃ d : Fin (factorialBranching n), n ≠ 0 →
      ∀ i : ℕ, P.ι i n = d → n.factorial ≤ oracleNatComplexity A i := by
    intro n
    by_cases hn : n = 0
    · exact ⟨⟨0, factorialBranching_pos n⟩, fun h => absurd hn h⟩
    · obtain ⟨d, hd⟩ := exists_factorial_digit_avoiding_low_complexity P A n hn
      exact ⟨d, fun _ => hd⟩
  choose x hx using hdig
  refine ⟨x, ?_⟩
  -- complexity at the factorial scales
  have hK : ∀ n : ℕ, n ≠ 0 →
      n.factorial ≤ precisionComplexityNat P A x (factorialScale n) := by
    intro n hn
    obtain ⟨i, hi, hieq⟩ :=
      staticPointDimensions_attained P A x (factorialScale n) (factorialScale_pos n)
    have hcoord := factorialProduct_coord_eq_of_dist_lt (P.ι i) x n hi
    have := hx n hn i hcoord
    unfold precisionComplexityNat
    rw [hieq, ENat.toNat_natCast]
    exact this
  -- the information mass is at least one at those scales, for every s ≤ 1
  have hmass : ∀ s : PositiveGaugeIndex, s.1 ≤ 1 → ∀ n : ℕ, n ≠ 0 →
      1 ≤ gaugedPointMass P powerGauge A x s (factorialScale n) := by
    intro s hs1 n hn
    have hsc : factorialScale n = (1 / 2 : ℝ) ^ n.factorial := by
      simp [factorialScale, hn]
    unfold gaugedPointMass
    have hw : (powerGauge.gaugeAt s).weight (ENNReal.ofReal (factorialScale n)) =
        ENNReal.ofReal (factorialScale n) ^ s.1 := rfl
    rw [hw, ENNReal.ofReal_rpow_of_nonneg (factorialScale_pos n).le s.2.le]
    have hreal : (1 : ℝ) ≤ (2 : ℝ) ^ (precisionComplexityNat P A x (factorialScale n)) *
        factorialScale n ^ s.1 := by
      have hKn := hK n hn
      generalize precisionComplexityNat P A x (factorialScale n) = K at hKn ⊢
      rw [hsc, ← Real.rpow_natCast ((1 / 2 : ℝ)) n.factorial,
        ← Real.rpow_mul (by norm_num)]
      have h2 : (2 : ℝ) ^ (n.factorial : ℝ) ≤ (2 : ℝ) ^ K := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hKn
      have h3 : (1 / 2 : ℝ) ^ ((n.factorial : ℝ) * s.1) =
          ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ^ s.1 := by
        rw [Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
          Real.inv_rpow (by positivity)]
      rw [h3]
      have h4 : ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      have h5 : ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ^ s.1 :=
        by
          have hpos : 0 < ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ := by positivity
          calc ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹
              = ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ^ s.1 :=
              Real.rpow_le_rpow_of_exponent_ge hpos h4 hs1
      have hpos2 : 0 < (2 : ℝ) ^ (n.factorial : ℝ) := by positivity
      calc (1 : ℝ) = (2 : ℝ) ^ (n.factorial : ℝ) * ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ :=
            (mul_inv_cancel₀ hpos2.ne').symm
        _ ≤ (2 : ℝ) ^ K * ((2 : ℝ) ^ (n.factorial : ℝ))⁻¹ ^ s.1 := by
            apply mul_le_mul h2 h5 (by positivity) (by positivity)
    have hcast : (2 : ℝ≥0∞) ^ (precisionComplexityNat P A x (factorialScale n)) *
        ENNReal.ofReal (factorialScale n ^ s.1) =
        ENNReal.ofReal ((2 : ℝ) ^ (precisionComplexityNat P A x (factorialScale n)) *
          factorialScale n ^ s.1) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [hcast]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  -- hence the limsup does not vanish for any s ≤ 1
  unfold gaugedStrongPointDimension
  refine le_iInf₂ fun s hzero => ?_
  by_contra hlt
  push Not at hlt
  have hs1 : s.1 < 1 := by
    have := (ENNReal.ofReal_lt_one).1 hlt
    exact this
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), 1 ≤ gaugedPointMass P powerGauge A x s δ := by
    refine factorialScale_tendsto_nhdsGT.frequently ?_
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hmass s hs1.le n (by omega)
  have hge : (1 : ℝ≥0∞) ≤ limsup (gaugedPointMass P powerGauge A x s) (𝓝[>] (0 : ℝ)) :=
    le_limsup_of_frequently_le hfreq
  rw [hzero] at hge
  exact absurd hge (by norm_num)

/-- The factorial product admits a presentation (any dense sequence of the compact space). -/
theorem factorialProduct_nonempty_presentation : Nonempty (Presentation FactorialProduct) := by
  have : Nonempty FactorialProduct := ⟨factorialZero⟩
  have : TopologicalSpace.SeparableSpace FactorialProduct := inferInstance
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq FactorialProduct
  exact ⟨⟨u, hu, inferInstance⟩⟩

/-- **Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i) is false as printed.**

The power gauges satisfy both printed hypotheses of Theorem 4.2(i) and have a precision family.
Yet for the compact factorial product, every presentation and every oracle `A` give
`sup_x Dim^{θ,A}(x) ≥ 1`, while the actual-diameter packing dimension is `0`. So no oracle
achieves the packing dimension. -/
theorem lutzLutzMayordomo_theorem42i_printed_false :
    -- the printed hypotheses on the gauge family
    (∀ s t : PositiveGaugeIndex, s.1 < t.1 →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (powerGauge.gaugeAt t).weight (ENNReal.ofReal (2 * r)) ≤
          ENNReal.ofReal (2 ^ t.1) * (powerGauge.gaugeAt s).weight (ENNReal.ofReal r)) ∧
    (∀ s : PositiveGaugeIndex, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((powerGauge.gaugeAt s).weight (ENNReal.ofReal r)).toReal ≤
        1 / Real.log (Real.log (r⁻¹))) ∧
    HasPrecisionFamily powerGauge ∧
    IsCompact (Set.univ : Set FactorialProduct) ∧
    Nonempty (Presentation FactorialProduct) ∧
    -- and the failure of the achieving inequality
    ∀ P : Presentation FactorialProduct, ∀ A : Set ℕ,
      actualGaugePackingDimension powerGauge (Set.univ : Set FactorialProduct) <
        ⨆ x ∈ (Set.univ : Set FactorialProduct), gaugedStrongPointDimension P powerGauge A x := by
  refine ⟨powerGauge_cross_parameter_scale_eventually, powerGauge_loglog_eventually_le,
    powerGauge_hasPrecisionFamily, isCompact_univ, factorialProduct_nonempty_presentation, ?_⟩
  intro P A
  rw [factorialProduct_actualGaugePackingDimension_eq_zero]
  obtain ⟨x, hx⟩ := exists_factorial_point_strongDimension_ge_one P A
  exact lt_of_lt_of_le one_pos (le_trans hx (le_iSup₂_of_le x (Set.mem_univ x) le_rfl))

end

end Kolmogorov.PointToSet
