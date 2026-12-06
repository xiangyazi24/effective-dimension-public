/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Kakeya.IncidenceCompiler
import EffectiveDimension.Kakeya.SegmentGeometry
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# The incidence dimension inequality for plane Kakeya sets

This module proves the dimension inequality behind the incidence argument in the proof of
Theorem 5 of N. Lutz and J. H. Lutz, "Algorithmic information, plane Kakeya sets, and
conditional dimension" (2018), namely Lemma 4 together with the repaired Claims 3 and 4.

Fix an oracle `A` and a slope `m` and an intercept `b` in the unit interval.  Let `D` be a
finite-precision incidence compiler for `(A, m, b)`.

* `kakeyaIncidence_rankComplexity_sublinear` : the oracle complexity of the rank of the point
  `x` among the envelopes is sublinear in the precision for almost every `x` in `[0, 1]`.
  This combines the logarithmic bound on oracle complexity with the Borel–Cantelli estimate
  for the incidence multiplicity.
* `kakeyaIncidence_finite_precision_lower` : at every precision, the sum of the precision
  complexity of the slope and the precision complexity of `x` relative to the parameter oracle
  is at most the precision complexity of the plane point `(x, m x + b)`, plus the complexity of
  the rank, plus a logarithmic error.  The conditional term at the same precision cancels
  between the upper bound of the compiler and the lower bound for Kakeya triples.
* `kakeyaIncidence_dimension_ae` : for almost every `x` in `[0, 1]` the lower dimension of
  `(x, m x + b)` relative to `A` is at least the lower dimension of `m` relative to `A` plus the
  lower dimension of `x` relative to the joined parameter oracle.
* `exists_highPoint_on_normalized_line` : if the slope has dimension one relative to `A`, then
  some `x` in `[0, 1/2]` gives a point `(x, m x + b)` of lower dimension at least two.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Computability BigOperators

/-- A real sequence divided by `n + 1` and tending to zero: the constant sequence over `n + 1`
vanishes. -/
private theorem tendsto_const_div_nat_add_one (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine ((tendsto_const_div_atTop_nhds_zero_nat c).comp
    (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
  simp

/-- The lower limit of a nonnegative, bounded real sequence is preserved by
embedding its values into the extended nonnegative reals. This is the
real-to-ENNReal normalization used for lower point dimensions.
See Lutz–Lutz (2018), the definition of lower point dimension. -/
theorem ennreal_liminf_ofReal
    {ι : Type*} {f : Filter ι} [NeBot f]
    (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (hupper : ∃ B : ℝ, ∀ᶠ i in f, u i ≤ B) :
    ENNReal.ofReal (liminf u f) =
      liminf (fun i => ENNReal.ofReal (u i)) f := by
  let v : ι → ℝ≥0 := fun i => ⟨u i, hu i⟩
  rcases hupper with ⟨B, hB⟩
  let b : ℝ≥0 := ⟨max B 0, le_max_right B 0⟩
  have hB' : ∀ᶠ i in f, v i ≤ b := by
    filter_upwards [hB] with i hi
    exact_mod_cast (le_trans hi (le_max_left B 0))
  have hv : f.IsCoboundedUnder (· ≥ ·) v :=
    IsCoboundedUnder.of_frequently_le (a := b) hB'.frequently
  have hreal : liminf u f = ((liminf v f : ℝ≥0) : ℝ) := by
    exact NNReal.toReal_liminf (u := v) (f := f)
  calc
    ENNReal.ofReal (liminf u f)
        = ((liminf v f : ℝ≥0) : ℝ≥0∞) := by
          rw [hreal]
          exact ENNReal.ofReal_coe_nnreal
    _ = liminf (fun i => (v i : ℝ≥0∞)) f :=
      ENNReal.ofNNReal_liminf hv
    _ = liminf (fun i => ENNReal.ofReal (u i)) f := by
      refine liminf_congr (Filter.Eventually.of_forall fun i => ?_)
      exact (ENNReal.ofReal_eq_coe_nnreal (hu i)).symm

/-- Lower limits are superadditive up to an error vanishing along the sequence:
if `u n + v n ≤ w n + e n` with `e n → 0`, then `liminf u + liminf v ≤ liminf w`. -/
private theorem liminf_add_le_of_vanishing_error
    {u v w e : ℕ → ℝ}
    (hu : IsBoundedUnder (· ≥ ·) atTop u)
    (hv : IsBoundedUnder (· ≥ ·) atTop v)
    (hw : IsCoboundedUnder (· ≥ ·) atTop w)
    (he : Tendsto e atTop (𝓝 0))
    (hcmp : ∀ n, u n + v n ≤ w n + e n) :
    liminf u atTop + liminf v atTop ≤ liminf w atTop := by
  by_contra h
  have hgap : liminf w atTop < liminf u atTop + liminf v atTop :=
    lt_of_not_ge h
  let ε : ℝ :=
    (liminf u atTop + liminf v atTop - liminf w atTop) / 4
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hεeq :
      4 * ε = liminf u atTop + liminf v atTop - liminf w atTop := by
    dsimp [ε]
    ring
  have huEv : ∀ᶠ n in atTop, liminf u atTop - ε < u n :=
    Filter.eventually_lt_of_lt_liminf (by dsimp [ε]; linarith) hu
  have hvEv : ∀ᶠ n in atTop, liminf v atTop - ε < v n :=
    Filter.eventually_lt_of_lt_liminf (by dsimp [ε]; linarith) hv
  have hwFr : ∃ᶠ n in atTop, w n < liminf w atTop + ε :=
    Filter.frequently_lt_of_liminf_lt hw (by linarith [hε])
  have heEv : ∀ᶠ n in atTop, e n < ε :=
    he.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hnW, hnU, hnV, hnE⟩ :=
    (hwFr.and_eventually (huEv.and (hvEv.and heEv))).exists
  linarith [hcmp n, hεeq]

/-- The precision complexity at dyadic radius `2⁻⁽ⁿ⁺¹⁾`, divided by `n + 1`, is bounded for the
points of a bounded cube.  See Lutz–Lutz (2018), the definition of point dimension. -/
private theorem normalized_precision_complexity_dyadic_bounded
    (A : Set ℕ) (d R : ℕ)
    (z : EuclideanSpace ℝ (Fin d))
    (hz : ∀ j : Fin d, |z j| ≤ (R : ℝ)) :
    ∃ B : ℝ, ∀ n : ℕ,
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (n + 1)) : ℝ) / ((n : ℝ) + 1) ≤ B := by
  obtain ⟨M, hM, hprecision⟩ :=
    euclideanPrecisionComplexity_linear_shell A d R
  refine ⟨3 * M, ?_⟩
  intro n
  have hprecision' := hprecision z hz (n + 1)
  have hcost :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (n + 1)) : ℝ) + 1 ≤
        M * ((n : ℝ) + 3) := by
    exact hprecision'.trans_eq (by push_cast; ring)
  have hfactor : (n : ℝ) + 3 ≤ 3 * ((n : ℝ) + 1) := by
    nlinarith
  have hmul :=
    mul_le_mul_of_nonneg_left hfactor (le_of_lt hM)
  have hcost' :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (n + 1)) : ℝ) ≤
        3 * M * ((n : ℝ) + 1) := by
    nlinarith [hcost, hmul]
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 hcost'

/-- The oracle complexity of the incidence rank is sublinear for almost every
point of the normalized interval.
See Lutz–Lutz (2018), the rank-enumeration estimate and the incidence
Borel–Cantelli argument. -/
theorem kakeyaIncidence_rankComplexity_sublinear
    (A : Set ℕ) (m b : ℝ)
    (D : KakeyaIncidenceCompiler A m b) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto
        (fun r : ℕ =>
          (oracleNatComplexity A (D.rank r x) : ℝ) /
            ((r : ℝ) + 1))
        atTop (𝓝 0) := by
  have hlog :=
    incidenceRankLogSublinear m b D.value D.rank D.rank_le_multiplicity
  obtain ⟨c, hc⟩ := oracleNatComplexity_log_bound A
  filter_upwards [hlog] with x hx
  have hconst :
      Tendsto (fun r : ℕ => c / ((r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_nat_add_one c
  have hupper :
      Tendsto
        (fun r : ℕ =>
          2 * (Real.logb 2 ((D.rank r x : ℝ) + 1) / ((r : ℝ) + 1)) +
            c / ((r : ℝ) + 1))
        atTop (𝓝 0) :=
    by
      have h := (hx.const_mul 2).add hconst
      rwa [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun r => by positivity
  · refine Filter.Eventually.of_forall fun r => ?_
    have hbound := hc (D.rank r x)
    have hdiv :=
      div_le_div_of_nonneg_right hbound
        (by positivity : 0 ≤ (r : ℝ) + 1)
    exact hdiv.trans_eq (by ring)

/-- The finite-precision incidence inequality after cancelling the identical
conditional complexity at precision r.
See Lutz–Lutz (2018), the point-chain inequality in the Kakeya incidence
argument. -/
theorem kakeyaIncidence_finite_precision_lower
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (D : KakeyaIncidenceCompiler A m b) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ (x : ℝ) (r : ℕ), x ∈ Set.Icc (0 : ℝ) 1 →
        (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne m) (dyadicRadius r) : ℝ) +
        (precisionComplexityNat (euclideanPresentation 1)
            (kakeyaParameterOracle A m b)
            (euclideanOne x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
            (kakeyaPlanePoint x (m * x + b)) (dyadicRadius r) : ℝ) +
        (oracleNatComplexity A (D.rank r x) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  have hm' : m ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hm.1], hm.2⟩
  have hb' : b ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hb.1], hb.2⟩
  obtain ⟨C₀, c₀, hC₀, hc₀, hlower⟩ :=
    kakeyaTriple_precision_lower A m b hm' hb'
  refine
    ⟨C₀ + D.logCoefficient, c₀ + D.additiveConstant,
      add_nonneg hC₀ D.logCoefficient_nonneg,
      add_nonneg hc₀ D.additiveConstant_nonneg, ?_⟩
  intro x r hx
  have hlow := hlower x r
  have hupper := D.upper r x hx
  linarith

/-- For fixed normalized slope and intercept, the lower point dimension on the
line is at least the sum of the slope dimension and the relative dimension of
the first coordinate for almost every x in [0,1].
See Lutz–Lutz (2018), the lower point-dimension incidence argument. -/
theorem kakeyaIncidence_dimension_ae
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne m)).1 +
      (staticPointDimensions (euclideanPresentation 1)
          (kakeyaParameterOracle A m b)
          (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 := by
  classical
  let D : KakeyaIncidenceCompiler A m b :=
    Classical.choice (exists_kakeyaIncidenceCompiler A m b hm hb)
  obtain ⟨C, c₀, hC, hc₀, hfinite⟩ :=
    kakeyaIncidence_finite_precision_lower A m b hm hb D
  have hRankAE := kakeyaIncidence_rankComplexity_sublinear A m b D
  let δ : ℕ → ℝ := fun n => dyadicRadius (n + 1)
  have hδpos : ∀ n, 0 < δ n := by
    intro n
    simpa [δ] using dyadicRadius_pos (n + 1)
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    have hzero : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hzero.comp (tendsto_add_atTop_nat 1)
  have hδratio :
      Tendsto
        (fun n : ℕ => Real.log (δ (n + 1)) / Real.log (δ n))
        atTop (𝓝 1) := by
    exact tendsto_log_dyadicRadius_succ_div.comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [hRankAE, ae_restrict_mem measurableSet_Icc] with x hRank hx
  have hmcoord : ∀ j : Fin 1, |euclideanOne m j| ≤ (2 : ℝ) := by
    intro j
    have hj : euclideanOne m j = m := by
      simp [euclideanOne]
    rw [hj]
    exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hxcoord : ∀ j : Fin 1, |euclideanOne x j| ≤ (2 : ℝ) := by
    intro j
    have hj : euclideanOne x j = x := by
      simp [euclideanOne]
    rw [hj]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmx_le_x : m * x ≤ x := by
    have h := mul_nonneg (sub_nonneg.mpr hm.2) hx.1
    nlinarith
  have hy0 : 0 ≤ m * x + b :=
    add_nonneg (mul_nonneg hm.1 hx.1) hb.1
  have hy2 : m * x + b ≤ 2 := by
    nlinarith [hmx_le_x, hx.2, hb.2]
  have hplaneCoord :
      ∀ j : Fin 2, |kakeyaPlanePoint x (m * x + b) j| ≤ (2 : ℝ) := by
    intro j
    fin_cases j
    · show |kakeyaPlanePoint x (m * x + b) (0 : Fin 2)| ≤ (2 : ℝ)
      rw [kakeyaPlanePoint_zero]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · show |kakeyaPlanePoint x (m * x + b) (1 : Fin 2)| ≤ (2 : ℝ)
      rw [kakeyaPlanePoint_one]
      exact abs_le.mpr ⟨by linarith, hy2⟩
  obtain ⟨B₀, hB₀⟩ :=
    normalized_precision_complexity_dyadic_bounded
      A 1 2 (euclideanOne m) hmcoord
  obtain ⟨B₁, hB₁⟩ :=
    normalized_precision_complexity_dyadic_bounded
      (kakeyaParameterOracle A m b) 1 2 (euclideanOne x) hxcoord
  obtain ⟨B₂, hB₂⟩ :=
    normalized_precision_complexity_dyadic_bounded
      A 2 2 (kakeyaPlanePoint x (m * x + b)) hplaneCoord
  let slopeCost : ℕ → ℝ := fun n =>
    (precisionComplexityNat (euclideanPresentation 1) A
      (euclideanOne m) (dyadicRadius (n + 1)) : ℝ) / ((n : ℝ) + 1)
  let parameterCost : ℕ → ℝ := fun n =>
    (precisionComplexityNat (euclideanPresentation 1)
      (kakeyaParameterOracle A m b) (euclideanOne x)
      (dyadicRadius (n + 1)) : ℝ) / ((n : ℝ) + 1)
  let planeCost : ℕ → ℝ := fun n =>
    (precisionComplexityNat (euclideanPresentation 2) A
      (kakeyaPlanePoint x (m * x + b))
      (dyadicRadius (n + 1)) : ℝ) / ((n : ℝ) + 1)
  let errorCost : ℕ → ℝ := fun n =>
    ((oracleNatComplexity A (D.rank (n + 1) x) : ℝ) +
      C * Real.logb 2 ((n : ℝ) + 3) + c₀) / ((n : ℝ) + 1)
  have hslopeNonneg : ∀ n, 0 ≤ slopeCost n := by
    intro n
    positivity
  have hparameterNonneg : ∀ n, 0 ≤ parameterCost n := by
    intro n
    positivity
  have hplaneNonneg : ∀ n, 0 ≤ planeCost n := by
    intro n
    positivity
  have hslopeUpper : ∀ n, slopeCost n ≤ B₀ := by
    intro n
    simpa [slopeCost] using hB₀ n
  have hparameterUpper : ∀ n, parameterCost n ≤ B₁ := by
    intro n
    simpa [parameterCost] using hB₁ n
  have hplaneUpper : ∀ n, planeCost n ≤ B₂ := by
    intro n
    simpa [planeCost] using hB₂ n
  have hslopeBelow : IsBoundedUnder (· ≥ ·) atTop slopeCost :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Filter.Eventually.of_forall hslopeNonneg)
  have hparameterBelow : IsBoundedUnder (· ≥ ·) atTop parameterCost :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Filter.Eventually.of_forall hparameterNonneg)
  have hslopeCob : IsCoboundedUnder (· ≥ ·) atTop slopeCost :=
    IsCoboundedUnder.of_frequently_le (a := B₀)
      (Filter.Eventually.of_forall hslopeUpper).frequently
  have hparameterCob : IsCoboundedUnder (· ≥ ·) atTop parameterCost :=
    IsCoboundedUnder.of_frequently_le (a := B₁)
      (Filter.Eventually.of_forall hparameterUpper).frequently
  have hplaneCob : IsCoboundedUnder (· ≥ ·) atTop planeCost :=
    IsCoboundedUnder.of_frequently_le (a := B₂)
      (Filter.Eventually.of_forall hplaneUpper).frequently
  have hslopeLimNonneg : 0 ≤ liminf slopeCost atTop :=
    le_liminf_of_le hslopeCob (Filter.Eventually.of_forall hslopeNonneg)
  have hparameterLimNonneg : 0 ≤ liminf parameterCost atTop :=
    le_liminf_of_le hparameterCob
      (Filter.Eventually.of_forall hparameterNonneg)
  have hRankShift :
      Tendsto
        (fun n : ℕ =>
          (oracleNatComplexity A (D.rank (n + 1) x) : ℝ) /
            ((n : ℝ) + 2))
        atTop (𝓝 0) := by
    refine (hRank.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  have hRankDiv :
      Tendsto
        (fun n : ℕ =>
          (oracleNatComplexity A (D.rank (n + 1) x) : ℝ) /
            ((n : ℝ) + 1))
        atTop (𝓝 0) := by
    have hRank2 := hRankShift.const_mul 2
    rw [mul_zero] at hRank2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hRank2 ?_ ?_
    · exact Filter.Eventually.of_forall fun n => by positivity
    · refine Filter.Eventually.of_forall fun n => ?_
      have hR :
          0 ≤ (oracleNatComplexity A (D.rank (n + 1) x) : ℝ) := by
        positivity
      have hineq :
          (oracleNatComplexity A (D.rank (n + 1) x) : ℝ) /
              ((n : ℝ) + 1) ≤
            (2 * (oracleNatComplexity A (D.rank (n + 1) x) : ℝ)) /
              ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hR, mul_nonneg hR (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc
        _ ≤
            (2 * (oracleNatComplexity A (D.rank (n + 1) x) : ℝ)) /
              ((n : ℝ) + 2) := hineq
        _ = 2 *
            ((oracleNatComplexity A (D.rank (n + 1) x) : ℝ) /
              ((n : ℝ) + 2)) := by ring
  have hshift3 : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have hlog :
      Tendsto
        (fun n : ℕ =>
          Real.logb 2 ((n : ℝ) + 3) / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
    have hbase :
        Tendsto (fun t : ℝ => Real.logb 2 t / (t - 2))
          atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using
        (Real.tendsto_pow_logb_div_mul_add_atTop
          (b := (2 : ℝ)) 1 (-2) 1 (by norm_num))
    refine (hbase.comp hshift3).congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have hlogC :
      Tendsto
        (fun n : ℕ =>
          C * Real.logb 2 ((n : ℝ) + 3) / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hlog.const_mul C
  have hconst :
      Tendsto (fun n : ℕ => c₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_nat_add_one c₀
  have herr : Tendsto errorCost atTop (𝓝 0) := by
    have hsum := hRankDiv.add (hlogC.add hconst)
    simp only [add_zero] at hsum
    exact hsum.congr (fun n => by simp only [errorCost]; ring)
  have hcmp : ∀ n, slopeCost n + parameterCost n ≤
      planeCost n + errorCost n := by
    intro n
    have hfin := hfinite x (n + 1) hx
    have hlogCast : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by
      push_cast
      ring
    rw [hlogCast] at hfin
    have hgeneric :
        ∀ s p q k l c t : ℝ, s + p ≤ q + k + l + c → 0 < t →
          s / t + p / t ≤ q / t + (k + l + c) / t := by
      intro s p q k l c t h ht
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    exact hgeneric _ _ _ _ _ _ _ hfin (by positivity)
  have hlim :
      liminf slopeCost atTop + liminf parameterCost atTop ≤
        liminf planeCost atTop :=
    liminf_add_le_of_vanishing_error
      hslopeBelow hparameterBelow hplaneCob herr hcmp
  have hdimSlope :
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 =
        liminf (fun n => ENNReal.ofReal (slopeCost n)) atTop := by
    calc
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 =
          liminf
            (fun n => normalizedPrecisionComplexity
              (euclideanPresentation 1) A (euclideanOne m) (δ n)) atTop :=
        dimension_along_scales
          (euclideanPresentation 1) A (euclideanOne m)
          δ hδpos hδzero hδratio
      _ = liminf (fun n => ENNReal.ofReal (slopeCost n)) atTop := by
        refine liminf_congr (Filter.Eventually.of_forall fun n => ?_)
        show normalizedPrecisionComplexity _ _ _ (dyadicRadius (n + 1)) = _
        rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
          (euclideanPresentation 1) A (euclideanOne m) (n + 1) (by omega)]
        simp [slopeCost, Nat.cast_add]
  have hdimParameter :
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 =
        liminf (fun n => ENNReal.ofReal (parameterCost n)) atTop := by
    calc
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 =
          liminf
            (fun n => normalizedPrecisionComplexity
              (euclideanPresentation 1) (kakeyaParameterOracle A m b)
              (euclideanOne x) (δ n)) atTop :=
        dimension_along_scales
          (euclideanPresentation 1) (kakeyaParameterOracle A m b)
          (euclideanOne x) δ hδpos hδzero hδratio
      _ = liminf (fun n => ENNReal.ofReal (parameterCost n)) atTop := by
        refine liminf_congr (Filter.Eventually.of_forall fun n => ?_)
        show normalizedPrecisionComplexity _ _ _ (dyadicRadius (n + 1)) = _
        rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
          (euclideanPresentation 1) (kakeyaParameterOracle A m b)
          (euclideanOne x) (n + 1) (by omega)]
        simp [parameterCost, Nat.cast_add]
  have hdimPlane :
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b))).1 =
        liminf (fun n => ENNReal.ofReal (planeCost n)) atTop := by
    calc
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b))).1 =
          liminf
            (fun n => normalizedPrecisionComplexity
              (euclideanPresentation 2) A
              (kakeyaPlanePoint x (m * x + b)) (δ n)) atTop :=
        dimension_along_scales
          (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) δ hδpos hδzero hδratio
      _ = liminf (fun n => ENNReal.ofReal (planeCost n)) atTop := by
        refine liminf_congr (Filter.Eventually.of_forall fun n => ?_)
        show normalizedPrecisionComplexity _ _ _ (dyadicRadius (n + 1)) = _
        rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
          (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b)) (n + 1) (by omega)]
        simp [planeCost, Nat.cast_add]
  have hdimSlope' :
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 =
        ENNReal.ofReal (liminf slopeCost atTop) := by
    calc
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 = _ := hdimSlope
      _ = ENNReal.ofReal (liminf slopeCost atTop) :=
        (ennreal_liminf_ofReal slopeCost hslopeNonneg
          ⟨B₀, Filter.Eventually.of_forall hslopeUpper⟩).symm
  have hdimParameter' :
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 =
        ENNReal.ofReal (liminf parameterCost atTop) := by
    calc
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 = _ :=
          hdimParameter
      _ = ENNReal.ofReal (liminf parameterCost atTop) :=
        (ennreal_liminf_ofReal parameterCost hparameterNonneg
          ⟨B₁, Filter.Eventually.of_forall hparameterUpper⟩).symm
  have hdimPlane' :
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b))).1 =
        ENNReal.ofReal (liminf planeCost atTop) := by
    calc
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b))).1 = _ := hdimPlane
      _ = ENNReal.ofReal (liminf planeCost atTop) :=
        (ennreal_liminf_ofReal planeCost hplaneNonneg
          ⟨B₂, Filter.Eventually.of_forall hplaneUpper⟩).symm
  have hdimENN :
      ENNReal.ofReal (liminf slopeCost atTop) +
        ENNReal.ofReal (liminf parameterCost atTop) ≤
        ENNReal.ofReal (liminf planeCost atTop) := by
    rw [← ENNReal.ofReal_add hslopeLimNonneg hparameterLimNonneg]
    exact ENNReal.ofReal_le_ofReal hlim
  rw [← hdimSlope', ← hdimParameter', ← hdimPlane'] at hdimENN
  exact hdimENN

/-- If the slope has full lower point dimension, some point on the normalized
line segment has full two-dimensional lower point dimension.
The selection intersects the incidence event with the full-dimension event
for the joined parameter oracle.
See Lutz–Lutz (2018), the Kakeya endgame. -/
theorem exists_highPoint_on_normalized_line
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hmDim :
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 = (1 : ℝ≥0∞)) :
    ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) ∧
      (2 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 := by
  classical
  let μ : Measure ℝ :=
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let half : Set ℝ := Set.Icc (0 : ℝ) (1 / 2 : ℝ)
  let good : ℝ → Prop :=
    fun x =>
      (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne m)).1 +
        (staticPointDimensions (euclideanPresentation 1)
          (kakeyaParameterOracle A m b) (euclideanOne x)).1 ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 ∧
      staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x) =
          ((1 : ℝ≥0∞), (1 : ℝ≥0∞))
  have hinc :
      ∀ᵐ x ∂μ,
        (staticPointDimensions (euclideanPresentation 1) A
            (euclideanOne m)).1 +
          (staticPointDimensions (euclideanPresentation 1)
            (kakeyaParameterOracle A m b) (euclideanOne x)).1 ≤
          (staticPointDimensions (euclideanPresentation 2) A
            (kakeyaPlanePoint x (m * x + b))).1 := by
    simpa [μ] using kakeyaIncidence_dimension_ae A m b hm hb
  have hparameter :
      ∀ᵐ x ∂μ,
        staticPointDimensions (euclideanPresentation 1)
          (kakeyaParameterOracle A m b) (euclideanOne x) =
            ((1 : ℝ≥0∞), (1 : ℝ≥0∞)) := by
    simpa [μ] using
      euclideanOne_point_dimensions_ae (kakeyaParameterOracle A m b)
  have hgood : ∀ᵐ x ∂μ, good x := by
    filter_upwards [hinc, hparameter] with x hxInc hxParameter
    exact ⟨hxInc, hxParameter⟩
  have hbad : μ {x | ¬ good x} = 0 :=
    ae_iff.mp hgood
  have hhalfSubset : half ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, le_trans hx.2 (by norm_num)⟩
  have hμhalf :
      μ half = (volume : Measure ℝ) half := by
    show ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) half = _
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hhalfSubset]
  have hhalfVol : 0 < (volume : Measure ℝ) half := by
    rw [Real.volume_Icc]
    norm_num [half]
  have hμhalfPos : 0 < μ half := by
    rw [hμhalf]
    exact hhalfVol
  have hcover :
      half ⊆ (half ∩ {x | good x}) ∪ {x | ¬ good x} := by
    intro x hx
    by_cases hg : good x
    · exact Or.inl ⟨hx, hg⟩
    · exact Or.inr hg
  have hmeasure :
      μ half ≤ μ (half ∩ {x | good x}) + μ {x | ¬ good x} := by
    calc
      μ half ≤ μ ((half ∩ {x | good x}) ∪ {x | ¬ good x}) :=
        measure_mono hcover
      _ ≤ μ (half ∩ {x | good x}) + μ {x | ¬ good x} :=
        measure_union_le _ _
  have hgoodHalf : 0 < μ (half ∩ {x | good x}) := by
    by_contra hnot
    have hzero : μ (half ∩ {x | good x}) = 0 :=
      le_antisymm (le_of_not_gt hnot) bot_le
    rw [hzero, hbad, add_zero] at hmeasure
    exact (not_le_of_gt hμhalfPos) hmeasure
  have hne : (half ∩ {x | good x}).Nonempty := by
    by_contra h
    have hEq : half ∩ {x | good x} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    simp [hEq] at hgoodHalf
  obtain ⟨x, hx⟩ := hne
  rcases hx with ⟨hxhalf, hxgood⟩
  change
    ((staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 +
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x (m * x + b))).1) ∧
    staticPointDimensions (euclideanPresentation 1)
      (kakeyaParameterOracle A m b) (euclideanOne x) =
        ((1 : ℝ≥0∞), (1 : ℝ≥0∞)) at hxgood
  rcases hxgood with ⟨hincx, hparameterx⟩
  have hparameterDim :
      (staticPointDimensions (euclideanPresentation 1)
        (kakeyaParameterOracle A m b) (euclideanOne x)).1 =
          (1 : ℝ≥0∞) := by
    simpa using congrArg Prod.fst hparameterx
  have hplaneDim :
      (2 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 := by
    rw [hmDim, hparameterDim] at hincx
    exact one_add_one_eq_two.symm.le.trans hincx
  exact ⟨x, hxhalf, hplaneDim⟩

end Kolmogorov.PointToSet
