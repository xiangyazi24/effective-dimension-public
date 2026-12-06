/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Interface.ComputableReals
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective point dimension for Frostman measures

A finite Frostman measure gives almost every point lower effective dimension at least
the Frostman exponent, relative to every fixed oracle. The proof applies the
all-oracles Hausdorff point-to-set theorem to each strict dimension sublevel set,
then uses the Frostman null-set criterion.

The point-to-set theorem imported below is proved by an ideal dyadic cover and a
geometric-tail estimate. Its counting step follows from the Kraft inequality for the
optimal oracle prefix machine; the sublevel estimate is also recorded explicitly here.

The mass-oracle structure records uniform rational upper approximations to dyadic-square
masses, as in the measure-coding input of Stull, arXiv:2207.12501v2, Lemma 33.
This one-sided approximation interface is not used for the point-dimension conclusion:
the Frostman and point-to-set hypotheses already imply the stronger all-oracles result.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal Computability

/-- The half-open dyadic square of side length 2⁻ʳ with lower-left
corner 2⁻ʳ a. This is the dyadic-square convention used in
Stull, arXiv:2207.12501v2, Lemma 36. -/
def dyadicSquare (r : ℕ) (a : Fin 2 → ℤ) : Set PlanePoint :=
  {x | ∀ j : Fin 2,
    (a j : ℝ) ≤ x j * (2 : ℝ) ^ r ∧
      x j * (2 : ℝ) ^ r < (a j : ℝ) + 1}

/-- An oracle for uniform rational upper approximations to the masses
of all half-open dyadic squares. The error at precision n is at
most 2⁻ⁿ. This is the dyadic form of the measure-coding input
in Stull, arXiv:2207.12501v2, Lemma 33. -/
structure MassOracle (A : Set ℕ) (μ : Measure PlanePoint)
    [IsFiniteMeasure μ] where
  /-- The rational approximation, indexed by square scale, integer
  square address, and approximation precision. -/
  approximation : ℕ → (Fin 2 → ℤ) → ℕ → ℚ
  /-- The approximation function is computable relative to the oracle. -/
  computes : ComputableIn {charOracle A}
    (fun p : (ℕ × (Fin 2 → ℤ)) × ℕ =>
      approximation p.1.1 p.1.2 p.2)
  /-- The rational approximation is nonnegative. -/
  nonnegative : ∀ r a n, 0 ≤ (approximation r a n : ℝ)
  /-- The approximation is an upper bound for the square mass. -/
  upper : ∀ r a n,
    μ (dyadicSquare r a) ≤
      ENNReal.ofReal (approximation r a n : ℝ)
  /-- The approximation converges from above with the stated error. -/
  accuracy : ∀ r a n,
    ENNReal.ofReal (approximation r a n : ℝ) ≤
      μ (dyadicSquare r a) + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)

/-- The prefix-Kraft sublevel estimate: the total number of natural
outputs whose oracle prefix complexity is below a real threshold
a is at most 2ᵃ. This is derived from oracle_kraft, not assumed as
a coding bound. See Lutz–Lutz, 2018, point-to-set principle. -/
private lemma tsum_ite_oracleNatComplexity_lt_le
    (A : Set ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑' i : ℕ,
      (if (oracleNatComplexity A i : ℝ) < a then (1 : ℝ≥0∞) else 0) ≤
        (2 : ℝ≥0∞) ^ a := by
  have hterm : ∀ i : ℕ,
      (if (oracleNatComplexity A i : ℝ) < a then (1 : ℝ≥0∞) else 0) ≤
        (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
    intro i
    split_ifs with h
    · have h1 :
        (2 : ℝ≥0∞)⁻¹ ^ a ≤
          (2 : ℝ≥0∞)⁻¹ ^ (oracleNatComplexity A i : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) h.le
      rw [ENNReal.rpow_natCast] at h1
      calc
        (1 : ℝ≥0∞) =
            (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ a := by
          rw [ENNReal.inv_rpow, ENNReal.mul_inv_cancel
            (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
            (ENNReal.rpow_ne_top_of_nonneg ha (by norm_num))]
        _ ≤
            (2 : ℝ≥0∞) ^ a *
              (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
          gcongr
    · exact bot_le
  calc
    _ ≤ ∑' i : ℕ,
        (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
      ENNReal.tsum_le_tsum hterm
    _ = (2 : ℝ≥0∞) ^ a *
        ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
      ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞) ^ a * 1 := by
      gcongr
      exact oracle_kraft A
    _ = (2 : ℝ≥0∞) ^ a := by rw [mul_one]

/-- At most 2^(L+1) natural outputs have oracle prefix complexity
at most L. The sum of their unit weights is bounded by the Kraft
estimate above. See Lutz–Lutz, 2018, point-to-set principle. -/
theorem oracleNatComplexity_sublevel_count
    (A : Set ℕ) (L : ℕ) :
    ∑' i : ℕ,
      (if oracleNatComplexity A i ≤ L then (1 : ℝ≥0∞) else 0) ≤
        (2 : ℝ≥0∞) ^ ((L : ℝ) + 1) := by
  have h :=
    tsum_ite_oracleNatComplexity_lt_le A
      (a := (L : ℝ) + 1) (by positivity)
  calc
    _ ≤ ∑' i : ℕ,
        (if (oracleNatComplexity A i : ℝ) < (L : ℝ) + 1
          then (1 : ℝ≥0∞) else 0) := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases hi : oracleNatComplexity A i ≤ L
      · have hlt :
          (oracleNatComplexity A i : ℝ) < (L : ℝ) + 1 := by
          exact_mod_cast Nat.lt_succ_of_le hi
        simp [hi, hlt]
      · have hnot :
          ¬ (oracleNatComplexity A i : ℝ) < (L : ℝ) + 1 := by
          intro hlt
          have hnat : oracleNatComplexity A i < L + 1 := by
            exact_mod_cast hlt
          exact hi (Nat.le_of_lt_succ hnat)
        simp [hi, hnot]
    _ ≤ (2 : ℝ≥0∞) ^ ((L : ℝ) + 1) := h

/-- A sequence of strict subexponents increasing to the Frostman
exponent. The ratio is chosen positive even at the initial index. -/
private noncomputable def frostmanDimensionApproximation (t : ℝ≥0) (n : ℕ) : ℝ :=
  (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2))

/-- Every term of the approximating sequence is positive when the
Frostman exponent is positive. -/
private theorem frostmanDimensionApproximation_pos
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (n : ℕ) :
    0 < frostmanDimensionApproximation t n := by
  unfold frostmanDimensionApproximation
  apply mul_pos ht
  exact div_pos (by positivity) (by positivity)

/-- Every term of the approximating sequence is strictly below the
Frostman exponent. -/
private theorem frostmanDimensionApproximation_lt
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (n : ℕ) :
    frostmanDimensionApproximation t n < (t : ℝ) := by
  have hratio :
      ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  unfold frostmanDimensionApproximation
  calc
    _ < (t : ℝ) * 1 := mul_lt_mul_of_pos_left hratio ht
    _ = (t : ℝ) := by ring

/-- The subexponents converge to the Frostman exponent. -/
private theorem frostmanDimensionApproximation_tendsto (t : ℝ≥0) :
    Tendsto (frostmanDimensionApproximation t) atTop (𝓝 (t : ℝ)) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hrecip : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hratio :
      Tendsto
        (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2))
        atTop (𝓝 1) := by
    have h :
        Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹)
          atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_eq_add_neg, neg_zero, add_zero] using
        (hrecip.neg.const_add (1 : ℝ))
    refine h.congr (fun n => ?_)
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hlim :
      Tendsto (fun n : ℕ => (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)))
        atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds.mul hratio)
  exact hlim

/-- For every fixed oracle, a Frostman measure gives full measure
to points whose lower static dimension is at least its exponent.
The proof applies the all-oracles Hausdorff point-to-set theorem to
each strict dimension sublevel set, then uses the Frostman null-set
criterion. Lutz–Lutz, 2018, point-to-set principle; Stull, Lemma 33. -/
theorem frostman_point_dimension_ae_of_ball_bound
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (hF : FrostmanBallBound μ t C) (A : Set ℕ) :
    ∀ᵐ y ∂μ,
      (t : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) A y).1 := by
  let P := euclideanPresentation 2
  let d : PlanePoint → ℝ≥0∞ :=
    fun y => (staticPointDimensions P A y).1
  have ht : 0 < (t : ℝ) := by
    exact_mod_cast hF.exponent_pos
  have hzero (n : ℕ) :
      μ {y : PlanePoint |
        d y < ENNReal.ofReal (frostmanDimensionApproximation t n)} = 0 := by
    let Z : Set PlanePoint :=
      {y | d y < ENNReal.ofReal (frostmanDimensionApproximation t n)}
    have hsup :
        (⨆ y ∈ Z, d y) ≤
          ENNReal.ofReal (frostmanDimensionApproximation t n) := by
      refine iSup_le fun y => iSup_le fun hy => ?_
      exact le_of_lt (by simpa [Z] using hy)
    have hdim :
        dimH Z ≤ ENNReal.ofReal (frostmanDimensionApproximation t n) := by
      calc
        dimH Z ≤ ⨆ y ∈ Z, d y :=
          hausdorffLeSupPointDimension P Z A
        _ ≤ ENNReal.ofReal (frostmanDimensionApproximation t n) := hsup
    have hlt :
        ENNReal.ofReal (frostmanDimensionApproximation t n) <
          (t : ℝ≥0∞) := by
      have hlt' :
          ENNReal.ofReal (frostmanDimensionApproximation t n) <
            ENNReal.ofReal (t : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff ht).2
          (frostmanDimensionApproximation_lt t ht n)
      simpa using hlt'
    have hmeasure : μ Z = 0 :=
      hF.measure_zero_of_dimH_lt (lt_of_le_of_lt hdim hlt)
    simpa [Z] using hmeasure
  have hgood (n : ℕ) :
      ∀ᵐ y ∂μ,
        ENNReal.ofReal (frostmanDimensionApproximation t n) ≤ d y := by
    rw [ae_iff]
    simpa [d, not_le] using hzero n
  have hall :
      ∀ᵐ y ∂μ, ∀ n : ℕ,
        ENNReal.ofReal (frostmanDimensionApproximation t n) ≤ d y :=
    ae_all_iff.2 hgood
  have htend :
      Tendsto
        (fun n : ℕ =>
          ENNReal.ofReal (frostmanDimensionApproximation t n))
        atTop (𝓝 (ENNReal.ofReal (t : ℝ))) :=
    ENNReal.tendsto_ofReal (frostmanDimensionApproximation_tendsto t)
  filter_upwards [hall] with y hy
  have hEventually : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (frostmanDimensionApproximation t n) ≤ d y :=
    Filter.Eventually.of_forall hy
  have hdim : ENNReal.ofReal (t : ℝ) ≤ d y :=
    le_of_tendsto htend hEventually
  simpa [d] using hdim

/-- Stull's measure-oracle hypothesis together with a finite nonzero
Frostman measure yields the almost-everywhere lower point-dimension
bound. In fact, the conclusion above holds for every fixed oracle,
so the mass-oracle premise is retained only for compatibility with
the later measure-coding argument in Stull, Lemma 33. -/
theorem frostman_point_dimension_ae
    {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    (_hμ : μ ≠ 0) {t : ℝ≥0} {C : ℝ}
    (hF : FrostmanBallBound μ t C) (A : Set ℕ)
    (_hMass : MassOracle A μ) :
    ∀ᵐ y ∂μ,
      (t : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) A y).1 :=
  frostman_point_dimension_ae_of_ball_bound hF A

end Kolmogorov.PointToSet


