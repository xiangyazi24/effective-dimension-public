/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.RelativeRandomReal
import KolmogorovMathlib.Oracle.PrefixComplexity.MonotonicityThreshold

/-!
# Relative Martin-Löf tests of reals

Stull, *The dimension spectrum conjecture for planar lines*,
arXiv:2102.00134v3, Section 4.2 and Lemma 11.
A uniformly oracle-enumerable family of unions of rational balls with
dyadic radii is an effective open test if its Lebesgue measures decay
as powers of one half. The short-description test is bounded by Kraft's
inequality, giving a uniform constant deficiency in precision complexity.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory
open scoped ENNReal Computability

/-- One level of an effective open real test, in the rational-center,
dyadic-radius basis (Stull, Section 4.2). -/
def relativeRealTestLevel (W : ℕ × ℕ × ℕ → Prop) (n : ℕ) : Set ℝ :=
  ⋃ i : ℕ, ⋃ r : ℕ, ⋃ (_ : W (n, i, r)),
    Metric.ball (realPresentation.ι i) (dyadicRadius r)

/-- A relative Martin-Löf test for Lebesgue measure on the real line:
the basis codes are uniformly enumerable in the oracle and the level
measures are at most two to the negative level (Stull, Section 4.2). -/
def IsRelativeMartinLofRealTest (B : Set ℕ) (W : ℕ × ℕ × ℕ → Prop) : Prop :=
  IsREIn B W ∧ ∀ n : ℕ,
    (volume : Measure ℝ) (relativeRealTestLevel W n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n

/-- Martin-Löf randomness of a real relative to an oracle: every relative
Martin-Löf test has a level omitting the real (Stull, Section 4.2).
Rational centers and dyadic radii form an effective basis of the real line. -/
def IsRelativeMartinLofRandomReal (B : Set ℕ) (x : ℝ) : Prop :=
  ∀ W : ℕ × ℕ × ℕ → Prop, IsRelativeMartinLofRealTest B W →
    ∃ n : ℕ, x ∉ relativeRealTestLevel W n

private theorem relativeShortBall_volume (x : ℝ) (k : ℕ) :
    (volume : Measure ℝ) (Metric.ball x (dyadicRadius (k + 1))) =
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [Real.volume_ball]
  have hrad : 2 * dyadicRadius (k + 1) = dyadicRadius k := by
    change (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) = (2 : ℝ)⁻¹ ^ k
    rw [pow_succ]
    ring
  rw [hrad]
  change ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ≥0∞)⁻¹ ^ k
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The short rational descriptions form a single oracle-relative
Martin-Löf test (Stull, Lemma 11, bounded precision deficiency). -/
theorem isRelativeMartinLofRealTest_shortDescriptions (B : Set ℕ) :
    IsRelativeMartinLofRealTest B
      (fun t => oracleNatComplexity B t.2.1 < t.2.2 - t.1) := by
  constructor
  · have hc : Computable (fun t : ℕ × ℕ × ℕ =>
        (t.2.1, ((t.2.2 - t.1 : ℕ) : ℚ))) :=
      (Computable.fst.comp Computable.snd).pair
        (computable_nat_to_rat.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to_comp)
    have hre := (isREIn_oracleNatComplexity_lt B).comp hc.computableIn
    have heq : (fun t : ℕ × ℕ × ℕ =>
        (oracleNatComplexity B t.2.1 : ℝ) < (((t.2.2 - t.1 : ℕ) : ℚ) : ℝ)) =
        (fun t => oracleNatComplexity B t.2.1 < t.2.2 - t.1) := by
      funext t
      apply propext
      norm_cast
    rw [← heq]
    exact hre
  · intro n
    let U : ℕ → Set ℝ := fun i =>
      Metric.ball (realPresentation.ι i) (dyadicRadius (oracleNatComplexity B i + n + 1))
    have hsub : relativeRealTestLevel
        (fun t => oracleNatComplexity B t.2.1 < t.2.2 - t.1) n ⊆ ⋃ i, U i := by
      intro x hx
      simp only [relativeRealTestLevel, Set.mem_iUnion] at hx
      obtain ⟨i, r, hr, hx⟩ := hx
      have hle : oracleNatComplexity B i + n + 1 ≤ r := by omega
      exact Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr
        ((Metric.mem_ball.mp hx).trans_le (dyadicRadius_antitone hle))⟩
    calc
      _ ≤ (volume : Measure ℝ) (⋃ i, U i) := measure_mono hsub
      _ ≤ ∑' i, (volume : Measure ℝ) (U i) := measure_iUnion_le _
      _ = ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n *
          (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i := by
        congr 1
        funext i
        change (volume : Measure ℝ) (Metric.ball (realPresentation.ι i)
          (dyadicRadius (oracleNatComplexity B i + n + 1))) = _
        rw [relativeShortBall_volume, pow_add, mul_comm]
      _ = (2 : ℝ≥0∞)⁻¹ ^ n * (∑' i : ℕ,
          (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i) := ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n * 1 := by gcongr; exact oracle_kraft B
      _ = _ := mul_one _

/-- Relative Martin-Löf randomness implies bounded deficiency for rational
precision complexity, uniformly in the dyadic precision
(Stull, Section 4.2 and Lemma 11). -/
theorem IsRelativeMartinLofRandomReal.boundedPrecisionDeficiency
    {B : Set ℕ} {x : ℝ} (hx : IsRelativeMartinLofRandomReal B x) :
    ∃ n : ℕ, ∀ r : ℕ, r ≤ precisionComplexityNat realPresentation B x (dyadicRadius r) + n := by
  obtain ⟨n, hn⟩ := hx _ (isRelativeMartinLofRealTest_shortDescriptions B)
  refine ⟨n, fun r => ?_⟩
  obtain ⟨i, hi, hcost⟩ :=
    staticPointDimensions_attained realPresentation B x (dyadicRadius r) (dyadicRadius_pos r)
  have hnat : precisionComplexityNat realPresentation B x (dyadicRadius r) =
      oracleNatComplexity B i := by simp [precisionComplexityNat, hcost]
  rw [hnat]
  by_contra! h
  apply hn
  simp only [relativeRealTestLevel, Set.mem_iUnion]
  exact ⟨i, r, by omega, Metric.mem_ball.mpr (by rwa [dist_comm])⟩

end Kolmogorov.PointToSet
