/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionAveragedMass
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log

/-!
# Summable bad-direction events and precision noninterference

Lutz--Stull, "Projection Theorems Using Effective Dimension", Theorem 4.4.

The Borel--Cantelli conclusion is proved under a quadratic bound for the
bad-direction measures. The input bound is not obtained from the unproved
effective averaged-mass interface in this module, hence the statement
is conditional and weaker than the printed theorem.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Computability BigOperators

/-- Euclidean dyadic precision complexity relative to an oracle.
Lutz--Stull, Theorem 4.4. -/
noncomputable def directionPrecisionComplexity (n : ℕ)
    (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℕ :=
  precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r)

/-- Binary logarithmic loss chosen so that the associated bad-event
measures are summable. Lutz--Stull, Theorem 4.4. -/
def directionLogBudget (r : ℕ) : ℕ := 2 * Nat.clog 2 (r + 2)

/-- Event that a direction oracle saves strictly more than the logarithmic
budget when describing a fixed point. Lutz--Stull, Theorem 4.4. -/
noncomputable def directionPrecisionBadEvent (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {e | directionPrecisionComplexity n (∅ : Set ℕ) z r >
    directionPrecisionComplexity n (pointOracle e) z r +
      directionLogBudget r}

/-- A finite-word recognition certificate permits applying Markov's
inequality to a bad-direction event. Lutz--Stull, Theorem 4.4. -/
theorem directionPrecisionBadEvent_markov
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (w : BitString) (t : ℝ≥0∞)
    (ht0 : t ≠ 0) (htop : t ≠ ⊤)
    (hm : AEMeasurable (fun e => directionOracleMass e w) μ)
    (hrecognize : directionPrecisionBadEvent n z r ⊆
      {e | t ≤ directionOracleMass e w}) :
    μ (directionPrecisionBadEvent n z r) ≤
      (∫⁻ e, directionOracleMass e w ∂μ) / t := by
  calc
    μ (directionPrecisionBadEvent n z r) ≤
        μ {e | t ≤ directionOracleMass e w} :=
      measure_mono hrecognize
    _ ≤ (∫⁻ e, directionOracleMass e w ∂μ) / t :=
      meas_ge_le_lintegral_div hm ht0 htop

/-- The inverse-square positive-integer sequence is ENNReal-summable.
Lutz--Stull, Theorem 4.4, Borel--Cantelli argument. -/
theorem directionQuadraticWeights_finite :
    (∑' r : ℕ, (((r + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) ≠ ⊤ := by
  have hs : Summable (fun r : ℕ =>
      ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
    have hp := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
    have h' := (summable_nat_add_iff 1).2 hp
    simpa only [inv_pow] using h'
  have hnn : Summable (fun r : ℕ =>
      ((r + 1 : ℕ) : ℝ≥0)⁻¹ ^ 2) := by
    rw [← NNReal.summable_coe]
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using hs
  have hf := ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
  convert hf using 2
  funext r
  symm
  rw [ENNReal.coe_pow, ENNReal.coe_inv (by positivity),
    ENNReal.coe_natCast]

/-- Quadratically bounded exceptional measures have finite total mass.
Lutz--Stull, Theorem 4.4. -/
theorem directionPrecisionBadEvent_summable
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hbad : ∀ r : ℕ,
      μ (directionPrecisionBadEvent n z r) ≤
        (((r + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) :
    (∑' r, μ (directionPrecisionBadEvent n z r)) ≠ ⊤ := by
  have hsum := ENNReal.tsum_le_tsum hbad
  exact ne_top_of_le_ne_top directionQuadraticWeights_finite hsum

/-- A summable sequence of bad-direction events produces one additive
constant valid at every precision, including the initial finite segment.
Lutz--Stull, Theorem 4.4, first inequality. -/
theorem directionPrecisionComplexity_ae_of_summableBad
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hsum : (∑' r, μ (directionPrecisionBadEvent n z r)) ≠ ⊤) :
    ∀ᵐ e ∂μ, ∃ c : ℕ, ∀ r : ℕ,
      directionPrecisionComplexity n (∅ : Set ℕ) z r ≤
        directionPrecisionComplexity n (pointOracle e) z r +
          directionLogBudget r + c := by
  filter_upwards [ae_eventually_notMem hsum] with e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  refine ⟨∑ i ∈ Finset.range N,
    directionPrecisionComplexity n (∅ : Set ℕ) z i, ?_⟩
  intro r
  by_cases hr : r < N
  · have hshort :
        directionPrecisionComplexity n (∅ : Set ℕ) z r ≤
          ∑ i ∈ Finset.range N,
            directionPrecisionComplexity n (∅ : Set ℕ) z i := by
      apply Finset.single_le_sum
      · intro i hi
        exact Nat.zero_le _
      · exact Finset.mem_range.mpr hr
    omega
  · have hnot : e ∉ directionPrecisionBadEvent n z r :=
      hN r (Nat.le_of_not_gt hr)
    have hgood :
        directionPrecisionComplexity n (∅ : Set ℕ) z r ≤
          directionPrecisionComplexity n (pointOracle e) z r +
            directionLogBudget r := by
      change ¬ (directionPrecisionComplexity n (∅ : Set ℕ) z r >
        directionPrecisionComplexity n (pointOracle e) z r +
          directionLogBudget r) at hnot
      exact Nat.le_of_not_gt hnot
    omega

/-- A quadratic bad-event bound yields almost-everywhere logarithmic
noninterference for the fixed point.
Lutz--Stull, Theorem 4.4, first inequality. -/
theorem directionPrecisionComplexity_ae_of_quadraticBad
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hbad : ∀ r : ℕ,
      μ (directionPrecisionBadEvent n z r) ≤
        (((r + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) :
    ∀ᵐ e ∂μ, ∃ c : ℕ, ∀ r : ℕ,
      directionPrecisionComplexity n (∅ : Set ℕ) z r ≤
        directionPrecisionComplexity n (pointOracle e) z r +
          directionLogBudget r + c :=
  directionPrecisionComplexity_ae_of_summableBad n z μ
    (directionPrecisionBadEvent_summable n z μ hbad)

end Kolmogorov.PointToSet
