/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31
import EffectiveDimension.Distance.PinnedLemma36CircleNull
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Projections.DyadicWindowSlope

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Computability MeasureTheory BigOperators

noncomputable section

/-- The pointwise eventual reading of Stull's Theorem 13 as printed,
without an upper bound on t. At precision zero use Real.logb 2 0 = 0;
this only adds the automatic nonnegative-complexity condition.
See arXiv:2207.12501v2, Theorem 13 (pp. 9–10 and 19). -/
def StullProjectionCutoffPrinted : Prop :=
  ∀ (x e : PlanePoint) (ε : ℚ) (C : ℕ),
    (1 : ℝ≥0∞) <
      (staticPointDimensions (euclideanPresentation 2) ∅ x).1 →
    ‖e‖ = 1 → 0 < ε → 0 < C →
    ∃ N : ℕ, ∀ r t : ℕ, N ≤ r →
      (r : ℝ) / (C : ℝ) ≤ (t : ℝ) →
      (∀ s : ℕ, s ≤ t →
        (s : ℝ) - (C : ℝ) * Real.logb 2 (s : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (pointOracle x) e (dyadicRadius s) : ℝ)) →
      (conditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) ∅ x
        (euclideanAppend (euclideanOne (projectionScalar e x)) e)
        r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ x
          (dyadicRadius r) : ℝ) -
          ((r : ℝ) + (t : ℝ)) / 2 + (ε : ℝ) * (r : ℝ)

private theorem stull_natComplexity_pos (A : Set ℕ) (i : ℕ) :
    1 ≤ oracleNatComplexity A i := by
  classical
  by_contra! h
  have hz : oracleNatComplexity A i = 0 := by omega
  have hnot : i ∉ ({i + 1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hpair := (ENNReal.sum_le_tsum
    (f := fun j : ℕ => (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A j)
    ({i, i + 1} : Finset ℕ)).trans (oracle_kraft A)
  rw [Finset.sum_insert hnot, Finset.sum_singleton, hz, pow_zero] at hpair
  have hw : (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (i + 1) ≠ 0 :=
    pow_ne_zero _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)
  exact (not_le_of_gt
    (ENNReal.lt_add_right (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hw)) hpair

/-- An optimal prefix machine has no zero-length unconditional
description of any natural-number output. Hence this also holds
for every attained Euclidean precision complexity. This handles
the precision-one case of hypothesis (P3) in Stull,
arXiv:2207.12501v2, Theorem 13. -/
theorem stull_precisionComplexityNat_pos
    (d : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    1 ≤ precisionComplexityNat (euclideanPresentation d) A z
      (dyadicRadius r) := by
  obtain ⟨i, _, hk⟩ := staticPointDimensions_attained
    (euclideanPresentation d) A z (dyadicRadius r) (dyadicRadius_pos r)
  have heq : precisionComplexityNat (euclideanPresentation d) A z
      (dyadicRadius r) = oracleNatComplexity A i := by
    simp [precisionComplexityNat, hk]
  rw [heq]
  exact stull_natComplexity_pos A i

private theorem stull_unitSphere_hausdorff_ne_zero :
    (μH[1] : Measure PlanePoint) (Metric.sphere 0 1) ≠ 0 := by
  have hLip : LipschitzWith 1 (fun z : PlanePoint => z 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    simpa only [NNReal.coe_one, one_mul] using
      euclidean_coordinate_dist_le z w (0 : Fin 2)
  have hcover : Metric.ball (0 : ℝ) 1 ⊆
      (fun z : PlanePoint => z 0) '' Metric.sphere 0 1 := by
    intro t ht
    have ht' : |t| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    have hnonneg : 0 ≤ 1 - t ^ 2 := by
      have hm := mul_nonneg (sub_nonneg.mpr ht'.le)
        (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg t))
      nlinarith only [hm, sq_abs t]
    let z : PlanePoint := WithLp.toLp 2
      (fun j : Fin 2 => if j = 0 then t else Real.sqrt (1 - t ^ 2))
    have hz0 : z 0 = t := by simp [z]
    have hz1 : z 1 = Real.sqrt (1 - t ^ 2) := by
      simp [z, show (1 : Fin 2) ≠ 0 by decide]
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hz0, hz1,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt hnonneg]
      ring
    have hz : ‖z‖ = 1 := by
      nlinarith [norm_nonneg z]
    exact ⟨z, by simpa only [Metric.mem_sphere, dist_zero_right] using hz, hz0⟩
  have hImage := hLip.hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ) ≤ 1) (Metric.sphere (0 : PlanePoint) 1)
  have hmeasure : (μH[1] : Measure ℝ)
      ((fun z : PlanePoint => z 0) '' Metric.sphere 0 1) ≤
      (μH[1] : Measure PlanePoint) (Metric.sphere 0 1) := by
    simpa using hImage
  have hball : (μH[1] : Measure ℝ) (Metric.ball 0 1) = 2 := by
    rw [hausdorffMeasure_real, Real.volume_ball]
    norm_num
  have hmass : (2 : ℝ≥0∞) ≤
      (μH[1] : Measure PlanePoint) (Metric.sphere 0 1) := by
    exact hball.symm.le.trans ((measure_mono hcover).trans hmeasure)
  exact ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hmass)

/-- One genuine unit direction satisfies the printed logarithmic
randomness condition at every precision, including precision one.
Stull, arXiv:2207.12501v2, Theorem 13, hypothesis (P3);
the direction is chosen once for the prescribed point oracle. -/
theorem stull_exists_direction_printed_randomness (x : PlanePoint) :
    ∃ (e : PlanePoint) (C : ℕ), ‖e‖ = 1 ∧ 0 < C ∧
      ∀ s : ℕ,
        (s : ℝ) - (C : ℝ) * Real.logb 2 (s : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (pointOracle x) e (dyadicRadius s) : ℝ) := by
  have hae : ∀ᵐ e ∂((μH[1] : Measure PlanePoint).restrict (Metric.sphere 0 1)),
      ∃ k : ℕ, ∀ s : ℕ,
        s ≤ precisionComplexityNat (euclideanPresentation 2)
          (pointOracle x) e (dyadicRadius s) + k := by
    exact pinnedCircle_lowerPrecision_ae (pointOracle x)
  obtain ⟨e, he, k, hk⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      stull_unitSphere_hausdorff_ne_zero hae
  let C : ℕ := max 1 k
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 k)
  have hunit : ‖e‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using he
  refine ⟨e, C, hunit, hC, ?_⟩
  intro s
  by_cases hs0 : s = 0
  · subst s
    simp
  by_cases hs1 : s = 1
  · subst s
    have hp : (1 : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (pointOracle x) e (dyadicRadius 1) : ℝ) := by
      exact_mod_cast stull_precisionComplexityNat_pos 2 (pointOracle x) e 1
    simpa using hp
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast (show 2 ≤ s by omega)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) hs2
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  have hkC : (k : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast (show k ≤ C from le_max_right 1 k)
  have hprod : (C : ℝ) ≤ (C : ℝ) * Real.logb 2 (s : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))
  have hdef : (s : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (pointOracle x) e (dyadicRadius s) : ℝ) + (k : ℝ) := by
    exact_mod_cast hk s
  linarith only [hkC, hprod, hdef]

/-- Existence of admissible witnesses with explicit scales: epsilon = 1/4,
t = 8*r, a classically chosen full-dimensional point and one fixed
direction satisfying (P3). Every sufficiently large precision violates
the conclusion of Stull, arXiv:2207.12501v2, Theorem 13 as printed. -/
theorem stull_theorem13_unbounded_cutoff_witness :
    ∃ (x e : PlanePoint) (C : ℕ),
      (staticPointDimensions (euclideanPresentation 2) ∅ x).1 = 2 ∧
      ‖e‖ = 1 ∧ 0 < C ∧
      (∀ s : ℕ,
        (s : ℝ) - (C : ℝ) * Real.logb 2 (s : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (pointOracle x) e (dyadicRadius s) : ℝ)) ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ r : ℕ, R ≤ r →
        (r : ℝ) / (C : ℝ) ≤ ((8 * r : ℕ) : ℝ) ∧
        (precisionComplexityNat (euclideanPresentation 2) ∅ x
          (dyadicRadius r) : ℝ) -
          ((r : ℝ) + ((8 * r : ℕ) : ℝ)) / 2 +
          (1 / 4 : ℝ) * (r : ℝ) < 0 := by
  have hball : 0 < (volume : Measure PlanePoint) (Metric.ball 0 1) :=
    Metric.measure_ball_pos (volume : Measure PlanePoint)
      (0 : PlanePoint) zero_lt_one
  have hae : ∀ᵐ z ∂((volume : Measure PlanePoint).restrict (Metric.ball 0 1)),
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 = 2 := by
    apply ae_restrict_of_ae
    simpa only [Nat.cast_ofNat] using
      euclidean_ae_full_relative_dimension 2 (∅ : Set ℕ)
  obtain ⟨x, hx, hdim⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hball.ne' hae
  have hxnorm : ‖x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hxbox : ∀ j : Fin 2, x j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    have hab : |x j| ≤ ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using
        euclidean_coordinate_dist_le x (0 : PlanePoint) j
    exact abs_le.mp (hab.trans hxnorm.le)
  obtain ⟨e, C, he, hC, hrand⟩ :=
    stull_exists_direction_printed_randomness x
  obtain ⟨D, hD, hcost⟩ := euclidean_box_precision_upper 2 (∅ : Set ℕ)
  have hden : 0 < 2 * D + 1 := by positivity
  obtain ⟨R, hR, hlog⟩ :=
    exists_scale_log_le_fraction (1 / (2 * D + 1)) (by positivity)
  refine ⟨x, e, C, hdim, he, hC, hrand, R, hR, ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := hR.trans hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast (show 1 ≤ C by omega)
  constructor
  · calc
      (r : ℝ) / (C : ℝ) ≤ (r : ℝ) := by
        apply (div_le_iff₀ hCpos).2
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hC1 hrpos.le
      _ ≤ ((8 * r : ℕ) : ℝ) := by
        push_cast
        linarith only [hrpos]
  · have hL1 : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (r : ℝ) + 2 by linarith only [hrpos])
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hscaled : Real.logb 2 ((r : ℝ) + 2) * (2 * D + 1) ≤ (r : ℝ) := by
      apply (le_div_iff₀ hden).1
      calc
        Real.logb 2 ((r : ℝ) + 2) ≤
            (1 / (2 * D + 1)) * (r : ℝ) := hlog r hr
        _ = (r : ℝ) / (2 * D + 1) := by ring
    have hmul := mul_le_mul_of_nonneg_left hL1 hD
    have hbudget : D * Real.logb 2 ((r : ℝ) + 2) + D ≤ (r : ℝ) := by
      nlinarith only [hscaled, hmul, hL1]
    have hKr := hcost x hxbox r
    norm_num at hKr
    push_cast
    linarith only [hKr, hbudget, hrpos]

/-- The omitted upper cutoff is a genuine failure of Stull,
arXiv:2207.12501v2, Theorem 13 as printed, not just a gap in
its proof. Even a threshold depending on the fixed direction cannot
make its conclusion valid. -/
theorem stull_theorem13_unbounded_cutoff_counterexample :
    ¬ StullProjectionCutoffPrinted := by
  intro h
  unfold StullProjectionCutoffPrinted at h
  obtain ⟨x, e, C, hdim, he, hC, hrand, R, _, hR⟩ :=
    stull_theorem13_unbounded_cutoff_witness
  have hx : (1 : ℝ≥0∞) <
      (staticPointDimensions (euclideanPresentation 2) ∅ x).1 := by
    rw [hdim]
    norm_num
  obtain ⟨N, hN⟩ := h x e (1 / 4) C hx he (by norm_num) hC
  let r := max N R
  obtain ⟨hcut, hneg⟩ := hR r (le_max_right N R)
  have hconcl := hN r (8 * r) (le_max_left N R) hcut
    (fun s _ => hrand s)
  have hnonneg := (Nat.cast_nonneg _ : (0 : ℝ) ≤ _).trans hconcl
  norm_num at hnonneg hneg
  linarith only [hnonneg, hneg]

end
end Kolmogorov.PointToSet
