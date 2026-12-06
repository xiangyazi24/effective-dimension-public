/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ADRegularEuclideanGrid

/-!
# AD-regular oracles in Euclidean spaces

Fiedler--Stull, Universal Sets for Projections, Section 5.2, Lemma 22.
A dimension-dependent precision shift makes every neighboring
dyadic corner sufficiently close. The loss in mass is a constant
depending only on the ambient dimension. The measure-grid coding
oracle therefore has the required upper logarithmic corridor.
Countable localization and the lower corridor complete Lemma 22.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Computability BigOperators

private theorem adRegular_dyadic_exponent_le_euclidean {k l : ℕ}
    (h : ((2 : ℝ≥0∞)⁻¹) ^ k ≤ ((2 : ℝ≥0∞)⁻¹) ^ l) : l ≤ k := by
  by_contra hn
  have hkl : (k : ℝ) < (l : ℝ) := by
    exact_mod_cast (lt_of_not_ge hn)
  have hlt := ENNReal.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹)
    (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1) hkl
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hlt
  exact (not_lt_of_ge h) hlt

/-- One oracle suffices for every point with a local critical lower
dyadic ball mass bound in a subprobability measure. The proof uses
the actual oracle produced by euclideanMeasureGridWeights and
rational-vector descriptions of nearby grid corners.
Fiedler--Stull, Lemma 22, upper half. -/
theorem exists_adRegularUpperOracle_of_probability_euclidean
    (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) :
    ∃ A : Set ℕ, ∀ x : (EuclideanSpace ℝ (Fin n)),
      (∃ b R : ℕ, ∀ s : ℕ, R ≤ s →
        ((2 : ℝ≥0∞)⁻¹) ^ (⌈α * (s : ℝ)⌉₊ + b) ≤
          μ (Metric.ball x (dyadicRadius s))) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation n) A x
          (dyadicRadius r) : ℝ) ≤
            α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨A, _, c, hdom⟩ :=
    euclideanMeasureGridWeights n μ hμ (∅ : Set ℕ)
  refine ⟨A, ?_⟩
  intro x hx
  obtain ⟨b, R, hball⟩ := hx
  let K (r : ℕ) : ℝ :=
    (precisionComplexityNat (euclideanPresentation n) A x
      (dyadicRadius r) : ℝ)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (2 * Real.sqrt (n : ℝ)) (by norm_num : (1 : ℝ) < 2)
  have hLk : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  let D₀ : ℝ := α * (k : ℝ) + (b : ℝ) + (c : ℝ) +
    (2 * (n : ℝ) + 1) + 2 * Real.logb 2 ((k : ℝ) + 1) + 5
  have hD₀ : 2 ≤ D₀ := by
    dsimp only [D₀]
    linarith only [mul_nonneg hα (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c,
      Nat.cast_nonneg (α := ℝ) n, hLk]
  have htail (r : ℕ) (hr : R ≤ r) :
      K r ≤ α * (r : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + D₀ := by
    let s : ℕ := r + k
    let m : ℕ := ⌈α * (s : ℝ)⌉₊ + b
    have hs : R ≤ s := by dsimp only [s]; omega
    obtain ⟨j, hj⟩ := adRegular_exists_neighbor_mass_euclidean μ x s m (hball s hs)
    let q := adRegularNeighborGrid_euclidean x s j
    let w := rationalEuclideanVectorCode n q
    have hmass : ((2 : ℝ≥0∞)⁻¹) ^ (m + (2 * n + 1)) ≤
        ((2 : ℝ≥0∞)⁻¹) ^
          (oracleComplexity A w - (pinnedMeasureScale s + c)) :=
      hj.trans (hdom s w)
    have hsmall :=
      adRegular_dyadic_exponent_le_euclidean hmass
    have hword : oracleComplexity A w ≤
        m + (2 * n + 1) + pinnedMeasureScale s + c := by omega
    have hrad : dyadicRadius s = dyadicRadius r / (2 : ℝ) ^ k := by
      simp only [s, dyadicRadius, pow_add, inv_pow, div_eq_mul_inv]
    have hgap : Real.sqrt (n : ℝ) * (2 * dyadicRadius s) < dyadicRadius r := by
      calc
        _ = (2 * Real.sqrt (n : ℝ)) * dyadicRadius s := by ring
        _ < (2 : ℝ) ^ k * dyadicRadius s :=
          mul_lt_mul_of_pos_right hk (dyadicRadius_pos s)
        _ = _ := by
          rw [hrad]
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    have hclose : dist (rationalEuclideanPoint q) x < dyadicRadius r :=
      (adRegular_neighbor_corner_dist_euclidean x s j).trans_lt hgap
    have hprec := euclideanPrecisionComplexity_le_rationalVectorCode
      A n x r q hclose
    have hbudget : K r ≤ (⌈α * (s : ℝ)⌉₊ : ℝ) +
        (b : ℝ) + (2 * (n : ℝ) + 1) + (pinnedMeasureScale s : ℝ) + (c : ℝ) := by
      have hh := hprec.trans hword
      dsimp only [K, m] at hh ⊢
      exact_mod_cast hh
    have hceil := Nat.ceil_lt_add_one
      (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) s))
    have hlogS :
        Real.logb 2 ((s : ℝ) + 2) ≤
          Real.logb 2 ((r : ℝ) + 2) + Real.logb 2 ((k : ℝ) + 1) := by
      have harg : (s : ℝ) + 2 ≤ ((k : ℝ) + 1) * ((r : ℝ) + 2) := by
        dsimp only [s]
        push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) k,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) r)]
      have hlog := Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) harg
      rw [Real.logb_mul (by positivity) (by positivity)] at hlog
      linarith only [hlog]
    have hsr : (s : ℝ) = (r : ℝ) + (k : ℝ) := by simp [s]
    have hlin : α * (s : ℝ) = α * (r : ℝ) + α * (k : ℝ) := by
      rw [hsr]
      ring
    dsimp only [D₀]
    linarith only [hbudget, hceil, pinnedMeasureScale_log s, hlogS, hlin]
  let S : ℝ := ∑ r ∈ Finset.range R, K r
  let D : ℝ := D₀ + S
  have hS : 0 ≤ S := by
    dsimp only [S, K]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hDD : D₀ ≤ D := by
    dsimp only [D]
    linarith only [hS]
  have hDtwo : 2 ≤ D := hD₀.trans hDD
  have hD : 0 ≤ D := by linarith only [hDtwo]
  refine ⟨D, hD, ?_⟩
  intro r
  change K r ≤ α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D
  have hL := adRegularLog_nonneg r
  by_cases hr : R ≤ r
  · have hmul := mul_le_mul_of_nonneg_right hDtwo hL
    linarith only [htail r hr, hmul, hDD]
  · have hr' : r ∈ Finset.range R := Finset.mem_range.mpr (lt_of_not_ge hr)
    have hKS : K r ≤ S :=
      Finset.single_le_sum
        (fun i _ => show 0 ≤ K i from Nat.cast_nonneg _) hr'
    have hSD : S ≤ D := by dsimp only [D]; linarith only [hD₀]
    linarith only [hKS, hSD, mul_nonneg hD hL,
      mul_nonneg hα (Nat.cast_nonneg (α := ℝ) r)]

/-- Local two-sided AD mass bounds give one upper coding oracle
on the entire Euclidean set. Normalize restrictions to a
countable cover of small open balls and take a countable join
of the resulting probability coding oracles.
Fiedler--Stull, Lemma 22, closed sets. -/
theorem exists_adRegularUpperOracle_of_local_bounds_euclidean
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (α C ρ : ℝ) (hα : 0 ≤ α)
    (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hlower : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      ENNReal.ofReal (C⁻¹ * t ^ α) ≤
        Measure.hausdorffMeasure α (E ∩ Metric.ball x t))
    (hupper : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      Measure.hausdorffMeasure α (E ∩ Metric.ball x t) ≤
        ENNReal.ofReal (C * t ^ α)) :
    ∃ A : Set ℕ, ∀ x ∈ E, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  classical
  let P := euclideanPresentation n
  let ε : ℝ := ρ / 4
  let μ := adRegularMeasure E α
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεsmall : 2 * ε < ρ := by dsimp only [ε]; linarith only [hρ]
  obtain ⟨k, hk⟩ :=
    pow_unbounded_of_one_lt (C * (2 * ε) ^ α) (by norm_num : (1 : ℝ) < 2)
  have hmass (j : ℕ) : μ (Metric.ball (P.ι j) ε) ≤ (2 : ℝ≥0∞) ^ k := by
    calc
      _ ≤ ENNReal.ofReal (C * (2 * ε) ^ α) :=
        adRegularMeasure_ball_upper E α C ρ hupper (P.ι j) ε hε hεsmall
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hk.le
      _ = _ := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  let ν (j : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
    (((2 : ℝ≥0∞)⁻¹) ^ k) • μ.restrict (Metric.ball (P.ι j) ε)
  have hν (j : ℕ) : ν j univ ≤ 1 := by
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    calc
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * (2 : ℝ≥0∞) ^ k :=
        mul_le_mul_right (hmass j) _
      _ = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hCpos : 0 < C := by linarith only [hC]
  have hCinv : 0 < C⁻¹ := inv_pos.mpr hCpos
  have hp₀ : ENNReal.ofReal C⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hCinv).ne'
  have hp₁ : ENNReal.ofReal C⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hC
  obtain ⟨b, hb, _⟩ := pinnedDyadicWeightLength hp₀ hp₁
  choose A hA using fun j : ℕ =>
    exists_adRegularUpperOracle_of_probability_euclidean n (ν j) (hν j) α hα
  refine ⟨oracleCountableJoin A, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp P.dense x ε hε
  have hmargin : 0 < ε - dist x (P.ι j) := by linarith only [hj]
  obtain ⟨R, hR⟩ :=
    exists_dyadicRadius_lt (show 0 < min ρ (ε - dist x (P.ι j)) by
      exact lt_min hρ hmargin)
  have hlocal : ∃ d R : ℕ, ∀ s : ℕ, R ≤ s →
      ((2 : ℝ≥0∞)⁻¹) ^ (⌈α * (s : ℝ)⌉₊ + d) ≤
        ν j (Metric.ball x (dyadicRadius s)) := by
    refine ⟨b + k, R, ?_⟩
    intro s hs
    have hδ := lt_of_le_of_lt (dyadicRadius_antitone hs) hR
    have hδρ := hδ.trans_le (min_le_left _ _)
    have hδmargin := hδ.trans_le (min_le_right _ _)
    have hsub : Metric.ball x (dyadicRadius s) ⊆ Metric.ball (P.ι j) ε := by
      intro y hy
      have hdist := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y x (P.ι j)).trans_lt
        (by linarith only [hdist, hδmargin]))
    have hmassLower : ENNReal.ofReal (C⁻¹ * dyadicRadius s ^ α) ≤
        μ (Metric.ball x (dyadicRadius s)) := by
      dsimp only [μ, adRegularMeasure]
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      exact hlower x hx _ (dyadicRadius_pos s) hδρ
    have hweight :
        ((2 : ℝ≥0∞)⁻¹) ^ ⌈α * (s : ℝ)⌉₊ ≤
          ENNReal.ofReal (dyadicRadius s ^ α) := by
      rw [← adRegular_ofReal_dyadic_weight]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.rpow_natCast, adRegular_dyadic_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (Nat.le_ceil _)
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr hsub]
    calc
      ((2 : ℝ≥0∞)⁻¹) ^ (⌈α * (s : ℝ)⌉₊ + (b + k)) =
          ((2 : ℝ≥0∞)⁻¹) ^ k *
            (((2 : ℝ≥0∞)⁻¹) ^ b * ((2 : ℝ≥0∞)⁻¹) ^ ⌈α * (s : ℝ)⌉₊) := by
        rw [pow_add, pow_add]
        ac_rfl
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ k *
            (ENNReal.ofReal C⁻¹ * ENNReal.ofReal (dyadicRadius s ^ α)) :=
        mul_le_mul_right (mul_le_mul' hb hweight) _
      _ = ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (C⁻¹ * dyadicRadius s ^ α) := by
        rw [ENNReal.ofReal_mul hCinv.le]
      _ ≤ _ := mul_le_mul_right hmassLower _
  exact adRegular_upper_corridor_of_turing_le (A j) (oracleCountableJoin A)
    (oracle_joins_countable A j) x α (hA j x hlocal)

/-- The geometric AD hypothesis on a closed Euclidean set gives
an oracle with the upper critical logarithmic corridor at every
point, even for an empty or singleton set.
Fiedler--Stull, Lemma 22, upper half. -/
theorem exists_adRegularUpperOracle_euclidean (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (α C : ℝ) (hAD : IsADRegular E α C) :
    ∃ A : Set ℕ, ∀ x ∈ E, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨_, hα, hC, hbounds⟩ := hAD
  by_cases hd : Metric.ediam E = 0
  · have hsub := Metric.ediam_eq_zero_iff.mp hd
    rcases Set.eq_empty_or_nonempty E with he | ⟨z, hz⟩
    · refine ⟨∅, ?_⟩
      intro x hx
      rw [he] at hx
      exact (Set.notMem_empty x hx).elim
    · refine ⟨pointOracle z, ?_⟩
      intro x hx
      have heq : x = z := hsub hx hz
      subst x
      obtain ⟨c, hc⟩ := pointOracle_precision_log z
      let D : ℝ := 2 + |c|
      have hDtwo : 2 ≤ D := by dsimp only [D]; linarith [abs_nonneg c]
      have hD : 0 ≤ D := by linarith only [hDtwo]
      have hDc : c ≤ D := by dsimp only [D]; linarith [le_abs_self c]
      refine ⟨D, hD, ?_⟩
      intro r
      have hlog : Real.logb 2 ((r : ℝ) + 1) ≤
          Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hscale := mul_le_mul_of_nonneg_right hDtwo (adRegularLog_nonneg r)
      linarith only [hc r, hlog, hscale, hDc,
        mul_nonneg hα (Nat.cast_nonneg (α := ℝ) r)]
  · obtain ⟨ρ, hρ, hcut⟩ :=
      adRegular_diameter_cutoff E (pos_iff_ne_zero.mpr hd)
    exact exists_adRegularUpperOracle_of_local_bounds_euclidean n E α C ρ hα hC hρ
      (fun x hx t ht htρ => (hbounds x hx t ht (hcut t htρ)).1)
      (fun x hx t ht htρ => (hbounds x hx t ht (hcut t htρ)).2)

/-- Fiedler--Stull, Lemma 22, in every finite ambient dimension.
Every closed AD-regular Euclidean set admits an AD-regular oracle,
and joining any auxiliary oracle preserves the property. -/
theorem exists_adRegularOracle_n (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hAD : IsADRegular E α C) :
    ∃ A : Set ℕ, IsADRegularOracle E α A ∧
      ∀ B : Set ℕ, IsADRegularOracle E α (oracleJoin A B) := by
  obtain ⟨A, hA⟩ := exists_adRegularUpperOracle_euclidean n E α C hAD
  refine ⟨A, isADRegularOracle_of_upper E α C hAD A hA, ?_⟩
  intro B
  apply isADRegularOracle_of_upper E α C hAD (oracleJoin A B)
  intro x hx
  exact adRegular_upper_corridor_of_turing_le A (oracleJoin A B)
    (oracle_joins A B) x α (hA x hx)

end Kolmogorov.PointToSet
