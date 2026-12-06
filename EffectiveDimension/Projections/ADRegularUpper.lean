/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ADRegularLower
import EffectiveDimension.Projections.EuclideanMeasureGridWeights
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AD-regular upper complexity on the real line

Fiedler--Stull, Universal Sets for Projections, Section 5.2,
Lemma 22. A probability measure with a local critical lower
mass estimate admits a single coding oracle. In one dimension
a ball of dyadic radius meets at most three signed dyadic cells
at the same scale. At least one of those cells has a definite
fraction of the ball mass. At two finer scales its rational
corner lies in the required approximation ball.

The measure-grid coding theorem supplies the actual oracle
and description lengths, using Kraft--Chaitin requests.
Countable localization handles closed unbounded AD-regular sets.
The lower estimate is then applied separately to each joined oracle.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Computability BigOperators

private abbrev RealLine := EuclideanSpace ℝ (Fin 1)

/-- The three signed dyadic corners neighboring the floor of
the given point. Fiedler--Stull, Lemma 22, local coding. -/
noncomputable def adRegularNeighborGrid (x : RealLine)
    (s : ℕ) (j : Fin 3) : Fin 1 → ℚ :=
  fun _ =>
    ((⌊x 0 * (2 : ℝ) ^ s⌋ + (j.val : ℤ) - 1 : ℤ) : ℚ) /
      (2 : ℚ) ^ s

private theorem adRegular_line_dist (x y : RealLine) :
    dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  exact Real.sqrt_sq dist_nonneg

private theorem adRegular_radius_mul_scale (s : ℕ) :
    dyadicRadius s * (2 : ℝ) ^ s = 1 := by
  unfold dyadicRadius
  rw [← mul_pow]
  norm_num

/-- A dyadic ball on the line is covered by the three neighboring
grid-code fibres. The signed floors differ by at most one.
Fiedler--Stull, Lemma 22, geometric coding. -/
theorem adRegular_ball_subset_neighbor_fibres (x : RealLine)
    (s : ℕ) :
    Metric.ball x (dyadicRadius s) ⊆
      ⋃ j : Fin 3, {y : RealLine |
        rationalEuclideanVectorCode 1 (realDyadicGrid y s) =
          rationalEuclideanVectorCode 1 (adRegularNeighborGrid x s j)} := by
  intro y hy
  let P : ℝ := (2 : ℝ) ^ s
  let a : ℤ := ⌊x 0 * P⌋
  let b : ℤ := ⌊y 0 * P⌋
  have hP : 0 < P := by dsimp only [P]; positivity
  have hδP : dyadicRadius s * P = 1 :=
    adRegular_radius_mul_scale s
  have hdist : dist (y 0) (x 0) < dyadicRadius s :=
    (euclidean_coordinate_dist_le y x 0).trans_lt
      (Metric.mem_ball.mp hy)
  rw [Real.dist_eq, abs_lt] at hdist
  have hlo := mul_lt_mul_of_pos_right hdist.1 hP
  have hhi := mul_lt_mul_of_pos_right hdist.2 hP
  rw [neg_mul, hδP, sub_mul] at hlo
  rw [sub_mul, hδP] at hhi
  have ha₁ : (a : ℝ) ≤ x 0 * P := Int.floor_le _
  have ha₂ : x 0 * P < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hb₁ : (b : ℝ) ≤ y 0 * P := Int.floor_le _
  have hb₂ : y 0 * P < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hab : (a : ℝ) < (b : ℝ) + 2 := by
    linarith only [ha₁, hb₂, hlo]
  have hba : (b : ℝ) < (a : ℝ) + 2 := by
    linarith only [hb₁, ha₂, hhi]
  have hab' : a < b + 2 := by exact_mod_cast hab
  have hba' : b < a + 2 := by exact_mod_cast hba
  let j : Fin 3 := ⟨(b - a + 1).toNat, by omega⟩
  have hj : (j.val : ℤ) = b - a + 1 := by
    dsimp only [j]
    omega
  have heq : realDyadicGrid y s = adRegularNeighborGrid x s j := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change (b : ℚ) / (2 : ℚ) ^ s =
      ((a + (j.val : ℤ) - 1 : ℤ) : ℚ) / (2 : ℚ) ^ s
    rw [show a + (j.val : ℤ) - 1 = b by omega]
  exact Set.mem_iUnion.mpr ⟨j, congrArg
    (rationalEuclideanVectorCode 1) heq⟩

/-- Each of the neighboring rational corners is within twice
the dyadic spacing of the point. Fiedler--Stull, Lemma 22. -/
theorem adRegular_neighbor_corner_dist (x : RealLine)
    (s : ℕ) (j : Fin 3) :
    dist (rationalEuclideanPoint (adRegularNeighborGrid x s j)) x <
      2 * dyadicRadius s := by
  have hδ : dyadicRadius s = 1 / (2 : ℝ) ^ s := by
    simp only [dyadicRadius, inv_pow, one_div]
  have hq :
      (adRegularNeighborGrid x s j 0 : ℝ) =
        (realDyadicFloor (x 0) s : ℝ) +
          ((j.val : ℝ) - 1) * dyadicRadius s := by
    unfold adRegularNeighborGrid realDyadicFloor
    rw [hδ]
    push_cast
    ring
  have hfloor := realDyadicFloor_error (x 0) s
  have hj : (j.val : ℝ) ≤ 2 := by
    exact_mod_cast (show j.val ≤ 2 by omega)
  have hδpos := dyadicRadius_pos s
  have hm₁ : 0 ≤ (j.val : ℝ) * dyadicRadius s :=
    mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hm₂ : (j.val : ℝ) * dyadicRadius s ≤
      2 * dyadicRadius s :=
    mul_le_mul_of_nonneg_right hj hδpos.le
  rw [adRegular_line_dist, rationalEuclideanPoint_apply, Real.dist_eq, hq]
  apply abs_lt.mpr
  constructor <;> nlinarith only [hfloor.1, hfloor.2, hm₁, hm₂, hδpos]

/-- A lower dyadic ball mass of 2^(-m) supplies a neighboring
cell of mass at least 2^(-(m+2)). The extra two bits suffice
because there are only three cells.
Fiedler--Stull, Lemma 22, local mass and coding. -/
theorem adRegular_exists_neighbor_mass (μ : Measure RealLine)
    (x : RealLine) (s m : ℕ)
    (hm : ((2 : ℝ≥0∞)⁻¹) ^ m ≤ μ (Metric.ball x (dyadicRadius s))) :
    ∃ j : Fin 3, ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) ≤
      μ {y : RealLine |
        rationalEuclideanVectorCode 1 (realDyadicGrid y s) =
          rationalEuclideanVectorCode 1 (adRegularNeighborGrid x s j)} := by
  let S (j : Fin 3) : Set RealLine := {y |
    rationalEuclideanVectorCode 1 (realDyadicGrid y s) =
      rationalEuclideanVectorCode 1 (adRegularNeighborGrid x s j)}
  let t : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (m + 2)
  have hcover : Metric.ball x (dyadicRadius s) ⊆ ⋃ j, S j :=
    adRegular_ball_subset_neighbor_fibres x s
  have hmass : μ (Metric.ball x (dyadicRadius s)) ≤ ∑ j, μ (S j) :=
    (measure_mono hcover).trans (measure_iUnion_fintype_le μ S)
  change ∃ j : Fin 3, t ≤ μ (S j)
  by_contra hn
  have hcell (j : Fin 3) : μ (S j) ≤ t :=
    (lt_of_not_ge (fun hj => hn ⟨j, hj⟩)).le
  have hsum : (∑ j, μ (S j)) ≤ (3 : ℝ≥0∞) * t := by
    calc
      _ ≤ ∑ _j : Fin 3, t := Finset.sum_le_sum (fun j _ => hcell j)
      _ = _ := by simp [nsmul_eq_mul]
  have ht₀ : t ≠ 0 := pow_ne_zero _ (by norm_num)
  have htTop : t ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hlt : (3 : ℝ≥0∞) * t < 4 * t := by
    have h3 : (3 : ℝ≥0∞) * t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) htTop
    have h4 : (4 : ℝ≥0∞) * t = 3 * t + t := by ring
    rw [h4]
    exact ENNReal.lt_add_right h3 ht₀
  have hfour : (4 : ℝ≥0∞) * t = ((2 : ℝ≥0∞)⁻¹) ^ m := by
    dsimp only [t]
    rw [pow_add, mul_comm (4 : ℝ≥0∞), mul_assoc]
    have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rw [show ((2 : ℝ≥0∞)⁻¹) ^ (2 : ℕ) * 4 = ((2 : ℝ≥0∞)⁻¹ * 2) * ((2 : ℝ≥0∞)⁻¹ * 2) by ring, h2]
    rw [mul_one, mul_one]
  rw [hfour] at hlt
  exact (not_lt_of_ge (hm.trans (hmass.trans hsum))) hlt

private theorem adRegular_dyadic_exponent_le {k l : ℕ}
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
theorem exists_adRegularUpperOracle_of_probability
    (μ : Measure RealLine) (hμ : μ univ ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) :
    ∃ A : Set ℕ, ∀ x : RealLine,
      (∃ b R : ℕ, ∀ s : ℕ, R ≤ s →
        ((2 : ℝ≥0∞)⁻¹) ^ (⌈α * (s : ℝ)⌉₊ + b) ≤
          μ (Metric.ball x (dyadicRadius s))) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation 1) A x
          (dyadicRadius r) : ℝ) ≤
            α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨A, _, c, hdom⟩ :=
    euclideanMeasureGridWeights 1 μ hμ (∅ : Set ℕ)
  refine ⟨A, ?_⟩
  intro x hx
  obtain ⟨b, R, hball⟩ := hx
  let K (r : ℕ) : ℝ :=
    (precisionComplexityNat (euclideanPresentation 1) A x
      (dyadicRadius r) : ℝ)
  let D₀ : ℝ := 2 * α + (b : ℝ) + (c : ℝ) + 8
  have hD₀ : 2 ≤ D₀ := by
    dsimp only [D₀]
    linarith only [hα, Nat.cast_nonneg (α := ℝ) b,
      Nat.cast_nonneg (α := ℝ) c]
  have htail (r : ℕ) (hr : R ≤ r) :
      K r ≤ α * (r : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + D₀ := by
    let s : ℕ := r + 2
    let m : ℕ := ⌈α * (s : ℝ)⌉₊ + b
    have hs : R ≤ s := by dsimp only [s]; omega
    obtain ⟨j, hj⟩ := adRegular_exists_neighbor_mass μ x s m (hball s hs)
    let q := adRegularNeighborGrid x s j
    let w := rationalEuclideanVectorCode 1 q
    have hmass : ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) ≤
        ((2 : ℝ≥0∞)⁻¹) ^
          (oracleComplexity A w - (pinnedMeasureScale s + c)) :=
      hj.trans (hdom s w)
    have hsmall :=
      adRegular_dyadic_exponent_le hmass
    have hword : oracleComplexity A w ≤
        m + 2 + pinnedMeasureScale s + c := by omega
    have hrad : dyadicRadius s = dyadicRadius r / 4 := by
      dsimp only [s, dyadicRadius]
      rw [pow_add]
      norm_num
      ring
    have hclose : dist (rationalEuclideanPoint q) x < dyadicRadius r := by
      apply (adRegular_neighbor_corner_dist x s j).trans
      rw [hrad]
      linarith only [dyadicRadius_pos r]
    have hprec := euclideanPrecisionComplexity_le_rationalVectorCode
      A 1 x r q hclose
    have hbudget : K r ≤ (⌈α * (s : ℝ)⌉₊ : ℝ) +
        (b : ℝ) + 2 + (pinnedMeasureScale s : ℝ) + (c : ℝ) := by
      have hh := hprec.trans hword
      dsimp only [K, m] at hh ⊢
      exact_mod_cast hh
    have hceil := Nat.ceil_lt_add_one
      (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) s))
    have hlogS :
        Real.logb 2 ((s : ℝ) + 2) ≤
          Real.logb 2 ((r : ℝ) + 2) + 1 := by
      have harg : (s : ℝ) + 2 ≤ 2 * ((r : ℝ) + 2) := by
        dsimp only [s]
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) r]
      have hlog := Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) harg
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num)] at hlog
      linarith only [hlog]
    have hsr : (s : ℝ) = (r : ℝ) + 2 := by simp [s]
    have hlin : α * (s : ℝ) = α * (r : ℝ) + 2 * α := by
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

/-- Oracle reducibility preserves a logarithmic upper
precision-complexity estimate. Fiedler--Stull, Lemma 22,
the upper estimate under joins. -/
theorem adRegular_upper_corridor_of_turing_le {n : ℕ}
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hupper : ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) B x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨D, hD, hA⟩ := hupper
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  have hmono := precisionComplexityNat_le_of_oracleNatComplexity_le
    (euclideanPresentation n) A B c (fun i => hc (natBits i))
  refine ⟨D + (c : ℝ), by positivity, ?_⟩
  intro r
  have hcost : (precisionComplexityNat (euclideanPresentation n) B x
      (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A x
          (dyadicRadius r) : ℝ) + (c : ℝ) := by
    exact_mod_cast hmono x (dyadicRadius r) (dyadicRadius_pos r)
  have hterm := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (adRegularLog_nonneg r)
  nlinarith only [hcost, hA r, hterm]

/-- Local two-sided AD mass bounds give one upper coding oracle
on the entire real-line set. Normalize restrictions to a
countable cover of small open balls and take a countable join
of the resulting probability coding oracles.
Fiedler--Stull, Lemma 22, closed sets. -/
theorem exists_adRegularUpperOracle_of_local_bounds
    (E : Set RealLine) (α C ρ : ℝ) (hα : 0 ≤ α)
    (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hlower : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      ENNReal.ofReal (C⁻¹ * t ^ α) ≤
        Measure.hausdorffMeasure α (E ∩ Metric.ball x t))
    (hupper : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      Measure.hausdorffMeasure α (E ∩ Metric.ball x t) ≤
        ENNReal.ofReal (C * t ^ α)) :
    ∃ A : Set ℕ, ∀ x ∈ E, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) A x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  classical
  let P := euclideanPresentation 1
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
  let ν (j : ℕ) : Measure RealLine :=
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
    exists_adRegularUpperOracle_of_probability (ν j) (hν j) α hα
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

/-- The geometric AD hypothesis on a closed real-line set gives
an oracle with the upper critical logarithmic corridor at every
point, even for an empty or singleton set.
Fiedler--Stull, Lemma 22, upper half. -/
theorem exists_adRegularUpperOracle (E : Set RealLine)
    (α C : ℝ) (hAD : IsADRegular E α C) :
    ∃ A : Set ℕ, ∀ x ∈ E, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) A x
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
    exact exists_adRegularUpperOracle_of_local_bounds E α C ρ hα hC hρ
      (fun x hx t ht htρ => (hbounds x hx t ht (hcut t htρ)).1)
      (fun x hx t ht htρ => (hbounds x hx t ht (hcut t htρ)).2)

/-- An upper critical logarithmic corridor on an AD-regular set,
together with the universal lower corridor, gives an AD-regular
oracle. Fiedler--Stull, equation (20) and Lemma 22. -/
theorem isADRegularOracle_of_upper {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hAD : IsADRegular E α C) (A : Set ℕ)
    (hupper : ∀ x ∈ E, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) ≤
          α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D) :
    IsADRegularOracle E α A := by
  have hmem : ∀ᵐ x ∂adRegularMeasure E α, x ∈ E :=
    ae_restrict_mem hAD.1.measurableSet
  unfold IsADRegularOracle
  filter_upwards [adRegular_lower_corridor E α C hAD A, hmem] with x hx hxE
  obtain ⟨D₁, hD₁, hlow⟩ := hx
  obtain ⟨D₂, hD₂, hhigh⟩ := hupper x hxE
  refine ⟨D₁ + D₂, by positivity, ?_⟩
  intro r
  have hL := adRegularLog_nonneg r
  constructor
  · nlinarith only [hlow r, hD₂, mul_nonneg hD₂ hL]
  · nlinarith only [hhigh r, hD₁, mul_nonneg hD₁ hL]

/-- Fiedler--Stull, Lemma 22 in ambient dimension one.
Every closed AD-regular set admits an AD-regular oracle, and
every binary join with that oracle is also AD-regular.
For each auxiliary oracle the conull set may depend on it. -/
theorem exists_adRegularOracle (E : Set RealLine)
    (α C : ℝ) (hAD : IsADRegular E α C) :
    ∃ A : Set ℕ, IsADRegularOracle E α A ∧
      ∀ B : Set ℕ, IsADRegularOracle E α (oracleJoin A B) := by
  obtain ⟨A, hA⟩ := exists_adRegularUpperOracle E α C hAD
  refine ⟨A, isADRegularOracle_of_upper E α C hAD A hA, ?_⟩
  intro B
  apply isADRegularOracle_of_upper E α C hAD (oracleJoin A B)
  intro x hx
  exact adRegular_upper_corridor_of_turing_le A (oracleJoin A B)
    (oracle_joins A B) x α (hA x hx)

end Kolmogorov.PointToSet
