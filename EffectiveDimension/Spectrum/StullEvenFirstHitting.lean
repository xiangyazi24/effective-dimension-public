/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullInitialBlock
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.Intersection
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# An even first-hitting tower for Stull's finite-scale witness

Stull, arXiv:2102.00134v3, Section 5.2 and Proposition 16(2).
We use the existing reference machine. The finite initial part of the
tower is forced by its three-bit rational parameter description.
The tail is forced by a uniform ambient upper bound. Kraft's inequality
gives a point with bounded additive precision deficiency in the required
small parameter ball, which in particular has logarithmic deficiency.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Kolmogorov
open scoped Topology ENNReal Computability BigOperators

noncomputable section

private def evenTower : ℕ → ℕ
  | 0 => 2
  | j + 1 => 2 ^ evenTower j

private theorem evenTower_succ (j : ℕ) :
    evenTower (j + 1) = 2 ^ evenTower j := rfl

private theorem succ_le_two_power (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem evenTower_mono : StrictMono evenTower :=
  strictMono_nat_of_lt_succ fun j => by
    rw [evenTower_succ]
    exact Nat.lt_of_succ_le (succ_le_two_power (evenTower j))

private theorem evenTower_two_le (j : ℕ) : 2 ≤ evenTower j := by
  exact evenTower_mono.monotone (Nat.zero_le j)

private theorem evenTower_index_power (j : ℕ) :
    2 ^ (j + 1) ≤ evenTower j := by
  induction j with
  | zero => norm_num [evenTower]
  | succ j ih =>
    rw [evenTower_succ]
    apply Nat.pow_le_pow_right (by decide)
    exact (succ_le_two_power (j + 1)).trans ih

private theorem evenTower_even (j : ℕ) : 2 ∣ evenTower j := by
  cases j with
  | zero => norm_num [evenTower]
  | succ j =>
    refine ⟨2 ^ (evenTower j - 1), ?_⟩
    have hp : 1 ≤ evenTower j := (by decide : 1 ≤ 2).trans (evenTower_two_le j)
    calc
      evenTower (j + 1) = 2 ^ (evenTower j - 1 + 1) := by
        rw [Nat.sub_add_cancel hp, evenTower_succ]
      _ = 2 * 2 ^ (evenTower j - 1) := by rw [pow_succ, mul_comm]

private theorem cube_le_two_power (n : ℕ) (hn : 10 ≤ n) :
    (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have h₀ : 0 ≤ (n : ℝ) - 4 := by linarith
    have h₁ := mul_nonneg h₀ (sq_nonneg (n : ℝ))
    have h₂ := mul_nonneg h₀ (Nat.cast_nonneg (α := ℝ) n)
    rw [Nat.cast_succ, pow_succ (2 : ℝ)]
    nlinarith only [ih, hn', h₁, h₂]

private theorem evenTower_log_upper (j : ℕ) :
    Real.logb 2 ((evenTower (j + 1) : ℝ) + 2) ≤
      (evenTower j : ℝ) + 1 := by
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ evenTower j := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ evenTower j :=
        pow_le_pow_right₀ (by norm_num) (by have := evenTower_two_le j; omega)
  have he : (evenTower (j + 1) : ℝ) = (2 : ℝ) ^ evenTower j := by
    exact_mod_cast evenTower_succ j
  have hbound : (evenTower (j + 1) : ℝ) + 2 ≤
      (2 : ℝ) ^ (evenTower j + 1) := by
    rw [he, pow_succ]
    linarith only [hp]
  have hh := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity) hbound
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hh
  simpa using hh

private theorem evenTower_overhead (C : ℝ) (hC : 0 ≤ C) :
    ∃ J : ℕ, ∀ j, J ≤ j →
      C * (Real.logb 2 ((evenTower (j + 1) : ℝ) + 2) + 1) ≤
        ((2 : ℝ) ^ (j + 1))⁻¹ * (evenTower (j + 1) : ℝ) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * C + 10)
  refine ⟨J, ?_⟩
  intro j hj
  have hlarge : j + 2 ≤ evenTower j :=
    (succ_le_two_power (j + 1)).trans (evenTower_index_power j)
  have hJle : (J : ℝ) ≤ (evenTower j : ℝ) := by
    exact_mod_cast (show J ≤ evenTower j by omega)
  have hn : (10 : ℝ) ≤ (evenTower j : ℝ) := by linarith
  have hnNat : 10 ≤ evenTower j := by exact_mod_cast hn
  have hCsmall : 2 * C ≤ (evenTower j : ℝ) := by linarith
  have hlog := evenTower_log_upper j
  have hcost :
      C * (Real.logb 2 ((evenTower (j + 1) : ℝ) + 2) + 1) ≤
        (evenTower j : ℝ) * (evenTower j : ℝ) := by
    calc
      _ ≤ C * (2 * (evenTower j : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog, hn]) hC
      _ = (2 * C) * (evenTower j : ℝ) := by ring
      _ ≤ (evenTower j : ℝ) * (evenTower j : ℝ) :=
        mul_le_mul_of_nonneg_right hCsmall (by positivity)
  have hindex : (2 : ℝ) ^ (j + 1) ≤ (evenTower j : ℝ) := by
    exact_mod_cast evenTower_index_power j
  have hcube := cube_le_two_power (evenTower j) hnNat
  have htotal :
      C * (Real.logb 2 ((evenTower (j + 1) : ℝ) + 2) + 1) *
          (2 : ℝ) ^ (j + 1) ≤ (evenTower (j + 1) : ℝ) := by
    calc
      _ ≤ ((evenTower j : ℝ) * (evenTower j : ℝ)) *
          (evenTower j : ℝ) :=
        mul_le_mul hcost hindex (by positivity) (by positivity)
      _ = (evenTower j : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ evenTower j := hcube
      _ = (evenTower (j + 1) : ℝ) := by exact_mod_cast (evenTower_succ j).symm
  have hdiv := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (j + 1))).2 htotal
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

private theorem parameter_box_reference_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      16 < a → a < 16 + 1 / 128 →
      10 < b → b < 10 + 1 / 128 →
      ∀ r : ℕ,
        (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ) ≤
          2 * (r : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  let q : Fin 2 → ℚ := ![16, 10]
  obtain ⟨C₀, hC₀, hbox⟩ := euclidean_box_precision_upper 2 ∅
  obtain ⟨c, hc⟩ := precisionComplexity_rationalTranslation 2 ∅ q
  obtain ⟨d, hd⟩ := exists_stullReferencePrecisionNat_comparison 2 ∅
  refine ⟨C₀ + (c : ℝ) + (d : ℝ), by positivity, ?_⟩
  intro a b ha ha' hb hb' r
  let z := lineParameters a b
  let y := z - rationalTranslationVector q
  have hy : ∀ i : Fin 2, y i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    fin_cases i
    · have he : y (0 : Fin 2) = a - 16 := by
        simp [y, z, q, rationalTranslationVector]
      change y (0 : Fin 2) ∈ Set.Icc (-1 : ℝ) 1
      rw [he, Set.mem_Icc]
      constructor <;> linarith
    · have he : y (1 : Fin 2) = b - 10 := by
        simp [y, z, q, rationalTranslationVector]
      change y (1 : Fin 2) ∈ Set.Icc (-1 : ℝ) 1
      rw [he, Set.mem_Icc]
      constructor <;> linarith
  have htranslate : y + rationalTranslationVector q = z :=
    sub_add_cancel _ _
  have ht := hc y (dyadicRadius r)
  rw [htranslate] at ht
  obtain ⟨i, _, hi⟩ := staticPointDimensions_attained
    (euclideanPresentation 2) ∅ y (dyadicRadius r) (dyadicRadius_pos r)
  have hfinite : precisionComplexity (euclideanPresentation 2) ∅ y
      (dyadicRadius r) ≠ ⊤ := by
    rw [hi]
    exact ENat.natCast_ne_top _
  have hfinite' : precisionComplexity (euclideanPresentation 2) ∅ y
      (dyadicRadius r) + (c : ENat) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨hfinite, ENat.natCast_ne_top c⟩
  have htNat :
      precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius r) + c := by
    have hh := ENat.toNat_le_toNat ht hfinite'
    simpa only [precisionComplexityNat,
      ENat.toNat_add hfinite (ENat.natCast_ne_top c), ENat.toNat_natCast] using hh
  have htrans :
      (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius r) : ℝ) + c :=
    by exact_mod_cast htNat
  have href :
      (stullReferencePrecisionNat 2 ∅ z r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) + d :=
    by exact_mod_cast (hd z r).1
  have hsmall := hbox y hy r
  have hmargin := mul_nonneg
    (show 0 ≤ (c : ℝ) + (d : ℝ) by positivity) (capLogScale_nonneg r)
  change (stullReferencePrecisionNat 2 ∅ z r : ℝ) ≤ _
  norm_num only [Nat.cast_ofNat] at hsmall
  linarith only [htrans, href, hsmall, hmargin]

private theorem ofReal_dyadic_radius (r : ℕ) :
    ENNReal.ofReal (dyadicRadius r) = (2 : ℝ≥0∞)⁻¹ ^ r := by
  unfold dyadicRadius
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem planar_dyadic_ball_volume (z : PlanePoint) (r : ℕ) :
    (volume : Measure PlanePoint) (Metric.ball z (dyadicRadius r)) =
      volume (Metric.ball (0 : PlanePoint) 1) * (2 : ℝ≥0∞)⁻¹ ^ (2 * r) := by
  simp only [EuclideanSpace.volume_ball_fin_two, ofReal_dyadic_radius,
    ENNReal.ofReal_one, one_pow, one_mul, ← pow_mul]
  rw [Nat.mul_comm r 2, mul_comm]

-- One forbidden ball per rational index, rather than one family per
-- precision. Its planar volume is bounded by the index's Kraft weight.
private theorem planar_ball_bounded_deficiency (c : PlanePoint) (N : ℕ) :
    ∃ z ∈ Metric.ball c (dyadicRadius N),
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 = 2 ∧
      ∀ r : ℕ, 2 * r ≤
        precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) + 2 * N + 2 := by
  classical
  let P := euclideanPresentation 2
  let K := fun i : ℕ => oracleNatComplexity ∅ i
  let U : ℕ → Set PlanePoint := fun i =>
    Metric.ball (P.ι i) (dyadicRadius (K i / 2 + N + 1))
  let W := (volume : Measure PlanePoint) (Metric.ball c (dyadicRadius N))
  have hW : W = volume (Metric.ball (0 : PlanePoint) 1) *
      (2 : ℝ≥0∞)⁻¹ ^ (2 * N) :=
    planar_dyadic_ball_volume c N
  have hsingle (i : ℕ) : (volume : Measure PlanePoint) (U i) ≤
      (W * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ ^ K i := by
    have hidx : 2 * N + 1 + K i ≤ 2 * (K i / 2 + N + 1) := by omega
    have hp := ENNReal.ofReal_le_ofReal (dyadicRadius_antitone hidx)
    simp only [ofReal_dyadic_radius] at hp
    change volume (Metric.ball (P.ι i) (dyadicRadius (K i / 2 + N + 1))) ≤ _
    rw [planar_dyadic_ball_volume, hW]
    calc
      _ ≤ volume (Metric.ball (0 : PlanePoint) 1) *
          (2 : ℝ≥0∞)⁻¹ ^ (2 * N + 1 + K i) := by
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by
        rw [pow_add, pow_add, pow_one]; ac_rfl
  have hmeasure : (volume : Measure PlanePoint) (⋃ i, U i) ≤ W * (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ∑' i : ℕ, volume (U i) := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, (W * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ ^ K i :=
        ENNReal.tsum_le_tsum hsingle
      _ = (W * (2 : ℝ≥0∞)⁻¹) * ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ K i :=
        ENNReal.tsum_mul_left
      _ ≤ (W * (2 : ℝ≥0∞)⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left (oracle_kraft ∅) (by positivity)
      _ = W * (2 : ℝ≥0∞)⁻¹ := mul_one _
  have hWpos : 0 < W :=
    Metric.measure_ball_pos (volume : Measure PlanePoint) c (dyadicRadius_pos N)
  have hWfin : W ≠ ⊤ :=
    (show W < ⊤ from measure_ball_lt_top).ne
  have hsmall : W * (2 : ℝ≥0∞)⁻¹ < W := by
    have hh := ENNReal.mul_lt_mul_right hWpos.ne' hWfin
      (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)
    simpa only [mul_one] using hh
  let S : Set PlanePoint := Metric.ball c (dyadicRadius N) \ (⋃ i, U i)
  have hS : (volume : Measure PlanePoint) S ≠ 0 := by
    intro hzero
    have hsub : Metric.ball c (dyadicRadius N) ⊆ S ∪ ⋃ i, U i := by
      intro z hz
      by_cases hh : z ∈ ⋃ i, U i
      · exact Or.inr hh
      · exact Or.inl ⟨hz, hh⟩
    have hle : W ≤ (volume : Measure PlanePoint) S +
        volume (⋃ i, U i) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hzero, zero_add] at hle
    exact (not_lt_of_ge (hle.trans hmeasure)) hsmall
  obtain ⟨z, hz, hdim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (ae_restrict_of_ae (euclidean_ae_full_relative_dimension 2 ∅))
  have hball : z ∈ Metric.ball c (dyadicRadius N) := hz.1
  have havoid : z ∉ ⋃ i, U i := hz.2
  refine ⟨z, hball, by simpa only [Nat.cast_ofNat] using hdim, ?_⟩
  intro r
  obtain ⟨i, hi, hcost⟩ := staticPointDimensions_attained P ∅ z
    (dyadicRadius r) (dyadicRadius_pos r)
  have hnat : precisionComplexityNat P ∅ z (dyadicRadius r) = K i := by
    simp [precisionComplexityNat, hcost, K]
  change 2 * r ≤ precisionComplexityNat P ∅ z (dyadicRadius r) + 2 * N + 2
  rw [hnat]
  by_contra hn
  have hr : K i / 2 + N + 1 ≤ r := by omega
  apply havoid (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  change dist z (P.ι i) < dyadicRadius (K i / 2 + N + 1)
  rw [dist_comm]
  exact hi.trans_le (dyadicRadius_antitone hr)

private theorem cheap_parameter_center :
    rationalEuclideanPoint ![(16 : ℚ), 10] = lineParameters 16 10 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rationalEuclideanPoint_apply]

/-- Stull, arXiv:2102.00134v3, Section 5.2 and Proposition 16(2):
there are dimension-two parameters of logarithmic precision deficiency
in the positive parameter box for which every first-hitting precision is
exactly the exponential lower endpoint. In particular all stages are
even, and their half-rate cuts are integers. -/
theorem stull2102_exists_even_firstHitting :
    ∃ (a b : ℝ) (h : ℕ → ℕ) (C : ℝ),
      16 < a ∧ a < 16 + 1 / 128 ∧
      10 < b ∧ b < 10 + 1 / 128 ∧
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters a b)).1 = 2 ∧
      IsStullFirstHittingSchedule a b h ∧
      h 0 = 2 ∧ h 1 = 4 ∧ (∀ j, h (j + 1) = 2 ^ h j) ∧
      (∀ j, 2 ∣ h j) ∧ 0 ≤ C ∧
      ∀ r : ℕ,
        2 * (r : ℝ) - C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
          (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ) := by
  obtain ⟨C₀, hC₀, hupper⟩ := parameter_box_reference_upper
  obtain ⟨J, hJ⟩ := evenTower_overhead C₀ hC₀
  let N := evenTower J + 10
  let δ := dyadicRadius N
  let c := lineParameters (16 + 2 * δ) (10 + 2 * δ)
  have hδ : 0 < δ := dyadicRadius_pos N
  have hδsmall : δ ≤ (1 / 1024 : ℝ) := by
    calc
      δ ≤ dyadicRadius 10 :=
        dyadicRadius_antitone (show 10 ≤ N by dsimp [N]; omega)
      _ = 1 / 1024 := by norm_num [dyadicRadius]
  have hδnear : 5 * δ < dyadicRadius (evenTower J) := by
    have he : δ = dyadicRadius (evenTower J) * (2 : ℝ)⁻¹ ^ 10 := by
      simp only [δ, N, dyadicRadius, pow_add]
    rw [he]
    norm_num
    linarith only [dyadicRadius_pos (evenTower J)]
  obtain ⟨z, hz, hdim, hdef⟩ := planar_ball_bounded_deficiency c N
  have h0 := (euclidean_coordinate_dist_le z c 0).trans_lt (Metric.mem_ball.mp hz)
  have h1 := (euclidean_coordinate_dist_le z c 1).trans_lt (Metric.mem_ball.mp hz)
  simp only [c, lineParameters_zero, lineParameters_one, Real.dist_eq] at h0 h1
  let a := z 0
  let b := z 1
  have ha : 16 < a := by
    dsimp [a]
    linarith only [(abs_lt.mp h0).1, hδ]
  have ha' : a < 16 + 1 / 128 := by
    dsimp [a]
    linarith only [(abs_lt.mp h0).2, hδsmall]
  have hb : 10 < b := by
    dsimp [b]
    linarith only [(abs_lt.mp h1).1, hδ]
  have hb' : b < 10 + 1 / 128 := by
    dsimp [b]
    linarith only [(abs_lt.mp h1).2, hδsmall]
  have hpair : lineParameters a b = z := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [a, b]
  have hcDist : dist (lineParameters 16 10) c ≤ 4 * δ := by
    apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 4 * δ)).mp
    dsimp only [c]
    rw [lineParameters_dist_sq]
    nlinarith only [sq_nonneg δ]
  have hnear : dist (rationalEuclideanPoint ![(16 : ℚ), 10]) (lineParameters a b) <
      dyadicRadius (evenTower J) := by
    rw [cheap_parameter_center, hpair]
    have hzc : dist c z < δ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz
    have ht := dist_triangle (lineParameters 16 10) c z
    linarith only [ht, hcDist, hzc, hδnear]
  have hqual (j : ℕ) :
      (stullReferencePrecisionNat 2 ∅ (lineParameters a b) (evenTower (j + 1)) : ℝ) ≤
        (2 + ((2 : ℝ) ^ (j + 1))⁻¹) * (evenTower (j + 1) : ℝ) := by
    by_cases hj : J ≤ j
    · have hu := hupper a b ha ha' hb hb' (evenTower (j + 1))
      have ho := hJ j hj
      linarith only [hu, ho]
    · have hj' : j + 1 ≤ J := by omega
      have hrad := dyadicRadius_antitone (evenTower_mono.monotone hj')
      have hthree := stullReferencePrecisionNat_le_three_line ∅
        (lineParameters a b) (evenTower (j + 1)) (hnear.trans_le hrad)
      have hcost :
          (stullReferencePrecisionNat 2 ∅ (lineParameters a b) (evenTower (j + 1)) : ℝ) ≤ 3 :=
        by exact_mod_cast hthree
      have hm : (2 : ℝ) ≤ (evenTower (j + 1) : ℝ) := by
        exact_mod_cast evenTower_two_le (j + 1)
      have hp : 0 ≤ ((2 : ℝ) ^ (j + 1))⁻¹ * (evenTower (j + 1) : ℝ) := by positivity
      linarith only [hcost, hm, hp]
  have hsched : IsStullFirstHittingSchedule a b evenTower := by
    refine ⟨rfl, ?_⟩
    intro j
    refine ⟨⟨(evenTower_succ j).ge, hqual j⟩, ?_⟩
    intro r hr
    exact (evenTower_succ j).le.trans hr.1
  obtain ⟨d, hd⟩ := exists_stullReferencePrecisionNat_comparison 2 ∅
  let C : ℝ := 2 * (N : ℝ) + 2 + (d : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨a, b, evenTower, C, ha, ha', hb, hb', ?_,
    hsched, rfl, by norm_num [evenTower], evenTower_succ, evenTower_even, hC, ?_⟩
  · rw [hpair]
    exact hdim
  · intro r
    rw [hpair]
    have hlow :
        2 * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) +
            2 * (N : ℝ) + 2 := by exact_mod_cast hdef r
    have hcomp :
        (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) ≤
          (stullReferencePrecisionNat 2 ∅ z r : ℝ) + d :=
      by exact_mod_cast (hd z r).2
    have hmargin := mul_nonneg hC (capLogScale_nonneg r)
    dsimp only [C] at hmargin ⊢
    linarith only [hlow, hcomp, hmargin]

end

end Kolmogorov.PointToSet
