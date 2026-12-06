/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionScaleSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Indexed high-dimensional scale schedules

Rational upper dyadic approximants permit a single decreasing sequence
of positive copied fractions to approach an arbitrary target in [0,1).
The pre-existing sparse good-scale selection at copying fraction 1/2
provides the stage precisions; independent floor estimates give the
indexed copy-cut geometry and one-stage lookahead.

Reference: Stull (2022), Section 5; Stull (2025), Sections 5.2–5.3.
-/

namespace Kolmogorov.PointToSet

open Filter Topology
open scoped ENNReal

private theorem indexed_nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

private theorem indexed_floor_double (x : ℝ) (hx : 0 ≤ x) :
    Nat.floor (2 * x) + 1 ≤ 2 * (Nat.floor x + 1) := by
  have htwice : 0 ≤ 2 * x := by positivity
  have hleft : ((Nat.floor (2 * x) : ℕ) : ℝ) ≤ 2 * x :=
    Nat.floor_le htwice
  have hright : x < (Nat.floor x : ℝ) + 1 :=
    Nat.lt_floor_add_one x
  have hreal :
      ((Nat.floor (2 * x) : ℕ) : ℝ) <
        ((2 * (Nat.floor x + 1) : ℕ) : ℝ) := by
    push_cast
    linarith only [hleft, hright]
  have hnat : Nat.floor (2 * x) <
      2 * (Nat.floor x + 1) := by
    exact_mod_cast hreal
  omega

/-- A dyadic rational strictly above the target rate.
Stull (2022), Section 5.2, stage precision parameters. -/
noncomputable def highDimensionUpperDyadicRate
    (s : ℝ) (base j : ℕ) : ℚ :=
  let D : ℕ := 2 ^ (base + j)
  ((Nat.floor ((D : ℝ) * s) + 1 : ℕ) : ℚ) / (D : ℚ)

/-- Positive rational copying fractions approaching any target
strictly below one. Stull (2022), Section 5.2. -/
noncomputable def highDimensionIndexedRate
    (s : ℝ) (base j : ℕ) : ℚ :=
  max (highDimensionUpperDyadicRate s base j)
    ((1 : ℚ) / ((j : ℚ) + 2))

/-- Fresh-region information tolerance.
Stull (2022), Lemma 19, rationalized precision slack. -/
def highDimensionFreshTolerance (j : ℕ) : ℚ :=
  1 / (64 * ((j : ℚ) + 2) ^ 2)

/-- Copied-stage crossing tolerance; its predecessor is small
against the following fresh-region tolerance.
Stull (2022), Lemma 15, finite crossing. -/
def highDimensionCopyTolerance (j : ℕ) : ℚ :=
  highDimensionFreshTolerance (j + 1) / 256

private theorem indexed_upper_dyadic_cast
    (s : ℝ) (base j : ℕ) :
    (highDimensionUpperDyadicRate s base j : ℝ) =
      ((Nat.floor ((2 : ℝ) ^ (base + j) * s) : ℝ) + 1) /
        (2 : ℝ) ^ (base + j) := by
  simp [highDimensionUpperDyadicRate]

private theorem indexed_upper_dyadic_bounds
    (s : ℝ) (hs : 0 ≤ s) (base j : ℕ) :
    s < (highDimensionUpperDyadicRate s base j : ℝ) ∧
    (highDimensionUpperDyadicRate s base j : ℝ) ≤
      s + ((2 : ℝ) ^ (base + j))⁻¹ := by
  have hD : 0 < (2 : ℝ) ^ (base + j) := by positivity
  have hfloor0 : 0 ≤ (2 : ℝ) ^ (base + j) * s :=
    mul_nonneg hD.le hs
  have hlow :=
    Nat.floor_le hfloor0
  have hhigh :=
    Nat.lt_floor_add_one ((2 : ℝ) ^ (base + j) * s)
  rw [indexed_upper_dyadic_cast]
  constructor
  · apply (lt_div_iff₀ hD).mpr
    nlinarith only [hhigh]
  · apply (div_le_iff₀ hD).mpr
    have hne : (2 : ℝ) ^ (base + j) ≠ 0 := ne_of_gt hD
    have heq :
        (s + ((2 : ℝ) ^ (base + j))⁻¹) *
            (2 : ℝ) ^ (base + j) =
          s * (2 : ℝ) ^ (base + j) + 1 := by
      field_simp [hne]
    rw [heq]
    nlinarith only [hlow]

private theorem indexed_upper_dyadic_antitone
    (s : ℝ) (hs : 0 ≤ s) (base j : ℕ) :
    highDimensionUpperDyadicRate s base (j + 1) ≤
      highDimensionUpperDyadicRate s base j := by
  let D : ℕ := 2 ^ (base + j)
  let x : ℝ := (D : ℝ) * s
  have hD : 0 < D := by dsimp only [D]; positivity
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg D) hs
  have hfloor := indexed_floor_double x hx
  have hfloorRat :
      ((Nat.floor (2 * x) + 1 : ℕ) : ℚ) ≤
        2 * (((Nat.floor x + 1 : ℕ) : ℚ)) := by
    exact_mod_cast hfloor
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have htwicePos : (0 : ℚ) < ((2 * D : ℕ) : ℚ) := by positivity
  have hratio :
      (((Nat.floor (2 * x) + 1 : ℕ) : ℚ) /
        ((2 * D : ℕ) : ℚ)) ≤
      (((Nat.floor x + 1 : ℕ) : ℚ) / (D : ℚ)) := by
    apply (div_le_div_iff₀ htwicePos hDpos).mpr
    have hm :=
      mul_le_mul_of_nonneg_right hfloorRat hDpos.le
    convert hm using 1; push_cast; ring
  have hden : 2 ^ (base + (j + 1)) = 2 * D := by
    dsimp only [D]
    rw [show base + (j + 1) = (base + j) + 1 by omega, pow_succ]
    ring
  have harg :
      ((2 ^ (base + (j + 1)) : ℕ) : ℝ) * s = 2 * x := by
    rw [hden]
    dsimp only [x]
    push_cast
    ring
  have hnew :
      highDimensionUpperDyadicRate s base (j + 1) =
        (((Nat.floor (2 * x) + 1 : ℕ) : ℚ) /
          ((2 * D : ℕ) : ℚ)) := by
    unfold highDimensionUpperDyadicRate
    dsimp only
    rw [harg, hden]
  have hold :
      highDimensionUpperDyadicRate s base j =
        (((Nat.floor x + 1 : ℕ) : ℚ) / (D : ℚ)) := by
    rfl
  rw [hnew, hold]
  exact hratio

private theorem indexed_upper_dyadic_tendsto
    (s : ℝ) (hs : 0 ≤ s) (base : ℕ) :
    Tendsto (fun j : ℕ =>
      (highDimensionUpperDyadicRate s base j : ℝ))
      atTop (nhds s) := by
  have hpow :
      Tendsto (fun j : ℕ => ((2 : ℝ) ^ (base + j))⁻¹)
        atTop (nhds 0) := by
    have ht :
        Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j)
          atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    have h := ht.const_mul (((2 : ℝ)⁻¹) ^ base)
    have hh :
        Tendsto (fun j : ℕ =>
          ((2 : ℝ)⁻¹) ^ base * ((2 : ℝ)⁻¹) ^ j)
          atTop (nhds 0) := by
      simpa only [mul_zero] using h
    convert hh using 1
    funext j
    simp only [pow_add, mul_inv_rev, inv_pow]
    ring
  have hupper :
      Tendsto (fun j : ℕ =>
        s + ((2 : ℝ) ^ (base + j))⁻¹)
        atTop (nhds s) := by
    simpa only [add_zero] using hpow.const_add s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper
  · exact fun j =>
      (indexed_upper_dyadic_bounds s hs base j).1.le
  · exact fun j =>
      (indexed_upper_dyadic_bounds s hs base j).2

private theorem indexed_rate_limits
    (s : ℝ) (hs : 0 ≤ s) (base : ℕ) :
    Tendsto (fun j : ℕ => (highDimensionIndexedRate s base j : ℝ))
      atTop (nhds s) := by
  have hupper :=
    indexed_upper_dyadic_tendsto s hs base
  have hden :
      Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hbelow :
      Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2))
        atTop (nhds 0) :=
    Tendsto.const_div_atTop hden 1
  have hmax := hupper.max hbelow
  have hsmax : max s (0 : ℝ) = s := max_eq_left hs
  simpa [highDimensionIndexedRate, hsmax] using hmax

private theorem indexed_rate_antitone
    (s : ℝ) (hs : 0 ≤ s) (base j : ℕ) :
    highDimensionIndexedRate s base (j + 1) ≤
      highDimensionIndexedRate s base j := by
  have hfirst := indexed_upper_dyadic_antitone s hs base j
  have hsecond :
      (1 : ℚ) / (((j + 1 : ℕ) : ℚ) + 2) ≤
        (1 : ℚ) / ((j : ℚ) + 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    norm_num
  exact max_le_max hfirst hsecond

private theorem indexed_fresh_tendsto :
    Tendsto (fun j : ℕ =>
      (highDimensionFreshTolerance j : ℝ))
      atTop (nhds 0) := by
  have hden :
      Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hrec :
      Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2))
        atTop (nhds 0) :=
    Tendsto.const_div_atTop hden 1
  have h := (hrec.pow 2).const_mul (1 / 64 : ℝ)
  have hcast (j : ℕ) :
      (highDimensionFreshTolerance j : ℝ) =
        (1 / 64 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 2)) ^ 2 := by
    simp only [highDimensionFreshTolerance, Rat.cast_div, Rat.cast_one,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast]
    have hden : ((j : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    (h.congr' (Eventually.of_forall (fun j => (hcast j).symm)))

private theorem indexed_copy_tendsto :
    Tendsto (fun j : ℕ =>
      (highDimensionCopyTolerance j : ℝ))
      atTop (nhds 0) := by
  have hsucc : Tendsto (fun j : ℕ => j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have h := (indexed_fresh_tendsto.comp hsucc).const_mul (1 / 256 : ℝ)
  simpa [highDimensionCopyTolerance, div_eq_mul_inv, mul_comm] using h

/-- The rational stage fractions decrease to the desired real
rate, remain positive, and exceed one over the stage index.
Stull (2022), Section 5.2, sparse construction. -/
def IsIndexedCopyProfile
    (s : ℝ) (rate gamma tau : ℕ → ℚ) : Prop :=
  (∀ j, 0 < rate j ∧ rate j < 1) ∧
  (∀ j, rate (j + 1) ≤ rate j) ∧
  Tendsto (fun j => (rate j : ℝ)) atTop (nhds s) ∧
  (∀ j : ℕ, (1 : ℚ) / ((j : ℚ) + 2) ≤ rate j) ∧
  (∀ j, 0 < gamma j ∧ gamma j ≤ rate j / 16) ∧
  (∀ j, 0 < tau j ∧ tau j ≤ gamma (j + 1) / 256) ∧
  Tendsto (fun j => (gamma j : ℝ)) atTop (nhds 0) ∧
  Tendsto (fun j => (tau j : ℝ)) atTop (nhds 0)

/-- Every target below one has an explicitly described rational
stage profile. Stull (2022), Section 5.2. -/
theorem exists_highDimensionIndexedRate
    (s : ℝ) (hs : 0 ≤ s ∧ s < 1) :
    ∃ base : ℕ, 2 ≤ base ∧
      (2 : ℝ) ^ base * (1 - s) > 2 ∧
      IsIndexedCopyProfile s
        (highDimensionIndexedRate s base)
        highDimensionFreshTolerance
        highDimensionCopyTolerance := by
  have hgap : 0 < 1 - s := sub_pos.mpr hs.2
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - s))
  have hpow : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast indexed_nat_lt_two_pow N
  have hlarge : 2 < (2 : ℝ) ^ N * (1 - s) := by
    have hh := (div_lt_iff₀ hgap).mp (hN.trans hpow)
    nlinarith only [hh]
  let base : ℕ := N + 2
  have hbase : 2 ≤ base := by dsimp only [base]; omega
  have hbaseGap : 2 < (2 : ℝ) ^ base * (1 - s) := by
    dsimp only [base]
    rw [pow_add]
    norm_num
    nlinarith only [hlarge, hgap]
  refine ⟨base, hbase, hbaseGap, ?_⟩
  have hpos (j : ℕ) :
      0 < highDimensionIndexedRate s base j ∧
        highDimensionIndexedRate s base j < 1 := by
    have hq := indexed_upper_dyadic_bounds s hs.1 base j
    have hDpos : 0 < (2 : ℝ) ^ (base + j) := by positivity
    have hDge : (2 : ℝ) ^ base ≤ (2 : ℝ) ^ (base + j) := by
      calc
        (2 : ℝ) ^ base = (2 : ℝ) ^ base * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ base * (2 : ℝ) ^ j := by
          apply mul_le_mul_of_nonneg_left
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          positivity
        _ = (2 : ℝ) ^ (base + j) := (pow_add _ _ _).symm
    have hgapScaled :=
      mul_le_mul_of_nonneg_right hDge hgap.le
    have hmargin : 1 <
        (2 : ℝ) ^ (base + j) * (1 - s) := by
      linarith only [hgapScaled, hbaseGap]
    have hsmall :
        ((2 : ℝ) ^ (base + j))⁻¹ < 1 - s := by
      have hh : (1 : ℝ) / (2 : ℝ) ^ (base + j) < 1 - s :=
        (div_lt_iff₀ hDpos).mpr (by nlinarith only [hmargin])
      simpa only [one_div] using hh
    have hqUpper : highDimensionUpperDyadicRate s base j < 1 := by
      have hh : (highDimensionUpperDyadicRate s base j : ℝ) < 1 := by
        linarith only [hq.2, hsmall]
      exact_mod_cast hh
    have hVpos : 0 < (1 : ℚ) / ((j : ℚ) + 2) := by positivity
    have hVlt : (1 : ℚ) / ((j : ℚ) + 2) < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have hnat : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      linarith only [hnat]
    constructor
    · exact lt_of_lt_of_le hVpos (le_max_right _ _)
    · exact max_lt hqUpper hVlt
  have hrateLower (j : ℕ) :
      (1 : ℚ) / ((j : ℚ) + 2) ≤
        highDimensionIndexedRate s base j :=
    le_max_right _ _
  have hgamma (j : ℕ) :
      0 < highDimensionFreshTolerance j ∧
        highDimensionFreshTolerance j ≤
          highDimensionIndexedRate s base j / 16 := by
    let t : ℚ := (j : ℚ) + 2
    have ht : 0 < t := by dsimp only [t]; positivity
    have htone : 1 ≤ t := by
      dsimp only [t]
      have hj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      linarith only [hj]
    have hsmall :
        (1 : ℚ) / (64 * t ^ 2) ≤ (1 / t) / 16 := by
      have hquad : t ≤ t ^ 2 := by
        have hmul : 0 ≤ t * (t - 1) :=
          mul_nonneg ht.le (sub_nonneg.mpr htone)
        nlinarith only [hmul]
      have hid : ((1 : ℚ) / t) / 16 = 1 / (16 * t) := by
        field_simp [ne_of_gt ht]
      rw [hid]
      apply (div_le_div_iff₀
        (by positivity : (0 : ℚ) < 64 * t ^ 2)
        (by positivity : (0 : ℚ) < 16 * t)).mpr
      nlinarith only [hquad]
    have hr := hrateLower j
    have hrate :
        (1 / t) / 16 ≤
          highDimensionIndexedRate s base j / 16 := by
      have hh := div_le_div_of_nonneg_right
        (by simpa only [t] using hr) (by norm_num : (0 : ℚ) ≤ 16)
      exact hh
    constructor
    · dsimp only [highDimensionFreshTolerance]
      positivity
    · simpa only [highDimensionFreshTolerance, t] using
        hsmall.trans hrate
  have htau (j : ℕ) :
      0 < highDimensionCopyTolerance j ∧
        highDimensionCopyTolerance j ≤
          highDimensionFreshTolerance (j + 1) / 256 := by
    have hg := (hgamma (j + 1)).1
    exact ⟨by dsimp only [highDimensionCopyTolerance]; positivity, le_rfl⟩
  exact ⟨hpos, indexed_rate_antitone s hs.1 base,
    indexed_rate_limits s hs.1 base, hrateLower,
    hgamma, htau, indexed_fresh_tendsto, indexed_copy_tendsto⟩

/-- The variable copy cut is the integer floor of the rational
stage fraction multiplied by the stage precision.
Stull (2022), Section 5.2, binary blocks. -/
noncomputable def highDimensionIndexedCut
    (rate : ℕ → ℚ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.floor ((rate j : ℝ) * (h j : ℝ))

private theorem indexed_square_le_two_pow (n : ℕ) (hn : 4 ≤ n) :
    n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hm : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
      rw [pow_succ]
      nlinarith only [hm, ih, hn]

private theorem indexed_stage_quadratic_succ (n : ℕ) :
    4 * (n + 3) ^ 2 ≤ 2 ^ (n + 11) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hpoly : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
        nlinarith only [Nat.zero_le n]
      change 4 * (n + 4) ^ 2 ≤ 2 ^ (n + 12)
      rw [show n + 12 = (n + 11) + 1 by omega, pow_succ]
      calc
        4 * (n + 4) ^ 2 ≤ 2 * (4 * (n + 3) ^ 2) := by
          nlinarith only [hpoly]
        _ ≤ 2 * 2 ^ (n + 11) :=
          Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 11) * 2 := by ring

private theorem indexed_stage_quadratic (j : ℕ) :
    4 * (j + 2) ^ 2 ≤ 2 ^ (j + 10) := by
  cases j with
  | zero => norm_num
  | succ j =>
      change 4 * (j + 3) ^ 2 ≤ 2 ^ (j + 11)
      exact indexed_stage_quadratic_succ j

private theorem indexed_cut_bounds
    (j H : ℕ) (q : ℚ)
    (hq : 0 < q ∧ q < 1)
    (hmin : (1 : ℚ) / ((j : ℚ) + 2) ≤ q)
    (hH : 2 ^ (j + 10) ≤ H) :
    0 < Nat.floor ((q : ℝ) * (H : ℝ)) ∧
      Nat.floor ((q : ℝ) * (H : ℝ)) < H ∧
      H ≤ (Nat.floor ((q : ℝ) * (H : ℝ))) ^ 2 := by
  let S : ℕ := Nat.floor ((q : ℝ) * (H : ℝ))
  have hHquad : 4 * (j + 2) ^ 2 ≤ H :=
    (indexed_stage_quadratic j).trans hH
  have hHpos : 0 < H := by
    have hpow : 0 < 2 ^ (j + 10) := by positivity
    exact hpow.trans_le hH
  have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
  have hqlt : (q : ℝ) < 1 := by exact_mod_cast hq.2
  have htpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have htlarge : (2 : ℝ) ≤ (j : ℝ) + 2 := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith only [hj]
  have hminReal :
      (1 : ℝ) / ((j : ℝ) + 2) ≤ (q : ℝ) := by
    have hc :
        (((1 : ℚ) / ((j : ℚ) + 2) : ℚ) : ℝ) ≤ (q : ℝ) :=
      Rat.cast_le.mpr hmin
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast] using hc
  have hfracle :
      (H : ℝ) / ((j : ℝ) + 2) ≤ (q : ℝ) * (H : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hminReal hHreal.le
    have heq :
        ((1 : ℝ) / ((j : ℝ) + 2)) * (H : ℝ) =
          (H : ℝ) / ((j : ℝ) + 2) := by ring
    simpa only [heq] using hh
  have hfloorNear :
      (q : ℝ) * (H : ℝ) < (S : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have hHquadReal :
      4 * ((j : ℝ) + 2) ^ 2 ≤ (H : ℝ) := by
    exact_mod_cast hHquad
  have hfour :
      4 * ((j : ℝ) + 2) ≤
        (H : ℝ) / ((j : ℝ) + 2) := by
    apply (le_div_iff₀ htpos).mpr
    nlinarith only [hHquadReal]
  have hSbigReal : 2 * ((j : ℝ) + 2) ≤ (S : ℝ) := by
    linarith only [hfour, hfracle, hfloorNear, htlarge]
  have hSbig : 2 * (j + 2) ≤ S := by exact_mod_cast hSbigReal
  have hSpos : 0 < S := by omega
  have hSbelow : S < H := by
    have hFloorLow : (S : ℝ) ≤ (q : ℝ) * (H : ℝ) :=
      Nat.floor_le (mul_nonneg hqpos.le hHreal.le)
    have hmul := mul_lt_mul_of_pos_right hqlt hHreal
    have hreal : (S : ℝ) < (H : ℝ) := by
      have hm : (q : ℝ) * (H : ℝ) < (H : ℝ) := by
        simpa only [one_mul] using hmul
      exact hFloorLow.trans_lt hm
    exact_mod_cast hreal
  have hBoundR :
      (H : ℝ) < ((S : ℝ) + 1) * ((j : ℝ) + 2) := by
    have hh := (div_lt_iff₀ htpos).mp
      (hfracle.trans_lt hfloorNear)
    nlinarith only [hh]
  have hBound : H < (S + 1) * (j + 2) := by
    exact_mod_cast hBoundR
  have hProd : 2 * (j + 2) * S ≤ S * S := by
    have hh := Nat.mul_le_mul_right S hSbig
    nlinarith only [hh]
  have hOne : 1 ≤ S := by omega
  have hOther : (j + 2) ≤ (j + 2) * S := by
    simpa only [mul_one] using
      (Nat.mul_le_mul_left (j + 2) hOne)
  have hSquare : (S + 1) * (j + 2) ≤ S * S := by
    nlinarith only [hProd, hOther]
  have hHSquare : H ≤ S ^ 2 := by
    have hh : H ≤ S * S := (Nat.le_of_lt hBound).trans hSquare
    nlinarith only [hh]
  change 0 < S ∧ S < H ∧ H ≤ S ^ 2
  exact ⟨hSpos, hSbelow, hHSquare⟩

private theorem indexed_cut_next_separated
    (j H Hnext : ℕ) (qNext : ℚ)
    (hH : 2 ^ (j + 10) ≤ H)
    (hgrowth : 2 ^ H ≤ Hnext)
    (hmin : (1 : ℚ) / ((j : ℚ) + 3) ≤ qNext) :
    H < Nat.floor ((qNext : ℝ) * (Hnext : ℝ)) := by
  have hLarge : j + 4 ≤ H := by
    have hpoly := indexed_stage_quadratic j
    have hnat : j + 4 ≤ 4 * (j + 2) ^ 2 := by
      nlinarith only [Nat.zero_le j]
    exact (hnat.trans hpoly).trans hH
  have hSquare : H * H ≤ 2 ^ H :=
    indexed_square_le_two_pow H (by omega)
  have hFactor : j + 3 ≤ H - 1 := by omega
  have hFactorScaled :=
    Nat.mul_le_mul_right H hFactor
  have hLeft : j + 3 ≤ H := by omega
  have hPoly : (j + 3) * (H + 1) ≤ H * H := by
    nlinarith only [hFactorScaled, hLeft, hLarge]
  have hNextNat :
      (j + 3) * (H + 1) ≤ Hnext :=
    hPoly.trans (hSquare.trans hgrowth)
  have hNextReal :
      ((j : ℝ) + 3) * ((H : ℝ) + 1) ≤ (Hnext : ℝ) := by
    exact_mod_cast hNextNat
  have hrate :
      (1 : ℝ) / ((j : ℝ) + 3) ≤ (qNext : ℝ) := by
    have hc :
        (((1 : ℚ) / ((j : ℚ) + 3) : ℚ) : ℝ) ≤ (qNext : ℝ) :=
      Rat.cast_le.mpr hmin
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast] using hc
  have hden : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hRealCut :
      ((H : ℝ) + 1) ≤ (qNext : ℝ) * (Hnext : ℝ) := by
    have hdiv :
        ((H : ℝ) + 1) ≤
          (Hnext : ℝ) / ((j : ℝ) + 3) :=
      (le_div_iff₀ hden).mpr (by nlinarith only [hNextReal])
    have hm :=
      mul_le_mul_of_nonneg_right hrate
        (Nat.cast_nonneg Hnext : (0 : ℝ) ≤ (Hnext : ℝ))
    have hprod :
        (Hnext : ℝ) / ((j : ℝ) + 3) ≤
          (qNext : ℝ) * (Hnext : ℝ) := by
      convert hm using 1; ring
    exact hdiv.trans hprod
  have hfloor :
      H + 1 ≤ Nat.floor ((qNext : ℝ) * (Hnext : ℝ)) := by
    apply Nat.le_floor
    simpa only [Nat.cast_add, Nat.cast_one] using hRealCut
  exact Nat.lt_of_succ_le hfloor

/-- A higher-dimensional good-scale schedule with variable
cuts and one-stage lookahead for fresh-region constants.
Stull (2022), Sections 5.2–5.3. -/
def IsIndexedHighDimensionScaleSchedule
    (a b d : ℝ) (rate : ℕ → ℚ)
    (copyNeed freshNeed h : ℕ → ℕ) : Prop :=
  IsHighDimensionScaleSchedule a b d (1 / 2)
    (fun j => max (copyNeed j)
      (max (freshNeed (j + 1)) (2 ^ (j + 10)))) h ∧
  (∀ j, 0 < highDimensionIndexedCut rate h j ∧
    highDimensionIndexedCut rate h j < h j ∧
    h j < highDimensionIndexedCut rate h (j + 1)) ∧
  (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2)

/-- Arbitrarily large good scales may be selected by the compiled
fixed-half generator; their variable cuts are then separated.
The required threshold for the next fresh stage is already met
by the previous stage. Stull (2022), Section 5.2. -/
theorem exists_indexedHighDimensionScaleSchedule
    (a b d s : ℝ)
    (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (copyNeed freshNeed : ℕ → ℕ) :
    ∃ h : ℕ → ℕ,
      IsIndexedHighDimensionScaleSchedule
        a b d rate copyNeed freshNeed h := by
  let threshold : ℕ → ℕ := fun j =>
    max (copyNeed j) (max (freshNeed (j + 1)) (2 ^ (j + 10)))
  obtain ⟨h, hSchedule⟩ :=
    exists_highDimensionScaleSchedule a b d (1 / 2)
      hd hDim (by constructor <;> norm_num) threshold
  have hBase (j : ℕ) : 2 ^ (j + 10) ≤ h j := by
    have ht : 2 ^ (j + 10) ≤ threshold j := by
      dsimp only [threshold]
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact ht.trans (hSchedule.2.2.2.1 j)
  have hCopy (j : ℕ) :
      0 < highDimensionIndexedCut rate h j ∧
        highDimensionIndexedCut rate h j < h j ∧
        h j < highDimensionIndexedCut rate h (j + 1) := by
    have hrate := hProfile.1 j
    have hmin := hProfile.2.2.2.1 j
    have hcur :=
      indexed_cut_bounds j (h j) (rate j) hrate hmin (hBase j)
    have hnextMin :
        (1 : ℚ) / ((j : ℚ) + 3) ≤ rate (j + 1) := by
      have hm := hProfile.2.2.2.1 (j + 1)
      have he : ((j + 1 : ℕ) : ℚ) + 2 = (j : ℚ) + 3 := by
        push_cast
        ring
      rw [he] at hm
      exact hm
    have hnext :=
      indexed_cut_next_separated j (h j) (h (j + 1)) (rate (j + 1))
        (hBase j) (hSchedule.2.2.1 j) hnextMin
    exact ⟨hcur.1, hcur.2.1, hnext⟩
  have hSquare (j : ℕ) :
      h j ≤ (highDimensionIndexedCut rate h j) ^ 2 :=
    (indexed_cut_bounds j (h j) (rate j)
      (hProfile.1 j) (hProfile.2.2.2.1 j) (hBase j)).2.2
  exact ⟨h, hSchedule, hCopy, hSquare⟩

/-- The previous stage has reached the threshold needed to
estimate information on the following fresh interval.
Stull (2022), Lemma 19, lookahead bookkeeping. -/
theorem indexedHighDimension_lookahead
    (a b d : ℝ) (rate : ℕ → ℚ)
    (copyNeed freshNeed h : ℕ → ℕ)
    (hStage : IsIndexedHighDimensionScaleSchedule
      a b d rate copyNeed freshNeed h) (j : ℕ) :
    freshNeed (j + 1) ≤ h j := by
  have hh := hStage.1.2.2.2.1 j
  exact (le_max_left _ _).trans
    ((le_max_right _ _).trans hh)

end Kolmogorov.PointToSet
