/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionPrecision
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Robustness of conditional dimensions under sublinear precision changes

The lower and upper diagonal conditional dimensions of x given y are the liminf and limsup of
the conditional precision complexity at equal precisions r, divided by r. If the condition
precision is replaced by s(r) with |s(r) - r| / r tending to 0, then both the liminf and the
limsup are unchanged. The output precision and the normalizing denominator stay the same.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, Theorem 7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem normalizedLog_tendsto :
    Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    by simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2)
    1 (-2) 1 one_ne_zero).comp hr
  convert h using 1
  funext r
  simp

private theorem normalized_nat_add_le {p q r : ℕ} {E : ℝ}
    (hr : 0 < r) (hE : 0 ≤ E) (h : (p : ℝ) ≤ (q : ℝ) + E) :
    (p : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (q : ℝ≥0∞) / (r : ℝ≥0∞) + ENNReal.ofReal (E / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpq := ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right hr').2 h)
  rw [ENNReal.ofReal_div_of_pos hr', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    add_div, ENNReal.ofReal_add (by positivity) (div_nonneg hE hr'.le),
    ENNReal.ofReal_div_of_pos hr', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hpq
  exact hpq

private theorem condition_pair_header_log_bound (A : Set ℕ) :
    ∃ C : ℝ, ∀ (r a h : ℕ), a ≤ r → h ≤ r →
      (oracleNatComplexity A (Nat.pair a h) : ℝ) ≤
        4 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC⟩ := oracleNatComplexity_log_bound A
  refine ⟨C, fun r a h ha hh => ?_⟩
  have hs : Nat.pair a h + 1 ≤ (r + 2) ^ 2 := by
    have hp := Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq a h)
    exact hp.trans (Nat.pow_le_pow_left (by omega) _)
  have hs' : (Nat.pair a h : ℝ) + 1 ≤ ((r : ℝ) + 2) ^ 2 := by exact_mod_cast hs
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (Nat.pair a h : ℝ) + 1 by positivity) hs'
  rw [Real.logb_pow] at hl
  norm_num at hl
  linarith [hC (Nat.pair a h)]

private theorem natCast_max_sub_min (r s : ℕ) :
    ((max r s - min r s : ℕ) : ℝ) = |(s : ℝ) - r| := by
  by_cases h : r ≤ s
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · have hh : s ≤ r := by omega
    rw [max_eq_left hh, min_eq_right hh, Nat.cast_sub hh, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast hh)

private theorem asymptotic_condition_precision
    (K : ℕ → ℕ → ℕ) (n : ℕ) (A : Set ℕ)
    (hanti : ∀ r a b : ℕ, a ≤ b → K r b ≤ K r a)
    (hstep : ∃ C : ℝ, ∀ r a h : ℕ,
      (K r a : ℝ) ≤ (K r (a + h) : ℝ) + (n : ℝ) * h +
        2 * Real.logb 2 ((h : ℝ) + 1) + (oracleNatComplexity A (Nat.pair a h) : ℝ) + C)
    (s : ℕ → ℕ)
    (hs : Tendsto (fun r : ℕ => |(s r : ℝ) - r| / (r : ℝ)) atTop (𝓝 0)) :
    liminf (fun r : ℕ => (K r r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop =
      liminf (fun r : ℕ => (K r (s r) : ℝ≥0∞) / (r : ℝ≥0∞)) atTop ∧
    limsup (fun r : ℕ => (K r r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop =
      limsup (fun r : ℕ => (K r (s r) : ℝ≥0∞) / (r : ℝ≥0∞)) atTop := by
  obtain ⟨C, hC⟩ := hstep
  obtain ⟨D, hD⟩ := condition_pair_header_log_bound A
  let u : ℕ → ℝ≥0∞ := fun r => (K r r : ℝ≥0∞) / (r : ℝ≥0∞)
  let v : ℕ → ℝ≥0∞ := fun r => (K r (s r) : ℝ≥0∞) / (r : ℝ≥0∞)
  let E : ℕ → ℝ := fun r => (n : ℝ) * |(s r : ℝ) - r| +
    6 * Real.logb 2 ((r : ℝ) + 2) + |C + D|
  let e : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (E r / r)
  have he : Tendsto e atTop (𝓝 0) := by
    have hsum := ((tendsto_const_nhds (x := (n : ℝ))).mul hs).add
      ((tendsto_const_nhds (x := (6 : ℝ))).mul normalizedLog_tendsto)
    have hsum' := hsum.add (tendsto_const_div_atTop_nhds_zero_nat |C + D|)
    simp only [mul_zero, add_zero] at hsum'
    have hE : Tendsto (fun r : ℕ => E r / r) atTop (𝓝 0) := by
      convert hsum' using 1
      funext r
      simp only [E, add_div, mul_div_assoc]
    simpa only [e, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hE
  have hnear := hs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hpos : ∀ᶠ r : ℕ in atTop, 0 < r :=
    eventually_atTop.2 ⟨1, fun r hr => by omega⟩
  have hab : ∀ᶠ r : ℕ in atTop, u r ≤ (v + e) r ∧ v r ≤ (u + e) r := by
    filter_upwards [hnear, hpos] with r hr hrpos
    let a := min r (s r)
    let h := max r (s r) - a
    have hgap : (h : ℝ) = |(s r : ℝ) - r| := natCast_max_sub_min r (s r)
    have hrpos' : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hh : h ≤ r := by
      have ht := (div_lt_iff₀ hrpos').mp hr
      rw [← hgap, one_mul] at ht
      exact_mod_cast ht.le
    have ha : a ≤ r := min_le_left _ _
    have has : a ≤ s r := min_le_right _ _
    have hsum : a + h = max r (s r) := by
      dsimp [h, a]
      omega
    have hmaxr : r ≤ a + h := hsum ▸ le_max_left _ _
    have hmaxs : s r ≤ a + h := hsum ▸ le_max_right _ _
    have hstep' := hC r a h
    have hhead := hD r a h ha hh
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (h : ℝ) + 1 by positivity)
      (show (h : ℝ) + 1 ≤ (r : ℝ) + 2 by
        have hc : (h : ℝ) ≤ r := by exact_mod_cast hh
        linarith)
    have hE : 0 ≤ E r := by
      dsimp [E]
      have hp : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
      positivity
    have hfin : (K r a : ℝ) ≤ (K r (a + h) : ℝ) + E r := by
      dsimp [E]
      rw [hgap] at hstep' hlog
      linarith [le_abs_self (C + D)]
    have hu₁ : (K r r : ℝ) ≤ K r a := by exact_mod_cast hanti r a r ha
    have hu₂ : (K r (a + h) : ℝ) ≤ K r r := by exact_mod_cast hanti r r (a + h) hmaxr
    have hv₁ : (K r (s r) : ℝ) ≤ K r a := by exact_mod_cast hanti r a (s r) has
    have hv₂ : (K r (a + h) : ℝ) ≤ K r (s r) := by
      exact_mod_cast hanti r (s r) (a + h) hmaxs
    exact ⟨normalized_nat_add_le hrpos hE (by linarith),
      normalized_nat_add_le hrpos hE (by linarith)⟩
  have huv := hab.mono fun _ h => h.1
  have hvu := hab.mono fun _ h => h.2
  exact ⟨(liminf_le_liminf huv).trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he v) |>.antisymm
    ((liminf_le_liminf hvu).trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he u)),
    (limsup_le_limsup huv).trans_eq (ENNReal.limsup_add_of_right_tendsto_zero he v) |>.antisymm
    ((limsup_le_limsup hvu).trans_eq (ENNReal.limsup_add_of_right_tendsto_zero he u))⟩

private theorem liminf_nat_succ (f : ℕ → ℝ≥0∞) :
    liminf (fun r => f (r + 1)) atTop = liminf f atTop := by
  unfold liminf
  change limsInf (map (f ∘ fun r : ℕ => r + 1) atTop) = _
  rw [← map_map, map_add_atTop_eq_nat]

private theorem limsup_nat_succ (f : ℕ → ℝ≥0∞) :
    limsup (fun r => f (r + 1)) atTop = limsup f atTop := by
  unfold limsup
  change limsSup (map (f ∘ fun r : ℕ => r + 1) atTop) = _
  rw [← map_map, map_add_atTop_eq_nat]

/-- The lower and upper diagonal conditional dimensions, in positive-scale
indexing. -/
noncomputable def conditionalPrecisionDiagonalDimensions
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ℝ≥0∞ × ℝ≥0∞ :=
  let f := fun r : ℕ =>
    (euclideanConditionPrecisionNat m n A x y (r + 1) (r + 1) : ℝ≥0∞) /
      ((r + 1 : ℕ) : ℝ≥0∞)
  (liminf f atTop, limsup f atTop)

/-- For positive dimensions, the diagonal conditional dimensions are the liminf and limsup
of the normalized conditional precision complexity at equal precisions `r + 1`. -/
theorem conditionalPrecisionDiagonalDimensions_eq
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let u := fun r : ℕ =>
      (conditionalPrecisionComplexityNat m n hm hn A x y (r + 1) (r + 1) : ℝ≥0∞) /
        ((r + 1 : ℕ) : ℝ≥0∞)
    conditionalPrecisionDiagonalDimensions m n A x y = (liminf u atTop, limsup u atTop) :=
  rfl

/-- A sublinear perturbation of the condition precision leaves both
diagonal conditional dimensions unchanged. The output precision and
normalizing denominator are unchanged. -/
theorem euclideanConditionalDimensions_sublinear_condition_precision
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (s : ℕ → ℕ)
    (hs : Tendsto (fun r : ℕ => |(s r : ℝ) - r| / (r : ℝ)) atTop (𝓝 0)) :
    let v := fun r : ℕ =>
      (euclideanConditionPrecisionNat m n A x y r (s r) : ℝ≥0∞) / (r : ℝ≥0∞)
    (conditionalPrecisionDiagonalDimensions m n A x y).1 = liminf v atTop ∧
    (conditionalPrecisionDiagonalDimensions m n A x y).2 = limsup v atTop := by
  let K := euclideanConditionPrecisionNat m n A x y
  have hanti (r a b : ℕ) (h : a ≤ b) : K r b ≤ K r a :=
    euclideanConditionPrecisionNat_antitone m n A x y r h
  have hstep : ∃ C : ℝ, ∀ r a h : ℕ,
      (K r a : ℝ) ≤ (K r (a + h) : ℝ) + (n : ℝ) * h +
        2 * Real.logb 2 ((h : ℝ) + 1) + (oracleNatComplexity A (Nat.pair a h) : ℝ) + C := by
    obtain ⟨C, hC⟩ := euclideanConditionPrecisionNat_increment m n A
    refine ⟨C, fun r a h => ?_⟩
    simpa only [K, add_comm (1 : ℝ) (h : ℝ)] using (hC x y r a h).2
  obtain ⟨hl, hu⟩ := asymptotic_condition_precision K n A hanti hstep s hs
  dsimp only [conditionalPrecisionDiagonalDimensions]
  exact ⟨(liminf_nat_succ _).trans hl, (limsup_nat_succ _).trans hu⟩

end Kolmogorov.PointToSet
