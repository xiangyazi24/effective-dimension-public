/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric precision scales for complementary information

The construction uses the integer scales floor((1 + δ)^j), with 0 < δ < 1.
The first gap is empty, the scales cover every positive precision,
and their gaps eventually grow. The number of stages before precision
r is logarithmic, so a quadratic stage error is sublinear in r.

Reference: N. Lutz, *Fractal Intersections and Products via
Algorithmic Dimension*, Section 6, proof of Lemmas 11 and 12.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology

noncomputable section

/-- The floor-geometric scale in the complementary-block construction.
N. Lutz, Section 6, construction preceding Lemma 11. -/
def complementaryScale (δ : ℝ) (j : ℕ) : ℕ :=
  ⌊(1 + δ) ^ j⌋₊

/-- The first complementary scale is one, independently of the ratio.
N. Lutz, Section 6, construction preceding Lemma 11. -/
@[simp] theorem complementaryScale_zero (δ : ℝ) :
    complementaryScale δ 0 = 1 := by
  simp [complementaryScale]

/-- The first successor scale is also one when 0 < δ < 1.
N. Lutz, Section 6, the possibly empty initial block. -/
theorem complementaryScale_one (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    complementaryScale δ 1 = 1 := by
  change ⌊(1 + δ) ^ 1⌋₊ = 1
  rw [pow_one]
  apply (Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ 1 + δ)).2
  constructor <;> norm_num <;> linarith only [hδ0, hδ1]

/-- The initial interval of the complementary scale schedule may have
length zero; N. Lutz, Section 6, block-boundary convention. -/
theorem complementaryScale_initial_gap (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    complementaryScale δ 1 - complementaryScale δ 0 = 0 := by
  rw [complementaryScale_one δ hδ0 hδ1, complementaryScale_zero]

/-- Every geometric precision scale is at least one.
N. Lutz, Section 6, construction preceding Lemma 11. -/
theorem complementaryScale_positive (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    1 ≤ complementaryScale δ j := by
  change 1 ≤ ⌊(1 + δ) ^ j⌋₊
  apply (Nat.one_le_floor_iff _).2
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + δ)

/-- Floor-geometric precision scales are nondecreasing.
N. Lutz, Section 6, construction preceding Lemma 11. -/
theorem complementaryScale_monotone (δ : ℝ) (hδ : 0 < δ) :
    Monotone (complementaryScale δ) := by
  intro j k hjk
  exact Nat.floor_mono
    (pow_right_mono₀ (by linarith : (1 : ℝ) ≤ 1 + δ) hjk)

/-- A floor-geometric scale differs from its real exponential by less than
one. N. Lutz, Section 6, discretized scale estimates. -/
theorem complementaryScale_floor_bounds (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    (complementaryScale δ j : ℝ) ≤ (1 + δ) ^ j ∧
      (1 + δ) ^ j < (complementaryScale δ j : ℝ) + 1 := by
  constructor
  · exact Nat.floor_le (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) j)
  · exact Nat.lt_floor_add_one ((1 + δ) ^ j)

/-- Floor-geometric scales tend to infinity.
N. Lutz, Section 6, the unbounded stage schedule. -/
theorem complementaryScale_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (complementaryScale δ) atTop atTop := by
  exact (tendsto_nat_floor_atTop (α := ℝ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt
      (by linarith : (1 : ℝ) < 1 + δ))

/-- The next scale has at most geometric growth and a uniform additive
floor error. N. Lutz, Section 6, interpolation in Lemma 11. -/
theorem complementaryScale_step_upper (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    (complementaryScale δ (j + 1) : ℝ) ≤
      (1 + δ) * (complementaryScale δ j : ℝ) + (1 + δ) := by
  have hnow := (complementaryScale_floor_bounds δ hδ j).2
  have hnext := (complementaryScale_floor_bounds δ hδ (j + 1)).1
  have hb : 0 ≤ (1 + δ : ℝ) := by linarith only [hδ]
  calc
    (complementaryScale δ (j + 1) : ℝ) ≤
        (1 + δ) ^ j * (1 + δ) := by
          simpa only [pow_succ] using hnext
    _ ≤ ((complementaryScale δ j : ℝ) + 1) * (1 + δ) :=
      mul_le_mul_of_nonneg_right hnow.le hb
    _ = (1 + δ) * (complementaryScale δ j : ℝ) + (1 + δ) := by
      ring

/-- Even after taking floors, a geometric step gains essentially
δ times its preceding exponential scale.
N. Lutz, Section 6, growing-block requirement. -/
theorem complementaryScale_gap_lower (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    δ * (1 + δ) ^ j <
      (complementaryScale δ (j + 1) : ℝ) -
        (complementaryScale δ j : ℝ) + 1 := by
  have hnow := (complementaryScale_floor_bounds δ hδ j).1
  have hnext := (complementaryScale_floor_bounds δ hδ (j + 1)).2
  rw [pow_succ] at hnext
  nlinarith only [hnow, hnext]

/-- Eventually each individual geometric block has at least any
prescribed finite length. N. Lutz, Section 6, growing blocks. -/
theorem complementaryScale_gaps_eventually_large
    (δ : ℝ) (hδ : 0 < δ) (K : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      complementaryScale δ j + K ≤ complementaryScale δ (j + 1) := by
  have hb : (1 : ℝ) < 1 + δ := by linarith only [hδ]
  have hgrowth :
      Tendsto (fun j : ℕ => δ * (1 + δ) ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop hδ
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hgrowth.eventually_ge_atTop ((K : ℝ) + 2))
  refine ⟨J, ?_⟩
  intro j hj
  have hlarge : (K : ℝ) + 2 ≤ δ * (1 + δ) ^ j := hJ j hj
  have hgap := complementaryScale_gap_lower δ hδ j
  have hreal :
      (complementaryScale δ j : ℝ) + (K : ℝ) <
        (complementaryScale δ (j + 1) : ℝ) := by
    linarith only [hlarge, hgap]
  exact_mod_cast hreal.le

/-- The natural-number lengths of successive complementary blocks
tend to infinity. N. Lutz, Section 6, growing-block requirement. -/
theorem complementaryScale_gap_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j : ℕ =>
      complementaryScale δ (j + 1) - complementaryScale δ j)
        atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro K
  obtain ⟨J, hJ⟩ :=
    complementaryScale_gaps_eventually_large δ hδ K
  filter_upwards [eventually_ge_atTop J] with j hj
  have h := hJ j hj
  omega

/-- Only finitely many blocks may be empty: eventually every stage
strictly increases the precision.
N. Lutz, Section 6, construction preceding Lemma 11. -/
theorem complementaryScale_eventually_strict
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      complementaryScale δ j < complementaryScale δ (j + 1) := by
  obtain ⟨J, hJ⟩ :=
    complementaryScale_gaps_eventually_large δ hδ 1
  refine ⟨J, ?_⟩
  intro j hj
  have h := hJ j hj
  omega

/-- Every positive integer precision lies in a stage interval, with
a strict upper endpoint. N. Lutz, Section 6, all-precision
interpolation in Lemma 11. -/
theorem complementaryScale_interval_cover_positive
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ j : ℕ,
      complementaryScale δ j ≤ r ∧
        r < complementaryScale δ (j + 1) := by
  have htop := complementaryScale_tendsto δ hδ
  obtain ⟨k, hk⟩ := (htop.eventually_ge_atTop (r + 1)).exists
  have hex : ∃ k : ℕ, r < complementaryScale δ k :=
    ⟨k, by omega⟩
  let m : ℕ := Nat.find hex
  have hm : r < complementaryScale δ m := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra hn
    have hz : m = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, complementaryScale_zero] at hm
    omega
  have hpred : complementaryScale δ (m - 1) ≤ r := by
    have hlt : m - 1 < m := by omega
    exact Nat.le_of_not_gt (Nat.find_min hex hlt)
  refine ⟨m - 1, hpred, ?_⟩
  have heq : m - 1 + 1 = m := by omega
  simpa only [heq] using hm

/-- The stage intervals cover all natural precisions except the
distinguished precision zero; this exception is forced by r₀ = 1.
N. Lutz, Section 6, initialization of the complementary construction. -/
theorem complementaryScale_interval_cover_nat
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ) :
    r = 0 ∨
      ∃ j : ℕ,
        complementaryScale δ j ≤ r ∧
          r < complementaryScale δ (j + 1) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · exact Or.inl rfl
  · exact Or.inr (complementaryScale_interval_cover_positive δ hδ r hr)

/-- A precision inside a stage bounds its next endpoint by a fixed
geometric multiple, including the floor error.
N. Lutz, Section 6, interpolation in Lemma 11. -/
theorem complementaryScale_stage_upper
    (δ : ℝ) (hδ : 0 < δ) {j r : ℕ}
    (hjr : complementaryScale δ j ≤ r) :
    (complementaryScale δ (j + 1) : ℝ) ≤
      (1 + δ) * (r : ℝ) + (1 + δ) := by
  have hreal : (complementaryScale δ j : ℝ) ≤ (r : ℝ) :=
    by exact_mod_cast hjr
  have hmul := mul_le_mul_of_nonneg_left hreal
    (by linarith only [hδ] : (0 : ℝ) ≤ 1 + δ)
  exact (complementaryScale_step_upper δ hδ j).trans
    (add_le_add hmul le_rfl)

/-- One positive constant controls all stage indices before any given
precision: j ≤ Cδ log₂(r + 2) whenever rⱼ ≤ r.
N. Lutz, Section 6, the stage bound in Lemma 12. -/
theorem complementaryScale_stage_log_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j r : ℕ),
      complementaryScale δ j ≤ r →
      (j : ℝ) ≤ C * Real.logb 2 ((r : ℝ) + 2) := by
  let ell : ℝ := Real.logb 2 (1 + δ)
  have hell : 0 < ell := by
    dsimp only [ell]
    apply Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    linarith only [hδ]
  refine ⟨ell⁻¹, inv_nonneg.mpr hell.le, ?_⟩
  intro j r hjr
  have hfloor := (complementaryScale_floor_bounds δ hδ j).2
  have hcast : (complementaryScale δ j : ℝ) ≤ (r : ℝ) :=
    by exact_mod_cast hjr
  have hp : (1 + δ) ^ j ≤ (r : ℝ) + 2 := by
    linarith only [hfloor, hcast]
  have hlog :
      Real.logb 2 ((1 + δ) ^ j) ≤
        Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by linarith only [hδ] : (0 : ℝ) < 1 + δ) j) hp
  have hlogPow :
      (j : ℝ) * ell ≤ Real.logb 2 ((r : ℝ) + 2) := by
    simpa only [Real.logb_pow, ell] using hlog
  have hdiv :
      (j : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) / ell :=
    (le_div_iff₀ hell).2 (by simpa only [mul_comm] using hlogPow)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

private theorem complementaryScale_log_square_div_tendsto (C : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 /
        ((r : ℝ) + 2)) atTop (𝓝 0) := by
  have htop : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have htwo :
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 2))
        atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 0 2 one_ne_zero).comp htop
    simpa only [Function.comp_def, one_mul, add_zero] using h
  have hone :
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 0 1 one_ne_zero).comp htop
    simpa only [Function.comp_def, one_mul, add_zero, pow_one] using h
  have hzero :
      Tendsto (fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 2))
        atTop (𝓝 0) :=
    Tendsto.const_div_atTop htop 1
  have hsum :
      Tendsto (fun r : ℕ =>
        C ^ 2 * (Real.logb 2 ((r : ℝ) + 2) ^ 2 /
          ((r : ℝ) + 2)) +
        (2 * C) * (Real.logb 2 ((r : ℝ) + 2) /
          ((r : ℝ) + 2)) +
        1 / ((r : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, add_zero] using
      ((htwo.const_mul (C ^ 2)).add
        (hone.const_mul (2 * C))).add hzero
  have heq :
      (fun r : ℕ =>
        (C * Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 /
          ((r : ℝ) + 2)) =
      (fun r : ℕ =>
        C ^ 2 * (Real.logb 2 ((r : ℝ) + 2) ^ 2 /
          ((r : ℝ) + 2)) +
        (2 * C) * (Real.logb 2 ((r : ℝ) + 2) /
          ((r : ℝ) + 2)) +
        1 / ((r : ℝ) + 2)) := by
    funext r
    have hden : (r : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [heq]
  exact hsum

/-- A single quadratic-stage error is o(r) uniformly over every stage
whose left endpoint is at most the precision r.
N. Lutz, Section 6, the O(j²) error in Lemma 12. -/
theorem complementaryScale_quadratic_uniform_sublinear
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ (r j : ℕ), R ≤ r →
        complementaryScale δ j ≤ r →
        (((j + 1 : ℕ) : ℝ) ^ 2) ≤ ε * (r : ℝ) := by
  obtain ⟨C, hC, hstage⟩ :=
    complementaryScale_stage_log_bound δ hδ
  have hlim := complementaryScale_log_square_div_tendsto C
  intro ε hε
  have hεthird : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds hεthird))
  refine ⟨max N 1, ?_⟩
  intro r j hr hjr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  have hrone : 1 ≤ r := (le_max_right N 1).trans hr
  have hroneR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrone
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hroneR]
  have hright :
      0 ≤ C * Real.logb 2 ((r : ℝ) + 2) + 1 := by
    exact add_nonneg (mul_nonneg hC hL) (by norm_num)
  have hjstep :
      (j : ℝ) + 1 ≤
        C * Real.logb 2 ((r : ℝ) + 2) + 1 := by
    linarith only [hstage j r hjr]
  have hsq :
      ((j : ℝ) + 1) ^ 2 ≤
        (C * Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 :=
    (sq_le_sq₀ (by positivity) hright).2 hjstep
  have hsmall :
      (C * Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 <
        (ε / 3) * ((r : ℝ) + 2) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 2)).1
      (hN r hrN)
  have hthree : (r : ℝ) + 2 ≤ 3 * (r : ℝ) := by
    linarith only [hroneR]
  have hscaled :=
    mul_le_mul_of_nonneg_left hthree (by positivity : 0 ≤ ε / 3)
  have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]
  nlinarith only [hsq, hsmall, hscaled]

/-- At the geometric stage endpoints the quadratic accumulated
block error divided by the precision tends to zero.
N. Lutz, Section 6, Lemma 12, accumulated stage error. -/
theorem complementaryScale_quadratic_tendsto
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j : ℕ =>
      (((j + 1 : ℕ) : ℝ) ^ 2) /
        (complementaryScale δ j : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hstage⟩ :=
    complementaryScale_stage_log_bound δ hδ
  have hmajor :
      Tendsto (fun j : ℕ =>
        3 * ((C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1) ^ 2 /
          ((complementaryScale δ j : ℝ) + 2))) atTop (𝓝 0) := by
    have h := (complementaryScale_log_square_div_tendsto C).comp
      (complementaryScale_tendsto δ hδ)
    simpa only [Function.comp_def, mul_zero] using h.const_mul 3
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) hmajor
  have hjpos : 1 ≤ complementaryScale δ j :=
    complementaryScale_positive δ hδ j
  have hjreal : (1 : ℝ) ≤ (complementaryScale δ j : ℝ) :=
    by exact_mod_cast hjpos
  have hL :
      0 ≤ Real.logb 2 ((complementaryScale δ j : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hjreal]
  have hright :
      0 ≤ C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1 := by
    exact add_nonneg (mul_nonneg hC hL) (by norm_num)
  have hbound :=
    hstage j (complementaryScale δ j) le_rfl
  have hstep :
      (j : ℝ) + 1 ≤
        C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1 := by
    linarith only [hbound]
  have hsq :
      (((j + 1 : ℕ) : ℝ) ^ 2) ≤
        (C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1) ^ 2 := by
    have hh := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
      hright).2 hstep
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hthree :
      (complementaryScale δ j : ℝ) + 2 ≤
        3 * (complementaryScale δ j : ℝ) := by
    linarith only [hjreal]
  have hproduct :=
    mul_le_mul_of_nonneg_left hthree
      (sq_nonneg
        (C * Real.logb 2 ((complementaryScale δ j : ℝ) + 2) + 1))
  have hden₁ : (0 : ℝ) < (complementaryScale δ j : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hjreal
  have hden₂ : (0 : ℝ) <
      (complementaryScale δ j : ℝ) + 2 := by positivity
  calc
    (((j + 1 : ℕ) : ℝ) ^ 2) /
          (complementaryScale δ j : ℝ) ≤
        (C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1) ^ 2 /
          (complementaryScale δ j : ℝ) :=
            div_le_div_of_nonneg_right hsq hden₁.le
    _ ≤
        (3 * (C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1) ^ 2) /
            ((complementaryScale δ j : ℝ) + 2) := by
          apply (div_le_div_iff₀ hden₁ hden₂).2
          nlinarith only [hproduct]
    _ = 3 * ((C * Real.logb 2
          ((complementaryScale δ j : ℝ) + 2) + 1) ^ 2 /
            ((complementaryScale δ j : ℝ) + 2)) := by
          ring

end

end Kolmogorov.PointToSet
