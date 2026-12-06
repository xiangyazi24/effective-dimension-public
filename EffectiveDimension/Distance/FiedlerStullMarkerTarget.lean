/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma28Saturated

/-!
# Marker-stage targets

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

A point `y` is a marker-stage target for the oracle `A` when its precision profile satisfies the
per-stage profile contract of the nested marker construction for every late stage, and every
sufficiently good condition has a short description of the fine centre of the stage. The
construction `exists_limit_contract` produces such a point for every oracle.

For a marker-stage target we prove, for every dimension parameter `d` in `[1.41, 2]` and with the
upper dimension parameter `2`:

* the lower dimension is at least `1.41` and the upper dimension is `2`;
* there are infinitely many actual selected teal intervals `[a, b]` of the interpolated profile
  whose mixed conditional complexity `K_{b, ⌈a⌉}(y | y)` is strictly smaller than `b - a`.
-/

namespace Kolmogorov.PointToSet

open Set Kolmogorov Filter
open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- A marker-stage target for the oracle `A`: the conclusion of the nested marker construction
for the point `y`. Fiedler–Stull (2309.11701), Lemma 28, strict saturation. -/
def MarkerStageTarget (A : Set ℕ) (y : PlanePoint) : Prop :=
  ∃ (L κ e e' lam : ℕ → ℕ) (N₀ : ℕ),
    (∀ n, N₀ ≤ n → ProfileContractStage (limitProfile A y) (L n) (stageScale (n + 1))
      (stageCeiling (L (n - 1))) (e n) (e' n) (κ n) (lam n)) ∧
    (∀ n, N₀ ≤ n → ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius (L n) →
      ∃ r : ℕ, dist ((euclideanPresentation 2).ι r) y < dyadicRadius (stageCeiling (L n)) ∧
        oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
          (euclideanCanonicalIndex 2 q) ≤ 2 * stageWidth (L n) + e n)

/-- Every oracle has a marker-stage target. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem exists_markerStageTarget (A : Set ℕ) : ∃ y : PlanePoint, MarkerStageTarget A y := by
  obtain ⟨y, L, κ, e, e', lam, N₀, h1, h2⟩ := exists_limit_contract A
  exact ⟨y, L, κ, e, e', lam, N₀, h1, h2⟩

/-- The scale of stage `n + 1` is the square of the scale of stage `n`. -/
theorem stageScale_succ_eq_mul (n : ℕ) : stageScale (n + 1) = stageScale n * stageScale n := by
  unfold stageScale
  rw [← pow_add]
  congr 1
  rw [show n + 1 + 10 = (n + 10) + 1 by ring, pow_succ]
  ring

namespace MarkerStageTarget

variable {A : Set ℕ} {y : PlanePoint}

/-- A marker-stage target has lower dimension at least `1.41`. Fiedler–Stull (2309.11701),
Lemma 28. -/
theorem lowerDimension (h : MarkerStageTarget A y) :
    ENNReal.ofReal (141 / 100) ≤ (staticPointDimensions (euclideanPresentation 2) A y).1 := by
  obtain ⟨L, κ, e, e', lam, N₀, hst, -⟩ := h
  obtain ⟨N2, hN2⟩ := profileContract_lower_bound (limitProfile A y) (limitProfile_mono A y) L
    (fun n => stageScale (n + 1)) e e' κ lam N₀ hst
  apply lowerDimension_of_precisionDyadic_eventually_ge
  filter_upwards [eventually_ge_atTop N2] with r hr
  have h1 := hN2 r hr
  have h2 : (141 : ℝ) * r ≤ 100 * (limitProfile A y r : ℝ) := by exact_mod_cast h1
  change 141 / 100 * (r : ℝ) ≤ (limitProfile A y r : ℝ)
  linarith

/-- A marker-stage target has upper dimension two. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem upperDimension (h : MarkerStageTarget A y) :
    (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal 2 := by
  refine le_antisymm ?_ ?_
  · have := euclidean_upper_relative_dimension_le_ambient 2 A y
    simpa using this
  obtain ⟨L, κ, e, e', lam, N₀, hst, -⟩ := h
  apply upperDimension_of_precisionDyadic_frequently_ge
  intro ε hε
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N₀ + N + 1 ≤ n ∧ 9 / ε ≤ n :=
    ⟨N₀ + N + 1 + ⌈9 / ε⌉₊, by omega, by
      have := Nat.le_ceil (9 / ε)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N₀, Nat.cast_nonneg (α := ℝ) N]⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : N₀ ≤ k := by omega
  have hprev := hst k hk
  have hcur := hst (k + 1) (by omega)
  have hsc : (k + 1) ≤ stageScale (k + 1) := by
    have h1 := stageScale_ge_pow (k + 1)
    have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmk := hprev.marker_lower
  have hceil := ProfileContractStage.stageCeiling_bounds (L k)
  have hfill := hcur.filler (stageScale (k + 1 + 1)) (by
      have := hcur.previous_small
      omega) le_rfl
  have hsm := hcur.slack_small
  have hps := hcur.previous_small
  simp only [Nat.add_sub_cancel] at hcur hsm hps hfill
  refine ⟨stageScale (k + 1 + 1), ?_, ?_⟩
  · have h2 := stageScale_succ_eq_mul (k + 1)
    nlinarith
  · have hm := stageScale_succ_eq_mul (k + 1)
    set s := stageScale (k + 1) with hs
    set m := stageScale (k + 1 + 1) with hmdef
    set p := stageCeiling (L k) with hp
    have hp3 : p ≤ 3 * s := by omega
    have hFm : 2 * m ≤ limitProfile A y m + 3 * p := by omega
    have hFmR : (2 * m : ℝ) ≤ (limitProfile A y m : ℝ) + 3 * p := by exact_mod_cast hFm
    have hp3R : (p : ℝ) ≤ 3 * s := by exact_mod_cast hp3
    have hsR : (9 : ℝ) ≤ ε * s := by
      have hn' : (9 : ℝ) / ε ≤ ((k + 1 : ℕ) : ℝ) := hn.2
      have hsR' : ((k + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hsc
      rw [div_le_iff₀ hε] at hn'
      have := mul_le_mul_of_nonneg_left hsR' hε.le
      linarith
    have hmR : (m : ℝ) = s * s := by exact_mod_cast hm
    change (2 - ε) * (m : ℝ) ≤ (limitProfile A y m : ℝ)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have e1 : ε * (m : ℝ) = ε * (s * s) := by rw [hmR]
    nlinarith [mul_le_mul_of_nonneg_right hsR hs0, e1, hFmR, hp3R]

/-- Fiedler–Stull (2309.11701), Lemma 28, strict saturation: a marker-stage target has, beyond
every bound `R`, an actual selected teal interval `[a, b]` of the interpolated profile, for every
dimension parameter `d` in `[1.41, 2]` and upper parameter `2`, whose mixed conditional complexity
is strictly smaller than `b - a`. -/
theorem selected_violation (h : MarkerStageTarget A y) {d : ℝ} (hd1 : 141 / 100 ≤ d)
    (hd2 : d ≤ 2) (R : ℝ) :
    ∃ (a : ℝ) (b : ℕ), R ≤ b ∧
      FS2309SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y)) d 2 a b ∧
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y b ⌈a⌉₊ : ℝ) <
        (b : ℝ) - a := by
  obtain ⟨L, κ, e, e', lam, N₀, hst, hcond⟩ := h
  have hmono : Monotone (limitProfile A y) := limitProfile_mono A y
  obtain ⟨N1, hN1⟩ := profileContract_saturated (limitProfile A y) hmono L
    (fun n => stageScale (n + 1)) e e' κ lam N₀ hst
  let n : ℕ := max (max N₀ N1) (⌈R⌉₊ + 1)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnR : ⌈R⌉₊ + 1 ≤ n := le_max_right _ _
  have hs := hN1 n hn1
  obtain ⟨a, b, hMa, haM, hb2, hbk, hbeq, hsel⟩ :=
    fs2309_saturated_crossing_of_stage (limitProfile A y) hmono hd1 hd2 hs
  have hcs := hst n hn0
  have hLn : n < L n := by
    have h1 := hcs.marker_upper
    have h2 : 2 ^ (n + 1 + 10) ≤ stageScale (n + 1) := stageScale_ge_pow (n + 1)
    have h3 : n < 2 ^ n := Nat.lt_two_pow_self
    have h4 : 2 ^ n ≤ 2 ^ (n + 1 + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hL1 : 1 ≤ L n := by omega
  have hRb : R ≤ (b : ℝ) := by
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : (⌈R⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈R⌉₊ ≤ n)
    have h3 : (n : ℝ) ≤ b := by exact_mod_cast (by omega : n ≤ b)
    linarith
  have hMcast : ((L n - 1 : ℕ) : ℝ) + 1 = (L n : ℝ) := by
    rw [Nat.cast_sub hL1]; push_cast; ring
  have hceila : ⌈a⌉₊ = L n := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · exact hMa
    · have : a < (L n : ℝ) := by rw [← hMcast]; exact haM
      exact this.le
  refine ⟨a, b, hRb, hsel, ?_⟩
  rw [hceila]
  have hK : conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y b
      (L n) ≤ 2 * stageWidth (L n) + e n := by
    apply conditionalPrecisionComplexityNat_le_of
    intro j hj
    obtain ⟨r, hr, hKr⟩ := hcond n hn0 j hj
    refine ⟨r, lt_of_lt_of_le hr (dyadicRadius_anti hbk), hKr⟩
  have hfb := hcs.free_block b (by omega)
  have hmv := hcs.marker_value.1
  have hjump := hcs.jump_large
  have hW := ProfileContractStage.stageWidth_bounds (L n)
  have hmin2 : min (2 * (b - L n)) (2 * stageWidth (L n)) = 2 * stageWidth (L n) :=
    min_eq_right (by omega)
  rw [hmin2] at hfb
  have hbeq' : limitProfile A y b + L n = limitProfile A y (L n - 1) + b + 2 := by
    have : L n - 1 + 1 = L n := by omega
    rw [this] at hbeq
    exact hbeq
  have hbL : lam n + 2 * stageWidth (L n) + L n ≤ b + 2 + e n := by omega
  have hlt : ((2 * stageWidth (L n) + e n : ℕ) : ℝ) < (b : ℝ) - a := by
    have : a < (L n : ℝ) := by rw [← hMcast]; exact haM
    have h2 : 2 * stageWidth (L n) + e n + 3 ≤ b - L n := by omega
    have h3 : ((2 * stageWidth (L n) + e n + 3 : ℕ) : ℝ) ≤ (b : ℝ) - (L n : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      rw [Nat.cast_sub (by omega)] at this
      exact this
    push_cast at h3 ⊢
    linarith
  have : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y b
        (L n) : ℝ) ≤ ((2 * stageWidth (L n) + e n : ℕ) : ℝ) := by exact_mod_cast hK
  linarith

end MarkerStageTarget

end

end Kolmogorov.PointToSet
