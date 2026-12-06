/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLimitContract
import EffectiveDimension.Distance.FiedlerStullTealSaturation
import EffectiveDimension.Projections.OptimalHausdorffProductRates
import EffectiveDimension.Euclidean.AlmostEveryFullDimension

/-!
# Lemma 28 of Fiedler–Stull (2309.11701) is false at strict saturation

The printed Lemma 28 asserts, for a point `y` and oracle `A` with `d ≤ dim(y)`,
`Dim(y) ≤ D`, that on every sufficiently late selected teal interval `[a, b]` the mixed
conditional complexity `K_{⌈b⌉,⌈a⌉}(y | y)` is at least `(b - a) · min {1, ρ(d,D) - ε}`.
When `ρ(d, D) - ε ≥ 1` the right-hand side is `b - a`. The nested marker stages produce one
point `y` and infinitely many actual selected teal intervals `[a, b]` with
`K_{⌈b⌉,⌈a⌉}(y | y) < b - a`, even though `dim(y) ≥ 1.41` and `Dim(y) ≤ 2`.
-/

namespace Kolmogorov.PointToSet

open Set Kolmogorov Filter
open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Fiedler–Stull (2309.11701), Lemma 28 as printed in the strict-saturation case
`ρ - ε ≥ 1`: for fixed oracle and point with the dimension hypotheses, on every
sufficiently late selected teal interval the ratio of the mixed conditional complexity
to the interval length is at least `min 1 (ρ - ε)`. -/
def FS2309Lemma28SaturatedPrinted : Prop :=
  ∀ (A : Set ℕ) (y : PlanePoint) {d D : ℝ}, 1 < d → d ≤ D → D ≤ 2 →
    ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1 →
    (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D →
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    let ρ := d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)
    ∀ ε : ℝ, 0 < ε → 1 ≤ ρ - ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b →
      min 1 (ρ - ε) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) / (b - a)

/-- A uniform description of an output centre for every condition bounds the finite
conditional precision complexity. -/
theorem conditionalPrecisionComplexityNat_le_of (A : Set ℕ) (y : PlanePoint) (r s N : ℕ)
    (h : ∀ j : ℕ, dist ((euclideanPresentation 2).ι j) y < dyadicRadius s →
      ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) y < dyadicRadius r ∧
        oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 i)
          (euclideanCanonicalIndex 2 j) ≤ N) :
    conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s ≤ N := by
  unfold conditionalPrecisionComplexityNat
  apply ENat.toNat_le_of_le_natCast
  unfold conditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  obtain ⟨i, hi, hK⟩ := h j hj
  exact iInf_le_of_le i (iInf_le_of_le hi (by exact_mod_cast hK))

/-- Fiedler–Stull (2309.11701), Lemma 28 fails in the strict-saturation case: one oracle and
one point with `dim ≥ 1.41` and `Dim ≤ 2` have infinitely many actual selected teal
intervals on which the mixed conditional complexity is strictly below the interval length,
although the printed bound at `ρ - ε ≥ 1` asserts the ratio is eventually at least one. -/
theorem not_FS2309Lemma28SaturatedPrinted : ¬ FS2309Lemma28SaturatedPrinted := by
  intro hL
  obtain ⟨y, L, κ, e, e', lam, N₀, hst, hcond⟩ := exists_limit_contract (∅ : Set ℕ)
  have hmono : Monotone (limitProfile (∅ : Set ℕ) y) := limitProfile_mono _ _
  obtain ⟨N1, hN1⟩ := profileContract_saturated (limitProfile (∅ : Set ℕ) y) hmono L
    (fun n => stageScale (n + 1)) e e' κ lam N₀ hst
  obtain ⟨N2, hN2⟩ := profileContract_lower_bound (limitProfile (∅ : Set ℕ) y) hmono L
    (fun n => stageScale (n + 1)) e e' κ lam N₀ hst
  have hlo : ENNReal.ofReal (141 / 100) ≤
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1 := by
    apply lowerDimension_of_precisionDyadic_eventually_ge
    filter_upwards [eventually_ge_atTop N2] with r hr
    have h1 := hN2 r hr
    have h2 : (141 : ℝ) * r ≤ 100 * (limitProfile (∅ : Set ℕ) y r : ℝ) := by exact_mod_cast h1
    change 141 / 100 * (r : ℝ) ≤ (limitProfile (∅ : Set ℕ) y r : ℝ)
    linarith
  have hhi : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2 ≤
      ENNReal.ofReal 2 := by
    have := euclidean_upper_relative_dimension_le_ambient 2 (∅ : Set ℕ) y
    simpa using this
  have h' := hL (∅ : Set ℕ) y (d := 141 / 100) (D := 2) (by norm_num) (by norm_num)
    (le_refl _) hlo hhi
  obtain ⟨R, hR⟩ := h' (619 / 43600) (by norm_num) (by norm_num)
  let n : ℕ := max (max N₀ N1) (⌈R⌉₊ + 1)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnR : ⌈R⌉₊ + 1 ≤ n := le_max_right _ _
  have hs := hN1 n hn1
  obtain ⟨a, b, hMa, haM, hb2, hbk, hbeq, hsel⟩ :=
    fs2309_saturated_crossing_of_stage (limitProfile (∅ : Set ℕ) y) hmono
      (d := 141 / 100) (by norm_num) (by norm_num) hs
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
  have hρ : (1 : ℝ) ≤ 141 / 100 * (2 * 2 - 141 / 100 - 1) / (2 ^ 2 + 2 - 2 * (141 / 100) - 1) -
      619 / 43600 := by norm_num
  have hmin : min 1 (141 / 100 * (2 * 2 - 141 / 100 - 1) / (2 ^ 2 + 2 - 2 * (141 / 100) - 1) -
      619 / 43600 : ℝ) = 1 := min_eq_left hρ
  have hratio := hR a b hRb hsel
  rw [hmin] at hratio
  have hceilb : ⌈(b : ℝ)⌉₊ = b := Nat.ceil_natCast b
  have hMcast : ((L n - 1 : ℕ) : ℝ) + 1 = (L n : ℝ) := by
    rw [Nat.cast_sub hL1]; push_cast; ring
  have hceila : ⌈a⌉₊ = L n := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · exact hMa
    · have : a < (L n : ℝ) := by rw [← hMcast]; exact haM
      exact this.le
  rw [hceilb, hceila] at hratio
  have hK : conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) (∅ : Set ℕ) y y b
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
  have hbeq' : limitProfile (∅ : Set ℕ) y b + L n = limitProfile (∅ : Set ℕ) y (L n - 1) + b + 2 := by
    have : L n - 1 + 1 = L n := by omega
    rw [this] at hbeq
    exact hbeq
  have hbL : lam n + 2 * stageWidth (L n) + L n ≤ b + 2 + e n := by omega
  have hpos : (0 : ℝ) < (b : ℝ) - a := by
    have : a < (L n : ℝ) := by rw [← hMcast]; exact haM
    have : (L n : ℝ) ≤ b := by exact_mod_cast (by omega : L n ≤ b)
    linarith
  have hlt : ((2 * stageWidth (L n) + e n : ℕ) : ℝ) < (b : ℝ) - a := by
    have : a < (L n : ℝ) := by rw [← hMcast]; exact haM
    have h1 : lam n + 2 * stageWidth (L n) + L n ≤ b + 2 + e n := hbL
    have h2 : 2 * stageWidth (L n) + e n + 3 ≤ b - L n := by omega
    have h3 : ((2 * stageWidth (L n) + e n + 3 : ℕ) : ℝ) ≤ (b : ℝ) - (L n : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      rw [Nat.cast_sub (by omega)] at this
      exact this
    push_cast at h3 ⊢
    linarith
  have hKr : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) (∅ : Set ℕ) y y b
      (L n) : ℝ) < (b : ℝ) - a := by
    have : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) (∅ : Set ℕ) y y b
        (L n) : ℝ) ≤ ((2 * stageWidth (L n) + e n : ℕ) : ℝ) := by exact_mod_cast hK
    linarith
  have := (div_lt_one hpos).mpr hKr
  linarith

end

end Kolmogorov.PointToSet
