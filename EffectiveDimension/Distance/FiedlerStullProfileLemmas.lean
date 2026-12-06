/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionShort
import EffectiveDimension.Distance.PinnedIntervals
import EffectiveDimension.Projections.RadialPairBound

/-!
# Fiedler–Stull (arXiv:2309.11701), Lemma 19, Observation 24, and Lemma 41

Admissible partitions and crossings of the continuous precision profile.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Lemma 19, with `r ≤ C t` and at most `2C` pieces. An admissible chain
may start at any nonnegative real endpoint. -/
theorem fiedlerStull2309_lemma19 {f : ℝ → ℝ} (hf : Continuous f)
    (C : ℕ) {a b r t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r)
    (ht : 0 ≤ t) (hspan : r ≤ (C : ℝ) * t) :
    ∃ n ≤ 2 * C, Nonempty (Chain (Admissible f t) a b n) :=
  lemma18_strong hf ht C hab (by linarith)

/-- The intermediate value argument for Observation 24. -/
private theorem crossing_of_endpoints {f : ℝ → ℝ} (hf : Continuous f)
    {b d D : ℝ} (hb : 0 < b) (hD : 1 < D) (hstart : f 0 < f b - d / D * b) :
    ∃ t ∈ Ioo (0 : ℝ) b,
      f t = f b + (D - 1) / D * (d * b - (d + 1) * t) - d * (b - t) := by
  let g (t : ℝ) := f t - (f b + (D - 1) / D * (d * b - (d + 1) * t) - d * (b - t))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have h0 : g 0 < 0 := by
    have heq : f b + (D - 1) / D * (d * b - (d + 1) * 0) - d * (b - 0) =
        f b - d / D * b := by
      field_simp
      ring
    dsimp only [g]
    linarith only [hstart, heq]
  have h1 : 0 < g b := by
    have heq : g b = (D - 1) / D * b := by dsimp only [g]; ring
    rw [heq]
    exact mul_pos (div_pos (by linarith) (by linarith)) hb
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hb.le hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 0) (g b) from ⟨h0.le, h1.le⟩)
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact h0.ne heq
  have htb : t < b := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    exact h1.ne' heq
  exact ⟨t, ⟨ht0, htb⟩, sub_eq_zero.mp heq⟩

/-- Observation 24 for the continuous piecewise-linear interpolation of
`K^A_s(y)`. The threshold depends on the lower dimension of `y`, and can be
chosen before `d` and `D`. -/
theorem fiedlerStull2309_observation24 (A : Set ℕ) (y : PlanePoint) {dy : ℝ}
    (hdy : 1 < dy)
    (hdim : ENNReal.ofReal dy ≤ (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ∃ C : ℝ, ∀ b d D : ℝ, C < b → d ≤ D → 1 < D →
      let f := rinterpolate (pinnedDistancePrecisionProfile A y)
      ∃ t ∈ Ioo (0 : ℝ) b,
        f t = f b + (D - 1) / D * (d * b - (d + 1) * t) - d * (b - t) := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let γ := (dy - 1) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  obtain ⟨N, hN⟩ := dim_lower_eventually A y (show 0 ≤ dy by linarith) hdim γ hγ
  refine ⟨max ((N : ℝ) + 1) ((F 0 + 1 + γ) / γ), ?_⟩
  intro b d D hb hdD hD
  have hbN : (N : ℝ) + 1 < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb0 : 0 < b := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNb : N ≤ ⌊b⌋₊ := Nat.le_floor (by linarith)
  have hfloor : b - 1 ≤ (⌊b⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one b]
  have hmono : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  have hlow : (dy - γ) * (⌊b⌋₊ : ℝ) ≤ F ⌊b⌋₊ := hN _ hNb
  have hφ : F ⌊b⌋₊ ≤ f b := floor_le_rinterpolate hmono hb0.le
  have hC := (div_lt_iff₀ hγ).mp (lt_of_le_of_lt (le_max_right _ _) hb)
  have hDy : dy - γ = 1 + γ := by dsimp only [γ]; ring
  have h1 := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 1 + γ by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    ((div_le_one (show 0 < D by linarith)).mpr hdD) hb0.le
  rw [hDy] at hlow
  have hs : f 0 < f b - d / D * b := by
    have hf0 : f 0 = F 0 := by simpa only [Nat.cast_zero] using rinterpolate_natCast F 0
    rw [hf0]
    nlinarith only [h1, h2, hC, hlow, hφ]
  exact crossing_of_endpoints (continuous_rinterpolate F) hb0 hD hs

/-- Lemma 41. A teal interval with the green endpoint equality has its lower
endpoint above a fixed fraction of the upper one. The endpoint equality may be
relaxed to the teal endpoint inequality `f b - b ≤ f a - a`. -/
theorem fiedlerStull2309_lemma41 {f : ℝ → ℝ} {a b dy ε : ℝ}
    (hf : MonotoneOn f (Ici 0)) (ha : 0 ≤ a) (hb : 0 < b) (hdy : 1 < dy)
    (hdy₂ : dy ≤ 2) (hε : 0 < ε) (hεdy : ε < (dy - 1) / 2)
    (hgreen : f b - b ≤ f a - a)
    (hprofile : ∀ s > (dy - 1) / 8 * b, (dy - ε) * s ≤ f s ∧ f s ≤ (2 + ε) * s) :
    a ≥ (dy - 1 - ε) / (3 + ε) * b ∧
      (dy - 1 - ε) / (3 + ε) * b ≥ (dy - 1) / 8 * b := by
  have hgap : 0 < dy - 1 := sub_pos.mpr hdy
  have hε₂ : ε < 1 / 2 := by linarith
  have hblow : (dy - ε) * b ≤ f b :=
    (hprofile b (by nlinarith [mul_nonneg (show 0 ≤ 2 - dy by linarith) hb.le])).1
  have has : (dy - 1) / 8 * b < a := by
    by_contra! hn
    let u := (dy - 1) / 7 * b
    have hu : (dy - 1) / 8 * b < u := by
      dsimp only [u]
      exact mul_lt_mul_of_pos_right (by linarith) hb
    have huu : 0 ≤ u := ha.trans (hn.trans hu.le)
    have hupper := (hprofile u hu).2
    have hfa := hf ha huu (hn.trans hu.le)
    have hdiff : 0 < ((dy - 1) / 2) * b - (2 + ε) * u := by
      have heq : ((dy - 1) / 2) * b - (2 + ε) * u =
          ((7 / 2 - (2 + ε)) / 7) * ((dy - 1) * b) := by dsimp only [u]; ring
      rw [heq]
      exact mul_pos (div_pos (by linarith) (by norm_num)) (mul_pos hgap hb)
    nlinarith only [hblow, hgreen, hupper, hfa, ha, hdiff,
      mul_pos (sub_pos.mpr hεdy) hb]
  have haw := (hprofile a has).2
  have hden : 0 < 3 + ε := by positivity
  constructor
  · rw [div_mul_eq_mul_div, ge_iff_le, div_le_iff₀ hden]
    nlinarith only [haw, hgreen, hblow, mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha]
  · have hq : (dy - 1) / 8 ≤ (dy - 1 - ε) / (3 + ε) := by
      rw [le_div_iff₀ hden]
      nlinarith only [hεdy, mul_nonneg (sub_nonneg.mpr hε₂.le) hgap.le, hgap.le]
    exact mul_le_mul_of_nonneg_right hq hb.le

/-- Rounding up a nonnegative endpoint charges at most one step in the
monotone affine precision profile. -/
theorem fiedlerStull_ceil_profile_error (F : ℕ → ℝ) (hF : Monotone F) (G : ℝ) (hG : 0 ≤ G)
    (hGrowth : ∀ a b : ℕ, a ≤ b → F b - F a ≤
      2 * ((b : ℝ) - a) + G * Real.logb 2 ((b : ℝ) + 2) + G)
    {u : ℝ} (hu : 0 ≤ u) {r : ℕ} (hr : ⌈u⌉₊ ≤ r) :
    F ⌈u⌉₊ - rinterpolate F u ≤ (G + 2) * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  have hF' := floor_le_rinterpolate hF hu
  have hab : ⌊u⌋₊ ≤ ⌈u⌉₊ := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono (Nat.le_ceil u)
  have hba : ⌈u⌉₊ ≤ ⌊u⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one u).le
  have hgap : (⌈u⌉₊ : ℝ) - (⌊u⌋₊ : ℝ) ≤ 1 := by
    have hc : (⌈u⌉₊ : ℝ) ≤ ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hba
    push_cast at hc
    linarith
  have hlog : Real.logb 2 ((⌈u⌉₊ : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 2)
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith only [hF', hGrowth _ _ hab, hgap, mul_le_mul_of_nonneg_left hlog hG, hL]

end

end Kolmogorov.PointToSet
