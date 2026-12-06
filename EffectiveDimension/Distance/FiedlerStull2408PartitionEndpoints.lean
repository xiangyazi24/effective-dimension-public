/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408TealChords
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Distance.ProfilePartitionFloor

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Observation 24 and Lemma 26

The crossing in equation (17) exists for the piecewise-linear precision
profile. At a teal step, the absence of doubling yellow intervals puts
both types of crossing at or below half the right endpoint.
-/

namespace Kolmogorov.PointToSet

open Set
open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal

/-- Observation 24 (lines 969–985): equation (17) has a solution between
zero and every sufficiently large real right endpoint. At fixed slope and
base oracle, the threshold depends only on the target. -/
theorem fiedlerStull2408_observation24 (A : Set ℕ) (y : PlanePoint) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ∃ C : ℕ, ∀ D : ℝ, (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D →
      ∀ b : ℝ, (C : ℝ) < b → ∃ s ∈ Ioo 0 b,
      rinterpolate (pinnedDistancePrecisionProfile A y) s =
        rinterpolate (pinnedDistancePrecisionProfile A y) b -
          σ * (b - s) + fs2408Kappa σ D * (b - 2 * s) := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  obtain ⟨q, hσq, hq⟩ := exists_between hdim
  have hqt : q ≠ ⊤ := ne_top_of_lt hq
  let d := q.toReal
  have hdq : ENNReal.ofReal d = q := ENNReal.ofReal_toReal hqt
  have hσd : σ < d := (ENNReal.ofReal_lt_ofReal_iff'.mp (show
      ENNReal.ofReal σ < ENNReal.ofReal d by rw [hdq]; exact hσq)).1
  have hd0 : 0 ≤ d := hσ.le.trans hσd.le
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    (b := d) (hdq.symm ▸ hq)
  have hstrip (n : ℕ) : d * (n : ℝ) - d * N ≤ F n := by
    by_cases hn : N ≤ n
    · have hD := hN n hn
      change d * (n : ℝ) ≤ F n at hD
      linarith only [hD, mul_nonneg hd0 (Nat.cast_nonneg (α := ℝ) N)]
    · have hn' : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hn' hd0)).trans
        (Nat.cast_nonneg (α := ℝ) _)
  obtain ⟨C, hC⟩ := exists_nat_gt ((f 0 + d * N) / (d - σ))
  refine ⟨C, fun D hDim b hb => ?_⟩
  let κ := fs2408Kappa σ D
  have hκ : 0 < κ := (fs2408_kappa_bounds hσ hσ1 (fs2408_sigma_lt_D hdim hDim)).1
  have hb0 : 0 < b := (Nat.cast_nonneg (α := ℝ) C).trans_lt hb
  have hf := continuous_rinterpolate F
  have hL : d * b - d * N ≤ f b := by
    simpa only [sub_eq_add_neg] using
      rinterpolate_affine_le (F := F) (m := d) (c := -(d * N))
        (fun n => by simpa only [sub_eq_add_neg] using hstrip n) hb0.le
  have hGrowth : f 0 < f b - σ * b := by
    have hCb := hC.trans hb
    have hGap := (div_lt_iff₀ (sub_pos.mpr hσd)).mp hCb
    nlinarith only [hL, hGap]
  let g : ℝ → ℝ := fun s => f s - σ * s + 2 * κ * s
  let H : ℝ := f b - σ * b + κ * b
  have hg : Continuous g := (hf.sub (continuous_id.const_mul σ)).add
    (continuous_id.const_mul (2 * κ))
  have hκb := mul_pos hκ hb0
  have h0 : g 0 < H := by dsimp only [g, H]; linarith only [hGrowth, hκb]
  have h1 : H < g b := by dsimp only [g, H]; linarith only [hκb]
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hb0.le hg.continuousOn
    (show H ∈ Icc (g 0) (g b) from ⟨h0.le, h1.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, ?_⟩
  · intro h
    rw [← h] at heq
    exact h0.ne heq
  · intro h
    rw [h] at heq
    exact h1.ne heq.symm
  · change g s = H at heq
    dsimp only [g, H] at heq
    change f s = f b - σ * (b - s) + κ * (b - 2 * s)
    linarith only [heq]

/-- Lemma 26 (lines 1007–1021): if no positive doubling interval ending
at `b` is yellow, every solution of equation (17) below `b` is at most
`b/2`. Every nonterminal solution of the slope-`σ` chord equation lies
strictly below `b/2`. In particular their maximum in (18) is at most `b/2`. -/
theorem fiedlerStull2408_lemma26 {f : ℝ → ℝ} (hf : Continuous f)
    {σ κ b : ℝ} (hκ : 0 < κ)
    (hNoYellow : ∀ a : ℝ, b / 2 ≤ a → a < b →
      ¬ (∀ s ∈ Icc a b, σ * (s - a) ≤ f s - f a))
    {u v : ℝ} (hu : u < b) (hv : v < b)
    (hCross : f u = f b - σ * (b - u) + κ * (b - 2 * u))
    (hChord : f v = f b - σ * (b - v)) :
    max u v ≤ b / 2 := by
  let g : ℝ → ℝ := fun s => f s - σ * s
  have hg : Continuous g := hf.sub (continuous_id.const_mul σ)
  have hStrict (a : ℝ) (ha : b / 2 ≤ a) (hab : a < b) :
      g b < g a := by
    by_contra! h
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨a, le_rfl, hab.le⟩ hg.continuousOn
    have hYellow (v : ℝ) (hv : a ≤ v) (hvb : v < b)
        (hmin' : ∀ s ∈ Icc a b, g v ≤ g s) : False := by
      apply hNoYellow v (ha.trans hv) hvb
      intro s hs
      have hs' := hmin' s ⟨hv.trans hs.1, hs.2⟩
      dsimp only [g] at hs'
      linarith only [hs']
    rcases lt_or_eq_of_le hm.2 with hm' | rfl
    · exact hYellow m hm.1 hm' (fun s hs => hmin hs)
    · exact hYellow a le_rfl hab (fun s hs => h.trans (hmin hs))
  apply max_le
  · by_contra! h
    have hgu := hStrict u h.le hu
    have hprod : 0 < κ * (2 * u - b) := mul_pos hκ (by linarith only [h])
    dsimp only [g] at hgu
    nlinarith only [hgu, hprod, hCross]
  · by_contra! h
    have hgv := hStrict v h.le hv
    dsimp only [g] at hgv
    linarith only [hgv, hChord]

end Kolmogorov.PointToSet
