/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLemma28

/-! # OSW Corollary 2.18

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Corollary 2.18: for `0 < σ < s ≤ 1` and `ε > 0` there is
`τ = τ(ε, σ, s) > 0` such that `(s, C)`-Frostman probability measures `μ, ν` on `[0,1)²` at distance `≥ 1/C`,
both of mass `≤ τ` on every `δ`-tube (some `δ > 0`), give `(σ, K, 1 − ε)`-thin tubes for `(μ, ν)` and `(ν, μ)`.

The proof is the paper's: the seed (Proposition 2.4, `osw_seed`) at a smaller `ε̄`, then `N` steps of
Lemma 2.8 (`osw_lemma_28_quant`) on the window `[min β σ, σ]`, each step losing a factor `5` in `ε̄`; the exponent
after `k` steps is `min (σ₀ + kη) σ`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

theorem OSWPairSetting.frostman_left {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C : ℝ}
    (h : OSWPairSetting μ ν X Y s C) : FrostmanBallBound μ s.toNNReal C := by
  refine ⟨by simpa using h.s_pos, by linarith [h.one_le_C], fun z r hr => ?_⟩
  rw [Real.coe_toNNReal _ h.s_pos.le]; exact h.frostμ z r hr

theorem OSWPairSetting.null_left {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C : ℝ}
    (h : OSWPairSetting μ ν X Y s C) : μ oswUnitSqᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 h.subX) h.nullX

/-- **OSW Corollary 2.18.** -/
theorem osw_cor_218 {σ s : ℝ} (hσ : 0 < σ) (hσs : σ < s) (hs1 : s ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (X Y : Set PlanePoint) (C : ℝ), OSWPairSetting μ ν X Y s C →
        ∀ δt : ℝ, 0 < δt →
        (∀ x e : PlanePoint, ‖e‖ = 1 → μ (pinLineTube x e δt) ≤ ENNReal.ofReal τ ∧
          ν (pinLineTube x e δt) ≤ ENNReal.ofReal τ) →
        ∃ K : ℝ, 1 ≤ K ∧ OSWThin μ ν σ K (1 - ε) ∧ OSWThin ν μ σ K (1 - ε) := by
  intro ε hε
  have hs0 : 0 < s := hσ.trans hσs
  have hsN0 : 0 < ((s.toNNReal : ℝ≥0) : ℝ) := by simpa using hs0
  have hsN1 : ((s.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by rw [Real.coe_toNNReal _ hs0.le]; exact hs1
  obtain ⟨c, β, hc, hβ, -, hseed⟩ := osw_seed hsN0 hsN1
  set σ₀ := min β σ with hσ₀def
  have hσ₀ : 0 < σ₀ := lt_min hβ hσ
  have hσ₀σ : σ₀ ≤ σ := min_le_right _ _
  obtain ⟨η, hη, A, B, hA, hB, hL⟩ := osw_lemma_28_quant hσ₀ hσ₀σ hσs hs1
  -- the number of steps
  obtain ⟨N, hN⟩ := exists_nat_ge ((σ - σ₀) / η)
  have hNη : σ - σ₀ ≤ N * η := by rwa [div_le_iff₀ hη] at hN
  set ε₀ := min ε (1 / 10) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 / 10 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  set εb := ε₀ / 5 ^ N with hεbdef
  have hεb : 0 < εb := by positivity
  have hεb1 : εb ≤ 1 := by
    rw [hεbdef, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 5 ^ N := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨c * εb, by positivity, fun μ ν _ _ X Y C hS δt hδt htube => ?_⟩
  -- the seed
  obtain ⟨K₀, hK₀, h₀μν, h₀νμ⟩ := hseed μ ν hS.frostman_left hS.symm.frostman_left hS.null_left
    hS.symm.null_left εb hεb hεb1 δt hδt htube
  -- the iteration
  let ex : ℕ → ℝ := fun k => min (σ₀ + k * η) σ
  have hex0 : ex 0 = σ₀ := by simp [ex, hσ₀σ]
  have hexσ₀ : ∀ k, σ₀ ≤ ex k := fun k => le_min (by
    have : (0 : ℝ) ≤ k * η := by positivity
    linarith) hσ₀σ
  have hexσ : ∀ k, ex k ≤ σ := fun k => min_le_right _ _
  have hstep : ∀ k, ex (k + 1) ≤ ex k + η := by
    intro k
    simp only [ex]
    rcases le_total (σ₀ + k * η) σ with h | h
    · rw [min_eq_left h]; push_cast
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; linarith [min_le_right (σ₀ + ((k + 1 : ℕ) : ℝ) * η) σ]
  have hiter : ∀ k, k ≤ N → ∃ K : ℝ, 1 ≤ K ∧
      OSWThin μ ν (ex k) K (1 - 5 ^ k * εb) ∧ OSWThin ν μ (ex k) K (1 - 5 ^ k * εb) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨max K₀ 1, le_max_right _ _, ?_, ?_⟩
      · rw [hex0, pow_zero, one_mul]
        exact (h₀μν.mono_K (le_max_left _ _)).mono_t (le_max_right _ _) hσ₀.le (min_le_left _ _)
      · rw [hex0, pow_zero, one_mul]
        exact (h₀νμ.mono_K (le_max_left _ _)).mono_t (le_max_right _ _) hσ₀.le (min_le_left _ _)
    | succ k ih =>
      intro hk
      obtain ⟨K, hK, h₁, h₂⟩ := ih (by omega)
      have hεk : 0 < 5 ^ k * εb := by positivity
      have hεk1 : 5 ^ k * εb ≤ 1 / 10 := by
        have h5 : (5 : ℝ) ^ k ≤ 5 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
        have : 5 ^ N * εb = ε₀ := by rw [hεbdef]; field_simp
        nlinarith
      have hC := hS.one_le_C
      obtain h₃ := hL (ex k) (hexσ₀ k) (hexσ k) μ ν X Y C K (5 ^ k * εb) hS hK hεk hεk1 h₁ h₂
      obtain h₄ := hL (ex k) (hexσ₀ k) (hexσ k) ν μ Y X C K (5 ^ k * εb) hS.symm hK hεk hεk1 h₂ h₁
      set K' := B * (C * K / (5 ^ k * εb)) ^ A with hK'def
      have hK'1 : 1 ≤ K' := by
        have h1 : 1 ≤ C * K / (5 ^ k * εb) := by
          rw [le_div_iff₀ hεk]; nlinarith
        have : 1 ≤ (C * K / (5 ^ k * εb)) ^ A := Real.one_le_rpow h1 hA
        nlinarith
      have hex1 : 0 ≤ ex (k + 1) := (hσ₀.le.trans (hexσ₀ _))
      have hc5 : (1 - 5 ^ (k + 1) * εb) = 1 - 5 * (5 ^ k * εb) := by ring
      refine ⟨K', hK'1, ?_, ?_⟩
      · rw [hc5]; exact h₃.mono_t hK'1 hex1 (hstep k)
      · rw [hc5]; exact h₄.mono_t hK'1 hex1 (hstep k)
  obtain ⟨K, hK, h₁, h₂⟩ := hiter N le_rfl
  have hexN : ex N = σ := by
    simp only [ex]; exact min_eq_right (by linarith)
  have hfin : 1 - ε ≤ 1 - 5 ^ N * εb := by
    have : 5 ^ N * εb = ε₀ := by rw [hεbdef]; field_simp
    linarith
  rw [hexN] at h₁ h₂
  exact ⟨K, hK, h₁.mono_c hfin, h₂.mono_c hfin⟩

end Kolmogorov.PointToSet
