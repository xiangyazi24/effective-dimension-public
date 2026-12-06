/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.CellProjectionContinuity

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: the three-direction claim

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2, Claim. Suppose the
proposition fails, so that for every large cell subset `Q ⊆ P` the bad set `robustBad δ Q θ T` has
`ν`-measure `> b`. If the energy-bad set `Θ_bad` and the `ρ`-neighbourhoods of two points have total
measure `≤ b`, a bad direction `t ∈ [−1,1]` avoids them, and comes with a cell subset `G ⊆ Q`,
`|G| > θ|Q|`, of small projection. Three steps give `t₁, t₂, t₃` (pairwise `ρ`-separated, not in
`Θ_bad`) and nested cell sets `P₃ ⊆ P₂ ⊆ P₁ ⊆ P` with `|p_{tᵢ}(Pᵢ)| ≤ T`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- One step of the claim. -/
theorem exists_bad_direction {ν : Measure ℝ} (hνI : ν (Icc (-1) 1)ᶜ = 0) {Θb : Set ℝ} {b c : ℝ≥0∞}
    (Ω : Finset ℝ) (hΩ : Ω.card ≤ 2) {r : ℝ} (hball : ∀ x, ν (ball x r) ≤ c)
    (hb : ν Θb + 2 * c ≤ b) {δ θ T : ℝ} {Q : Finset (ℤ × ℤ)} (hQ : b < ν (robustBad δ Q θ T)) :
    ∃ t ∈ Icc (-1 : ℝ) 1, t ∉ Θb ∧ (∀ ω ∈ Ω, r ≤ |t - ω|) ∧
      ∃ G ⊆ Q, θ * Q.card < G.card ∧ projVol δ G t ≤ T := by
  by_contra hcon
  push Not at hcon
  have hsub : robustBad δ Q θ T ⊆ (Icc (-1 : ℝ) 1)ᶜ ∪ Θb ∪ ⋃ ω ∈ Ω, ball ω r := by
    intro t ht
    by_cases h1 : t ∈ Icc (-1 : ℝ) 1
    · by_cases h2 : t ∈ Θb
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : ∀ ω ∈ Ω, r ≤ |t - ω|
        · obtain ⟨G, hG, hGc, hGv⟩ := ht
          exact absurd hGv (not_le.2 (hcon t h1 h2 h3 G hG hGc))
        · push Not at h3
          obtain ⟨ω, hω, hlt⟩ := h3
          refine Or.inr (mem_biUnion hω ?_)
          rw [mem_ball, Real.dist_eq]; exact hlt
    · exact Or.inl (Or.inl h1)
  have hU : ν (⋃ ω ∈ Ω, ball ω r) ≤ 2 * c :=
    calc ν (⋃ ω ∈ Ω, ball ω r) ≤ ∑ ω ∈ Ω, ν (ball ω r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ω ∈ Ω, c := Finset.sum_le_sum fun ω _ => hball ω
      _ = Ω.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * c := by gcongr; exact_mod_cast hΩ
  have hfin : ν (robustBad δ Q θ T) ≤ b :=
    calc ν (robustBad δ Q θ T) ≤ ν ((Icc (-1 : ℝ) 1)ᶜ ∪ Θb ∪ ⋃ ω ∈ Ω, ball ω r) := measure_mono hsub
    _ ≤ ν (Icc (-1 : ℝ) 1)ᶜ + ν Θb + ν (⋃ ω ∈ Ω, ball ω r) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 0 + ν Θb + 2 * c := by rw [hνI]; gcongr
    _ ≤ b := by rw [zero_add]; exact hb
  exact absurd hQ (not_lt.2 hfin)

/-- **The claim** in the proof of Proposition 5.2: three separated good directions and nested cell sets with
small projections. -/
theorem exists_three_directions {ν : Measure ℝ} (hνI : ν (Icc (-1) 1)ᶜ = 0) {Θb : Set ℝ}
    {b c : ℝ≥0∞} {r : ℝ} (hball : ∀ x, ν (ball x r) ≤ c) (hb : ν Θb + 2 * c ≤ b)
    {δ θ θ₀ T : ℝ} (hθ : 0 ≤ θ) (hθ₀ : θ₀ ≤ θ ^ 2) (hθ₀' : θ₀ ≤ 1) {P : Finset (ℤ × ℤ)}
    (hfail : ∀ Q ⊆ P, θ₀ * P.card ≤ Q.card → b < ν (robustBad δ Q θ T)) :
    ∃ t₁ t₂ t₃ : ℝ, ∃ P₁ P₂ P₃ : Finset (ℤ × ℤ),
      P₁ ⊆ P ∧ P₂ ⊆ P₁ ∧ P₃ ⊆ P₂ ∧
      θ * P.card < P₁.card ∧ θ * P₁.card < P₂.card ∧ θ * P₂.card < P₃.card ∧
      t₁ ∈ Icc (-1 : ℝ) 1 ∧ t₂ ∈ Icc (-1 : ℝ) 1 ∧ t₃ ∈ Icc (-1 : ℝ) 1 ∧
      t₁ ∉ Θb ∧ t₂ ∉ Θb ∧ t₃ ∉ Θb ∧
      r ≤ |t₂ - t₁| ∧ r ≤ |t₃ - t₁| ∧ r ≤ |t₃ - t₂| ∧
      projVol δ P₁ t₁ ≤ T ∧ projVol δ P₂ t₂ ≤ T ∧ projVol δ P₃ t₃ ≤ T := by
  have hP : θ₀ * P.card ≤ P.card := by
    have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨t₁, ht₁, ht₁b, -, P₁, hP₁, hP₁c, hP₁v⟩ :=
    exists_bad_direction hνI ∅ (by simp) hball hb (hfail P le_rfl hP)
  have hP₁' : θ₀ * P.card ≤ P₁.card := by
    have : θ₀ * P.card ≤ θ * P.card := by
      have h1 : θ ^ 2 ≤ θ ∨ θ₀ ≤ θ := by
        by_cases h : θ ≤ 1
        · left; nlinarith
        · right; push Not at h; linarith
      rcases h1 with h1 | h1
      · have : θ₀ ≤ θ := hθ₀.trans h1
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    linarith
  obtain ⟨t₂, ht₂, ht₂b, ht₂s, P₂, hP₂, hP₂c, hP₂v⟩ :=
    exists_bad_direction hνI {t₁} (by simp) hball hb (hfail P₁ hP₁ hP₁')
  have hP₂' : θ₀ * P.card ≤ P₂.card := by
    have h1 : θ * (θ * P.card) ≤ θ * P₁.card := mul_le_mul_of_nonneg_left hP₁c.le hθ
    have h2 : θ₀ * P.card ≤ θ ^ 2 * P.card := mul_le_mul_of_nonneg_right hθ₀ (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨t₃, ht₃, ht₃b, ht₃s, P₃, hP₃, hP₃c, hP₃v⟩ :=
    exists_bad_direction hνI {t₁, t₂} (Finset.card_le_two) hball hb
      (hfail P₂ (hP₂.trans hP₁) hP₂')
  refine ⟨t₁, t₂, t₃, P₁, P₂, P₃, hP₁, hP₂, hP₃, hP₁c, hP₂c, hP₃c, ht₁, ht₂, ht₃, ht₁b, ht₂b, ht₃b,
    ht₂s t₁ (by simp), ht₃s t₁ (by simp), ht₃s t₂ (by simp), hP₁v, hP₂v, hP₃v⟩

end Kolmogorov.PointToSet
