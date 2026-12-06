/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmLemmaB3

/-! # Shmerkin, Lemma B.3: the literal width

The stated width omits the measure-dependent factor present in the proof.
A single-scale bound permits a point mass; even one heavy plate can then
be too wide to fit inside any plate of the prescribed width. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

private theorem ball_not_subset_narrow_tube {r s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (p e : PlanePoint) (he : ‖e‖ = 1) :
    ¬ ball (0 : PlanePoint) r ⊆ pinLineTube p e s := by
  intro h
  let ρ : ℝ := (s + r) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hsρ : s < ρ := by dsimp [ρ]; linarith
  let z : PlanePoint := WithLp.toLp 2 ![ρ * e.ofLp 1, -ρ * e.ofLp 0]
  have hz0 : z.ofLp 0 = ρ * e.ofLp 1 := rfl
  have hz1 : z.ofLp 1 = -ρ * e.ofLp 0 := rfl
  have hcoord := unit_coord_sq he
  have hnormsq : ‖z‖ ^ 2 = ρ ^ 2 := by
    rw [plane_norm_sq, hz0, hz1]
    linear_combination ρ ^ 2 * hcoord
  have hnorm : ‖z‖ = ρ :=
    (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 hnormsq
  have hz : z ∈ ball (0 : PlanePoint) r := by
    simpa [mem_ball, dist_eq_norm, hnorm] using hρr
  have hnz : -z ∈ ball (0 : PlanePoint) r := by
    simpa [mem_ball, dist_eq_norm, hnorm] using hρr
  have hcross : planeCross z e = ρ := by
    rw [planeCross, hz0, hz1]
    linear_combination ρ * hcoord
  have hcrossneg : planeCross (-z) e = -ρ := by
    simp only [planeCross, PiLp.neg_apply] at hcross ⊢
    linarith only [hcross]
  have hplus := (mem_pinLineTube_iff he p z s).1 (h hz)
  have hminus := (mem_pinLineTube_iff he p (-z) s).1 (h hnz)
  rw [planeCross_sub_left, hcross, abs_lt] at hplus
  rw [planeCross_sub_left, hcrossneg, abs_lt] at hminus
  linarith [hplus.2, hminus.1]

/-- Shmerkin, Lemma B.3, is false at its literal printed width already for
d = 2, k = 1. The Dirac probability at zero satisfies the single-scale
bound with δ = 1/2, κ = 2, η = 1/4 and Cν = 4. No family of
δ^(κ−2η)-plates contains every heavy δ-plate, even with no size bound. -/
theorem shm_lemma_B3_printed_counterexample :
    let ν := Measure.dirac (0 : PlanePoint)
    let δ : ℝ := 1 / 2
    let κ : ℝ := 2
    let η : ℝ := 1 / 4
    let Cν : ℝ := 4
    IsProbabilityMeasure ν ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧ 0 < η ∧ 0 < Cν ∧
      ν (ball (0 : PlanePoint) 1)ᶜ = 0 ∧
      (∀ p : PlanePoint, ν (ball p δ ∩ ball 0 1) ≤ ENNReal.ofReal (Cν * δ ^ κ)) ∧
      ¬ ∃ F : Finset (PlanePoint × PlanePoint),
        (∀ τ ∈ F, ‖τ.2‖ = 1) ∧
        ∀ p e : PlanePoint, ‖e‖ = 1 →
          ENNReal.ofReal (δ ^ η) ≤ ν (pinLineTube p e δ ∩ ball 0 1) →
          ∃ τ ∈ F, pinLineTube p e δ ∩ ball 0 1 ⊆
            pinLineTube τ.1 τ.2 (δ ^ (κ - 2 * η)) ∩ ball 0 1 := by
  dsimp only
  refine ⟨inferInstance, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ isOpen_ball.measurableSet.compl]
    simp [mem_ball]
  · intro p
    have h : (4 : ℝ) * (1 / 2 : ℝ) ^ (2 : ℝ) = 1 := by
      rw [Real.rpow_two]
      norm_num
    rw [h, ENNReal.ofReal_one]
    exact prob_le_one
  · rintro ⟨F, hF, hcover⟩
    let e : PlanePoint := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he : ‖e‖ = 1 :=
      (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).norm_eq_one (0 : Fin 2)
    have hzero : (0 : PlanePoint) ∈ pinLineTube 0 e (1 / 2) ∩ ball 0 1 :=
      ⟨self_mem_pinLineTube 0 e (by norm_num), by simp [mem_ball]⟩
    have hheavy : ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ≤
        Measure.dirac (0 : PlanePoint) (pinLineTube 0 e (1 / 2) ∩ ball 0 1) := by
      rw [Measure.dirac_apply_of_mem hzero, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨τ, hτ, hsub⟩ := hcover 0 e he hheavy
    have hs : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 - 2 * (1 / 4 : ℝ)) := by positivity
    have hsr : (1 / 2 : ℝ) ^ (2 - 2 * (1 / 4 : ℝ)) < 1 / 2 := by
      calc
        _ < (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    apply ball_not_subset_narrow_tube hs hsr τ.1 τ.2 (hF τ hτ)
    intro z hz
    have hzW : z ∈ pinLineTube 0 e (1 / 2) := ⟨0, by simpa using hz⟩
    have hzB : z ∈ ball (0 : PlanePoint) 1 :=
      ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
    exact (hsub ⟨hzW, hzB⟩).1

end Kolmogorov.PointToSet
