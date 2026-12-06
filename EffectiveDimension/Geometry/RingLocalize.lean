/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RingExpansionRatioSetEstimate

/-!
# Localisation and rescaling of a Frostman measure

Two steps of the repaired proof of O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 1.2:

* `exists_heavy_ball`: for a probability measure on `K ⊆ [0,1]` with `μ(B(x,r)) ≤ E r^{2β}`, a ball
  `B₀ = B(x₀, r₀)`, `x₀ ∈ K`, nearly maximises `μ(B(y,r))/r^β` over `y ∈ K`, `r ∈ (0,2]`. Then
  `μ(B(y,ρ)) ≤ 2μ(B₀)(ρ/r₀)^β`, `μ(B₀) ≥ r₀^β/4` and `r₀^β ≥ 1/(4E)`. Centres stay in `K`, so the
  source's maximisation over intervals is not needed.
* `exists_rescaled_measure`: the image of `μ` restricted to `T⁻¹[λ₀,1]` under
  `T y = σ(y − p)/R` (`σ = ±1`), normalised, is a probability measure on `T(K) ∩ [λ₀, 1]` whose
  balls are controlled by balls of `μ` with radius multiplied by `R`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The affine map `y ↦ σ(y − p)/R`. -/
noncomputable def affMap (σ p R : ℝ) (y : ℝ) : ℝ := σ * (y - p) / R

variable {σ p R : ℝ}

theorem continuous_affMap : Continuous (affMap σ p R) := by unfold affMap; fun_prop

theorem sign_mul_self (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem abs_sign (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem affMap_inv (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (y : ℝ) :
    p + σ * R * affMap σ p R y = y := by
  unfold affMap
  have h := sign_mul_self hσ
  have hR' := hR.ne'
  have e : σ * R * (σ * (y - p) / R) = (σ * σ) * (y - p) := by field_simp
  rw [e, h]; ring

theorem affMap_preimage_ball (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (w ρ : ℝ) :
    affMap σ p R ⁻¹' ball w ρ = ball (p + σ * R * w) (R * ρ) := by
  ext y
  simp only [mem_preimage, mem_ball, Real.dist_eq]
  have h := sign_mul_self hσ
  have hR' := hR.ne'
  have e : affMap σ p R y - w = σ * (y - (p + σ * R * w)) / R := by
    have e2 : σ * (y - (p + σ * R * w)) / R = σ * (y - p) / R - (σ * σ) * w := by
      field_simp; ring
    rw [e2, h, one_mul]; rfl
  rw [e, abs_div, abs_mul, abs_sign hσ, one_mul, abs_of_pos hR, div_lt_iff₀ hR, mul_comm ρ]

/-- **Rescaled measure.** -/
theorem exists_rescaled_measure {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ} (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) {lam : ℝ}
    (hI : μ (affMap σ p R ⁻¹' Icc lam 1) ≠ 0) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      IsCompact (affMap σ p R '' (K ∩ affMap σ p R ⁻¹' Icc lam 1)) ∧
      affMap σ p R '' (K ∩ affMap σ p R ⁻¹' Icc lam 1) ⊆ Icc lam 1 ∧
      ν (affMap σ p R '' (K ∩ affMap σ p R ⁻¹' Icc lam 1))ᶜ = 0 ∧
      ∀ y : ℝ, ∀ ρ : ℝ, 0 < ρ → ν (ball (affMap σ p R y) ρ) ≤
        (μ (affMap σ p R ⁻¹' Icc lam 1))⁻¹ * μ (ball y (R * ρ)) := by
  set T := affMap σ p R
  have hT : Continuous T := continuous_affMap
  set I := T ⁻¹' Icc lam 1
  have hIc : IsClosed I := isClosed_Icc.preimage hT
  set ν : Measure ℝ := (μ I)⁻¹ • (μ.restrict I).map T
  have hfin : μ I ≠ ⊤ := measure_ne_top μ I
  have hK' : IsCompact (T '' (K ∩ I)) := (hK.inter_right hIc).image hT
  refine ⟨ν, ⟨?_⟩, hK', ?_, ?_, ?_⟩
  · simp only [ν, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hT.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hI hfin]
  · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
  · simp only [ν, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hT.measurable hK'.isClosed.isOpen_compl.measurableSet,
      Measure.restrict_apply (hT.measurable hK'.isClosed.isOpen_compl.measurableSet)]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_ hμK)
    rintro y ⟨hy, hyI⟩ hyK
    exact hy ⟨y, ⟨hyK, hyI⟩, rfl⟩
  · intro y ρ hρ
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hT.measurable measurableSet_ball,
      Measure.restrict_apply (hT.measurable measurableSet_ball)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc μ (T ⁻¹' ball (T y) ρ ∩ I) ≤ μ (T ⁻¹' ball (T y) ρ) := measure_mono inter_subset_left
      _ = μ (ball y (R * ρ)) := by
        rw [show T = affMap σ p R from rfl, affMap_preimage_ball hσ hR, affMap_inv hσ hR]

/-- **Heavy ball.** -/
theorem exists_heavy_ball {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    (hK01 : K ⊆ Icc 0 1) (hμK : μ Kᶜ = 0) {E β : ℝ} (hE : 1 ≤ E) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hb : ∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (E * r ^ (2 * β))) :
    ∃ x₀ ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 2 ∧ 1 / (4 * E) ≤ r₀ ^ β ∧
      r₀ ^ β / 4 ≤ μ.real (ball x₀ r₀) ∧
      ∀ y ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 → μ.real (ball y ρ) ≤ 2 * μ.real (ball x₀ r₀) * (ρ / r₀) ^ β := by
  have hE0 : 0 < E := by linarith
  -- `K` is nonempty and carries full mass
  have hμK1 : μ K = 1 := by
    have := measure_univ (μ := μ)
    have h2 : μ univ ≤ μ K + μ Kᶜ := by rw [← union_compl_self K]; exact measure_union_le _ _
    rw [hμK, add_zero] at h2
    exact le_antisymm prob_le_one (this ▸ h2)
  have hKne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hμK1
  have hbr : ∀ y ∈ K, ∀ r : ℝ, 0 < r → μ.real (ball y r) ≤ E * r ^ β * r ^ β := by
    intro y hy r hr
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) (hb y hy r hr)
    rw [two_mul, Real.rpow_add hr] at this
    simpa [measureReal_def, mul_assoc] using this
  set f : ℝ × ℝ → ℝ := fun q => μ.real (ball q.1 q.2) / q.2 ^ β
  set D := K ×ˢ Ioc (0 : ℝ) 2
  have hbdd : BddAbove (f '' D) := by
    refine ⟨2 * E, ?_⟩
    rintro _ ⟨⟨y, r⟩, ⟨hy, hr0, hr2⟩, rfl⟩
    have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hr0 β
    have h2 : r ^ β ≤ 2 := by
      calc r ^ β ≤ 2 ^ β := Real.rpow_le_rpow hr0.le hr2 hβ.le
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    show μ.real (ball y r) / r ^ β ≤ 2 * E
    rw [div_le_iff₀ hrb]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ E * r ^ β)
    nlinarith [hbr y hy r hr0]
  obtain ⟨y₁, hy₁⟩ := hKne
  have hf2 : 1 / 2 ≤ f (y₁, 2) := by
    have hball : μ.real (ball y₁ 2) = 1 := by
      have hsub : K ⊆ ball y₁ 2 := by
        intro z hz
        rw [mem_ball, Real.dist_eq, abs_lt]
        have := hK01 hz; have := hK01 hy₁
        constructor <;> linarith [(hK01 hz).1, (hK01 hz).2, (hK01 hy₁).1, (hK01 hy₁).2]
      have : μ (ball y₁ 2) = 1 := le_antisymm prob_le_one (hμK1 ▸ measure_mono hsub)
      simp [measureReal_def, this]
    show 1 / 2 ≤ μ.real (ball y₁ 2) / 2 ^ β
    rw [hball, one_div_le_one_div (by norm_num) (by positivity)]
    calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  set S := sSup (f '' D)
  have hmem1 : f (y₁, 2) ∈ f '' D := ⟨(y₁, 2), ⟨hy₁, by norm_num, le_rfl⟩, rfl⟩
  have hS : 1 / 2 ≤ S := hf2.trans (le_csSup hbdd hmem1)
  obtain ⟨_, ⟨⟨x₀, r₀⟩, ⟨hx₀, hr₀, hr₂⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup ⟨_, hmem1⟩ (show S / 2 < S by linarith)
  have hrb : 0 < r₀ ^ β := Real.rpow_pos_of_pos hr₀ β
  set m₀ := μ.real (ball x₀ r₀)
  have hfm : f (x₀, r₀) = m₀ / r₀ ^ β := rfl
  have hm₀ : r₀ ^ β / 4 ≤ m₀ := by
    rw [hfm, lt_div_iff₀ hrb] at hlt
    nlinarith
  refine ⟨x₀, hx₀, r₀, hr₀, hr₂, ?_, hm₀, ?_⟩
  · have h1 := hbr x₀ hx₀ r₀ hr₀
    rw [div_le_iff₀ (by positivity)]
    have : r₀ ^ β * (1 / 4) ≤ r₀ ^ β * (E * r₀ ^ β) := by nlinarith
    nlinarith [le_of_mul_le_mul_left this hrb]
  · intro y hy ρ hρ hρ2
    have hρb : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
    have h1 : f (y, ρ) ≤ S := le_csSup hbdd ⟨(y, ρ), ⟨hy, hρ, hρ2⟩, rfl⟩
    have h2 : μ.real (ball y ρ) / ρ ^ β ≤ 2 * (m₀ / r₀ ^ β) := by
      have : S < 2 * f (x₀, r₀) := by linarith
      exact h1.trans this.le
    rw [div_le_iff₀ hρb] at h2
    rw [Real.div_rpow hρ.le hr₀.le]
    calc μ.real (ball y ρ) ≤ 2 * (m₀ / r₀ ^ β) * ρ ^ β := h2
      _ = 2 * m₀ * (ρ ^ β / r₀ ^ β) := by ring

end Kolmogorov.PointToSet
