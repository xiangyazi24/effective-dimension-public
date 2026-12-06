/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmThmB1

/-! # Thin tubes and the seed of the Orponen–Shmerkin–Wang bootstrap

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Definition 2.1 in pin-axis form (`OSWThin`): `(μ,ν)` has
`(t, K, c)`-thin tubes if a measurable `G` of `μ × ν`-mass at least `c` satisfies
`ν (pinLineTube x e r ∩ G|ₓ) ≤ K r^t` for every `x`, unit `e` and `r > 0`. A tube that contains `x` lies in the
twice wider tube whose axis passes through `x`, so this differs from the printed notion by `2^t` in `K` only.

The seed (OSW Proposition 2.4) is Shmerkin's Theorem B.1 (`shm_thm_B1`) for measures on `[0,1)²`, moved to
the unit disc by the translation `z ↦ z − (1/2, 1/2)`; it holds for `(μ,ν)` and `(ν,μ)` at once. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The half-open unit square `[0,1)²`. -/
def oswUnitSq : Set PlanePoint :=
  {z | 0 ≤ z.ofLp 0 ∧ z.ofLp 0 < 1 ∧ 0 ≤ z.ofLp 1 ∧ z.ofLp 1 < 1}

theorem measurableSet_oswUnitSq : MeasurableSet oswUnitSq := by
  have h0 : Measurable fun z : PlanePoint => z.ofLp 0 := by fun_prop
  have h1 : Measurable fun z : PlanePoint => z.ofLp 1 := by fun_prop
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)))

/-- **Thin tubes** (OSW Definition 2.1, pin-axis form). -/
def OSWThin (μ ν : Measure PlanePoint) (t K c : ℝ) : Prop :=
  ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧ ENNReal.ofReal c ≤ μ.prod ν G ∧
    ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ t)

theorem OSWThin.mono_c {μ ν : Measure PlanePoint} {t K c c' : ℝ} (h : OSWThin μ ν t K c)
    (hc : c' ≤ c) : OSWThin μ ν t K c' := by
  obtain ⟨G, hG, hm, hb⟩ := h
  exact ⟨G, hG, (ENNReal.ofReal_le_ofReal hc).trans hm, hb⟩

theorem OSWThin.mono_K {μ ν : Measure PlanePoint} {t K K' c : ℝ} (h : OSWThin μ ν t K c)
    (hK : K ≤ K') : OSWThin μ ν t K' c := by
  obtain ⟨G, hG, hm, hb⟩ := h
  refine ⟨G, hG, hm, fun x e he r hr => (hb x e he r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr.le _)

/-- A smaller nonnegative exponent, for `K ≥ 1` and a probability `ν`. -/
theorem OSWThin.mono_t {μ ν : Measure PlanePoint} [IsProbabilityMeasure ν] {t t' K c : ℝ}
    (h : OSWThin μ ν t K c) (hK : 1 ≤ K) (ht' : 0 ≤ t') (htt : t' ≤ t) : OSWThin μ ν t' K c := by
  obtain ⟨G, hG, hm, hb⟩ := h
  refine ⟨G, hG, hm, fun x e he r hr => ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (hb x e he r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 htt) (by linarith)))
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hr1.le ht'))

theorem dist_sub_left_eq (y w z : PlanePoint) : dist (y - w) z = dist y (z + w) := by
  rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

theorem preimage_sub_pinLineTube (w x e : PlanePoint) (r : ℝ) :
    (fun y => y - w) ⁻¹' pinLineTube x e r = pinLineTube (x + w) e r := by
  ext y
  simp only [mem_preimage, pinLineTube, mem_ofPred_eq]
  refine exists_congr fun t => ?_
  rw [dist_sub_left_eq, add_right_comm]

theorem preimage_sub_ball (w x : PlanePoint) (r : ℝ) :
    (fun y => y - w) ⁻¹' ball x r = ball (x + w) r := by
  ext y
  simp only [mem_preimage, mem_ball, dist_sub_left_eq]

theorem FrostmanBallBound.map_sub {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) (w : PlanePoint) :
    FrostmanBallBound (μ.map fun y => y - w) t C := by
  refine ⟨h.exponent_pos, h.constant_pos, fun x r hr => ?_⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_ball, preimage_sub_ball]
  exact h.bound _ r hr

/-- Thin tubes transfer back along a translation. -/
theorem OSWThin.of_map_sub {μ ν : Measure PlanePoint} [SFinite μ] [SFinite ν] {t K c : ℝ}
    (w : PlanePoint) (h : OSWThin (μ.map fun y => y - w) (ν.map fun y => y - w) t K c) :
    OSWThin μ ν t K c := by
  obtain ⟨G', hG', hm, hb⟩ := h
  have hf : Measurable fun y : PlanePoint => y - w := by fun_prop
  refine ⟨Prod.map (fun y => y - w) (fun y => y - w) ⁻¹' G', (hf.prodMap hf) hG', ?_, ?_⟩
  · rw [Measure.map_prod_map μ ν hf hf, Measure.map_apply (hf.prodMap hf) hG'] at hm
    exact hm
  · intro x e he r hr
    have := hb (x - w) e he r hr
    rw [Measure.map_apply hf ((measurableSet_pinLineTube _ _ _).inter
      (measurable_prodMk_left hG'))] at this
    convert this using 2
    rw [preimage_inter, preimage_sub_pinLineTube, sub_add_cancel]
    rfl

/-- The centre `(1/2, 1/2)` of the unit square. -/
noncomputable def oswSqCentre : PlanePoint := !₂[1 / 2, 1 / 2]

theorem norm_sub_oswSqCentre_le {z : PlanePoint} (hz : z ∈ oswUnitSq) : ‖z - oswSqCentre‖ ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  have hsq := plane_norm_sq (z - oswSqCentre)
  simp only [oswSqCentre, PiLp.sub_apply] at hsq
  norm_num at hsq
  have : ‖z - oswSqCentre‖ ^ 2 ≤ 1 := by unfold oswSqCentre; rw [hsq]; nlinarith
  nlinarith [norm_nonneg (z - oswSqCentre)]

theorem map_sub_centre_compl_closedBall {μ : Measure PlanePoint} (hμ : μ oswUnitSqᶜ = 0) :
    (μ.map fun y => y - oswSqCentre) (closedBall (0 : PlanePoint) 1)ᶜ = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_closedBall.compl]
  refine measure_mono_null (fun z hz => ?_) hμ
  intro hzS
  exact hz (by simpa [mem_closedBall, dist_zero_right] using norm_sub_oswSqCentre_le hzS)

/-- The seed for one order of the pair. -/
theorem osw_seed_one {β c : ℝ} {s : ℝ≥0}
    (hB1 : ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ},
        FrostmanBallBound μ s Cμ → FrostmanBallBound ν s Cν →
        μ (closedBall (0 : PlanePoint) 1)ᶜ = 0 → ν (closedBall (0 : PlanePoint) 1)ᶜ = 0 →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δt : ℝ, 0 < δt →
        (∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε)) →
        ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧
          ENNReal.ofReal (1 - ε) ≤ μ.prod ν G ∧ ∃ K : ℝ, 0 < K ∧
          ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
            ν (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ β))
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ}
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hμS : μ oswUnitSqᶜ = 0) (hνS : ν oswUnitSqᶜ = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {δt : ℝ} (hδt : 0 < δt)
    (hthin : ∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε)) :
    ∃ K : ℝ, 0 < K ∧ OSWThin μ ν β K (1 - ε) := by
  have hf : Measurable fun y : PlanePoint => y - oswSqCentre := by fun_prop
  obtain ⟨G, hG, hm, K, hK, hb⟩ := hB1 (μ.map fun y => y - oswSqCentre)
    (ν.map fun y => y - oswSqCentre) (hμ.map_sub _) (hν.map_sub _)
    (map_sub_centre_compl_closedBall hμS) (map_sub_centre_compl_closedBall hνS) ε hε hε1 δt hδt
    (fun x e he => by
      rw [Measure.map_apply hf (measurableSet_pinLineTube _ _ _), preimage_sub_pinLineTube]
      exact hthin _ e he)
  exact ⟨K, hK, OSWThin.of_map_sub oswSqCentre ⟨G, hG, hm, hb⟩⟩

/-- **OSW Proposition 2.4** (from Shmerkin's Theorem B.1), for `(μ,ν)` and `(ν,μ)` at once. -/
theorem osw_seed {s : ℝ≥0} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β ≤ (s : ℝ) * s / 40 ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ},
        FrostmanBallBound μ s Cμ → FrostmanBallBound ν s Cν →
        μ oswUnitSqᶜ = 0 → ν oswUnitSqᶜ = 0 →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δt : ℝ, 0 < δt →
        (∀ x e : PlanePoint, ‖e‖ = 1 → μ (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε) ∧
          ν (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε)) →
        ∃ K : ℝ, 0 < K ∧ OSWThin μ ν β K (1 - ε) ∧ OSWThin ν μ β K (1 - ε) := by
  obtain ⟨c, β, hc, hβ, hβs, hB1⟩ := shm_thm_B1 (α := s) (κ := s) hs0 hs0 hs1 hs1
  refine ⟨c, β, hc, hβ, hβs, fun μ ν _ _ Cμ Cν hμ hν hμS hνS ε hε hε1 δt hδt htube => ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := osw_seed_one hB1 μ ν hμ hν hμS hνS hε hε1 hδt fun x e he => (htube x e he).2
  obtain ⟨K₂, hK₂, h₂⟩ := osw_seed_one hB1 ν μ hν hμ hνS hμS hε hε1 hδt fun x e he => (htube x e he).1
  exact ⟨max K₁ K₂, lt_max_of_lt_left hK₁, h₁.mono_K (le_max_left _ _), h₂.mono_K (le_max_right _ _)⟩

end Kolmogorov.PointToSet
