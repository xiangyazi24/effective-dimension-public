/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionPrinted
import EffectiveDimension.Geometry.DeltaThick

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2 for a nonempty union of balls

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Proposition 5.2.

Proposition 5.2 is false as printed for the empty union of balls
(`osw_prop52_printed_false`); the printed statement with `E` nonempty follows from
Theorem 1.3 (`osw_theorem13_core`), taking `F = E`: a union of radius-`δ` balls has area at least
`δ/6` times its `δ`-covering number, and its covering number is at least `|E| / (4δ²)`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- **O'Regan–Shmerkin–Wang, Proposition 5.2**, as printed, for nonempty `E`: a universal
constant `C ≥ 1`, and exponents and a scale cutoff depending on `α, β, κ` only. -/
def OSWProposition52PrintedNonempty : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ α β κ : ℝ, 0 < α → α < 2 → 0 < β → 0 < κ →
      ∃ η ε δ₀ : ℝ, 0 < ε ∧ 10 * ε < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∀ (ν : Measure PlanePoint) (E : Set PlanePoint),
            oswCircleMeasure κ (δ ^ (-ε)) ν →
            E ⊆ ball 0 (δ ^ (-ε)) →
            E.Nonempty →
            oswPlanarDeltaSet δ β (δ ^ (-ε)) E →
            volume E ≤ ENNReal.ofReal (δ ^ (2 - α)) →
            ∃ (Θ : Set PlanePoint) (F : Set PlanePoint),
              Θ ⊆ ν.support ∧ ENNReal.ofReal (1 - δ ^ ε) < ν Θ ∧
              oswPlanarBallUnion δ F ∧ F ⊆ E ∧
              ENNReal.ofReal (δ ^ (C * η)) * volume E < volume F ∧
              ∀ θ ∈ Θ, ∀ G ⊆ F, oswPlanarBallUnion δ G →
                ENNReal.ofReal (δ ^ ε) * volume F < volume G →
                ENNReal.ofReal (δ ^ (-η)) * volume E ^ (1 / 2 : ℝ) <
                  volume (projectionImage θ G)

theorem projectionImage_ballUnionOf {δ : ℝ} {θ : PlanePoint} (hθ : ‖θ‖ = 1)
    (s : Finset PlanePoint) :
    projectionImage θ (ballUnionOf s δ) =
      ⋃ d ∈ s, Icc (projectionScalar θ d - δ) (projectionScalar θ d + δ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
    refine mem_iUnion₂.2 ⟨d, hd, ?_⟩
    have h1 := projectionScalar_dist_le θ x d hθ
    have h2 := mem_closedBall.1 hxd
    rw [dist_eq_norm] at h2
    rw [abs_le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro hy
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hy
    have hyd' : |y - projectionScalar θ d| ≤ δ := abs_le.2 ⟨by linarith [hyd.1], by linarith [hyd.2]⟩
    refine ⟨d + (y - projectionScalar θ d) • θ, mem_iUnion₂.2 ⟨d, hd, mem_closedBall.2 ?_⟩, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs]
      exact hyd'
    · have hn := plane_norm_sq θ
      rw [hθ] at hn
      have h' : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by linarith
      simp only [projectionScalar_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (y - (θ 0 * d 0 + θ 1 * d 1)) * h'

theorem oswCoveringNumber_le_deltaCount {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hfin : (deltaCells δ A).Finite) : oswCoveringNumber δ A ≤ deltaCount δ A := by
  classical
  refine (oswCoveringNumber_le (hfin.toFinset.image fun k : ℤ => ((k : ℝ) + 1 / 2) * δ) ?_).trans ?_
  · intro x hx
    have hk : ⌊x / δ⌋ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨x, hx, rfl⟩
    refine mem_iUnion₂.2 ⟨((⌊x / δ⌋ : ℝ) + 1 / 2) * δ, Finset.mem_image_of_mem _ hk,
      mem_closedBall.2 ?_⟩
    have h1 := Int.floor_le (x / δ)
    have h2 := Int.lt_floor_add_one (x / δ)
    rw [le_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  · rw [deltaCount, Set.ncard_eq_toFinset_card _ hfin]
    exact Finset.card_image_le

/-- A union of radius-`δ` balls has projection of area at least `δ / 6` times its covering number. -/
theorem ofReal_mul_covering_le {δ : ℝ} (hδ : 0 < δ) {θ : PlanePoint} (hθ : ‖θ‖ = 1)
    (s : Finset PlanePoint) :
    ENNReal.ofReal (δ * oswCoveringNumber δ (projectionImage θ (ballUnionOf s δ))) ≤
      6 * volume (projectionImage θ (ballUnionOf s δ)) := by
  rw [projectionImage_ballUnionOf hθ]
  set U : Set ℝ := ⋃ d ∈ s, Icc (projectionScalar θ d - δ) (projectionScalar θ d + δ) with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hbdd : Bornology.IsBounded U :=
    (Bornology.isBounded_biUnion_finset s).2 fun _ _ => Metric.isBounded_Icc _ _
  have hfin := deltaCells_finite_of_bounded hδ hbdd
  have hth : IsThick δ U := by
    intro u hu
    obtain ⟨d, hd, hud⟩ := mem_iUnion₂.1 hu
    refine ⟨min u (projectionScalar θ d), ⟨min_le_left _ _, ?_⟩, ?_⟩
    · rcases le_total u (projectionScalar θ d) with h | h
      · rw [min_eq_left h]; linarith [hud.1, hud.2]
      · rw [min_eq_right h]; linarith [hud.1, hud.2]
    · intro w hw
      refine mem_iUnion₂.2 ⟨d, hd, ⟨?_, ?_⟩⟩
      · rcases le_total u (projectionScalar θ d) with h | h
        · rw [min_eq_left h] at hw; linarith [hud.1, hw.1]
        · rw [min_eq_right h] at hw; linarith [hw.1]
      · have := hw.2
        have h2 : min u (projectionScalar θ d) ≤ projectionScalar θ d := min_le_right _ _
        linarith
  have h1 := deltaCount_mul_le_volume hδ hδ le_rfl hUm hfin hth
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast oswCoveringNumber_le_deltaCount hδ hfin)
    hδ.le

theorem prop52_numeric {δ D x Nc N : ℝ} (hδ : 0 < δ) (hD : 12 ≤ D) (hNc : 0 ≤ Nc)
    (hx : x ≤ 4 * δ ^ 2 * Nc) (hN : D ^ 2 * Nc ^ (1 / 2 : ℝ) < N) :
    6 * (D * x ^ (1 / 2 : ℝ)) < δ * N := by
  have h1 : x ^ (1 / 2 : ℝ) ≤ 2 * δ * Nc ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc Real.sqrt x ≤ Real.sqrt (4 * δ ^ 2 * Nc) := Real.sqrt_le_sqrt hx
      _ = 2 * δ * Real.sqrt Nc := by
        rw [Real.sqrt_mul (by positivity), show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
  have hS : 0 ≤ Nc ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNc _
  have hD0 : 0 ≤ D := by linarith
  calc 6 * (D * x ^ (1 / 2 : ℝ)) ≤ 6 * (D * (2 * δ * Nc ^ (1 / 2 : ℝ))) := by gcongr
    _ = (12 * D * δ) * Nc ^ (1 / 2 : ℝ) := by ring
    _ ≤ (D * D * δ) * Nc ^ (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hS
        nlinarith [mul_nonneg hD0 hδ.le]
    _ = δ * (D ^ 2 * Nc ^ (1 / 2 : ℝ)) := by ring
    _ < δ * N := mul_lt_mul_of_pos_left hN hδ

theorem volume_le_covering_card {δ : ℝ} (hδ : 0 < δ) {A : Set PlanePoint} {t : Finset PlanePoint}
    (ht : A ⊆ ⋃ c ∈ t, closedBall c δ) :
    volume A ≤ ENNReal.ofReal (4 * δ ^ 2 * t.card) := by
  calc volume A ≤ ∑ c ∈ t, volume (closedBall c δ) :=
        (measure_mono ht).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ c ∈ t, ENNReal.ofReal (4 * δ ^ 2) :=
        Finset.sum_le_sum fun c _ => volume_closedBall_plane_le c hδ.le
    _ = ENNReal.ofReal (4 * δ ^ 2 * t.card) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * δ ^ 2 by positivity),
          ENNReal.ofReal_natCast, mul_comm]

/-- The covering-number conclusion of Theorem 1.3 gives the area conclusion of Proposition 5.2 for
unions of balls. -/
theorem prop52_of_covering {δ η₀ : ℝ} (hδ : 0 < δ) (hD : 12 ≤ δ ^ (-(η₀ / 2))) {s s' : Finset PlanePoint}
    {θ : PlanePoint} (hθ : ‖θ‖ = 1) (hfin : volume (ballUnionOf s δ) ≠ ⊤)
    (hN : δ ^ (-η₀) * (oswCoveringNumber δ (ballUnionOf s δ) : ℝ) ^ (1 / 2 : ℝ) <
      (oswCoveringNumber δ (projectionImage θ (ballUnionOf s' δ)) : ℝ)) :
    ENNReal.ofReal (δ ^ (-(η₀ / 2))) * volume (ballUnionOf s δ) ^ (1 / 2 : ℝ) <
      volume (projectionImage θ (ballUnionOf s' δ)) := by
  obtain ⟨t, htc, ht⟩ := exists_cover_card_eq (δ := δ) (A := ballUnionOf s δ) ⟨s, subset_rfl⟩
  have hvolE := volume_le_covering_card hδ ht
  rw [htc] at hvolE
  obtain ⟨x, hx0, hxE⟩ : ∃ x : ℝ, 0 ≤ x ∧ volume (ballUnionOf s δ) = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm⟩
  rw [hxE, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvolE
  have hD0 : 0 ≤ δ ^ (-(η₀ / 2)) := Real.rpow_nonneg hδ.le _
  have hD2 : δ ^ (-η₀) = (δ ^ (-(η₀ / 2))) ^ 2 := by
    rw [rpow_pow_eq hδ]; congr 1; push_cast; ring
  rw [hD2] at hN
  have hnum := prop52_numeric hδ hD (Nat.cast_nonneg _) hvolE hN
  have hNpos : (0 : ℝ) < oswCoveringNumber δ (projectionImage θ (ballUnionOf s' δ)) := by
    refine lt_of_le_of_lt ?_ hN
    positivity
  have h6 := ofReal_mul_covering_le hδ hθ s'
  rw [hxE, ENNReal.ofReal_rpow_of_nonneg hx0 (by norm_num), ← ENNReal.ofReal_mul hD0]
  have h7 : ENNReal.ofReal (6 * (δ ^ (-(η₀ / 2)) * x ^ (1 / 2 : ℝ))) <
      6 * volume (projectionImage θ (ballUnionOf s' δ)) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hnum) h6
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)] at h7
  have h8 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [← h8] at h7
  exact (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).1 h7

/-- **O'Regan–Shmerkin–Wang, Proposition 5.2**, as printed, for nonempty `E`: with the universal
constant `C = 1`. -/
theorem osw_prop52_nonempty : OSWProposition52PrintedNonempty := by
  refine ⟨1, le_rfl, ?_⟩
  intro α β κ hα hα2 hβ hκ
  obtain ⟨η₀, ε, δ₀, h20, hη0, hε, hε1, hδ0, hδ01, H⟩ := osw_theorem13_core hα hα2 hβ hκ
  obtain ⟨δ₁, hδ₁, hδ₁1, hE⟩ := eventually_le_rpow_neg 12 (show 0 < η₀ / 2 by positivity)
  refine ⟨η₀ / 2, ε, min δ₀ δ₁, hε, by linarith, lt_min hδ0 hδ₁,
    (min_le_left _ _).trans hδ01, ?_⟩
  intro δ hδ hδ' ν E hν hEb hEne hEset hvol
  have hδ0' : δ < δ₀ := lt_of_lt_of_le hδ' (min_le_left _ _)
  have hD := hE δ hδ (lt_of_lt_of_le hδ' (min_le_right _ _))
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ0' hδ01
  obtain ⟨Θ, hΘs, hΘm, hΘg⟩ := H δ hδ hδ0' ν E hν hEb hEset hvol
  obtain ⟨⟨s, hsE⟩, _⟩ := hEset
  subst hsE
  have hfin : volume (ballUnionOf s δ) ≠ ⊤ := (measure_mono hEb).trans_lt measure_ball_lt_top |>.ne
  obtain ⟨c, hc⟩ := hEne
  obtain ⟨c', hc's, _⟩ := mem_iUnion₂.1 hc
  have hpos : 0 < volume (ballUnionOf s δ) :=
    lt_of_lt_of_le (measure_closedBall_pos volume c' hδ)
      (measure_mono (subset_iUnion₂ (s := fun c _ => closedBall c δ) c' hc's))
  refine ⟨Θ, ballUnionOf s δ, hΘs, hΘm, ⟨s, rfl⟩, subset_rfl, ?_, ?_⟩
  · have hlt : δ ^ (1 * (η₀ / 2)) < 1 := Real.rpow_lt_one hδ.le hδ1 (by positivity)
    calc ENNReal.ofReal (δ ^ (1 * (η₀ / 2))) * volume (ballUnionOf s δ)
        < 1 * volume (ballUnionOf s δ) :=
          (ENNReal.mul_lt_mul_iff_left hpos.ne' hfin).2 (ENNReal.ofReal_lt_one.2 hlt)
      _ = _ := one_mul _
  · rintro θ hθ G hGE ⟨s', rfl⟩ hGv
    have hθn : ‖θ‖ = 1 := by simpa using hν.2.1 (hΘs hθ)
    exact prop52_of_covering hδ hD hθn hfin (hΘg θ hθ _ hGE hGv)

end Kolmogorov.PointToSet
