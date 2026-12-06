/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialChartRelations
import EffectiveDimension.Projections.RadialIncidenceScales
import EffectiveDimension.Projections.RadialDirectionCells

/-!
# A uniform subset of one pinned radial image

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. A relation of positive
retained mass has a pin with a sufficiently large target fibre. The
line-cell bound for that fibre yields a uniform set of actual radial
directions with the same exponent and a controlled loss.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

private theorem eventually_radialDirection_choice_margins {ε γ : ℝ}
    (hγ : 0 < γ) (hγsmall : γ < 1 / 100) (hγε : 32 * γ < ε / 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let δ := FrostmanDyadic.side N
      1 < (2 : ℝ) ^ (6 * N + 1) * δ ^ (6 : ℝ) ∧
      ((6 * N + 1 : ℕ) : ℝ) * δ ^ (6 * γ) + (((3 * (2 : ℕ) ^ N) ^ 2 : ℕ) : ℝ) * δ ^ (6 : ℝ) ≤
        δ ^ (5 * γ) ∧
      8 * (288 * δ ^ (-(ε / 4))) / δ ^ (6 * γ) ≤ δ ^ (-ε) := by
  filter_upwards [rw_eventually_poly_le 14 γ hγ 1,
    rw_eventually_poly_le 2304 γ hγ 0, Filter.eventually_ge_atTop 1] with N h14 h2304 hN
  simp only [pow_one] at h14
  simp only [pow_zero, mul_one] at h2304
  let δ := FrostmanDyadic.side N
  have hδ : 0 < δ := FrostmanDyadic.side_pos N
  have hδ1 : δ ≤ 1 := FrostmanDyadic.side_antitone (Nat.zero_le N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbin : 2 * ((6 * N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * N) := by
    refine le_trans ?_ h14
    push_cast
    linarith only [hN1]
  have h18 : (18 : ℝ) ≤ (2 : ℝ) ^ (γ * N) := (by norm_num : (18 : ℝ) ≤ 2304).trans h2304
  have hbalance : (2 : ℝ) ^ (γ * N) * δ ^ (6 * γ) = δ ^ (5 * γ) := by
    dsimp only [δ]
    rw [side_rpow_eq_two_rpow, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hbin' : 2 * (((6 * N + 1 : ℕ) : ℝ) * δ ^ (6 * γ)) ≤ δ ^ (5 * γ) := by
    rw [← mul_assoc, ← hbalance]
    exact mul_le_mul_of_nonneg_right hbin (Real.rpow_nonneg hδ.le _)
  have hlight : (((3 * (2 : ℕ) ^ N) ^ 2 : ℕ) : ℝ) * δ ^ (6 : ℝ) =
      9 * δ ^ (4 : ℝ) := by
    have htwo : δ * (2 : ℝ) ^ N = 1 := osSide_mul_two_pow N
    push_cast
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ = 9 * (δ * (2 : ℝ) ^ N) ^ 2 * δ ^ (4 : ℕ) := by ring
      _ = _ := by rw [htwo, one_pow, mul_one]
  have hlight' : 2 * ((((3 * (2 : ℕ) ^ N) ^ 2 : ℕ) : ℝ) * δ ^ (6 : ℝ)) ≤ δ ^ (5 * γ) := by
    rw [hlight, ← hbalance, ← mul_assoc]
    norm_num only
    have hsmall : δ ^ (4 : ℝ) ≤ δ ^ (6 * γ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hγsmall])
    exact mul_le_mul h18 hsmall (Real.rpow_nonneg hδ.le _) (by positivity)
  refine ⟨?_, by linarith only [hbin', hlight'], ?_⟩
  · have hone : (2 : ℝ) ^ (6 * N + 1) * δ ^ (6 : ℝ) = 2 := by
      calc
        _ = (2 : ℝ) ^ (1 : ℝ) := by
          dsimp only [δ]
          rw [← Real.rpow_natCast, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
        _ = 2 := Real.rpow_one _
    rw [hone]
    norm_num
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos hδ (6 * γ))).mpr
    calc
      8 * (288 * δ ^ (-(ε / 4))) = 2304 * δ ^ (-(ε / 4)) := by ring
      _ ≤ (2 : ℝ) ^ (γ * N) * δ ^ (-(ε / 4)) :=
        mul_le_mul_of_nonneg_right h2304 (Real.rpow_nonneg hδ.le _)
      _ ≤ δ ^ (-ε) * δ ^ (6 * γ) := by
        dsimp only [δ]
        simp only [side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have hgap : γ + ε / 4 ≤ ε - 6 * γ := by linarith only [hγε, hγ]
        have hgapN := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        linarith only [hgapN]

private theorem exists_radial_pin_of_positive_relation
    (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (hν : ∀ y ∈ Y, 0 ≤ ν y)
    (hμtotal : (∑ x ∈ X, μ x) ≤ 1) (hf : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ f x y)
    {m : ℝ} (hm : 0 < m) (hmass : m ≤ radialRelationMass X Y μ ν f) :
    ∃ x ∈ X, m ≤ ∑ y ∈ Y, ν y * f x y := by
  classical
  let row (x : PlanePoint) := ∑ y ∈ Y, ν y * f x y
  have hX : X.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, radialRelationMass, sum_empty] at hmass
    exact hm.not_ge hmass
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X row hX
  have hrow : 0 ≤ row x := sum_nonneg fun y hy => mul_nonneg (hν y hy) (hf x hx y hy)
  refine ⟨x, hx, hmass.trans ?_⟩
  calc
    radialRelationMass X Y μ ν f = ∑ z ∈ X, μ z * row z := by
      simp only [radialRelationMass, row, mul_sum, mul_assoc]
    _ ≤ ∑ z ∈ X, μ z * row x :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hmax z hz) (hμ z hz)
    _ = (∑ z ∈ X, μ z) * row x := by rw [sum_mul]
    _ ≤ row x := mul_le_of_le_one_left hrow hμtotal

/-- A relation of retained mass `δ^(5γ)` with line-cell loss `ε/4`
produces a finite set of transformed radial directions with dyadic
loss `ε`. The fine-cell selection uses the coordinates after the
linear isometry, and the same subset works for every exponent below
the fibre exponent. -/
theorem eventually_exists_radialPinnedDirectionSubset_isometry {ε γ : ℝ}
    (hγ : 0 < γ) (hγsmall : γ < 1 / 100) (hγε : 32 * γ < ε / 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
        (F : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) (neg : Bool) (β : ℝ),
      0 ≤ β → β ≤ 1 →
      (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1) → (∀ y ∈ Y, 0 ≤ ν y) →
      (∑ x ∈ X, μ x) ≤ 1 → (∑ y ∈ Y, ν y) ≤ 1 →
      RadialChartRelation X Y f →
      (∀ x ∈ X, ∀ y ∈ Y, 0 < f x y → if neg then y 0 < x 0 else x 0 < y 0) →
      FrostmanDyadic.side N ^ (5 * γ) ≤ radialRelationMass X Y μ ν f →
      RadialForwardFibreBound N X Y ν f (ε / 4) β →
      ∃ x ∈ X, ∃ S : Finset PlanePoint,
        S ⊆ (Y.erase x).image (fun y => F (pinnedRadialDirection x y)) ∧
        dyadicPointCount N S = S.card ∧
        ∀ τ ≤ β, IsDyadicBallNonconcentrated N τ (FrostmanDyadic.side N ^ (-ε)) S := by
  classical
  filter_upwards [eventually_radialDirection_choice_margins hγ hγsmall hγε] with N hmargins
  intro X Y μ ν f F neg β hβ₀ hβ₁ hX hY hμsum hνsum hchart hori hmass hfibre
  let δ := FrostmanDyadic.side N
  have hδ : 0 < δ := FrostmanDyadic.side_pos N
  have hδ1 : δ ≤ 1 := FrostmanDyadic.side_antitone (Nat.zero_le N)
  obtain ⟨x, hx, hrow⟩ := exists_radial_pin_of_positive_relation X Y μ ν f
    (fun z hz => (hX z hz).1) hY hμsum (fun z hz y hy => (hchart.1 z hz y hy).1)
    (Real.rpow_pos_of_pos hδ (5 * γ)) hmass
  let Ys := Y.filter (fun y => 0 < f x y)
  let w (y : PlanePoint) := ν y * f x y
  let d₀ := pinnedRadialDirection x
  let d (y : PlanePoint) := F (d₀ y)
  have hYs : Ys ⊆ Y := filter_subset _ _
  have hw : ∀ y ∈ Ys, 0 ≤ w y := fun y hy =>
    mul_nonneg (hY y (hYs hy)) (hchart.1 x hx y (hYs hy)).1
  have hsum : (∑ y ∈ Ys, w y) = ∑ y ∈ Y, ν y * f x y := by
    simp only [Ys, sum_filter]
    refine sum_congr rfl fun y hy => ?_
    by_cases hf : 0 < f x y
    · rw [ite_eq_left hf]
    · have hz : f x y = 0 := le_antisymm (le_of_not_gt hf) (hchart.1 x hx y hy).1
      simp [w, hz]
  have hprob : (∑ y ∈ Ys, w y) ≤ 1 := by
    rw [hsum]
    refine le_trans ?_ hνsum
    refine sum_le_sum fun y hy => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hchart.1 x hx y hy).2 (hY y hy)
  have hdir : ∀ y ∈ Ys, |radialChartSlope false x y| ≤ 1 ∧
      radialChartPoint false (d₀ y) = if neg then -radialSlopeDirection (radialChartSlope false x y)
        else radialSlopeDirection (radialChartSlope false x y) := by
    intro y hy
    obtain ⟨hyY, hf⟩ := mem_filter.mp hy
    have hs := hchart.2 x hx y hyY hf
    have ho := hori x hx y hyY hf
    refine ⟨abs_le.mpr ⟨hs.2.1, hs.2.2.le⟩, ?_⟩
    cases neg with
    | false =>
      have hp : 0 < (y - x) 0 := by
        rw [PiLp.sub_apply]
        exact sub_pos.mpr (by simpa using ho)
      simpa [d₀, pinnedRadialDirection, radialChartPoint, radialChartSlope, PiLp.sub_apply] using
        radialSlopeDirection_normalize_pos (y - x) hp
    | true =>
      have hp : (y - x) 0 < 0 := by
        rw [PiLp.sub_apply]
        exact sub_neg.mpr (by simpa using ho)
      simpa [d₀, pinnedRadialDirection, radialChartPoint, radialChartSlope, PiLp.sub_apply] using
        radialSlopeDirection_normalize_neg (y - x) hp
  have hcell : ∀ m ≤ N, ∀ L : DyadicCellAddress,
      radialPinCellWeight Ys w (fun y => dyadicTubeLabel m (radialJoiningParameters false x y)) L ≤
        δ ^ (-(ε / 4)) * FrostmanDyadic.side m ^ β := by
    intro m hm L
    refine le_trans ?_ (hfibre x hx m hm L)
    unfold radialPinCellWeight radialLineFibreMass
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => ?_
    · intro y hy
      exact mem_filter.mpr ⟨hYs (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    · have hyY := (mem_filter.mp hy).1
      exact mul_nonneg (hY y hyY) (hchart.1 x hx y hyY).1
  have hε : 0 < ε := by linarith only [hγ, hγε]
  have hA : 1 ≤ δ ^ (-(ε / 4)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr (by positivity))
  have hball₀ := radialDirectionBallMass_le_of_lineCells N Ys w x false neg hA hβ₀ hβ₁
    hw hprob (hX x hx).2 hdir hcell
  have hball : ∀ z r, δ ≤ r → r ≤ 1 →
      radialDirectionBallMass Ys w d z r ≤ (288 * δ ^ (-(ε / 4))) * r ^ β := by
    intro z r hz hr
    have hs : Ys.filter (fun y => d y ∈ Metric.ball z r) =
        Ys.filter (fun y => d₀ y ∈ Metric.ball (F.symm z) r) := by
      ext y
      have hd : dist (d y) z = dist (d₀ y) (F.symm z) := by
        calc
          dist (d y) z = dist (F (d₀ y)) (F (F.symm z)) :=
            congrArg (dist (F (d₀ y))) (F.apply_symm_apply z).symm
          _ = _ := F.isometry.dist_eq _ _
      simp only [mem_filter, Metric.mem_ball, hd]
    unfold radialDirectionBallMass
    rw [hs]
    exact hball₀ (F.symm z) r hz hr
  have hneq : ∀ y ∈ Ys, y ≠ x := by
    intro y hy he
    have hh := (hchart.2 x hx y (hYs hy) (mem_filter.mp hy).2).1
    exact hh (congrArg (fun z : PlanePoint => z 0) he)
  have hocc := radialDirection_occupied_card_le N Ys d fun y hy => by
    change ‖F (pinnedRadialDirection x y)‖ ≤ 1
    rw [F.norm_map, pinnedRadialDirection_unit x y (hneq y hy).symm]
  have hkeep : ((6 * N + 1 : ℕ) : ℝ) * δ ^ (6 * γ) ≤
      (∑ y ∈ Ys, w y) - ((Ys.image (fun y => dyadicPointLabel N (d y))).card : ℝ) * δ ^ (6 : ℝ) := by
    have hoccR : ((Ys.image (fun y => dyadicPointLabel N (d y))).card : ℝ) ≤
        (((3 * (2 : ℕ) ^ N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hocc
    have hlight := mul_le_mul_of_nonneg_right hoccR (Real.rpow_nonneg hδ.le (6 : ℝ))
    rw [hsum]
    linarith only [hlight, hrow, hmargins.2.1]
  have hA' : 1 ≤ 288 * δ ^ (-(ε / 4)) := by linarith only [hA]
  obtain ⟨S, hS, hcard, hnc⟩ := exists_radialDirectionCellSubset_of_ballMass N Ys w d
    hA' hβ₁ (Real.rpow_pos_of_pos hδ (6 * γ)) hw hprob (Real.rpow_pos_of_pos hδ (6 : ℝ))
    (by omega : 0 < 6 * N + 1) hmargins.1 hkeep hball
  refine ⟨x, hx, S, ?_, hcard, ?_⟩
  · refine hS.trans (Finset.image_subset_image ?_)
    intro y hy
    exact mem_erase.mpr ⟨hneq y hy, hYs hy⟩
  · intro τ hτ
    refine ⟨hnc.1, ?_⟩
    intro v r hδr hr1
    have hr := hδ.trans_le hδr
    have hpow := Real.rpow_le_rpow_of_exponent_ge hr hr1 hτ
    have hmono : 8 * (288 * δ ^ (-(ε / 4))) / δ ^ (6 * γ) * r ^ β ≤
        δ ^ (-ε) * r ^ τ :=
      mul_le_mul hmargins.2.2 hpow (Real.rpow_nonneg hr.le _)
        (Real.rpow_nonneg hδ.le _)
    exact (hnc.2 v r hδr hr1).trans (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _))

/-- The same selection in the original coordinates, without a
coordinate change of the radial directions. -/
theorem eventually_exists_radialPinnedDirectionSubset {ε γ : ℝ}
    (hγ : 0 < γ) (hγsmall : γ < 1 / 100) (hγε : 32 * γ < ε / 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
        (neg : Bool) (β : ℝ),
      0 ≤ β → β ≤ 1 →
      (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1) → (∀ y ∈ Y, 0 ≤ ν y) →
      (∑ x ∈ X, μ x) ≤ 1 → (∑ y ∈ Y, ν y) ≤ 1 →
      RadialChartRelation X Y f →
      (∀ x ∈ X, ∀ y ∈ Y, 0 < f x y → if neg then y 0 < x 0 else x 0 < y 0) →
      FrostmanDyadic.side N ^ (5 * γ) ≤ radialRelationMass X Y μ ν f →
      RadialForwardFibreBound N X Y ν f (ε / 4) β →
      ∃ x ∈ X, ∃ S : Finset PlanePoint,
        S ⊆ (Y.erase x).image (pinnedRadialDirection x) ∧
        dyadicPointCount N S = S.card ∧
        ∀ τ ≤ β, IsDyadicBallNonconcentrated N τ (FrostmanDyadic.side N ^ (-ε)) S := by
  filter_upwards [eventually_exists_radialPinnedDirectionSubset_isometry hγ hγsmall hγε] with _ h
  intro X Y μ ν f neg β
  exact h X Y μ ν f (LinearIsometryEquiv.refl ℝ PlanePoint) neg β

end

end Kolmogorov.PointToSet
