/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Heavy
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Projections.RadialProjectionCells
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Projections.RadialRichFibres

/-!
# Passing from line-cell mass to a set of radial directions

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. In a fixed signed
slope chart, a ball of directions restricts the joining-line parameters
to a comparable ball. A single class of direction-cell weights then
gives a finite set of actual directions with the dyadic ball bound.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- The mass of weighted targets whose directions lie in the specified ball. -/
def radialDirectionBallMass {Y : Type*} (Ys : Finset Y) (w : Y → ℝ) (d : Y → PlanePoint)
    (v : PlanePoint) (r : ℝ) : ℝ := by
  classical
  exact ∑ y ∈ Ys.filter (fun y => d y ∈ Metric.ball v r), w y

private theorem radialDirectionBallMass_le_total {Y : Type*} (Ys : Finset Y)
    (w : Y → ℝ) (d : Y → PlanePoint) (hw : ∀ y ∈ Ys, 0 ≤ w y)
    (v : PlanePoint) (r : ℝ) :
    radialDirectionBallMass Ys w d v r ≤ ∑ y ∈ Ys, w y := by
  classical
  unfold radialDirectionBallMass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y hy _ => hw y hy

private theorem radialDirection_rpow_scale {r β : ℝ}
    (hr : 0 ≤ r) (hβ : β ≤ 1) {C : ℝ} (hC : 1 ≤ C) :
    (C * r) ^ β ≤ C * r ^ β := by
  rw [Real.mul_rpow (zero_le_one.trans hC) hr]
  have h : C ^ β ≤ C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hβ
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr _)

private theorem radialDirection_le_rpow {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : β ≤ 1) :
    r ≤ r ^ β := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 hβ

private theorem radialChart_parameters_dist_le (t : Bool) (x : PlanePoint) (a b : ℝ)
    (hx : |radialChartPoint t x 0| ≤ 1) :
    dist (lineParameters a (radialChartIntercept t x a))
        (lineParameters b (radialChartIntercept t x b)) ≤ 2 * |a - b| := by
  have hb : |radialChartIntercept t x a - radialChartIntercept t x b| ≤ |a - b| := by
    have he : radialChartIntercept t x a - radialChartIntercept t x b =
        (a - b) * -(radialChartPoint t x 0) := by
      unfold radialChartIntercept
      ring
    rw [he, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * |a - b|)).mp
  rw [lineParameters_dist_sq, ← sq_abs (a - b),
    ← sq_abs (radialChartIntercept t x a - radialChartIntercept t x b)]
  nlinarith only [hsq, sq_nonneg |a - b|]

/-- Bounds on the dyadic line fibres in a signed slope chart give bounds
on the mass of direction balls. The chart can interchange coordinates
and the sign records the orientation of the displacement. -/
theorem radialDirectionBallMass_le_of_lineCells (n : ℕ) (Ys : Finset PlanePoint)
    (w : PlanePoint → ℝ) (x : PlanePoint) (t neg : Bool) {A β : ℝ}
    (hA : 1 ≤ A) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hw : ∀ y ∈ Ys, 0 ≤ w y) (hprob : (∑ y ∈ Ys, w y) ≤ 1)
    (hx : |radialChartPoint t x 0| ≤ 1)
    (hchart : ∀ y ∈ Ys, |radialChartSlope t x y| ≤ 1 ∧
      radialChartPoint t (pinnedRadialDirection x y) =
        if neg then -radialSlopeDirection (radialChartSlope t x y)
        else radialSlopeDirection (radialChartSlope t x y))
    (hline : ∀ m ≤ n, ∀ L : DyadicCellAddress,
      radialPinCellWeight Ys w (fun y => dyadicTubeLabel m (radialJoiningParameters t x y)) L ≤
        A * FrostmanDyadic.side m ^ β) :
    ∀ (v : PlanePoint) (r : ℝ), FrostmanDyadic.side n ≤ r → r ≤ 1 →
      radialDirectionBallMass Ys w (pinnedRadialDirection x) v r ≤ (288 * A) * r ^ β := by
  classical
  intro v r hδ hr1
  have hr := (FrostmanDyadic.side_pos n).trans_le hδ
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hcoeff : 0 ≤ (288 * A) * r ^ β := by positivity
  by_cases hrsmall : 16 * r < 1
  · let B := Ys.filter (fun y => pinnedRadialDirection x y ∈ Metric.ball v r)
    change (∑ y ∈ B, w y) ≤ _
    by_cases hB : B.Nonempty
    · obtain ⟨z, hz⟩ := hB
      obtain ⟨hzY, hzB⟩ := mem_filter.mp hz
      obtain ⟨m, hmlo, hmhi⟩ := exists_side_window (show 0 < 16 * r by positivity) hrsmall
      have hmn : m ≤ n := by
        by_contra h
        have hanti := FrostmanDyadic.side_antitone (le_of_lt (lt_of_not_ge h))
        linarith only [hanti, hδ, hmlo, hr]
      obtain ⟨U, hU, hcover⟩ :=
        dyadicClosedBall_covered_by_nine m (radialJoiningParameters t x z) hmlo
      let lab (y : PlanePoint) := dyadicTubeLabel m (radialJoiningParameters t x y)
      have hmaps : ∀ y ∈ B, lab y ∈ U := by
        intro y hy
        obtain ⟨hyY, hyB⟩ := mem_filter.mp hy
        have hdist : dist (pinnedRadialDirection x y) (pinnedRadialDirection x z) < 2 * r := by
          have hy' := Metric.mem_ball.mp hyB
          have hz' := Metric.mem_ball.mp hzB
          have h := dist_triangle (pinnedRadialDirection x y) v (pinnedRadialDirection x z)
          rw [dist_comm v (pinnedRadialDirection x z)] at h
          linarith only [hy', hz', h]
        have hdir :
            dist (radialSlopeDirection (radialChartSlope t x y))
                (radialSlopeDirection (radialChartSlope t x z)) =
              dist (pinnedRadialDirection x y) (pinnedRadialDirection x z) := by
          rw [← radialChartPoint_dist t (pinnedRadialDirection x z) (pinnedRadialDirection x y),
            (hchart y hyY).2, (hchart z hzY).2]
          cases neg <;> simp
        have hslope := radialSlopeDirection_inverse_bound (hchart y hyY).1 (hchart z hzY).1
        rw [hdir] at hslope
        have hparam := radialChart_parameters_dist_le t x (radialChartSlope t x y)
          (radialChartSlope t x z) hx
        have hmem : radialJoiningParameters t x y ∈
            Metric.closedBall (radialJoiningParameters t x z) (16 * r) := by
          apply Metric.mem_closedBall.mpr
          change dist (lineParameters _ _) (lineParameters _ _) ≤ _
          linarith only [hparam, hslope, hdist]
        obtain ⟨Q, hQ⟩ := Set.mem_iUnion.mp (hcover hmem)
        obtain ⟨hQU, hlabel⟩ := Set.mem_iUnion.mp hQ
        change lab y = Q at hlabel
        rwa [hlabel]
      calc
        _ = ∑ L ∈ U, ∑ y ∈ B.filter (fun y => lab y = L), w y :=
          (sum_fiberwise_of_maps_to hmaps w).symm
        _ ≤ ∑ L ∈ U, radialPinCellWeight Ys w lab L := by
          refine sum_le_sum fun L _ => ?_
          unfold radialPinCellWeight
          refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => hw y (mem_filter.mp hy).1
          intro y hy
          obtain ⟨hyB, hyL⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp hyB).1, hyL⟩
        _ ≤ ∑ _L ∈ U, A * FrostmanDyadic.side m ^ β :=
          sum_le_sum fun L _ => hline m hmn L
        _ = (U.card : ℝ) * (A * FrostmanDyadic.side m ^ β) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 9 * (A * FrostmanDyadic.side m ^ β) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hU)
            (mul_nonneg hA₀ (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le β))
        _ ≤ 9 * (A * (32 * r ^ β)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (FrostmanDyadic.side_pos m).le (by linarith only [hmhi]) hβ₀).trans
              (radialDirection_rpow_scale hr.le hβ₁ (C := 32) (by norm_num))) hA₀
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, sum_empty]
      exact hcoeff
  · have hlo : 1 ≤ 16 * r := le_of_not_gt hrsmall
    calc
      _ ≤ ∑ y ∈ Ys, w y := radialDirectionBallMass_le_total Ys w _ hw v r
      _ ≤ 1 := hprob
      _ ≤ 16 * r := hlo
      _ ≤ 16 * r ^ β := mul_le_mul_of_nonneg_left (radialDirection_le_rpow hr hr1 hβ₁) (by norm_num)
      _ ≤ (288 * A) * r ^ β :=
        mul_le_mul_of_nonneg_right (by linarith only [hA]) (Real.rpow_nonneg hr.le _)

/-- Retaining one class of fine-cell weights and choosing one actual
direction in each cell gives a uniform nonconcentrated direction set.
The mass threshold `m` is the amount available after removing light
cells and dividing by the number `J` of weight classes. -/
theorem exists_radialDirectionCellSubset_of_ballMass {Y : Type*} (n : ℕ)
    (Ys : Finset Y) (w : Y → ℝ) (d : Y → PlanePoint) {A β m v : ℝ} {J : ℕ}
    (hA : 1 ≤ A) (hβ₁ : β ≤ 1) (hm : 0 < m)
    (hw : ∀ y ∈ Ys, 0 ≤ w y) (hprob : (∑ y ∈ Ys, w y) ≤ 1)
    (hv : 0 < v) (hJ : 0 < J) (hmax : 1 < (2 : ℝ) ^ J * v)
    (hkeep : (J : ℝ) * m ≤ (∑ y ∈ Ys, w y) -
      ((Ys.image (fun y => dyadicPointLabel n (d y))).card : ℝ) * v)
    (hball : ∀ (z : PlanePoint) (r : ℝ), FrostmanDyadic.side n ≤ r → r ≤ 1 →
      radialDirectionBallMass Ys w d z r ≤ A * r ^ β) :
    ∃ S : Finset PlanePoint, S ⊆ Ys.image d ∧ dyadicPointCount n S = S.card ∧
      IsDyadicBallNonconcentrated n β (8 * A / m) S := by
  classical
  let lab (y : Y) := dyadicPointLabel n (d y)
  let W := radialPinCellWeight Ys w lab
  obtain ⟨P, hP, p, hp, hbin, hretain⟩ :=
    exists_radial_pin_cell_weight_class Ys w lab hw hprob hv hJ hmax
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hmW : m ≤ ∑ Q ∈ P, W Q :=
    le_of_mul_le_mul_left (hkeep.trans hretain) hJpos
  have hPne : P.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty] at hmW
    exact (not_le_of_gt hm) hmW
  have hpick (Q : DyadicCellAddress) (hQ : Q ∈ P) : ∃ y ∈ Ys, lab y = Q :=
    mem_image.mp (hP hQ)
  choose pick hpick_mem hpick_lab using hpick
  let R (Q : DyadicCellAddress) := if hQ : Q ∈ P then d (pick Q hQ) else 0
  let S := P.image R
  have hRpick (Q : DyadicCellAddress) (hQ : Q ∈ P) : R Q = d (pick Q hQ) := by
    simp only [R, dite_eq_left hQ]
  have hRlab (Q : DyadicCellAddress) (hQ : Q ∈ P) : dyadicPointLabel n (R Q) = Q := by
    rw [hRpick Q hQ]
    exact hpick_lab Q hQ
  have hlabels (C : Finset DyadicCellAddress) (hC : C ⊆ P) :
      dyadicPointCells n (C.image R) = C := by
    unfold dyadicPointCells
    rw [Finset.image_image]
    ext L
    constructor
    · intro hL
      obtain ⟨Q, hQ, hQL⟩ := mem_image.mp hL
      change dyadicPointLabel n (R Q) = L at hQL
      rwa [← hQL, hRlab Q (hC hQ)]
    · intro hL
      exact mem_image.mpr ⟨L, hL, hRlab L (hC hL)⟩
  have hRinj : Set.InjOn R (P : Set DyadicCellAddress) := by
    intro Q hQ L hL h
    exact (hRlab Q hQ).symm.trans ((congrArg (dyadicPointLabel n) h).trans (hRlab L hL))
  have hP' : dyadicPointCells n S = P := hlabels P (fun _ hQ => hQ)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hy
    exact Finset.mem_image.mpr ⟨pick Q hQ, hpick_mem Q hQ, (hRpick Q hQ).symm⟩
  · change dyadicPointCount n S = (P.image R).card
    rw [dyadicPointCount, hP', Finset.card_image_of_injOn hRinj]
  · refine ⟨hPne.image R, ?_⟩
    intro z r hδ hr1
    have hr := (FrostmanDyadic.side_pos n).trans_le hδ
    let C := P.filter fun Q => R Q ∈ Metric.ball z r
    have hCP : C ⊆ P := filter_subset _ _
    have hSfilter : S.filter (fun y => y ∈ Metric.ball z r) = C.image R := by
      ext y
      simp only [S, C, mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hy⟩
        exact ⟨Q, ⟨hQ, hy⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ, hy⟩, rfl⟩
        exact ⟨⟨Q, hQ, rfl⟩, hy⟩
    have hWball : (∑ Q ∈ C, W Q) ≤ radialDirectionBallMass Ys w d z (4 * r) := by
      have hnear (y : Y) (hQ : lab y ∈ C) : d y ∈ Metric.ball z (4 * r) := by
        obtain ⟨hQP, hQball⟩ := mem_filter.mp hQ
        have hrepresentative : R (lab y) ∈ FrostmanDyadic.cell n (lab y) :=
          hRlab (lab y) hQP
        have htarget : d y ∈ FrostmanDyadic.cell n (lab y) := rfl
        have hdist := Metric.mem_ball.mp (cell_subset_ball hrepresentative htarget)
        have hcenter := Metric.mem_ball.mp hQball
        apply Metric.mem_ball.mpr
        have ht := dist_triangle (d y) (R (lab y)) z
        linarith only [ht, hdist, hcenter, hδ]
      calc
        _ = ∑ y ∈ Ys, if lab y ∈ C then w y else 0 := by
          simp only [W, radialPinCellWeight, sum_filter]
          rw [sum_comm]
          simp only [Finset.sum_ite_eq]
        _ ≤ ∑ y ∈ Ys, if d y ∈ Metric.ball z (4 * r) then w y else 0 := by
          refine sum_le_sum fun y hy => ?_
          by_cases hQ : lab y ∈ C
          · rw [ite_eq_left hQ, ite_eq_left (hnear y hQ)]
          · rw [ite_eq_right hQ]
            split_ifs
            · exact hw y hy
            · exact le_rfl
        _ = radialDirectionBallMass Ys w d z (4 * r) := by
          simp only [radialDirectionBallMass, sum_filter]
    have hBall : radialDirectionBallMass Ys w d z (4 * r) ≤ 4 * A * r ^ β := by
      have hA₀ := zero_le_one.trans hA
      by_cases hbig : 4 * r ≤ 1
      · have henlarge : FrostmanDyadic.side n ≤ 4 * r := by linarith only [hδ, hr]
        calc
          _ ≤ A * (4 * r) ^ β := hball z (4 * r) henlarge hbig
          _ ≤ A * (4 * r ^ β) :=
            mul_le_mul_of_nonneg_left (radialDirection_rpow_scale hr.le hβ₁ (by norm_num)) hA₀
          _ = _ := by ring
      · have hbase : r ≤ r ^ β := radialDirection_le_rpow hr hr1 hβ₁
        calc
          _ ≤ ∑ y ∈ Ys, w y := radialDirectionBallMass_le_total Ys w d hw z _
          _ ≤ 1 := hprob
          _ ≤ 4 * r := (lt_of_not_ge hbig).le
          _ ≤ 4 * r ^ β := mul_le_mul_of_nonneg_left hbase (by norm_num)
          _ ≤ (4 * A) * r ^ β :=
            mul_le_mul_of_nonneg_right (by linarith only [hA]) (Real.rpow_nonneg hr.le _)
    have hlo : p * (C.card : ℝ) ≤ ∑ Q ∈ C, W Q := by
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using
        (sum_le_sum (fun Q hQ => (hbin Q (hCP hQ)).1) :
          (∑ _Q ∈ C, p) ≤ ∑ Q ∈ C, W Q)
    have hhi : (∑ Q ∈ P, W Q) ≤ 2 * p * (P.card : ℝ) := by
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using
        (sum_le_sum (fun Q hQ => (hbin Q hQ).2) :
          (∑ Q ∈ P, W Q) ≤ ∑ _Q ∈ P, 2 * p)
    have hkey : (C.card : ℝ) * m ≤ (8 * A * r ^ β) * (P.card : ℝ) := by
      calc
        _ ≤ (C.card : ℝ) * (2 * p * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hmW.trans hhi) (by positivity)
        _ = (p * (C.card : ℝ)) * (2 * (P.card : ℝ)) := by ring
        _ ≤ (4 * A * r ^ β) * (2 * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (hlo.trans (hWball.trans hBall)) (by positivity)
        _ = _ := by ring
    unfold dyadicBallPointCount dyadicPointCount
    rw [hSfilter, hlabels C hCP, hP']
    apply le_of_mul_le_mul_right _ hm
    have heq : (8 * A / m * r ^ β * (P.card : ℝ)) * m =
        (8 * A * r ^ β) * (P.card : ℝ) := by
      calc
        _ = (8 * A / m * m) * r ^ β * (P.card : ℝ) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hm.ne']
    exact hkey.trans_eq heq.symm

/-- At scale `2⁻ⁿ`, all directions of norm at most one occupy at most
`(3 ⋅ 2ⁿ)²` global dyadic cells, including the cells on the positive
boundary of the coordinate square. -/
theorem radialDirection_occupied_card_le {Y : Type*} (n : ℕ)
    (Ys : Finset Y) (d : Y → PlanePoint) (hd : ∀ y ∈ Ys, ‖d y‖ ≤ 1) :
    (Ys.image (fun y => dyadicPointLabel n (d y))).card ≤ (3 * (2 : ℕ) ^ n) ^ 2 := by
  let R := (2 : ℤ) ^ n
  let I := Finset.Icc (-R) R
  have hscale : (R : ℝ) * FrostmanDyadic.side n = 1 := by
    rw [mul_comm]
    simpa only [R, Int.cast_pow, Int.cast_ofNat] using osSide_mul_two_pow n
  have hδ := FrostmanDyadic.side_pos n
  have hsub : (Ys.image (fun y => dyadicPointLabel n (d y))) ⊆ I ×ˢ I := by
    intro Q hQ
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hQ
    have hcoord (j : Fin 2) : FrostmanDyadic.coord n (d y) j ∈ I := by
      have habs : |d y j| ≤ 1 := by
        have h := (PiLp.norm_apply_le (d y) j).trans (hd y hy)
        simpa only [Real.norm_eq_abs] using h
      have hlo : ((-R : ℤ) : ℝ) ≤ d y j / FrostmanDyadic.side n := by
        apply (le_div_iff₀ hδ).mpr
        rw [Int.cast_neg, neg_mul, hscale]
        exact (abs_le.mp habs).1
      have hhi : d y j / FrostmanDyadic.side n ≤ (R : ℝ) := by
        apply (div_le_iff₀ hδ).mpr
        rw [hscale]
        exact (abs_le.mp habs).2
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo, ?_⟩
      exact (Int.floor_mono hhi).trans_eq (Int.floor_intCast R)
    exact Finset.mem_product.mpr ⟨hcoord 0, hcoord 1⟩
  have hcard : I.card ≤ 3 * (2 : ℕ) ^ n := by
    have heq : R + 1 - -R = ((2 * (2 : ℕ) ^ n + 1 : ℕ) : ℤ) := by
      simp only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring
    change (Finset.Icc (-R) R).card ≤ _
    rw [Int.card_Icc, heq, Int.toNat_natCast]
    have hN : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by norm_num)
    omega
  calc
    _ ≤ (I ×ˢ I).card := card_le_card hsub
    _ ≤ (3 * (2 : ℕ) ^ n) ^ 2 := by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hcard hcard

end

end Kolmogorov.PointToSet
