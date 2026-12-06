/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanDyadic
import EffectiveDimension.Distance.PinnedGridAtoms
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import EffectiveDimension.Distance.PinnedMeasureDeficit

/-!
# Dyadic cells for pinned measure retention

Stull, arXiv:2207.12501v2, Lemma 36(ii). A dyadic lattice gives
bounded overlap for open balls and a bounded number of cells near
each rational approximation at the given precision.
-/

namespace Kolmogorov.PointToSet

open Filter Function MeasureTheory Set FrostmanDyadic
open scoped ENNReal

noncomputable section

/-- The rational lower-left corner of a planar dyadic cell. -/
def pinnedDyadicCorner (n : ℕ) (a : Index) : Fin 2 → ℚ :=
  ![(a.1 : ℚ) * (2 : ℚ)⁻¹ ^ n, (a.2 : ℚ) * (2 : ℚ)⁻¹ ^ n]

/-- The lower-left corner represented as an index of the Euclidean presentation. -/
def pinnedDyadicCornerIndex (n : ℕ) (a : Index) : ℕ :=
  @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) (pinnedDyadicCorner n a)

private theorem pinnedDyadicCorner_apply (n : ℕ) (a : Index) (i : Fin 2) :
    (euclideanPresentation 2).ι (pinnedDyadicCornerIndex n a) i =
      ((![(a.1 : ℝ), (a.2 : ℝ)]) i) * side n := by
  fin_cases i <;>
    simp [pinnedDyadicCornerIndex, pinnedDyadicCorner, euclideanPresentation, side,
      one_div]

private theorem pinnedDyadicCorner_label (n : ℕ) (a : Index) :
    label n ((euclideanPresentation 2).ι (pinnedDyadicCornerIndex n a)) = a := by
  apply Prod.ext
  · change coord n _ 0 = a.1
    rw [coord, pinnedDyadicCorner_apply]
    simp [mul_div_cancel_right₀ _ (side_pos n).ne']
  · change coord n _ 1 = a.2
    rw [coord, pinnedDyadicCorner_apply]
    simp [mul_div_cancel_right₀ _ (side_pos n).ne']

private theorem side_add_two (r : ℕ) : dyadicRadius r = 4 * side (r+2) := by
  rw [side, dyadicRadius, pow_add]
  norm_num [one_div]
  ring

/-- Each point of the cell has its rational corner within the open precision ball. -/
theorem pinnedDyadicCell_subset_ball (r : ℕ) (a : Index) :
    cell (r+2) a ⊆ Metric.ball ((euclideanPresentation 2).ι
      (pinnedDyadicCornerIndex (r+2) a)) (dyadicRadius r) := by
  intro y hy
  let q := (euclideanPresentation 2).ι (pinnedDyadicCornerIndex (r+2) a)
  have hq : q ∈ cell (r+2) a := pinnedDyadicCorner_label _ _
  have hdiam : edist y q ≤ ENNReal.ofReal (2 * side (r+2)) :=
    (Metric.edist_le_ediam_of_mem hy hq).trans (ediam_cell_le _ _)
  have hd : dist y q ≤ 2 * side (r+2) := by
    rw [edist_dist] at hdiam
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (side_pos (r+2)).le)).mp hdiam
  exact Metric.mem_ball.mpr (hd.trans_lt (by rw [side_add_two]; linarith [side_pos (r+2)]))

private def labelWindow (k : ℤ) := (Finset.Icc (-k) k) ×ˢ (Finset.Icc (-k) k)

private theorem labelWindow_sub_mem {n : ℕ} {k : ℤ} {x y : PlanePoint}
    (h : dist y x < (k : ℝ) * side n) :
    ((label n y).1 - (label n x).1, (label n y).2 - (label n x).2) ∈ labelWindow k := by
  have coord_bounds (i : Fin 2) : coord n y i - coord n x i ∈ Finset.Icc (-k) k := by
    have habs := (coord_distance_le y x i).trans_lt h
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    have h₁ : x i / side n - (k : ℝ) ≤ y i / side n := by
      apply (le_div_iff₀ (side_pos n)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (side_pos n).ne']
      linarith
    have h₂ : y i / side n ≤ x i / side n + (k : ℝ) := by
      apply (div_le_iff₀ (side_pos n)).mpr
      rw [add_mul, div_mul_cancel₀ _ (side_pos n).ne']
      linarith
    have hfloor₁ := Int.floor_mono h₁
    have hfloor₂ := Int.floor_mono h₂
    rw [Int.floor_sub_intCast] at hfloor₁
    rw [Int.floor_add_intCast] at hfloor₂
    rw [Finset.mem_Icc]
    change -k ≤ ⌊y i / side n⌋ - ⌊x i / side n⌋ ∧
      ⌊y i / side n⌋ - ⌊x i / side n⌋ ≤ k
    omega
  exact Finset.mem_product.mpr ⟨coord_bounds 0, coord_bounds 1⟩

private theorem pinnedDyadicCell_tsum (μ : Measure PlanePoint) (n : ℕ) :
    (∑' a : Index, μ (cell n a)) = μ univ := by
  have hD : Pairwise (Disjoint on cell n) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  have hU : (⋃ a : Index, cell n a) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨label n y, rfl⟩
  rw [← measure_iUnion hD (measurableSet_cell n), hU]

/-- At any precision the total mass of the open balls centered at the finer
dyadic corners is bounded by a fixed multiple of the entire measure. -/
theorem pinnedDyadicBall_tsum_le (μ : Measure PlanePoint) (r : ℕ) :
    (∑' a : Index, μ (Metric.ball ((euclideanPresentation 2).ι
      (pinnedDyadicCornerIndex (r+2) a)) (dyadicRadius r))) ≤ 81 * μ univ := by
  let n := r + 2
  let W := labelWindow 4
  let shift (a b : Index) : Index := (a.1 + b.1, a.2 + b.2)
  let B (a : Index) := Metric.ball ((euclideanPresentation 2).ι
    (pinnedDyadicCornerIndex n a)) (dyadicRadius r)
  have cover (a : Index) : B a ⊆ ⋃ b ∈ W, cell n (shift a b) := by
    intro y hy
    let q := (euclideanPresentation 2).ι (pinnedDyadicCornerIndex n a)
    have hd : dist y q < ((4 : ℤ) : ℝ) * side n := by
      change dist y q < 4 * side (r+2)
      rw [← side_add_two]
      exact Metric.mem_ball.mp hy
    have hb := labelWindow_sub_mem hd
    have hq : label n q = a := pinnedDyadicCorner_label n a
    rw [hq] at hb
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hb, ?_⟩⟩
    change label n y = shift a ((label n y).1 - a.1, (label n y).2 - a.2)
    apply Prod.ext <;> dsimp [shift] <;> omega
  have row (b : Index) : (∑' a : Index, μ (cell n (shift a b))) = μ univ := by
    let e : Index ≃ Index :=
      { toFun := fun a => shift a b
        invFun := fun a => (a.1 - b.1, a.2 - b.2)
        left_inv := fun a => by apply Prod.ext <;> dsimp [shift] <;> omega
        right_inv := fun a => by apply Prod.ext <;> dsimp [shift] <;> omega }
    exact (e.tsum_eq (fun a => μ (cell n a))).trans (pinnedDyadicCell_tsum μ n)
  calc
    _ ≤ ∑' a : Index, ∑ b ∈ W, μ (cell n (shift a b)) :=
      ENNReal.tsum_le_tsum fun a =>
        (measure_mono (cover a)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ b ∈ W, ∑' a : Index, μ (cell n (shift a b)) := by
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    _ = 81 * μ univ := by
      simp [row, W, labelWindow, Finset.card_product, Int.card_Icc, nsmul_eq_mul]

private theorem pinnedPrecision_le_corner (A : Set ℕ) (y : PlanePoint) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius r) :
    precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) ≤
      oracleNatComplexity A i := by
  have h : precisionComplexity (euclideanPresentation 2) A y (dyadicRadius r) ≤
      (oracleNatComplexity A i : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

/-- If the mass of each open corner ball is bounded by its base-oracle complexity
weight times a scale factor, no fixed second oracle can save more than the scale
cost and a summable safety margin at almost every point. -/
theorem pinnedPrecisionDeficit_ae_of_dyadicBallWeights
    (μ : Measure PlanePoint) (A J : Set ℕ) (pad tail : ℕ → ℕ)
    (hdom : ∀ r a, μ (Metric.ball ((euclideanPresentation 2).ι
      (pinnedDyadicCornerIndex (r+2) a)) (dyadicRadius r)) ≤
      2 ^ pad r * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (pinnedDyadicCornerIndex (r+2) a))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤) :
    ∀ᵐ y ∂μ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) + (pad r + tail r) := by
  let bad (r : ℕ) := {y : PlanePoint |
    precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) + (pad r + tail r) <
      precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r)}
  have mass (r : ℕ) : μ (bad r) ≤ 289 * (2 : ℝ≥0∞)⁻¹ ^ tail r := by
    let n := r + 2
    let W := labelWindow 8
    let center (i : ℕ) := (euclideanPresentation 2).ι i
    let a (i : ℕ) (b : Index) : Index :=
      ((label n (center i)).1 + b.1, (label n (center i)).2 + b.2)
    let corner (i : ℕ) (b : Index) := pinnedDyadicCornerIndex n (a i b)
    let K (i : ℕ) := oracleNatComplexity J i
    let U (i : ℕ) (b : Index) :=
      if K i + (pad r + tail r) < oracleNatComplexity A (corner i b) then
        cell n (a i b) else ∅
    have cover : bad r ⊆ ⋃ i : ℕ, ⋃ b ∈ W, U i b := by
      intro y hy
      obtain ⟨i, hi, hk⟩ := staticPointDimensions_attained
        (euclideanPresentation 2) J y (dyadicRadius r) (dyadicRadius_pos r)
      have hJ : precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) = K i := by
        simp [precisionComplexityNat, hk, K]
      let q := center (pinnedDyadicCornerIndex n (label n y))
      have hyq : dist y q < dyadicRadius r :=
        pinnedDyadicCell_subset_ball r (label n y) rfl
      have hpq : dist q (center i) < ((8 : ℤ) : ℝ) * side n := by
        have htri := dist_triangle q y (center i)
        rw [dist_comm q y] at htri
        change dist (center i) y < dyadicRadius r at hi
        rw [dist_comm (center i) y] at hi
        have he : ((8 : ℤ) : ℝ) * side n = 2 * dyadicRadius r := by
          rw [side_add_two]
          norm_num [n]
          ring
        rw [he]
        linarith only [htri, hyq, hi]
      have hwin := labelWindow_sub_mem hpq
      change ((label n q).1 - (label n (center i)).1,
        (label n q).2 - (label n (center i)).2) ∈ W at hwin
      have hlabel : label n q = label n y := pinnedDyadicCorner_label _ _
      rw [hlabel] at hwin
      let b := ((label n y).1 - (label n (center i)).1,
        (label n y).2 - (label n (center i)).2)
      have hby : a i b = label n y := by
        apply Prod.ext <;> dsimp [a, b] <;> omega
      have hkA := pinnedPrecision_le_corner A y r (corner i b) (by
        rw [dist_comm]
        simpa only [corner, hby] using hyq)
      have hlt : K i + (pad r + tail r) < oracleNatComplexity A (corner i b) := by
        change precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) +
          (pad r + tail r) < precisionComplexityNat (euclideanPresentation 2) A y
            (dyadicRadius r) at hy
        rw [hJ] at hy
        exact hy.trans_le hkA
      refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hwin, ?_⟩⟩⟩
      simp [U, hlt, cell, hby]
    have atom (i : ℕ) (b : Index) :
        μ (U i b) ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ K i := by
      by_cases h : K i + (pad r + tail r) < oracleNatComplexity A (corner i b)
      · rw [show U i b = cell n (a i b) from ite_eq_left h]
        calc
          _ ≤ μ (Metric.ball (center (corner i b)) (dyadicRadius r)) :=
            measure_mono (pinnedDyadicCell_subset_ball r _)
          _ ≤ 2 ^ pad r * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (corner i b) :=
            hdom r (a i b)
          _ ≤ 2 ^ pad r * (2 : ℝ≥0∞)⁻¹ ^ (pad r + (tail r + K i)) := by
            have hk : pad r + (tail r + K i) ≤ oracleNatComplexity A (corner i b) := by
              omega
            have hwgt := pow_le_pow_of_le_one
              (by norm_num : (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹)
              (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) hk
            exact mul_le_mul_right hwgt _
          _ = _ := by
            rw [pow_add, ← mul_assoc, ← mul_pow,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul, pow_add]
      · simp [U, h]
    calc
      μ (bad r) ≤ μ (⋃ i : ℕ, ⋃ b ∈ W, U i b) := measure_mono cover
      _ ≤ ∑' i : ℕ, μ (⋃ b ∈ W, U i b) := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, (289 * (2 : ℝ≥0∞)⁻¹ ^ tail r) * (2 : ℝ≥0∞)⁻¹ ^ K i := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc
          _ ≤ ∑ b ∈ W, μ (U i b) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _b ∈ W, (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ K i :=
            Finset.sum_le_sum fun b _ => atom i b
          _ = _ := by simp [W, labelWindow, Finset.card_product, Int.card_Icc, nsmul_eq_mul,
            mul_assoc]
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        simpa only [mul_one] using mul_le_mul_right (oracle_kraft J)
          (289 * (2 : ℝ≥0∞)⁻¹ ^ tail r)
  have hsum : (∑' r, μ (bad r)) < ⊤ := by
    refine (ENNReal.tsum_le_tsum mass).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) htail
  have hfin := ae_finite_setOfPred_mem (μ := μ) (s := bad) hsum.ne
  filter_upwards [hfin] with y hy
  obtain ⟨R, hR⟩ := hy.bddAbove
  refine ⟨R+1, fun r hr => le_of_not_gt ?_⟩
  intro hf
  have hk : r ≤ R := hR (show r ∈ {i | y ∈ bad i} from hf)
  omega

end

end Kolmogorov.PointToSet
