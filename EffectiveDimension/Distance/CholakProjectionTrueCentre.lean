/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionBounds
import EffectiveDimension.Line.AdvisedPointChain

/-!
# The true centre of a direction

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5. The centre read
from a long prefix of `A ⊕ e` is the precision-`r` floor of the first
rational point named for `e`. This file records its geometry: it lies in
the chart around the fixed rational `realDyadicGrid e 5`, its grid code
costs at most the grid code of `e` plus a logarithm, and its coarse
parents bound the precision complexity of `e`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

theorem coord_dist_le {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |p i - q i| ≤ dist p q := by
  have := PiLp.dist_apply_le p q i
  rwa [Real.dist_eq] at this

theorem dyadicRadius_eq (r : ℕ) : dyadicRadius r = 1 / (2 : ℝ) ^ r := by
  unfold dyadicRadius
  rw [inv_pow, one_div]

theorem indexVector_close (e : EuclideanSpace ℝ (Fin 2)) (r : ℕ) (i : Fin 2) :
    |(indexVector (euclideanPointIndex e r) i : ℝ) - e i| < 1 / 2 ^ r := by
  have h := euclideanPointIndex_spec e r
  rw [euclideanPresentation_ι_eq, dyadicRadius_eq] at h
  have := coord_dist_le (rationalEuclideanPoint (indexVector (euclideanPointIndex e r))) e i
  simp only [rationalEuclideanPoint_apply] at this
  linarith

theorem grid_coord_close (g : Q2) (r : ℕ) (i : Fin 2) :
    0 ≤ (g i : ℝ) - (grid g r i : ℚ) ∧ (g i : ℝ) - (grid g r i : ℚ) < 1 / 2 ^ r := by
  obtain ⟨h1, h2⟩ := rationalDyadicFloor_error (g i) r
  have h1' : ((0 : ℚ) : ℝ) ≤ ((g i - rationalDyadicFloor (g i) r : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2' : ((g i - rationalDyadicFloor (g i) r : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ r : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  refine ⟨h1', ?_⟩
  rw [one_div, ← inv_pow]
  exact h2'

theorem trueCentre_close (e : EuclideanSpace ℝ (Fin 2)) (r : ℕ) (i : Fin 2) :
    |(trueCentre e r i : ℝ) - e i| < 2 / 2 ^ r := by
  have h1 := indexVector_close e r i
  have h2 := grid_coord_close (indexVector (euclideanPointIndex e r)) r i
  have h3 : (trueCentre e r i : ℝ) = (grid (indexVector (euclideanPointIndex e r)) r i : ℚ) :=
    rfl
  rw [h3]
  have := abs_sub_le ((grid (indexVector (euclideanPointIndex e r)) r i : ℚ) : ℝ)
    (indexVector (euclideanPointIndex e r) i : ℝ) (e i)
  rw [abs_sub_comm ((grid (indexVector (euclideanPointIndex e r)) r i : ℚ) : ℝ)
    (indexVector (euclideanPointIndex e r) i : ℝ), abs_of_nonneg h2.1] at this
  have : (2 : ℝ) / 2 ^ r = 1 / 2 ^ r + 1 / 2 ^ r := by ring
  linarith [h2.2]

/-! ## The chart -/

/-- The fixed rational chart point near `e`. -/
def chartPoint (e : EuclideanSpace ℝ (Fin 2)) : Q2 := realDyadicGrid e 5

theorem chartPoint_close (e : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |(e i : ℝ) - chartPoint e i| ≤ 1 / 32 := by
  obtain ⟨h1, h2⟩ := realDyadicFloor_error (e i) 5
  rw [dyadicRadius_eq] at h2
  show |(e i : ℝ) - (realDyadicFloor (e i) 5 : ℚ)| ≤ 1 / 32
  rw [abs_of_nonneg h1]
  have : (1 : ℝ) / 2 ^ 5 = 1 / 32 := by norm_num
  linarith

theorem unit_coords {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    (e 0 : ℝ) ^ 2 + (e 1 : ℝ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_eq e
  rw [he, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  have h0 : 0 ≤ (e 0 : ℝ) ^ 2 + (e 1 : ℝ) ^ 2 := by positivity
  have := Real.sq_sqrt h0
  rw [← h] at this
  linarith

theorem unit_coord_le {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (i : Fin 2) :
    |(e i : ℝ)| ≤ 1 := by
  have h := unit_coords he
  have hall : ∀ j : Fin 2, (e j : ℝ) ^ 2 ≤ 1 := Fin.forall_fin_two.mpr
    ⟨by nlinarith [sq_nonneg (e 1 : ℝ)], by nlinarith [sq_nonneg (e 0 : ℝ)]⟩
  exact (sq_le_one_iff_abs_le_one _).mp (hall i)

theorem chartPoint_le {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (i : Fin 2) :
    |(chartPoint e i : ℝ)| ≤ 3 / 2 := by
  have h1 := chartPoint_close e i
  have h2 := unit_coord_le he i
  have := abs_sub_abs_le_abs_sub (chartPoint e i : ℝ) (e i)
  rw [abs_sub_comm] at this
  linarith

theorem trueCentre_chartOK {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {r : ℕ}
    (hr : 5 ≤ r) : chartOK (chartPoint e) r (trueCentre e r) := by
  set g := trueCentre e r
  have hp : (2 : ℝ) ^ 5 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hη : (2 : ℝ) / 2 ^ r ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcoord (i : Fin 2) : |(g i : ℝ) - chartPoint e i| ≤ 1 / 8 := by
    have h1 := trueCentre_close e r i
    have h2 := chartPoint_close e i
    have := abs_sub_le (g i : ℝ) (e i) (chartPoint e i)
    linarith
  have hsum := unit_coords he
  have hd0 := abs_lt.mp (trueCentre_close e r 0)
  have hd1 := abs_lt.mp (trueCentre_close e r 1)
  have he0 := abs_le.mp (unit_coord_le he 0)
  have he1 := abs_le.mp (unit_coord_le he 1)
  set η : ℝ := 2 / 2 ^ r
  have hη0 : 0 < η := by positivity
  have habs : |(e 0 : ℝ)| + |(e 1 : ℝ)| ≤ 3 / 2 := by
    have : (|(e 0 : ℝ)| + |(e 1 : ℝ)|) ^ 2 ≤ (3 / 2) ^ 2 := by
      nlinarith [sq_abs (e 0 : ℝ), sq_abs (e 1 : ℝ), sq_nonneg (|(e 0 : ℝ)| - |(e 1 : ℝ)|)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp this
  have hsq (i : Fin 2) : |(g i : ℝ) ^ 2 - (e i) ^ 2| ≤ η * (2 * |(e i : ℝ)| + η) := by
    have hdi := (trueCentre_close e r i).le
    have : (g i : ℝ) ^ 2 - (e i) ^ 2 = ((g i : ℝ) - e i) * ((g i : ℝ) - e i + 2 * e i) := by
      ring
    rw [this, abs_mul]
    refine mul_le_mul hdi ?_ (abs_nonneg _) hη0.le
    calc |(g i : ℝ) - e i + 2 * e i| ≤ |(g i : ℝ) - e i| + |2 * (e i : ℝ)| := abs_add_le _ _
      _ ≤ η + 2 * |(e i : ℝ)| := by
        rw [abs_mul, abs_two]
        linarith
      _ = 2 * |(e i : ℝ)| + η := by ring
  have hcirc : |(g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 - 1| ≤ 9 / 2 ^ r := by
    have : (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 - 1 =
        ((g 0 : ℝ) ^ 2 - (e 0) ^ 2) + ((g 1 : ℝ) ^ 2 - (e 1) ^ 2) := by
      rw [← hsum]; ring
    rw [this]
    have h0 := hsq 0
    have h1 := hsq 1
    have hb : η * (2 * |(e 0 : ℝ)| + η) + η * (2 * |(e 1 : ℝ)| + η) ≤ 9 / 2 ^ r := by
      have : η * (2 * |(e 0 : ℝ)| + η) + η * (2 * |(e 1 : ℝ)| + η) =
          η * (2 * (|(e 0 : ℝ)| + |(e 1 : ℝ)|) + 2 * η) := by ring
      rw [this]
      have h9 : (9 : ℝ) / 2 ^ r = η * (9 / 2) := by
        simp only [η]; ring
      rw [h9]
      exact mul_le_mul_of_nonneg_left (by linarith) hη0.le
    exact (abs_add_le _ _).trans (by linarith)
  rw [chartOK_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h' : ((|g 0 - chartPoint e 0| : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by
      push_cast; exact hcoord 0
    exact Rat.cast_le.mp h'
  · have h' : ((|g 1 - chartPoint e 1| : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by
      push_cast; exact hcoord 1
    exact Rat.cast_le.mp h'
  · have h' : ((|dot g g - 1| : ℚ) : ℝ) ≤ ((9 / 2 ^ r : ℚ) : ℝ) := by
      push_cast [dot]
      convert hcirc using 2
      ring
    exact Rat.cast_le.mp h'

/-! ## The grid cost of the true centre -/

theorem floor_sub_floor_mem {a b : ℝ} (h : |a - b| < 1) :
    ⌊a⌋ - ⌊b⌋ = -1 ∨ ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a⌋ - ⌊b⌋ = 1 := by
  have h1 := abs_floor_sub_floor_le a b
  have h2 : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| < 2 := by linarith
  have h3 : |⌊a⌋ - ⌊b⌋| < 2 := by exact_mod_cast h2
  have := abs_lt.mp h3
  omega

/-- A nearby precision-`r` grid point, shifted by offsets in `{-1,0,1}`. -/
def nearShift (b : Fin 2 → Fin 3) (p : BitString × ℕ) : BitString :=
  vcode (pt2 (shiftCoord (vdec p.1 0) p.2 (((b 0 : ℕ) : ℤ) - 1))
    (shiftCoord (vdec p.1 1) p.2 (((b 1 : ℕ) : ℤ) - 1)))

theorem nearShift_computable (b : Fin 2 → Fin 3) : Computable (nearShift b) := by
  have hv := vdec_computable.comp (Computable.fst (α := BitString) (β := ℕ))
  have hc (i : Fin 2) : Computable (fun p : BitString × ℕ =>
      shiftCoord (vdec p.1 i) p.2 (((b i : ℕ) : ℤ) - 1)) :=
    shiftCoord_computable (computable_apply_coord hv i) Computable.snd (Computable.const _)
  exact vcode_computable.comp (pt2_computable (hc 0) (hc 1))

theorem trueCentre_eq_nearShift (e : EuclideanSpace ℝ (Fin 2)) (r : ℕ) :
    ∃ b : Fin 2 → Fin 3,
      vcode (trueCentre e r) = nearShift b (vcode (realDyadicGrid e r), r) := by
  set q := indexVector (euclideanPointIndex e r)
  have hk (i : Fin 2) : ∃ k : Fin 3, ⌊(q i : ℝ) * 2 ^ r⌋ - ⌊(e i : ℝ) * 2 ^ r⌋ = (k : ℤ) - 1 := by
    have hc := indexVector_close e r i
    have hP : (0 : ℝ) < 2 ^ r := by positivity
    have : |(q i : ℝ) * 2 ^ r - e i * 2 ^ r| < 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos hP]
      calc |(q i : ℝ) - e i| * 2 ^ r < 1 / 2 ^ r * 2 ^ r :=
            mul_lt_mul_of_pos_right hc hP
        _ = 1 := by field_simp
    rcases floor_sub_floor_mem this with h | h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  choose b hb using hk
  refine ⟨b, ?_⟩
  unfold nearShift
  congr 1
  rw [← pt2_eta (trueCentre e r)]
  simp only [vdec_vcode]
  have hi (i : Fin 2) : trueCentre e r i =
      shiftCoord (realDyadicGrid e r i) r (((b i : ℕ) : ℤ) - 1) := by
    unfold shiftCoord
    rw [show rationalDyadicFloor (realDyadicGrid e r i) r = realDyadicGrid e r i from
      rationalDyadicFloor_realDyadicFloor (e i) le_rfl]
    have hfl : ⌊q i * (2 : ℚ) ^ r⌋ = ⌊(q i : ℝ) * 2 ^ r⌋ := by
      rw [← Rat.floor_cast (α := ℝ)]
      push_cast; rfl
    have hbi := hb i
    change rationalDyadicFloor (q i) r = realDyadicFloor (e i) r + _
    unfold rationalDyadicFloor realDyadicFloor
    rw [hfl]
    have : ⌊(q i : ℝ) * 2 ^ r⌋ = ⌊(e i : ℝ) * 2 ^ r⌋ + (((b i : ℕ) : ℤ) - 1) := by
      rw [← hbi]; ring
    rw [this]
    push_cast
    ring
  rw [hi 0, hi 1]

theorem trueCentre_complexity_le (A : Set ℕ) :
    ∃ c : ℝ, ∀ (e : EuclideanSpace ℝ (Fin 2)) (r : ℕ),
      (oracleComplexity A (vcode (trueCentre e r)) : ℝ) ≤
        (oracleComplexity A (vcode (realDyadicGrid e r)) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_finite_cost A nearShift nearShift_computable
  refine ⟨c, fun e r => ?_⟩
  obtain ⟨b, hb⟩ := trueCentre_eq_nearShift e r
  rw [hb]
  exact hc b _ r

/-! ## Parents of the true centre -/

theorem trueCentre_parent_precision (A : Set ℕ) (e : EuclideanSpace ℝ (Fin 2)) {q r : ℕ}
    (hq : 2 ≤ q) (hqr : q < r) :
    precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (q - 2)) ≤
      oracleComplexity A (vcode (grid (trueCentre e r) q)) := by
  apply euclideanPrecisionComplexity_le_rationalVectorCode A 2 e (q - 2)
  set g := grid (trueCentre e r) q
  have hP : (2 : ℝ) ^ q ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hqr.le
  have hP2 : (2 : ℝ) * 2 ^ q ≤ 2 ^ r := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hqr
    rw [pow_succ] at this
    linarith
  have hcoord (i : Fin 2) : |(g i : ℝ) - e i| < 2 / 2 ^ q := by
    have h1 := grid_coord_close (trueCentre e r) q i
    have h2 := trueCentre_close e r i
    have h3 : (2 : ℝ) / 2 ^ r ≤ 1 / 2 ^ q := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have := abs_sub_le (g i : ℝ) (trueCentre e r i) (e i)
    rw [abs_sub_comm (g i : ℝ) (trueCentre e r i : ℝ)] at this
    have h1' : |((trueCentre e r i : ℚ) : ℝ) - (g i : ℚ)| < 1 / 2 ^ q := by
      rw [abs_of_nonneg h1.1]; exact h1.2
    have : (2 : ℝ) / 2 ^ q = 1 / 2 ^ q + 1 / 2 ^ q := by ring
    linarith
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [rationalEuclideanPoint_apply, Real.dist_eq]
  have hrad : dyadicRadius (q - 2) = 4 / 2 ^ q := by
    rw [dyadicRadius_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
    norm_num
  rw [hrad]
  have hpos : (0 : ℝ) < 4 / 2 ^ q := by positivity
  rw [Real.sqrt_lt' hpos]
  have s0 := sq_lt_sq' (by linarith [(abs_lt.mp (hcoord 0)).1]) (abs_lt.mp (hcoord 0)).2
  have s1 := sq_lt_sq' (by linarith [(abs_lt.mp (hcoord 1)).1]) (abs_lt.mp (hcoord 1)).2
  rw [sq_abs, sq_abs]
  have : (4 / (2 : ℝ) ^ q) ^ 2 = 2 * (2 / 2 ^ q) ^ 2 + 2 * (2 / 2 ^ q) ^ 2 := by ring
  nlinarith

end

end Kolmogorov.PointToSet.Cholak
