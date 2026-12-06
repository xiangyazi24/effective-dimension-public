/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionDecoder

/-!
# Geometric bounds for the two-strip decoder

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5, steps 6 and 7.

* The decoder offsets are at most `4B/τ + 1` when the determinant of the two
  centres is at least `τ` (`gridOffset_abs_le`).
* Two chart centres whose parents are not adjacent have determinant at least
  `2^{-q}/2` (`det2_ge_of_not_near`).
* Each kept centre has at most `9·2^b` kept centres with adjacent parents
  (`near_card_le`).
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Floors -/

theorem abs_floor_sub_floor_le (a b : ℝ) : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ |a - b| + 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  push_cast
  rw [abs_le]
  constructor <;> cases abs_cases (a - b) <;> linarith

theorem abs_sub_gt_of_floor (a b : ℝ) :
    |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| - 1 < |a - b| := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  push_cast
  cases abs_cases ((⌊a⌋ : ℝ) - ⌊b⌋) <;> cases abs_cases (a - b) <;> linarith

/-! ## The decoder offsets -/

theorem det2_cast (g h : Q2) :
    ((det2 g h : ℚ) : ℝ) = stripDet ((g 0 : ℝ), (g 1 : ℝ)) ((h 0 : ℝ), (h 1 : ℝ)) := by
  simp [det2, stripDet]

theorem gridOffset_abs_le (gu gv d : Q2) (ou ov : ℚ) (r B : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hgu : ∀ i, |(gu i : ℝ)| ≤ 2) (hgv : ∀ i, |(gv i : ℝ)| ≤ 2)
    (hdet : τ ≤ |((det2 gu gv : ℚ) : ℝ)|)
    (hu : |((ou - dot gu d : ℚ) : ℝ)| ≤ B / 2 ^ r)
    (hv : |((ov - dot gv d : ℚ) : ℝ)| ≤ B / 2 ^ r) (i : Fin 2) :
    |((gridOffset (stripSolve gu gv ou ov i) (d i) r : ℤ) : ℝ)| ≤ 4 * B / τ + 1 := by
  have hdet0 : det2 gu gv ≠ 0 := by
    intro h0
    rw [h0] at hdet
    simp at hdet
    linarith
  obtain ⟨su, sv⟩ := dot_stripSolve gu gv ou ov hdet0
  set p := stripSolve gu gv ou ov
  set P : ℝ := 2 ^ r
  have hP : 0 < P := by positivity
  let u : ℝ × ℝ := ((gu 0 : ℝ) / 2, (gu 1 : ℝ) / 2)
  let v : ℝ × ℝ := ((gv 0 : ℝ) / 2, (gv 1 : ℝ) / 2)
  let x : ℝ × ℝ := ((d 0 : ℝ) * P, (d 1 : ℝ) * P)
  let y : ℝ × ℝ := ((p 0 : ℝ) * P, (p 1 : ℝ) * P)
  have hhalf (t : ℝ) (ht : |t| ≤ 2) : |t / 2| ≤ 1 := by
    rw [abs_div]; norm_num; linarith
  have hsu : stripValue u x - stripValue u y = P / 2 * ((dot gu d : ℚ) - ou : ℝ) := by
    have : ((dot gu p : ℚ) : ℝ) = ou := by exact_mod_cast su
    simp only [stripValue, u, x, y, dot] at this ⊢
    push_cast at this ⊢
    linear_combination (-P / 2) * this
  have hsv : stripValue v x - stripValue v y = P / 2 * ((dot gv d : ℚ) - ov : ℝ) := by
    have : ((dot gv p : ℚ) : ℝ) = ov := by exact_mod_cast sv
    simp only [stripValue, v, x, y, dot] at this ⊢
    push_cast at this ⊢
    linear_combination (-P / 2) * this
  have hE (o t : ℝ) (h : |o - t| ≤ B / P) : |P / 2 * (t - o)| ≤ B / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < P / 2), abs_sub_comm]
    calc P / 2 * |o - t| ≤ P / 2 * (B / P) := by gcongr
      _ = B / 2 := by field_simp
  have h1 : |stripValue u x - stripValue u y| ≤ B / 2 := by
    rw [hsu]; apply hE; push_cast at hu; exact hu
  have h2 : |stripValue v x - stripValue v y| ≤ B / 2 := by
    rw [hsv]; apply hE; push_cast at hv; exact hv
  have hdet' : τ / 4 ≤ |stripDet u v| := by
    have : stripDet u v = ((det2 gu gv : ℚ) : ℝ) / 4 := by
      rw [det2_cast]; simp only [stripDet, u, v]; ring
    rw [this, abs_div]
    norm_num
    try linarith
  obtain ⟨hx1, hx2⟩ := twoStrip_inverse u v x y (τ / 4) (B / 2) (by positivity) (by positivity)
    ⟨hhalf _ (hgu 0), hhalf _ (hgu 1)⟩ ⟨hhalf _ (hgv 0), hhalf _ (hgv 1)⟩ hdet' h1 h2
  have hbound : |(d i : ℝ) * P - (p i : ℝ) * P| ≤ 4 * B / τ := by
    have : 2 * (B / 2 : ℝ) / (τ / 4) = 4 * B / τ := by field_simp
    fin_cases i
    · simpa [x, y, this] using hx1
    · simpa [x, y, this] using hx2
  have hfl := abs_floor_sub_floor_le ((d i : ℝ) * P) ((p i : ℝ) * P)
  unfold gridOffset
  have hc1 : ((⌊(d i) * (2 : ℚ) ^ r⌋ : ℤ)) = ⌊(d i : ℝ) * P⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, P]
  have hc2 : ((⌊(p i) * (2 : ℚ) ^ r⌋ : ℤ)) = ⌊(p i : ℝ) * P⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, P]
  rw [hc1, hc2]
  linarith

/-! ## Chart centres -/

theorem chart_coord_close {e₀ : Q2} {r : ℕ} {g : Q2} (h : chartOK e₀ r g) (i : Fin 2) :
    |(g i : ℝ) - e₀ i| ≤ 1 / 8 := by
  obtain ⟨h0, h1, -⟩ := (chartOK_iff e₀ r g).mp h
  have hall : ∀ j : Fin 2, |g j - e₀ j| ≤ 1 / 8 := Fin.forall_fin_two.mpr ⟨h0, h1⟩
  have h2 : ((|g i - e₀ i| : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr (hall i)
  push_cast at h2
  exact h2

theorem chart_coord_le {e₀ : Q2} {r : ℕ} {g : Q2} (h : chartOK e₀ r g)
    (he₀ : ∀ i, |(e₀ i : ℝ)| ≤ 3 / 2) (i : Fin 2) : |(g i : ℝ)| ≤ 2 := by
  have hi := chart_coord_close h i
  have := he₀ i
  have := abs_sub_abs_le_abs_sub (g i : ℝ) (e₀ i)
  linarith

theorem chart_close {e₀ : Q2} {r : ℕ} {g h : Q2} (hg : chartOK e₀ r g) (hh : chartOK e₀ r h)
    (i : Fin 2) : |(g i : ℝ) - h i| ≤ 1 / 4 := by
  have k1 := chart_coord_close hg i
  have k2 := chart_coord_close hh i
  have := abs_sub_le (g i : ℝ) (e₀ i) (h i)
  rw [abs_sub_comm (e₀ i : ℝ)] at this
  linarith

theorem chart_circle {e₀ : Q2} {r : ℕ} {g : Q2} (hg : chartOK e₀ r g) :
    |(g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 - 1| ≤ 9 / 2 ^ r := by
  obtain ⟨-, -, h⟩ := (chartOK_iff e₀ r g).mp hg
  have : |((dot g g - 1 : ℚ) : ℝ)| ≤ ((9 / 2 ^ r : ℚ) : ℝ) := by exact_mod_cast h
  push_cast [dot] at this
  convert this using 2
  ring

theorem sq_le_sixteenth {t : ℝ} (ht : |t| ≤ 1 / 4) : t ^ 2 ≤ 1 / 16 := by
  rw [← sq_abs]
  calc |t| ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    _ = 1 / 16 := by norm_num

/-- Two chart centres separated by `2^{-q}` in one coordinate have
determinant at least `2^{-q}/2`, once `144·2^{-r} ≤ 2^{-2q}`. -/
theorem det2_ge_of_chart {e₀ : Q2} {r q : ℕ} {gu gv : Q2} (hu : chartOK e₀ r gu)
    (hv : chartOK e₀ r gv) (i : Fin 2) (hsep : 1 / 2 ^ q ≤ |(gu i : ℝ) - gv i|)
    (hrq : 144 / (2 : ℝ) ^ r ≤ (1 / 2 ^ q) ^ 2) :
    (1 / 2 ^ q) / 2 ≤ |((det2 gu gv : ℚ) : ℝ)| := by
  rw [det2_cast]
  have c0 := sq_le_sixteenth (chart_close hu hv 0)
  have c1 := sq_le_sixteenth (chart_close hu hv 1)
  have hsq : (1 / 2 ^ q : ℝ) ^ 2 ≤ ((gu i : ℝ) - gv i) ^ 2 := by
    rw [← sq_abs ((gu i : ℝ) - gv i)]
    exact pow_le_pow_left₀ (by positivity) hsep 2
  have hsum : ∀ j : Fin 2, ((gu j : ℝ) - gv j) ^ 2 ≤
      ((gu 0 : ℝ) - gv 0) ^ 2 + ((gu 1 : ℝ) - gv 1) ^ 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hη : 16 * (9 / (2 : ℝ) ^ r) ≤ (1 / 2 ^ q) ^ 2 := by
    rw [show (16 : ℝ) * (9 / 2 ^ r) = 144 / 2 ^ r by ring]
    exact hrq
  exact stripDet_ge_of_nearCircle ((gu 0 : ℝ), (gu 1 : ℝ)) ((gv 0 : ℝ), (gv 1 : ℝ))
    (1 / 2 ^ q) (9 / 2 ^ r) (by positivity) (chart_circle hu) (chart_circle hv) hη
    (by show ((gu 0 : ℝ) - gv 0) ^ 2 + ((gu 1 : ℝ) - gv 1) ^ 2 ≤ 1 / 4; linarith)
    (hsq.trans (hsum i))

/-! ## Adjacent parents -/

/-- The integer coordinates of the precision-`q` parent. -/
def parentIdx (g : Q2) (q : ℕ) (i : Fin 2) : ℤ := ⌊g i * (2 : ℚ) ^ q⌋

/-- Two cells have adjacent (or equal) precision-`q` parents. -/
def NearCells (q : ℕ) (u v : BitString) : Prop :=
  ∀ i, |parentIdx (vdec u) q i - parentIdx (vdec v) q i| ≤ 1

/-- The at most nine precision-`q` parents adjacent to that of `v`. -/
def cellsAround (q : ℕ) (v : BitString) : Finset BitString :=
  ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).image fun k =>
    vcode (pt2 (((parentIdx (vdec v) q 0 + k.1 : ℤ) : ℚ) / (2 : ℚ) ^ q)
      (((parentIdx (vdec v) q 1 + k.2 : ℤ) : ℚ) / (2 : ℚ) ^ q))

instance (q : ℕ) (u v : BitString) : Decidable (NearCells q u v) := by
  unfold NearCells; infer_instance

theorem cellsAround_card_le (q : ℕ) (v : BitString) : (cellsAround q v).card ≤ 9 :=
  Finset.card_image_le.trans (by simp)

theorem gridCode_mem_cellsAround {q : ℕ} {u v : BitString} (h : NearCells q u v) :
    gridCode u q ∈ cellsAround q v := by
  refine Finset.mem_image.mpr ⟨(parentIdx (vdec u) q 0 - parentIdx (vdec v) q 0,
    parentIdx (vdec u) q 1 - parentIdx (vdec v) q 1), ?_, ?_⟩
  · have h0 := abs_le.mp (h 0)
    have h1 := abs_le.mp (h 1)
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · unfold gridCode
    congr 1
    rw [← pt2_eta (grid (vdec u) q)]
    simp [grid, rationalDyadicGrid, rationalDyadicFloor, parentIdx]

theorem near_card_le (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ)
    (e₀ : Q2) (a : BitString) (V : Finset BitString)
    (hV : ∀ z ∈ V, KeptRel A Φ hΦ K₀ B e₀ a z) (v : BitString) :
    (V.filter (fun u => NearCells (param a 2) u v)).card ≤ capOf a * 9 := by
  classical
  calc
    _ ≤ capOf a * (cellsAround (param a 2) v).card :=
      capped_neighbour_card_le V (parentOf a) (cellsAround (param a 2) v)
        (fun u => NearCells (param a 2) u v) (capOf a)
        (fun c _ => kept_parent_card_le A Φ hΦ K₀ B e₀ a V hV c)
        (fun u _ hn => gridCode_mem_cellsAround hn)
    _ ≤ capOf a * 9 := Nat.mul_le_mul_left _ (cellsAround_card_le _ _)

/-- Cells with non-adjacent parents are `2^{-q}` apart in one coordinate. -/
theorem sep_of_not_near {q : ℕ} {u v : BitString} (h : ¬ NearCells q u v) :
    ∃ i, 1 / (2 : ℝ) ^ q ≤ |((vdec u i : ℚ) : ℝ) - (vdec v i : ℚ)| := by
  simp only [NearCells, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have hfl := abs_sub_gt_of_floor (((vdec u i : ℚ) : ℝ) * 2 ^ q) (((vdec v i : ℚ) : ℝ) * 2 ^ q)
  have hc (g : Q2) : parentIdx g q i = ⌊((g i : ℚ) : ℝ) * 2 ^ q⌋ := by
    unfold parentIdx
    rw [← Rat.floor_cast (α := ℝ)]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  rw [← hc, ← hc] at hfl
  have h2 : (2 : ℝ) ≤ |((parentIdx (vdec u) q i - parentIdx (vdec v) q i : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (2 : ℤ) ≤ _ from hi)
  rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)] at hfl
  rw [div_le_iff₀ (by positivity)]
  linarith

end

end Kolmogorov.PointToSet.Cholak
