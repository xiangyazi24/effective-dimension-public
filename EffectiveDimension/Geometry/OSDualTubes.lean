/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentration

/-!
# Orponen–Shmerkin, §2.3: dyadic δ-tubes through dyadic squares

Source: T. Orponen, P. Shmerkin, *On the Hausdorff dimension of Furstenberg sets and orthogonal
projections in the plane*, arXiv:2106.03338v3, Definitions 2.8–2.10, Lemma 2.11 and the geometry behind
Corollary 2.12 and Proposition 2.13.

Scale `δ = 2⁻ⁿ`. A point square is an address `p ∈ ℤ²` (the square `δ·([p₁,p₁+1) × [p₂,p₂+1))`) and a
tube is an address `T ∈ ℤ²` (the union of the lines `y = a x + b` with `(a,b) ∈ δ·([T₁,T₁+1) × [T₂,T₂+1))`).
After the dilation `(x,y,b) ↦ (x,y,b)/δ`, which fixes slopes, a tube meets a square iff `osMeets n p T`.
Squares live in `[0,1)²` (`OSUnitCell`) and slopes in `[-1,1)` (`OSSlopeOK`).

* `intercept_close` (Lemma 2.11): tubes of one slope through one square have intercept indices within 3.
* `slope_close`: tubes through two squares at `ℓ∞`-distance `D ≥ 8` (in units of `δ`) have slope indices
  differing by less than `16·2ⁿ/D + 1`.
* `intercept_close_of_slope`: tubes through one square with slope indices in an interval of length `ℓ`
  have intercept indices within `ℓ + 3`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A dyadic tube meets a dyadic square, in coordinates dilated by `2ⁿ` (slopes unchanged). -/
def osMeets (n : ℕ) (p T : ℤ × ℤ) : Prop :=
  ∃ X a B : ℝ, (p.1 : ℝ) ≤ X ∧ X < p.1 + 1 ∧
    (T.1 : ℝ) * FrostmanDyadic.side n ≤ a ∧ a < (T.1 + 1) * FrostmanDyadic.side n ∧
    (T.2 : ℝ) ≤ B ∧ B < T.2 + 1 ∧ (p.2 : ℝ) ≤ a * X + B ∧ a * X + B < p.2 + 1

/-- A dyadic `δ`-square inside `[0,1)²`. -/
def OSUnitCell (n : ℕ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < 2 ^ n ∧ 0 ≤ p.2 ∧ p.2 < 2 ^ n

/-- A dyadic tube with slopes in `[-1,1)`. -/
def OSSlopeOK (n : ℕ) (T : ℤ × ℤ) : Prop :=
  -(2 : ℤ) ^ n ≤ T.1 ∧ T.1 < 2 ^ n

/-- The `ℓ∞` distance of two square addresses (in units of `δ`). -/
def osDist (p q : ℤ × ℤ) : ℤ := max |q.1 - p.1| |q.2 - p.2|

theorem osSide_mul_two_pow (n : ℕ) : FrostmanDyadic.side n * (2 : ℝ) ^ n = 1 := by
  unfold FrostmanDyadic.side
  rw [← mul_pow]; norm_num

theorem osDist_comm (p q : ℤ × ℤ) : osDist p q = osDist q p := by
  unfold osDist
  rw [abs_sub_comm q.1, abs_sub_comm q.2]

theorem osDist_nonneg (p q : ℤ × ℤ) : 0 ≤ osDist p q :=
  le_max_of_le_left (abs_nonneg _)

theorem osDist_pos {p q : ℤ × ℤ} (h : p ≠ q) : 0 < osDist p q := by
  rcases lt_or_eq_of_le (osDist_nonneg p q) with h' | h'
  · exact h'
  · exfalso; apply h
    have h1 : |q.1 - p.1| ≤ 0 := h' ▸ le_max_left _ _
    have h2 : |q.2 - p.2| ≤ 0 := h' ▸ le_max_right _ _
    have := abs_nonpos_iff.mp h1; have := abs_nonpos_iff.mp h2
    exact Prod.ext (by omega) (by omega)

theorem osDist_lt {n : ℕ} {p q : ℤ × ℤ} (hp : OSUnitCell n p) (hq : OSUnitCell n q) :
    osDist p q < 2 ^ n := by
  obtain ⟨h1, h2, h3, h4⟩ := hp; obtain ⟨g1, g2, g3, g4⟩ := hq
  unfold osDist
  refine max_lt (abs_lt.mpr ⟨by omega, by omega⟩) (abs_lt.mpr ⟨by omega, by omega⟩)

/-- The slope of a tube with `OSSlopeOK` has absolute value at most one. -/
theorem abs_slope_le_one {n : ℕ} {T : ℤ × ℤ} (hT : OSSlopeOK n T) {a : ℝ}
    (ha1 : (T.1 : ℝ) * FrostmanDyadic.side n ≤ a) (ha2 : a < (T.1 + 1) * FrostmanDyadic.side n) :
    |a| ≤ 1 := by
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  have h1 : (-(2 : ℝ) ^ n) ≤ T.1 := by exact_mod_cast hT.1
  have h2 : (T.1 : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hT.2
  rw [abs_le]; constructor <;> nlinarith

/-- Coordinates of a unit cell, as reals. -/
theorem unitCell_real {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) :
    (0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) + 1 ≤ 2 ^ n := by
  obtain ⟨h1, h2, -, -⟩ := hp
  exact ⟨by exact_mod_cast h1, by exact_mod_cast (show p.1 + 1 ≤ 2 ^ n by omega)⟩

/-- **Lemma 2.11.** Two tubes with the same slope index through one square have intercept indices
within `3`. -/
theorem intercept_close {n : ℕ} {p T T' : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T)
    (hu : T.1 = T'.1) (h : osMeets n p T) (h' : osMeets n p T') : |T.2 - T'.2| ≤ 3 := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := h
  obtain ⟨X', a', B', hX1', hX2', ha1', ha2', hB1', hB2', hY1', hY2'⟩ := h'
  rw [← hu] at ha1' ha2'
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  obtain ⟨hp0, hp1⟩ := unitCell_real hp
  have haa : |a| ≤ 1 := abs_slope_le_one hT ha1 ha2
  have hdiff : |a' - a| ≤ FrostmanDyadic.side n := by
    rw [abs_le]; constructor <;> nlinarith
  -- |a X - a' X'| < 2
  have e1 : |a * (X - X')| < 1 := by
    rw [abs_mul]
    have : |X - X'| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |a| * |X - X'| ≤ 1 * |X - X'| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ < 1 := by linarith
  have e2 : |(a' - a) * X'| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ X')]
    calc |a' - a| * X' ≤ FrostmanDyadic.side n * 2 ^ n :=
          mul_le_mul hdiff (by linarith) (by linarith) hs.le
      _ = 1 := hδ
  have hBB : |B - B'| < 3 := by
    have hid : B - B' = (a * X + B) - (a' * X' + B') - a * (X - X') + (a' - a) * X' := by ring
    rw [hid]
    have hY : |(a * X + B) - (a' * X' + B')| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |(a * X + B) - (a' * X' + B') - a * (X - X') + (a' - a) * X'|
        ≤ |(a * X + B) - (a' * X' + B')| + |a * (X - X')| + |(a' - a) * X'| := by
          have := abs_add_le ((a * X + B) - (a' * X' + B') - a * (X - X')) ((a' - a) * X')
          have := abs_sub ((a * X + B) - (a' * X' + B')) (a * (X - X'))
          linarith
      _ < 3 := by linarith
  have hv : |((T.2 - T'.2 : ℤ) : ℝ)| < 4 := by
    push_cast
    rw [abs_lt] at hBB ⊢; constructor <;> linarith
  have : |T.2 - T'.2| < 4 := by
    have h5 : ((|T.2 - T'.2| : ℤ) : ℝ) < 4 := by rw [Int.cast_abs]; exact hv
    exact_mod_cast h5
  have := abs_lt.mp this
  rw [abs_le]; omega

/-- A tube through two squares: its slope nearly matches the displacement. -/
theorem slope_displacement {n : ℕ} {p q T : ℤ × ℤ} (hq : OSUnitCell n q) (hT : OSSlopeOK n T)
    (h : osMeets n p T) (h' : osMeets n q T) :
    ∃ a : ℝ, (T.1 : ℝ) * FrostmanDyadic.side n ≤ a ∧ a < (T.1 + 1) * FrostmanDyadic.side n ∧
      |((q.2 - p.2 : ℤ) : ℝ) - a * ((q.1 - p.1 : ℤ) : ℝ)| < 4 := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := h
  obtain ⟨X', a', B', hX1', hX2', ha1', ha2', hB1', hB2', hY1', hY2'⟩ := h'
  refine ⟨a, ha1, ha2, ?_⟩
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  obtain ⟨hq0, hq1⟩ := unitCell_real hq
  have haa : |a| ≤ 1 := abs_slope_le_one hT ha1 ha2
  have hdiff : |a' - a| ≤ FrostmanDyadic.side n := by
    rw [abs_le]; constructor <;> nlinarith
  have e1 : |a * ((X' - X) - ((q.1 : ℝ) - p.1))| < 1 := by
    rw [abs_mul]
    have : |(X' - X) - ((q.1 : ℝ) - p.1)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |a| * _ ≤ 1 * |(X' - X) - ((q.1 : ℝ) - p.1)| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ < 1 := by linarith
  have e2 : |(a' - a) * X'| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ X')]
    calc |a' - a| * X' ≤ FrostmanDyadic.side n * 2 ^ n :=
          mul_le_mul hdiff (by linarith) (by linarith) hs.le
      _ = 1 := hδ
  push_cast
  have hid : ((q.2 : ℝ) - p.2) - a * ((q.1 : ℝ) - p.1) =
      (((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B))) + a * ((X' - X) - ((q.1 : ℝ) - p.1))
        + (a' - a) * X' + (B' - B) := by ring
  rw [hid]
  have h1 : |((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B))| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have h4 : |B' - B| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  calc _ ≤ |((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B))|
        + |a * ((X' - X) - ((q.1 : ℝ) - p.1))| + |(a' - a) * X'| + |B' - B| := by
        have := abs_add_le ((((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B)))
          + a * ((X' - X) - ((q.1 : ℝ) - p.1)) + (a' - a) * X') (B' - B)
        have := abs_add_le ((((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B)))
          + a * ((X' - X) - ((q.1 : ℝ) - p.1))) ((a' - a) * X')
        have := abs_add_le (((q.2 : ℝ) - p.2) - ((a' * X' + B') - (a * X + B)))
          (a * ((X' - X) - ((q.1 : ℝ) - p.1)))
        linarith
    _ < 4 := by linarith

/-- **Common tubes of two separated squares.** Two tubes through both of two squares at `ℓ∞`-distance
`D ≥ 8` have slope indices with `|u - u'| · D < 16 · 2ⁿ + D`. -/
theorem slope_close {n : ℕ} {p q T T' : ℤ × ℤ} (hq : OSUnitCell n q)
    (hT : OSSlopeOK n T) (hT' : OSSlopeOK n T')
    (h1 : osMeets n p T) (h2 : osMeets n q T) (h3 : osMeets n p T') (h4 : osMeets n q T')
    (hD : 8 ≤ osDist p q) :
    (|T.1 - T'.1| : ℝ) * (osDist p q : ℝ) < 16 * 2 ^ n + osDist p q := by
  obtain ⟨a, ha1, ha2, ha⟩ := slope_displacement hq hT h1 h2
  obtain ⟨a', ha1', ha2', ha'⟩ := slope_displacement hq hT' h3 h4
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  set d1 : ℝ := ((q.1 - p.1 : ℤ) : ℝ)
  set d2 : ℝ := ((q.2 - p.2 : ℤ) : ℝ)
  set D : ℝ := (osDist p q : ℝ)
  have hD8 : (8 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hD
  have hDdef : D = max |d1| |d2| := by
    simp only [D, d1, d2, osDist]; push_cast; rfl
  have haa : |a| ≤ 1 := abs_slope_le_one hT ha1 ha2
  -- |a - a'| |d1| < 8
  have hdiff : |(a - a') * d1| < 8 := by
    have hid : (a - a') * d1 = (d2 - a' * d1) - (d2 - a * d1) := by ring
    rw [hid]
    calc |(d2 - a' * d1) - (d2 - a * d1)| ≤ |d2 - a' * d1| + |d2 - a * d1| := abs_sub _ _
      _ < 8 := by linarith
  -- |d1| ≥ D/2
  have hd2 : |d2| < 4 + |d1| := by
    have : |d2| ≤ |d2 - a * d1| + |a * d1| := by
      have := abs_add_le (d2 - a * d1) (a * d1); simpa using this
    have : |a * d1| ≤ |d1| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) haa
    linarith
  have hd1 : D ≤ 2 * |d1| := by
    rw [hDdef]
    rcases le_total |d1| |d2| with h | h
    · rw [max_eq_right h]; rw [hDdef, max_eq_right h] at hD8; linarith
    · rw [max_eq_left h]; linarith [abs_nonneg d1]
  have hAD : |a - a'| * D < 16 := by
    rw [abs_mul] at hdiff
    nlinarith [abs_nonneg (a - a')]
  -- slope indices
  have hu : (|T.1 - T'.1| : ℝ) * FrostmanDyadic.side n < |a - a'| + FrostmanDyadic.side n := by
    rcases abs_cases ((T.1 : ℝ) - T'.1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [le_abs_self (a - a'), neg_abs_le (a - a')]
  have hD0 : 0 < D := by linarith
  have key : (|T.1 - T'.1| : ℝ) * FrostmanDyadic.side n * D < 16 + FrostmanDyadic.side n * D := by
    nlinarith
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have k2 := mul_lt_mul_of_pos_right key h2n
  have e1 : (|T.1 - T'.1| : ℝ) * FrostmanDyadic.side n * D * 2 ^ n = (|T.1 - T'.1| : ℝ) * D := by
    linear_combination ((|T.1 - T'.1| : ℝ) * D) * hδ
  have e2 : (16 + FrostmanDyadic.side n * D) * 2 ^ n = 16 * 2 ^ n + D := by
    linear_combination D * hδ
  rw [e1, e2] at k2
  exact k2

/-- Tubes through one square: intercept indices differ by at most the slope-index gap plus `3`. -/
theorem intercept_close_gen {n : ℕ} {p T T' : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T)
    (h : osMeets n p T) (h' : osMeets n p T') : |T.2 - T'.2| ≤ |T.1 - T'.1| + 3 := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := h
  obtain ⟨X', a', B', hX1', hX2', ha1', ha2', hB1', hB2', hY1', hY2'⟩ := h'
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  obtain ⟨hp0, hp1⟩ := unitCell_real hp
  have haa : |a| ≤ 1 := abs_slope_le_one hT ha1 ha2
  set g : ℝ := |(T.1 : ℝ) - T'.1|
  have hdiff : |a' - a| ≤ (g + 1) * FrostmanDyadic.side n := by
    rw [abs_le]; constructor <;>
      nlinarith [le_abs_self ((T.1 : ℝ) - T'.1), neg_abs_le ((T.1 : ℝ) - T'.1)]
  have e1 : |a * (X - X')| < 1 := by
    rw [abs_mul]
    have : |X - X'| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |a| * |X - X'| ≤ 1 * |X - X'| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ < 1 := by linarith
  have e2 : |(a' - a) * X'| ≤ g + 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ X')]
    calc |a' - a| * X' ≤ ((g + 1) * FrostmanDyadic.side n) * 2 ^ n :=
          mul_le_mul hdiff (by linarith) (by linarith) (by positivity)
      _ = g + 1 := by rw [mul_assoc, hδ, mul_one]
  have hBB : |B - B'| < g + 3 := by
    have hid : B - B' = (a * X + B) - (a' * X' + B') - a * (X - X') + (a' - a) * X' := by ring
    rw [hid]
    have hY : |(a * X + B) - (a' * X' + B')| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |(a * X + B) - (a' * X' + B') - a * (X - X') + (a' - a) * X'|
        ≤ |(a * X + B) - (a' * X' + B')| + |a * (X - X')| + |(a' - a) * X'| := by
          have := abs_add_le ((a * X + B) - (a' * X' + B') - a * (X - X')) ((a' - a) * X')
          have := abs_sub ((a * X + B) - (a' * X' + B')) (a * (X - X'))
          linarith
      _ < g + 3 := by linarith
  have hv : ((|T.2 - T'.2| : ℤ) : ℝ) < ((|T.1 - T'.1| + 4 : ℤ) : ℝ) := by
    push_cast
    rw [abs_lt] at hBB
    rcases abs_cases ((T.2 : ℝ) - T'.2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have := (Int.cast_lt (R := ℝ)).mp hv
  omega

end

end Kolmogorov.PointToSet
