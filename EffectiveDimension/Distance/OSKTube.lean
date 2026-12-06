/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKCells

/-!
# Orponen–Shmerkin 2301.10199, Lemma 4.61: a discrete tube estimate

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Lemma 4.61 (text l. 1795–1830).
The paper uses the local multiplicity estimate in the disc `B(x₀, 8)`,
where `x₀` is an arbitrary point of the nonempty intersection of the tube
with the set under consideration. This disc is in physical coordinates.
The four-piece covering below is a separate discrete argument in this
library, not the paper's covering argument or the literal estimate (4.62).

Write `δ = 2^{-n}` and `D = 2^{n-a}`, with `a ≤ n`. A fine cell index `q`
represents the grid point `δ q`; a level-`a` index represents a grid point
in units of `2^{-a}`. The projection `osPi l q = q₁ + l q₂` is in index
units, so the interval `[L, L + W D)` at the fine scale has length
`W 2^{-a}` in the corresponding physical scalar projection
`(x,y) ↦ x + l y`. A fine strip has projection tolerance `ω'` in fine
cell units (physically `ω' δ`); a coarse filtered window has projection
tolerance `ω` in coarse cell units (physically `ω 2^{-a}`).

Assume `0 ≤ l < 1`, `0 ≤ ω' ≤ D`, `W + 3 ≤ ω`, `2W + 5 ≤ 2^a`, and
`2W + 7 ≤ 2^e`. The set `S` has fine indices in `[0, 2^n)^2`, corresponding
to the physical unit square, and all its projections lie in the stated
interval. At every `p ∈ S` assume high fine multiplicity
`M ≤ osMult ω' n n n l P p` and low coarse multiplicity
`osMult ω n a a l P p < 4 · 2^{σa}`. Assume also `OSRegW n t C P` and `0 ≤ C`.

For nonempty `S`, the discrete proof chooses a lowest and a highest row
representative. The fine strip union is covered by the descendants of
two coarse filtered windows at their ancestors and two fine end boxes.
The coarse windows have coordinate radius `2^a` (physical sup-norm
radius `1`). The exceptional end bands contain at most `W + 3` coarse
rows each; their fine boxes have coordinate radius `2^{n-a+e}` (physical
sup-norm radius `2^{e-a}`). These are features of the discrete construction,
not restrictions on the paper's local multiplicity windows.
Counting descendants and the end boxes by regularity, and double counting
fine projection bins, gives the explicit discrete ingredient
`card_bins_tube_mul_le`:

  `|π_l(S)|_δ · M ≤ (2ω' + 2)(8 · 2^{σa} + 2 · 2^{te}) C 2^{t(n-a)}`,

where `|π_l(S)|_δ` denotes `(osBins l S).card` in this model.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-! ### Real helpers -/

/-- For `0 ≤ l < 1`, put `D = 2^{n-a}` and `Q = osAnc a n q`.
Then `D π_l(Q) ≤ π_l(q) < D π_l(Q) + 2D` in fine index units.
When `a ≤ n`, `Q` is the level-`a` ancestor of the level-`n` cell `q`:
`D Q` is its lower corner in fine index units, so multiplying by `2^{-n}`
gives the physical corner `2^{-a} Q`. When `a > n`, natural subtraction
saturates at zero, hence `D = 1` and `Q = q` by `osAnc_eq`.
The bound still holds, but this is the identity map, not an ancestor
at the finer physical scale `2^{-a}`.
Orponen–Shmerkin, Lemma 4.61 (discrete cell geometry). -/
theorem osPi_anc_bounds {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a n : ℕ) (q : ℤ × ℤ) :
    (2 : ℝ) ^ (n - a) * osPi l (osAnc a n q) ≤ osPi l q ∧
      osPi l q < (2 : ℝ) ^ (n - a) * osPi l (osAnc a n q) + 2 * 2 ^ (n - a) := by
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := osAnc_real_bounds a n q
  set D : ℝ := (2 : ℝ) ^ (n - a)
  have hD : 0 < D := by positivity
  have e1 := mul_le_mul_of_nonneg_left b3 hl0
  have e2 := mul_le_mul_of_nonneg_left b4.le hl0
  have e3 : l * D ≤ D := mul_le_of_le_one_left hD.le hl1.le
  unfold osPi
  constructor <;> nlinarith

/-- Asymmetric strip-to-tube estimate: let `D > 0`, with `a1` in the
closed enlarged interval `[L - D, L + W D + D]` and `a2` in the
original half-open interval `[L, L + W D)`. If `D u ≤ a1 < D u + 2D`
and `D v ≤ a2 < D v + 2D`, then `|u - v| ≤ W + 3`.
In the discrete tube cover, `u` is the ancestor projection of a strip
cell and `v` is that of a tube cell; their fine projections need not
both lie in the original tube.
Orponen–Shmerkin, Lemma 4.61 (discrete cell geometry). -/
theorem osk_strip_close {D L W u v a1 a2 : ℝ} (hD : 0 < D) (hu1 : D * u ≤ a1) (hu2 : a1 < D * u + 2 * D)
    (hv1 : D * v ≤ a2) (hv2 : a2 < D * v + 2 * D) (ha1 : L - D ≤ a1) (ha1' : a1 ≤ L + W * D + D)
    (ha2 : L ≤ a2) (ha2' : a2 < L + W * D) : |u - v| ≤ W + 3 := by
  rw [abs_le]; constructor
  · have : D * (-(W + 3)) < D * (u - v) := by nlinarith
    exact (lt_of_mul_lt_mul_left this hD.le).le
  · have : D * (u - v) < D * (W + 3) := by nlinarith
    exact (lt_of_mul_lt_mul_left this hD.le).le

/-- If `0 ≤ l < 1`, the projection separation `|π_l(Q) − π_l(X)| ≤ W + 3`
and row separation `|Q₂ − X₂| ≤ A − (W + 3)` imply the horizontal
coordinate bound `|Q₁ − X₁| ≤ A`. This is only a coordinate bound;
occupied filtered-window membership additionally uses the hypotheses of
`osk_tube_window_mem`. Orponen–Shmerkin, Lemma 4.61 (discrete geometry). -/
theorem osk_row_window {l W A : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {Q X : ℤ × ℤ}
    (hs : |osPi l Q - osPi l X| ≤ W + 3) (hrow : |(Q.2 : ℝ) - X.2| ≤ A - (W + 3)) :
    |(Q.1 : ℝ) - X.1| ≤ A := by
  have e : (Q.1 : ℝ) - X.1 = (osPi l Q - osPi l X) - l * ((Q.2 : ℝ) - X.2) := by unfold osPi; ring
  have e2 : |l * ((Q.2 : ℝ) - X.2)| ≤ |(Q.2 : ℝ) - X.2| := by
    rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_of_le_one_left (abs_nonneg _) hl1.le
  rw [e]
  calc |(osPi l Q - osPi l X) - l * ((Q.2 : ℝ) - X.2)|
      ≤ |osPi l Q - osPi l X| + |l * ((Q.2 : ℝ) - X.2)| := abs_sub _ _
    _ ≤ (W + 3) + (A - (W + 3)) := add_le_add hs (e2.trans hrow)
    _ = A := by ring

/-- For lower end rows with `−A ≤ Q₂ − X₂ ≤ −A + (W + 2)`, the strip
bound `|π_l(Q) − π_l(X)| ≤ W + 3` gives `|Q₁ − X₁ − g| ≤ 2W + 5`
when `0 ≤ l < 1`, `0 ≤ W` and the real approximate shift `g` satisfies
`g ≤ l A < g + 1`. The tube cover uses the integer floor of `l A`,
cast to the reals, as one such shift.
Orponen–Shmerkin, Lemma 4.61 (discrete geometry). -/
theorem osk_edge_lo {l W A g : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hW : 0 ≤ W) (hg1 : g ≤ l * A)
    (hg2 : l * A < g + 1) {Q X : ℤ × ℤ} (hs : |osPi l Q - osPi l X| ≤ W + 3)
    (hr1 : -A ≤ (Q.2 : ℝ) - X.2) (hr2 : (Q.2 : ℝ) - X.2 ≤ -A + (W + 2)) :
    |(Q.1 : ℝ) - X.1 - g| ≤ 2 * W + 5 := by
  have e : (Q.1 : ℝ) - X.1 = (osPi l Q - osPi l X) - l * ((Q.2 : ℝ) - X.2) := by unfold osPi; ring
  rw [abs_le] at hs
  have m1 := mul_le_mul_of_nonneg_left hr1 hl0
  have m2 := mul_le_mul_of_nonneg_left hr2 hl0
  have m3 : l * (W + 2) ≤ W + 2 := mul_le_of_le_one_left (by linarith) hl1.le
  rw [e, abs_le]; constructor <;> nlinarith

/-- For upper end rows with `A − (W + 2) ≤ Q₂ − X₂ ≤ A`, the strip
bound `|π_l(Q) − π_l(X)| ≤ W + 3` gives `|Q₁ − X₁ + g| ≤ 2W + 5`
when `0 ≤ l < 1`, `0 ≤ W` and the real approximate shift `g` satisfies
`g ≤ l A < g + 1`. The tube cover uses the integer floor of `l A`,
cast to the reals, as one such shift.
Orponen–Shmerkin, Lemma 4.61 (discrete geometry). -/
theorem osk_edge_hi {l W A g : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hW : 0 ≤ W) (hg1 : g ≤ l * A)
    (hg2 : l * A < g + 1) {Q X : ℤ × ℤ} (hs : |osPi l Q - osPi l X| ≤ W + 3)
    (hr1 : A - (W + 2) ≤ (Q.2 : ℝ) - X.2) (hr2 : (Q.2 : ℝ) - X.2 ≤ A) :
    |(Q.1 : ℝ) - X.1 + g| ≤ 2 * W + 5 := by
  have e : (Q.1 : ℝ) - X.1 = (osPi l Q - osPi l X) - l * ((Q.2 : ℝ) - X.2) := by unfold osPi; ring
  rw [abs_le] at hs
  have m1 := mul_le_mul_of_nonneg_left hr1 hl0
  have m2 := mul_le_mul_of_nonneg_left hr2 hl0
  have m3 : l * (W + 2) ≤ W + 2 := mul_le_of_le_one_left (by linarith) hl1.le
  rw [e, abs_le]; constructor <;> nlinarith

/-- From the ancestor to the cell: `|Q₁ − z| ≤ K` gives `|q₁ − D z| ≤ D (K + 1)`.
Orponen–Shmerkin, Lemma 4.61 (cell geometry). -/
theorem osk_cell_of_anc {D K z Q q : ℝ} (hD : 0 < D) (h : |Q - z| ≤ K) (b1 : D * Q ≤ q) (b2 : q < D * Q + D) :
    |q - D * z| ≤ D * (K + 1) := by
  rw [abs_le] at h ⊢
  have m1 := mul_le_mul_of_nonneg_left h.1 hD.le
  have m2 := mul_le_mul_of_nonneg_left h.2 hD.le
  constructor <;> nlinarith

/-! ### Integer helpers -/

/-- The row of `osAnc a n q` is the integer quotient `q₂ / 2^{n-a}`.
For `a ≤ n` this is the row index of the level-`a` ancestor of the
level-`n` cell, with the coarse side length measured in fine cell units.
For `a > n`, natural subtraction saturates at zero, the divisor is `1`,
and the formula gives the original row `q₂`, not a finer-scale
ancestor row. Orponen–Shmerkin, Lemma 4.61 (discrete cell geometry). -/
theorem osk_anc_snd (a n : ℕ) (q : ℤ × ℤ) : (osAnc a n q).2 = q.2 / 2 ^ (n - a) := by
  rw [osAnc_eq]

/-- The level-n unit-window radius splits into the level-a radius times
the descendant side length, for Orponen–Shmerkin, Lemma 4.61. -/
theorem osk_pow_split {a n : ℕ} (han : a ≤ n) : (2 : ℤ) ^ n = 2 ^ a * 2 ^ (n - a) := by
  rw [← pow_add, Nat.add_sub_cancel' han]

/-! ### Covering the strips of a tube -/

/-- Two overlapping row windows and the two end bands cover the entire
strip row range. Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_row_cases {q p lo hi A W : ℤ}
    (hA : 2 * W + 5 ≤ A) (hlo0 : 0 ≤ lo) (hhiA : hi < A)
    (hlop : lo ≤ p) (hphi : p ≤ hi) (hq : |q - p| ≤ A) :
    |q - lo| ≤ A - (W + 3) ∨
    |q - hi| ≤ A - (W + 3) ∨
    (-A ≤ q - lo ∧ q - lo ≤ -A + (W + 2)) ∨
    (A - (W + 2) ≤ q - hi ∧ q - hi ≤ A) := by
  rw [abs_le] at hq
  by_cases cA : lo - A + (W + 3) ≤ q ∧ q ≤ lo + A - (W + 3)
  · left
    exact abs_le.2 ⟨by omega, by omega⟩
  by_cases cB : hi - A + (W + 3) ≤ q ∧ q ≤ hi + A - (W + 3)
  · right
    left
    exact abs_le.2 ⟨by omega, by omega⟩
  right
  right
  rcases lt_or_ge q (lo - A + (W + 3)) with cC | cC
  · left
    constructor <;> omega
  · right
    have cD : hi + A - (W + 3) < q := by
      by_contra hc
      push Not at hc
      rcases le_or_gt q (lo + A - (W + 3)) with h5 | h5
      · exact cA ⟨cC, h5⟩
      · rcases le_or_gt (hi - A + (W + 3)) q with h6 | h6
        · exact cB ⟨h6, hc⟩
        · omega
    constructor <;> omega

/-- The strip row range at the fine scale descends to the four row
alternatives at the ancestor scale. Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_tube_ancestor_rows {W n a : ℕ}
    (han : a ≤ n) (haW : 2 * W + 5 ≤ 2 ^ a)
    {xl xh p q : ℤ × ℤ}
    (hqrow : |q.2 - p.2| ≤ (2 : ℤ) ^ n)
    (hpl : xl.2 ≤ p.2) (hph : p.2 ≤ xh.2)
    (hxl0 : 0 ≤ xl.2) (hxh1 : xh.2 < (2 : ℤ) ^ n) :
    |(osAnc a n q).2 - (osAnc a n xl).2| ≤ 2 ^ a - (W + 3) ∨
    |(osAnc a n q).2 - (osAnc a n xh).2| ≤ 2 ^ a - (W + 3) ∨
    (-(2 : ℤ) ^ a ≤ (osAnc a n q).2 - (osAnc a n xl).2 ∧
      (osAnc a n q).2 - (osAnc a n xl).2 ≤ -(2 : ℤ) ^ a + (W + 2)) ∨
    ((2 : ℤ) ^ a - (W + 2) ≤ (osAnc a n q).2 - (osAnc a n xh).2 ∧
      (osAnc a n q).2 - (osAnc a n xh).2 ≤ (2 : ℤ) ^ a) := by
  have hDz : (0 : ℤ) < 2 ^ (n - a) := by positivity
  have hsplit := osk_pow_split han
  have r1 : |(osAnc a n q).2 - (osAnc a n p).2| ≤ 2 ^ a := by
    rw [osk_anc_snd, osk_anc_snd]
    exact osk_abs_ediv_sub_le hDz (by rw [← hsplit]; exact hqrow)
  have r2 : (osAnc a n xl).2 ≤ (osAnc a n p).2 := by
    rw [osk_anc_snd, osk_anc_snd]
    exact Int.ediv_le_ediv hDz hpl
  have r3 : (osAnc a n p).2 ≤ (osAnc a n xh).2 := by
    rw [osk_anc_snd, osk_anc_snd]
    exact Int.ediv_le_ediv hDz hph
  have r4 : 0 ≤ (osAnc a n xl).2 := by
    rw [osk_anc_snd]
    exact Int.ediv_nonneg hxl0 hDz.le
  have r5 : (osAnc a n xh).2 < 2 ^ a := by
    rw [osk_anc_snd]
    exact Int.ediv_lt_of_lt_mul hDz (by rw [← hsplit]; exact hxh1)
  have haW' : 2 * (W : ℤ) + 5 ≤ 2 ^ a := by exact_mod_cast haW
  exact osk_row_cases haW' r4 r5 r2 r3 r1

/-- The ancestor projection of a fine strip cell is within W+3 of the
ancestor projection of any tube cell. Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_tube_ancestor_close {ω' l L : ℝ} {W n a : ℕ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hω'D : ω' ≤ (2 : ℝ) ^ (n - a))
    {p q x : ℤ × ℤ} (hline : osLineNbr ω' l p q)
    (htp : L ≤ osPi l p ∧ osPi l p < L + W * 2 ^ (n - a))
    (htx : L ≤ osPi l x ∧ osPi l x < L + W * 2 ^ (n - a)) :
    |osPi l (osAnc a n q) - osPi l (osAnc a n x)| ≤ W + 3 := by
  rw [osLineNbr_iff, abs_le] at hline
  obtain ⟨bq1, bq2⟩ := osPi_anc_bounds hl0 hl1 a n q
  obtain ⟨bx1, bx2⟩ := osPi_anc_bounds hl0 hl1 a n x
  exact osk_strip_close (by positivity) bq1 bq2 bx1 bx2
    (by linarith only [hline.1, htp.1, hω'D])
    (by linarith only [hline.2, htp.2, hω'D]) htx.1 htx.2

/-- Suppose `W : ℕ`, `0 ≤ l < 1`, and `(W : ℝ) + 3 ≤ ω`. Let `Q` be
an occupied ancestor, i.e. `Q ∈ P.image (osAnc a n)`. If its projection
separation from `X` is `|osPi l Q - osPi l X| ≤ W + 3` and its integer
row separation is `|Q.2 - X.2| ≤ 2 ^ a - (W + 3)`, then `Q` belongs to
`(osWin n a P X a).filter (osLineNbr ω l X)`. The slope and separation
bounds imply the horizontal coordinate bound `|Q₁ - X₁| ≤ 2^a`;
the row bound gives the vertical coordinate bound, and the projection
separation together with the width inequality gives line-neighbor
membership. Orponen–Shmerkin, Lemma 4.61 (discrete cell geometry). -/
private theorem osk_tube_window_mem {ω l : ℝ} {W n a : ℕ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hωW : (W : ℝ) + 3 ≤ ω)
    {P : Finset (ℤ × ℤ)} {Q X : ℤ × ℤ}
    (hQP : Q ∈ P.image (osAnc a n))
    (hs : |osPi l Q - osPi l X| ≤ W + 3)
    (hrow : |Q.2 - X.2| ≤ 2 ^ a - (W + 3)) :
    Q ∈ (osWin n a P X a).filter (osLineNbr ω l X) := by
  have hrow' : |(Q.2 : ℝ) - X.2| ≤ 2 ^ a - (W + 3) := by exact_mod_cast hrow
  have h1 := osk_row_window hl0 hl1 hs hrow'
  have hrowA : |Q.2 - X.2| ≤ (2 : ℤ) ^ a := by
    have hWz : (0 : ℤ) ≤ W := by positivity
    linarith only [hrow, hWz]
  refine mem_filter.2 ⟨mem_filter.2 ⟨hQP, by exact_mod_cast h1, hrowA⟩, ?_⟩
  rw [osLineNbr_iff]
  exact hs.trans hωW

/-- A box of radius 2W+5 in ancestor coordinates lifts to a fine
window of radius 2^(n-a+e). Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_tube_lift_box {W n a e : ℕ} {q z : ℤ × ℤ}
    (heW : 2 * W + 7 ≤ 2 ^ e)
    (hx : |((osAnc a n q).1 : ℝ) - z.1| ≤ 2 * (W : ℝ) + 5)
    (hy : |((osAnc a n q).2 : ℝ) - z.2| ≤ 2 * (W : ℝ) + 5) :
    osInWin ((2 : ℤ) ^ (n - a) * z.1, 2 ^ (n - a) * z.2) (n - a + e) q := by
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := osAnc_real_bounds a n q
  have hD : (0 : ℝ) < (2 : ℝ) ^ (n - a) := by positivity
  have heW' : 2 * (W : ℝ) + 7 ≤ 2 ^ e := by exact_mod_cast heW
  have m : (2 : ℝ) ^ (n - a) * (2 * W + 5 + 1) ≤ (2 : ℝ) ^ (n - a + e) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [heW']) hD.le
  have f1 := (osk_cell_of_anc hD hx c1 c2).trans m
  have f2 := (osk_cell_of_anc hD hy c3 c4).trans m
  constructor
  · have h : |(q.1 : ℝ) - (((2 : ℤ) ^ (n - a) * z.1 : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ (n - a + e) := by
      push_cast
      exact f1
    exact_mod_cast h
  · have h : |(q.2 : ℝ) - (((2 : ℤ) ^ (n - a) * z.2 : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ (n - a + e) := by
      push_cast
      exact f2
    exact_mod_cast h

/-- The bottom exceptional rows belong to the lower end box of the
tube cover. Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_tube_lower_end {l : ℝ} {W n a e : ℕ} {q X : ℤ × ℤ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (heW : 2 * W + 7 ≤ 2 ^ e)
    (hs : |osPi l (osAnc a n q) - osPi l X| ≤ W + 3)
    (hr1 : -(2 : ℤ) ^ a ≤ (osAnc a n q).2 - X.2)
    (hr2 : (osAnc a n q).2 - X.2 ≤ -(2 : ℤ) ^ a + (W + 2)) :
    osInWin ((2 : ℤ) ^ (n - a) * (X.1 + ⌊l * 2 ^ a⌋),
      2 ^ (n - a) * (X.2 - 2 ^ a)) (n - a + e) q := by
  let Q := osAnc a n q
  have e1 : -(2 : ℝ) ^ a ≤ (Q.2 : ℝ) - X.2 := by exact_mod_cast hr1
  have e2 : (Q.2 : ℝ) - X.2 ≤ -(2 : ℝ) ^ a + (W + 2) := by exact_mod_cast hr2
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have g1 := Int.floor_le (l * 2 ^ a)
  have g2 := Int.lt_floor_add_one (l * 2 ^ a)
  have k1 := osk_edge_lo hl0 hl1 hW0 g1 g2 hs e1 e2
  have k1' : |(Q.1 : ℝ) - ((X.1 + ⌊l * 2 ^ a⌋ : ℤ) : ℝ)| ≤ 2 * W + 5 := by
    push_cast
    rw [← sub_sub]
    exact k1
  have k2 : |(Q.2 : ℝ) - ((X.2 - 2 ^ a : ℤ) : ℝ)| ≤ 2 * W + 5 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [e1, e2, hW0]
  exact osk_tube_lift_box (W := W) (a := a) (z := (X.1 + ⌊l * 2 ^ a⌋, X.2 - 2 ^ a))
    heW k1' k2

/-- The top exceptional rows belong to the upper end box of the
tube cover. Orponen–Shmerkin, Lemma 4.61. -/
private theorem osk_tube_upper_end {l : ℝ} {W n a e : ℕ} {q X : ℤ × ℤ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (heW : 2 * W + 7 ≤ 2 ^ e)
    (hs : |osPi l (osAnc a n q) - osPi l X| ≤ W + 3)
    (hr1 : (2 : ℤ) ^ a - (W + 2) ≤ (osAnc a n q).2 - X.2)
    (hr2 : (osAnc a n q).2 - X.2 ≤ (2 : ℤ) ^ a) :
    osInWin ((2 : ℤ) ^ (n - a) * (X.1 - ⌊l * 2 ^ a⌋),
      2 ^ (n - a) * (X.2 + 2 ^ a)) (n - a + e) q := by
  let Q := osAnc a n q
  have e1 : (2 : ℝ) ^ a - (W + 2) ≤ (Q.2 : ℝ) - X.2 := by exact_mod_cast hr1
  have e2 : (Q.2 : ℝ) - X.2 ≤ (2 : ℝ) ^ a := by exact_mod_cast hr2
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have g1 := Int.floor_le (l * 2 ^ a)
  have g2 := Int.lt_floor_add_one (l * 2 ^ a)
  have k1 := osk_edge_hi hl0 hl1 hW0 g1 g2 hs e1 e2
  have k1' : |(Q.1 : ℝ) - ((X.1 - ⌊l * 2 ^ a⌋ : ℤ) : ℝ)| ≤ 2 * W + 5 := by
    push_cast
    rw [show (Q.1 : ℝ) - (X.1 - ⌊l * 2 ^ a⌋) =
      Q.1 - X.1 + ⌊l * 2 ^ a⌋ by ring]
    exact k1
  have k2 : |(Q.2 : ℝ) - ((X.2 + 2 ^ a : ℤ) : ℝ)| ≤ 2 * W + 5 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [e1, e2, hW0]
  exact osk_tube_lift_box (W := W) (a := a) (z := (X.1 - ⌊l * 2 ^ a⌋, X.2 + 2 ^ a))
    heW k1' k2

/-- Discrete four-piece cover for Orponen–Shmerkin, Lemma 4.61.
Suppose `q ∈ osStrip ω' l n P p`, the rows satisfy
`0 ≤ xl₂ ≤ p₂ ≤ xh₂ < 2^n`, and the fine projections of `p`, `xl`, `xh`
all lie in `[L, L + W 2^{n-a})`. Assume `0 ≤ l < 1`,
`ω' ≤ 2^{n-a}`, `W + 3 ≤ ω`, `a ≤ n`, `2W + 5 ≤ 2^a`, and
`2W + 7 ≤ 2^e`. Set `D = 2^{n-a}`, `A = 2^a`,
`Xl = osAnc a n xl`, `Xh = osAnc a n xh`, and `g = ⌊l A⌋`.
Then at least one of the following holds:

* The ancestor `osAnc a n q` lies in the coarse occupied window
  `osWin n a P Xl a` filtered by `osLineNbr ω l Xl`.
* The ancestor `osAnc a n q` lies in the analogous filtered window at `Xh`.
* The fine cell `q` lies in the `osInWin` box of radius `2^{n-a+e}`
  centered at `D (Xl₁ + g, Xl₂ − A)`.
* The fine cell `q` lies in the `osInWin` box of the same radius
  centered at `D (Xh₁ − g, Xh₂ + A)`.

The endpoints are only row bounds with the stated projection constraints;
they need not be extrema of a supplied set or belong to `P`. The first
two alternatives concern a coarse ancestor, the last two the fine cell. -/
theorem osk_tube_cover {ω ω' l L : ℝ} {W n a e : ℕ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hω'D : ω' ≤ (2 : ℝ) ^ (n - a)) (hωW : (W : ℝ) + 3 ≤ ω) (haW : 2 * W + 5 ≤ 2 ^ a)
    (heW : 2 * W + 7 ≤ 2 ^ e) (han : a ≤ n) {P : Finset (ℤ × ℤ)} {xl xh p q : ℤ × ℤ}
    (hq : q ∈ osStrip ω' l n P p) (hpl : xl.2 ≤ p.2) (hph : p.2 ≤ xh.2) (hxl0 : 0 ≤ xl.2)
    (hxh1 : xh.2 < 2 ^ n)
    (htp : L ≤ osPi l p ∧ osPi l p < L + W * 2 ^ (n - a))
    (htl : L ≤ osPi l xl ∧ osPi l xl < L + W * 2 ^ (n - a))
    (hth : L ≤ osPi l xh ∧ osPi l xh < L + W * 2 ^ (n - a)) :
    osAnc a n q ∈ (osWin n a P (osAnc a n xl) a).filter (osLineNbr ω l (osAnc a n xl)) ∨
    osAnc a n q ∈ (osWin n a P (osAnc a n xh) a).filter (osLineNbr ω l (osAnc a n xh)) ∨
    osInWin ((2 : ℤ) ^ (n - a) * ((osAnc a n xl).1 + ⌊l * 2 ^ a⌋), 2 ^ (n - a) * ((osAnc a n xl).2 - 2 ^ a))
      (n - a + e) q ∨
    osInWin ((2 : ℤ) ^ (n - a) * ((osAnc a n xh).1 - ⌊l * 2 ^ a⌋), 2 ^ (n - a) * ((osAnc a n xh).2 + 2 ^ a))
      (n - a + e) q := by
  obtain ⟨hqP, ⟨_, w2⟩, hline⟩ := mem_filter.1 hq
  have sl := osk_tube_ancestor_close (n := n) (a := a) (W := W) hl0 hl1 hω'D hline htp htl
  have sh := osk_tube_ancestor_close (n := n) (a := a) (W := W) hl0 hl1 hω'D hline htp hth
  have hQP : osAnc a n q ∈ P.image (osAnc a n) := mem_image_of_mem _ hqP
  rcases osk_tube_ancestor_rows (a := a) han haW w2 hpl hph hxl0 hxh1 with h | h | h | h
  · exact Or.inl (osk_tube_window_mem hl0 hl1 hωW hQP sl h)
  · exact Or.inr (Or.inl (osk_tube_window_mem hl0 hl1 hωW hQP sh h))
  · exact Or.inr (Or.inr (Or.inl
      (osk_tube_lower_end (n := n) (a := a) hl0 hl1 heW sl h.1 h.2)))
  · exact Or.inr (Or.inr (Or.inr
      (osk_tube_upper_end (n := n) (a := a) hl0 hl1 heW sh h.1 h.2)))

/-! ### Lemma 4.61 -/

/-- Explicit discrete ingredient of Orponen–Shmerkin, Lemma 4.61,
not the literal statement (4.62). Let `S` be contained in the physical
unit square, i.e. both fine cell indices of each `p ∈ S` lie in
`[0, 2^n)`, and let its `osPi l` projections lie in the interval
`[L, L + W 2^{n-a})`. Assume high fine multiplicity
`M ≤ osMult ω' n n n l P p` and low coarse multiplicity
`osMult ω n a a l P p < 4 · 2^{σa}` at every `p ∈ S`, together with
window regularity `OSRegW n t C P` and `0 ≤ C`. The slope, widths and
scales obey `0 ≤ l < 1`, `0 ≤ ω' ≤ 2^{n-a}`, `W + 3 ≤ ω`, `a ≤ n`,
`2W + 5 ≤ 2^a`, and `2W + 7 ≤ 2^e`.
Then the number of fine projection bins, multiplied by `M`, satisfies

  `(osBins l S).card · M ≤ (2ω' + 2)(8 · 2^{σa} + 2 · 2^{te}) C 2^{t(n-a)}`.

The estimate follows from the two coarse filtered windows and two fine
end boxes, regularity, and the fine-bin double count. -/
theorem card_bins_tube_mul_le {ω ω' l M σ t C L : ℝ} {W n a e : ℕ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hω' : 0 ≤ ω') (hω'D : ω' ≤ (2 : ℝ) ^ (n - a)) (hωW : (W : ℝ) + 3 ≤ ω)
    (haW : 2 * W + 5 ≤ 2 ^ a) (heW : 2 * W + 7 ≤ 2 ^ e) (hC : 0 ≤ C) (han : a ≤ n)
    {P S : Finset (ℤ × ℤ)} (hR : OSRegW n t C P)
    (hU : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 < 2 ^ n) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ n))
    (hH : ∀ p ∈ S, M ≤ (osMult ω' n n n l P p : ℝ))
    (hL : ∀ p ∈ S, (osMult ω n a a l P p : ℝ) < 4 * 2 ^ (σ * a))
    (hT : ∀ p ∈ S, L ≤ osPi l p ∧ osPi l p < L + W * 2 ^ (n - a)) :
    ((osBins l S).card : ℝ) * M ≤ (2 * ω' + 2) *
      ((8 * 2 ^ (σ * a) + 2 * 2 ^ (t * e)) * (C * 2 ^ (t * ((n - a : ℕ) : ℝ)))) := by
  classical
  refine (card_bins_mul_le_union hω' hH).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have hCD : 0 ≤ C * (2 : ℝ) ^ (t * ((n - a : ℕ) : ℝ)) := by positivity
  rcases S.eq_empty_or_nonempty with hS | hne
  · rw [hS, biUnion_empty, card_empty, Nat.cast_zero]; positivity
  obtain ⟨xl, hxl, hxlmin⟩ := S.exists_min_image (fun p => p.2) hne
  obtain ⟨xh, hxh, hxhmax⟩ := S.exists_max_image (fun p => p.2) hne
  set Mlo := (osWin n a P (osAnc a n xl) a).filter (osLineNbr ω l (osAnc a n xl))
  set Mhi := (osWin n a P (osAnc a n xh) a).filter (osLineNbr ω l (osAnc a n xh))
  set c₁ : ℤ × ℤ := ((2 : ℤ) ^ (n - a) * ((osAnc a n xl).1 + ⌊l * 2 ^ a⌋),
    2 ^ (n - a) * ((osAnc a n xl).2 - 2 ^ a))
  set c₂ : ℤ × ℤ := ((2 : ℤ) ^ (n - a) * ((osAnc a n xh).1 - ⌊l * 2 ^ a⌋),
    2 ^ (n - a) * ((osAnc a n xh).2 + 2 ^ a))
  have hcov : S.biUnion (osStrip ω' l n P) ⊆
      ((P.filter fun q => osAnc a n q ∈ Mlo) ∪ (P.filter fun q => osAnc a n q ∈ Mhi)) ∪
        ((P.filter fun q => osInWin c₁ (n - a + e) q) ∪ (P.filter fun q => osInWin c₂ (n - a + e) q)) := by
    intro q hq
    obtain ⟨p, hp, hqs⟩ := mem_biUnion.1 hq
    have hqP := (mem_filter.1 hqs).1
    rcases osk_tube_cover hl0 hl1 hω'D hωW haW heW han hqs (hxlmin p hp) (hxhmax p hp)
      (hU xl hxl).2.1 (hU xh hxh).2.2 (hT p hp) (hT xl hxl) (hT xh hxh) with h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hqP, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hqP, h⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hqP, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hqP, h⟩))
  have cE : ∀ c : ℤ × ℤ, ((P.filter fun q => osInWin c (n - a + e) q).card : ℝ) ≤
      C * 2 ^ (t * ((n - a : ℕ) : ℝ)) * 2 ^ (t * e) := by
    intro c
    have := hR n le_rfl c (n - a + e)
    rw [osWin, image_osAnc_self] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_add (by norm_num)]; push_cast; ring_nf
  have k1 := card_filter_anc_mem_le (a := a) hR Mlo
  have k2 := card_filter_anc_mem_le (a := a) hR Mhi
  have m1 : (Mlo.card : ℝ) ≤ 4 * 2 ^ (σ * a) := (hL xl hxl).le
  have m2 : (Mhi.card : ℝ) ≤ 4 * 2 ^ (σ * a) := (hL xh hxh).le
  have hE1 := cE c₁
  have hE2 := cE c₂
  have u1 := card_union_le (P.filter fun q => osAnc a n q ∈ Mlo) (P.filter fun q => osAnc a n q ∈ Mhi)
  have u2 := card_union_le (P.filter fun q => osInWin c₁ (n - a + e) q)
    (P.filter fun q => osInWin c₂ (n - a + e) q)
  have u3 := card_union_le ((P.filter fun q => osAnc a n q ∈ Mlo) ∪ (P.filter fun q => osAnc a n q ∈ Mhi))
    ((P.filter fun q => osInWin c₁ (n - a + e) q) ∪ (P.filter fun q => osInWin c₂ (n - a + e) q))
  have u0 := card_le_card hcov
  have u : ((S.biUnion (osStrip ω' l n P)).card : ℝ) ≤
      (P.filter fun q => osAnc a n q ∈ Mlo).card + (P.filter fun q => osAnc a n q ∈ Mhi).card +
        ((P.filter fun q => osInWin c₁ (n - a + e) q).card +
          (P.filter fun q => osInWin c₂ (n - a + e) q).card) := by
    exact_mod_cast u0.trans (u3.trans (add_le_add u1 u2))
  have p1 := mul_le_mul_of_nonneg_right m1 hCD
  have p2 := mul_le_mul_of_nonneg_right m2 hCD
  nlinarith only [u, k1, k2, hE1, hE2, p1, p2]

end

end Kolmogorov.PointToSet
