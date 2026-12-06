/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProjFrame

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.40: corrected counting analogue in cell form

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 4.40 (text l. 1533–1542), quoting
T. Orponen, *On arithmetic sums of Ahlfors-regular sets*, arXiv:2104.07514, Proposition 5.1 and its
proof (text l. 1919–2079).

Fix a slope `λ` with `|λ| ≤ 1`, a strip-width parameter `ω ≥ 1`, and levels `a ≤ b ≤ n`,
with `r = 2^{-b}` and `R = 2^{-a}`. All spatial windows are coordinatewise (`ℓ∞`)
windows in cell indices. The fine multiplicity of a level-`n` cell `p` is counted at level `b`
with radius `2^b` and projection-offset bound `ω`; the coarse multiplicity is counted at
level `a` with radius `2^a` and projection-offset bound `ω + 2`. These bounds are in the
respective level's index units, so the two window radii correspond to physical radius `1`.
If the fine count is at least `X`, the coarse count is at most `M`, and `X ≥ 2 M Y` with
`Y ≥ 0`, at least half of the fine fibre cells belong to parent fibres of size at least `Y`.
They have local multiplicity at least `Y` in a level-`b` window of radius `2^{b-a}`
(physical radius `R`) with projection-offset bound `2ω`.

`os_prop_440` is the corrected counting analogue of the exceptional-set estimate in OS
Proposition 4.40, not the printed weighted estimate. Under the Frostman hypothesis it
bounds the total weight of the exceptional level-`n` cells in the unit cell by
`K(ω) C r^t` times the number of distinct level-`b` ancestors of the locally high
multiplicity cells in the unit cell and its eight neighbours, where
`K(ω) = 2 (2 (⌈ω⌉₊ + 1) + 1) = 4⌈ω⌉₊ + 6`. Here `C r^t` is an upper bound
for the weight supported in any one level-`b` cell. The coefficient depends only on
`ω`, not on the scales, the target, or the weight.

The bound is in terms of the number of high multiplicity cells, not their weight: the step (5.15)
of the GAFA proof bounds the weight of an `r`-disc centred on `K` from below by `r^γ / C_γ`, which a
`(γ, C_γ)`-regular measure in the sense of GAFA Definition 3.2 or OS Definition 4.2 (Frostman and
covering bounds only) need not satisfy. The proof below sorts the cells `p` by their
fibre strip `⌊c₁ + λ c₂⌋` (the intervals `I ∈ D_r(ℝ)` of the GAFA proof) and uses the fact
that every unit-cell strip cell belongs to the fine fibre of a representative of the strip.
The heavy parent fibres of that fine fibre then control the whole strip.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The strip index `⌊c₁ + λ c₂⌋` of a cell along the fibres of `π_λ`, in OS Proposition 4.40. -/
def osStripIdx (l : ℝ) (c : ℤ × ℤ) : ℤ := ⌊(c.1 : ℝ) + l * c.2⌋

/-! ### Fibres of the parent map -/

/-- If `S` has at most `M` parents, the cells of `S` whose parent fibre in `S` has `≥ Y` cells number
at least `|S| - M Y` (the counting step of OS Proposition 4.40). -/
theorem card_heavy_fibre_ge (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ) {M Y : ℝ} (hY : 0 ≤ Y)
    (hM : ((S.image f).card : ℝ) ≤ M) :
    (S.card : ℝ) - M * Y ≤
      ((S.filter fun c => Y ≤ ((S.filter fun c' => f c' = f c).card : ℝ)).card : ℝ) := by
  classical
  set L := S.filter fun c => ¬Y ≤ ((S.filter fun c' => f c' = f c).card : ℝ) with hLdef
  have hL : (L.card : ℝ) ≤ M * Y := by
    have h1 : L.card = ∑ Q ∈ S.image f, (L.filter fun c => f c = Q).card :=
      card_eq_sum_card_fiberwise (fun c hc => mem_image_of_mem f (mem_filter.1 hc).1)
    have h2 : ∀ Q ∈ S.image f, (((L.filter fun c => f c = Q).card : ℕ) : ℝ) ≤ Y := by
      intro Q _
      rcases (L.filter fun c => f c = Q).eq_empty_or_nonempty with he | ⟨c, hc⟩
      · rw [he, card_empty, Nat.cast_zero]; exact hY
      · rw [mem_filter] at hc
        obtain ⟨hcL, rfl⟩ := hc
        have hcl := (mem_filter.1 hcL).2
        push Not at hcl
        refine le_trans ?_ hcl.le
        exact_mod_cast card_le_card fun c' hc' => by
          rw [mem_filter] at hc' ⊢; exact ⟨(mem_filter.1 hc'.1).1, hc'.2⟩
    calc (L.card : ℝ) = ∑ Q ∈ S.image f, ((L.filter fun c => f c = Q).card : ℝ) := by
          rw [h1]; push_cast; rfl
      _ ≤ ∑ _Q ∈ S.image f, Y := sum_le_sum h2
      _ = (S.image f).card * Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * Y := mul_le_mul_of_nonneg_right hM hY
  have h := card_filter_add_card_filter_not (s := S)
    (fun c => Y ≤ ((S.filter fun c' => f c' = f c).card : ℝ))
  have h' : (S.card : ℝ) = ((S.filter fun c => Y ≤ ((S.filter fun c' => f c' = f c).card : ℝ)).card : ℝ)
      + L.card := by rw [hLdef]; exact_mod_cast h.symm
  linarith

/-! ### Parent cells -/

/-- Dyadic parent division shrinks a one-sided coordinate difference, as used in OS Proposition 4.40. -/
theorem ediv_two_pow_sub_le {d m : ℕ} {x y : ℤ} (h : x - y ≤ 2 ^ (m + d)) :
    x / 2 ^ d - y / 2 ^ d ≤ 2 ^ m := by
  have hpos : (0 : ℤ) < 2 ^ d := by positivity
  have h1 : x / 2 ^ d ≤ (y + 2 ^ m * 2 ^ d) / 2 ^ d :=
    Int.ediv_le_ediv hpos (by rw [← pow_add]; linarith)
  rw [Int.add_mul_ediv_right _ _ hpos.ne'] at h1
  linarith

/-- Cells with a common parent at `d` levels up are within `2^d` of each other (OS Proposition 4.40). -/
theorem abs_sub_le_of_ediv_eq {d : ℕ} {x y : ℤ} (h : x / 2 ^ d = y / 2 ^ d) : |x - y| ≤ 2 ^ d := by
  have hpos : (0 : ℤ) < 2 ^ d := by positivity
  have h1 := Int.ediv_mul_le x hpos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hpos
  have h3 := Int.ediv_mul_le y hpos.ne'
  have h4 := Int.lt_ediv_add_one_mul_self y hpos
  rw [h] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

/-- A fine window descends to the corresponding coarse window in OS Proposition 4.40. -/
theorem osAnc_win {a b j : ℕ} {c c' : ℤ × ℤ} (h : osInWin c (j + (b - a)) c') :
    osInWin (osAnc a b c) j (osAnc a b c') := by
  rw [osAnc_eq, osAnc_eq]
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · have := ediv_two_pow_sub_le (m := j) (d := b - a) (x := c.1) (y := c'.1) (by linarith)
    simp only; linarith
  · exact ediv_two_pow_sub_le (by linarith)
  · have := ediv_two_pow_sub_le (m := j) (d := b - a) (x := c.2) (y := c'.2) (by linarith)
    simp only; linarith
  · exact ediv_two_pow_sub_le (by linarith)

/-- Fine cells with the same coarse ancestor lie in the local window of OS Proposition 4.40. -/
theorem osAnc_win_of_eq {a b : ℕ} {c c' : ℤ × ℤ} (h : osAnc a b c' = osAnc a b c) :
    osInWin c (b - a) c' := by
  rw [osAnc_eq, osAnc_eq, Prod.ext_iff] at h
  exact ⟨abs_sub_le_of_ediv_eq h.1, abs_sub_le_of_ediv_eq h.2⟩

/-- Passing to parents shrinks the fibre offset by `2^{b-a}`, up to `2` (OS Proposition 4.40). -/
theorem osLine_anc {a b : ℕ} {l : ℝ} (hl : |l| ≤ 1) (c c' : ℤ × ℤ) :
    |(((osAnc a b c').1 - (osAnc a b c).1 : ℤ) : ℝ) + l * (((osAnc a b c').2 - (osAnc a b c).2 : ℤ) : ℝ)|
        * (2 : ℝ) ^ (b - a) ≤
      |((c'.1 - c.1 : ℤ) : ℝ) + l * ((c'.2 - c.2 : ℤ) : ℝ)| + 2 * (2 : ℝ) ^ (b - a) := by
  rw [osAnc_eq, osAnc_eq]
  simp only
  have hK : (0 : ℤ) < 2 ^ (b - a) := by positivity
  set K : ℝ := (2 : ℝ) ^ (b - a) with hKdef
  have hKpos : 0 < K := by positivity
  have hc : ∀ x : ℤ, ((x / 2 ^ (b - a) : ℤ) : ℝ) * K ≤ x ∧ (x : ℝ) + 1 ≤ ((x / 2 ^ (b - a) : ℤ) + 1) * K := by
    intro x
    have := ediv_real_bounds (x := x) hK
    push_cast at this
    exact this
  obtain ⟨a1, a2⟩ := hc c.1
  obtain ⟨b1, b2⟩ := hc c.2
  obtain ⟨a1', a2'⟩ := hc c'.1
  obtain ⟨b1', b2'⟩ := hc c'.2
  set u : ℝ := ((c'.1 : ℝ) - ((c'.1 / 2 ^ (b - a) : ℤ) : ℝ) * K) - ((c.1 : ℝ) - ((c.1 / 2 ^ (b - a) : ℤ) : ℝ) * K)
  set v : ℝ := ((c'.2 : ℝ) - ((c'.2 / 2 ^ (b - a) : ℤ) : ℝ) * K) - ((c.2 : ℝ) - ((c.2 / 2 ^ (b - a) : ℤ) : ℝ) * K)
  have hu : |u| ≤ K := by rw [abs_le]; constructor <;> linarith
  have hv : |v| ≤ K := by rw [abs_le]; constructor <;> linarith
  have hlv : |l * v| ≤ K := by
    rw [abs_mul]; calc |l| * |v| ≤ 1 * K := mul_le_mul hl hv (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  have e : ((((c'.1 / 2 ^ (b - a) - c.1 / 2 ^ (b - a) : ℤ)) : ℝ) +
      l * (((c'.2 / 2 ^ (b - a) - c.2 / 2 ^ (b - a) : ℤ)) : ℝ)) * K =
      (((c'.1 - c.1 : ℤ) : ℝ) + l * ((c'.2 - c.2 : ℤ) : ℝ)) - u - l * v := by
    push_cast; ring
  rw [← abs_of_pos hKpos, ← abs_mul, e, abs_of_pos hKpos]
  calc _ ≤ |(((c'.1 - c.1 : ℤ) : ℝ) + l * ((c'.2 - c.2 : ℤ) : ℝ)) - u| + |l * v| := abs_sub _ _
    _ ≤ |((c'.1 - c.1 : ℤ) : ℝ) + l * ((c'.2 - c.2 : ℤ) : ℝ)| + |u| + |l * v| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- The fibre offset is the difference of strip coordinates (OS Proposition 4.40). -/
theorem osLine_eq_sub (l : ℝ) (c q : ℤ × ℤ) :
    ((q.1 - c.1 : ℤ) : ℝ) + l * ((q.2 - c.2 : ℤ) : ℝ) =
      ((q.1 : ℝ) + l * q.2) - ((c.1 : ℝ) + l * c.2) := by
  push_cast; ring

/-- Level-`b` cells within `2^b` of the unit cell have level-`0` parent in the `3 × 3` block (OS Proposition 4.40). -/
theorem osInWin_zero_of_near {b : ℕ} {c₀ c : ℤ × ℤ} (h0 : osAnc 0 b c₀ = (0, 0))
    (h : osInWin c₀ b c) : osInWin (0, 0) 0 (osAnc 0 b c) := by
  rw [osAnc_zero_eq_zero_iff] at h0
  obtain ⟨⟨h01, h02⟩, ⟨h03, h04⟩⟩ := h0
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  rw [osAnc_eq, Nat.sub_zero]
  have hpos : (0 : ℤ) < 2 ^ b := by positivity
  have key : ∀ x : ℤ, -2 ^ b ≤ x → x < 2 * 2 ^ b → |x / 2 ^ b| ≤ 2 ^ 0 := by
    intro x hx1 hx2
    rw [pow_zero, abs_le]
    constructor
    · rw [Int.le_ediv_iff_mul_le hpos]; linarith
    · have : x / 2 ^ b < 2 := by rw [Int.ediv_lt_iff_lt_mul hpos]; linarith
      omega
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero]
  · exact key _ (by linarith) (by linarith)
  · exact key _ (by linarith) (by linarith)

/-- Let `b ≤ n` and let `c` be an occupied level-`b` cell, i.e. a member of
`P.image (osAnc b n)`, with level-`0` ancestor in the nine-cell block around the
unit cell. If a subset of its fibre with projection-offset bound `ω` in the
coordinatewise (`ℓ∞`) window of radius `2^j` has at least `Y` distinct level-`b`
cells, then `c` belongs to the high-multiplicity parent image restricted to that
nine-cell block. Both `ω` and `2^j` are measured in level-`b` index units.
This is the local counting step of OS Proposition 4.40. -/
theorem mem_osHigh_image {n b j : ℕ} (hbn : b ≤ n) {ω l Y : ℝ} {P F : Finset (ℤ × ℤ)} {c : ℤ × ℤ}
    (hc : c ∈ P.image (osAnc b n)) (hbox : osInWin (0, 0) 0 (osAnc 0 b c))
    (hF : F ⊆ (osWin n b P c j).filter (osLineNbr ω l c)) (hY : Y ≤ (F.card : ℝ)) :
    c ∈ ((osHigh ω n b j l Y P).filter fun p => osInWin (0, 0) 0 (osAnc 0 n p)).image (osAnc b n) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
  refine mem_image_of_mem _ (mem_filter.2 ⟨mem_filter.2 ⟨hp, ?_⟩, ?_⟩)
  · refine hY.trans ?_
    unfold osMult
    exact_mod_cast card_le_card hF
  · rwa [← osAnc_comp (Nat.zero_le b) hbn]

/-! ### Strip geometry and counting (OS Proposition 4.40) -/

/-- The level-b cells of P in the unit cell and in one projection strip. -/
private def unitStripCells (n b : ℕ) (P : Finset (ℤ × ℤ)) (l : ℝ) (k : ℤ) :
    Finset (ℤ × ℤ) :=
  (P.image (osAnc b n)).filter fun c => osAnc 0 b c = (0, 0) ∧ osStripIdx l c = k

/-- The level-b parents of high multiplicity cells in the unit cell and its eight neighbours. -/
private def highMultiplicityParents (n b j : ℕ) (ω l Y : ℝ) (P : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  ((osHigh ω n b j l Y P).filter fun p =>
    osInWin (0, 0) 0 (osAnc 0 n p)).image (osAnc b n)

/-- The cells in H whose strip index differs from k by at most W. -/
private def nearStripCells (l : ℝ) (W : ℕ) (H : Finset (ℤ × ℤ)) (k : ℤ) :
    Finset (ℤ × ℤ) :=
  H.filter fun c => |osStripIdx l c - k| ≤ W

/-- Two cells of the unit cell are in each other's unit window. -/
private theorem unit_cells_in_win {b : ℕ} {c q : ℤ × ℤ}
    (hc : osAnc 0 b c = (0, 0)) (hq : osAnc 0 b q = (0, 0)) :
    osInWin c b q := by
  rw [osAnc_zero_eq_zero_iff] at hc hq
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [hc.1.2, hq.1.1]
  · linarith only [hc.1.1, hq.1.2]
  · linarith only [hc.2.2, hq.2.1]
  · linarith only [hc.2.1, hq.2.2]

/-- Two cells in the same projection strip have fibre offset at most one. -/
private theorem lineNbr_of_strip_eq {l : ℝ} {c q : ℤ × ℤ}
    (h : osStripIdx l q = osStripIdx l c) : osLineNbr 1 l c q := by
  unfold osStripIdx at h
  have hc₁ := Int.floor_le ((c.1 : ℝ) + l * c.2)
  have hc₂ := Int.lt_floor_add_one ((c.1 : ℝ) + l * c.2)
  have hq₁ := Int.floor_le ((q.1 : ℝ) + l * q.2)
  have hq₂ := Int.lt_floor_add_one ((q.1 : ℝ) + l * q.2)
  rw [h] at hq₁ hq₂
  change |((q.1 - c.1 : ℤ) : ℝ) + l * ((q.2 - c.2 : ℤ) : ℝ)| ≤ 1
  rw [osLine_eq_sub, abs_le]
  constructor
  · linarith only [hq₁, hc₂]
  · linarith only [hc₁, hq₂]

/-- A fibre offset of at most ω changes the integer strip index by at most
the natural ceiling of ω plus one. -/
private theorem strip_distance_le {ω l : ℝ} {c q : ℤ × ℤ}
    (h : osLineNbr ω l c q) :
    |osStripIdx l q - osStripIdx l c| ≤ ((⌈ω⌉₊ + 1 : ℕ) : ℤ) := by
  change |((q.1 - c.1 : ℤ) : ℝ) + l * ((q.2 - c.2 : ℤ) : ℝ)| ≤ ω at h
  rw [osLine_eq_sub, abs_le] at h
  have hc₁ := Int.floor_le ((c.1 : ℝ) + l * c.2)
  have hc₂ := Int.lt_floor_add_one ((c.1 : ℝ) + l * c.2)
  have hq₁ := Int.floor_le ((q.1 : ℝ) + l * q.2)
  have hq₂ := Int.lt_floor_add_one ((q.1 : ℝ) + l * q.2)
  have hW : ω + 1 ≤ ((⌈ω⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [Nat.le_ceil ω]
  rw [abs_le]
  constructor
  · have hh : -((⌈ω⌉₊ + 1 : ℕ) : ℝ) ≤
        (osStripIdx l q : ℝ) - (osStripIdx l c : ℝ) := by
      unfold osStripIdx
      linarith only [h.1, hc₁, hq₂, hW]
    exact_mod_cast hh
  · have hh : (osStripIdx l q : ℝ) - (osStripIdx l c : ℝ) ≤
        ((⌈ω⌉₊ + 1 : ℕ) : ℝ) := by
      unfold osStripIdx
      linarith only [h.2, hc₂, hq₁, hW]
    exact_mod_cast hh

/-- The number of distinct level-`a` ancestors of the representative's fine
level-`b` fibre (width parameter `ω`, coordinatewise radius `2^b`) is at most its
coarse multiplicity (width parameter `ω + 2`, coordinatewise radius `2^a`).
The proof establishes the set inclusion of the parent image in the widened
coarse fibre window and then applies cardinality monotonicity, as in the
counting argument of OS Proposition 4.40. -/
private theorem fineFibre_parent_card_le {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {ω l : ℝ} (hl : |l| ≤ 1) (hω : 0 ≤ ω) (P : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) :
    (((osWin n b P (osAnc b n p₀) b).filter
      (osLineNbr ω l (osAnc b n p₀))).image (osAnc a b)).card ≤
      osMult (ω + 2) n a a l P p₀ := by
  classical
  unfold osMult
  apply card_le_card
  intro Q hQ
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hQ
  obtain ⟨hcW, hcl⟩ := mem_filter.1 hc
  obtain ⟨hcP, hcw⟩ := mem_filter.1 hcW
  refine mem_filter.2 ⟨mem_filter.2 ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hcP
    rw [osAnc_comp hab hbn]
    exact mem_image_of_mem _ hp
  · rw [← osAnc_comp hab hbn p₀]
    refine osAnc_win ?_
    rwa [show a + (b - a) = b by omega]
  · have h₁ := osLine_anc (a := a) (b := b) hl (osAnc b n p₀) c
    rw [osAnc_comp hab hbn p₀] at h₁
    have hK : (1 : ℝ) ≤ (2 : ℝ) ^ (b - a) := one_le_pow₀ (by norm_num)
    have hωK : ω ≤ ω * (2 : ℝ) ^ (b - a) := le_mul_of_one_le_right hω hK
    change |((c.1 - (osAnc b n p₀).1 : ℤ) : ℝ) +
      l * ((c.2 - (osAnc b n p₀).2 : ℤ) : ℝ)| ≤ ω at hcl
    have h₂ : |(((osAnc a b c).1 - (osAnc a n p₀).1 : ℤ) : ℝ) +
        l * (((osAnc a b c).2 - (osAnc a n p₀).2 : ℤ) : ℝ)| *
        (2 : ℝ) ^ (b - a) ≤ (ω + 2) * (2 : ℝ) ^ (b - a) := by
      linarith only [h₁, hcl, hωK]
    exact le_of_mul_le_mul_right h₂ (by positivity)

/-- Every heavy parent fibre of a subset of the representative's fine fibre contributes
its cells to the high multiplicity parent image in the nearby strips. -/
private theorem heavy_fibre_subset_near {n a b : ℕ} (hbn : b ≤ n)
    {ω l Y : ℝ} {P S : Finset (ℤ × ℤ)} {c₀ : ℤ × ℤ}
    (hc₀u : osAnc 0 b c₀ = (0, 0))
    (hS : S ⊆ (osWin n b P c₀ b).filter (osLineNbr ω l c₀)) :
    (S.filter fun c => Y ≤ ((S.filter fun c' => osAnc a b c' = osAnc a b c).card : ℝ)) ⊆
      nearStripCells l (⌈ω⌉₊ + 1)
        (highMultiplicityParents n b (b - a) (2 * ω) l Y P) (osStripIdx l c₀) := by
  classical
  intro c hc
  obtain ⟨hcS, hcY⟩ := mem_filter.1 hc
  obtain ⟨hcW, hcl⟩ := mem_filter.1 (hS hcS)
  obtain ⟨hcP, hcw⟩ := mem_filter.1 hcW
  rw [nearStripCells, mem_filter]
  refine ⟨?_, strip_distance_le hcl⟩
  unfold highMultiplicityParents
  refine mem_osHigh_image hbn hcP (osInWin_zero_of_near hc₀u hcw) ?_ hcY
  intro c' hc'
  obtain ⟨hc'S, hc'a⟩ := mem_filter.1 hc'
  obtain ⟨hc'W, hc'l⟩ := mem_filter.1 (hS hc'S)
  obtain ⟨hc'P, -⟩ := mem_filter.1 hc'W
  refine mem_filter.2 ⟨mem_filter.2 ⟨hc'P, osAnc_win_of_eq hc'a⟩, ?_⟩
  simp only [osLineNbr, osLine_eq_sub, abs_le] at hcl hc'l ⊢
  constructor
  · linarith only [hcl.2, hc'l.1]
  · linarith only [hcl.1, hc'l.2]

/-- A strip containing a good representative has at most twice as many unit-cell fine
cells as there are high multiplicity fine cells in the nearby strips. -/
private theorem unitStrip_card_le_near {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {P : Finset (ℤ × ℤ)} {l ω X M Y : ℝ}
    (hl : |l| ≤ 1) (hω : 1 ≤ ω) (hY : 0 ≤ Y) (hX : 2 * M * Y ≤ X)
    {p₀ : ℤ × ℤ} (hp₀u : osAnc 0 n p₀ = (0, 0))
    (hp₀X : X ≤ (osMult ω n b b l P p₀ : ℝ))
    (hp₀M : (osMult (ω + 2) n a a l P p₀ : ℝ) ≤ M) :
    ((unitStripCells n b P l (osStripIdx l (osAnc b n p₀))).card : ℝ) ≤
      2 * ((nearStripCells l (⌈ω⌉₊ + 1)
        (highMultiplicityParents n b (b - a) (2 * ω) l Y P)
        (osStripIdx l (osAnc b n p₀))).card : ℝ) := by
  classical
  set c₀ := osAnc b n p₀ with hc₀
  set S := (osWin n b P c₀ b).filter (osLineNbr ω l c₀) with hSdef
  have hc₀u : osAnc 0 b c₀ = (0, 0) := by
    rw [hc₀, osAnc_comp (Nat.zero_le b) hbn]
    exact hp₀u
  have hstrip : unitStripCells n b P l (osStripIdx l c₀) ⊆ S := by
    intro c hc
    unfold unitStripCells at hc
    obtain ⟨hcP, hcu, hck⟩ := mem_filter.1 hc
    rw [hSdef]
    refine mem_filter.2 ⟨mem_filter.2 ⟨hcP, unit_cells_in_win hc₀u hcu⟩, ?_⟩
    exact (lineNbr_of_strip_eq hck).trans hω
  have hcard : ((unitStripCells n b P l (osStripIdx l c₀)).card : ℝ) ≤
      (S.card : ℝ) := Nat.cast_le.2 (card_le_card hstrip)
  have hSX : X ≤ (S.card : ℝ) := hp₀X
  have hM : ((S.image (osAnc a b)).card : ℝ) ≤ M := by
    refine le_trans ?_ hp₀M
    exact Nat.cast_le.2 (fineFibre_parent_card_le hab hbn hl (by linarith only [hω]) P p₀)
  have hh := card_heavy_fibre_ge S (osAnc a b) hY hM
  have hsub := heavy_fibre_subset_near (a := a) (Y := Y) hbn hc₀u
    (show S ⊆ (osWin n b P c₀ b).filter (osLineNbr ω l c₀) from fun _ hc => hc)
  have hheavy :
      ((S.filter fun c => Y ≤ ((S.filter fun c' =>
        osAnc a b c' = osAnc a b c).card : ℝ)).card : ℝ) ≤
      ((nearStripCells l (⌈ω⌉₊ + 1)
        (highMultiplicityParents n b (b - a) (2 * ω) l Y P)
        (osStripIdx l c₀)).card : ℝ) := Nat.cast_le.2 (card_le_card hsub)
  linarith only [hcard, hSX, hX, hh, hheavy]

/-! ### Weighted counting and bounded strip overlap -/

/-- The total weight of cells whose level-b parents belong to T is at most the
Frostman bound at level b times the cardinality of T. -/
private theorem mass_le_parent_card {n b : ℕ} (hbn : b ≤ n) {t C : ℝ}
    {P G T : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} (hF : OSFrostW n t C P w)
    (hG : G ⊆ P) (hmap : ∀ p ∈ G, osAnc b n p ∈ T) :
    ∑ p ∈ G, w p ≤ (C * (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - b))) * T.card := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := G) (t := T) (g := osAnc b n) hmap w]
  calc
    ∑ c ∈ T, ∑ p ∈ G.filter (fun p => osAnc b n p = c), w p
        ≤ ∑ _c ∈ T, C * (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - b)) := by
          refine sum_le_sum fun c _ => le_trans ?_ (hF.2 b hbn c 0)
          unfold osWinMass
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF.1 p
          obtain ⟨hpG, hpc⟩ := mem_filter.1 hp
          refine mem_filter.2 ⟨hG hpG, ?_⟩
          rw [hpc]
          exact ⟨by simp, by simp⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Each cell is counted by at most 2W+1 of the nearby-strip sets. -/
private theorem sum_nearStrip_card_le (l : ℝ) (W : ℕ) (H : Finset (ℤ × ℤ))
    (K : Finset ℤ) :
    ∑ k ∈ K, ((nearStripCells l W H k).card : ℝ) ≤ (2 * (W : ℝ) + 1) * H.card := by
  classical
  have e : ∀ k, ((nearStripCells l W H k).card : ℝ) =
      ∑ c ∈ H, if |osStripIdx l c - k| ≤ W then (1 : ℝ) else 0 := by
    intro k
    rw [nearStripCells, card_filter]
    push_cast
    rfl
  simp only [e]
  rw [sum_comm]
  calc
    ∑ c ∈ H, ∑ k ∈ K, (if |osStripIdx l c - k| ≤ W then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ H, ((2 * W + 1 : ℕ) : ℝ) := by
          refine sum_le_sum fun c _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hsub : (K.filter fun k => |osStripIdx l c - k| ≤ W) ⊆
              Icc (osStripIdx l c - W) (osStripIdx l c + W) := by
            intro k hk
            have hk' := (mem_filter.1 hk).2
            rw [abs_le] at hk'
            rw [mem_Icc]
            constructor <;> linarith only [hk'.1, hk'.2]
          have hcard := card_le_card hsub
          rw [Int.card_Icc] at hcard
          have he : (osStripIdx l c + W + 1 - (osStripIdx l c - W)).toNat =
              2 * W + 1 := by omega
          rw [he] at hcard
          exact_mod_cast hcard
    _ = (2 * (W : ℝ) + 1) * H.card := by
          rw [sum_const, nsmul_eq_mul]
          push_cast
          ring

/-! ### Proposition 4.40 -/

/-- **Corrected counting analogue of OS Proposition 4.40 / GAFA Proposition 5.1**
(cell form), rather than the printed weighted exceptional-set estimate.
For `a ≤ b ≤ n`, `|l| ≤ 1`, `ω ≥ 1`, `Y ≥ 0` and `X ≥ 2 M Y`, the total
Frostman weight of level-`n` cells in the unit cell with fine multiplicity at
least `X` at level `b` and coarse multiplicity at most `M` at level `a` is at most
`(4⌈ω⌉₊ + 6) C (2^{-b})^t` times the number of distinct level-`b` ancestors of
locally high multiplicity cells in the unit cell and its eight neighbours.
The fine and coarse multiplicities have width parameters `ω` and `ω + 2`,
respectively, and coordinatewise (`ℓ∞`) window radii `2^b` and `2^a` in their
respective index units (physical radius `1`). The output count uses threshold
`Y`, width parameter `2ω`, and coordinatewise radius `2^{b-a}` in level-`b`
index units (physical radius `2^{-a}`). The coefficient depends only on `ω`. -/
theorem os_prop_440 {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {t C : ℝ} {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ → ℝ} (hF : OSFrostW n t C P w) {l ω X M Y : ℝ} (hl : |l| ≤ 1) (hω : 1 ≤ ω)
    (hY : 0 ≤ Y) (hX : 2 * M * Y ≤ X) :
    osUnitMass n (P.filter fun p => X ≤ (osMult ω n b b l P p : ℝ) ∧
        (osMult (ω + 2) n a a l P p : ℝ) ≤ M) w ≤
      2 * (2 * ((⌈ω⌉₊ : ℝ) + 1) + 1) * (C * (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - b))) *
        ((((osHigh (2 * ω) n b (b - a) l Y P).filter fun p => osInWin (0, 0) 0 (osAnc 0 n p)).image
          (osAnc b n)).card : ℝ) := by
  classical
  set G := P.filter fun p => X ≤ (osMult ω n b b l P p : ℝ) ∧
    (osMult (ω + 2) n a a l P p : ℝ) ≤ M
  set Gu := G.filter fun p => osAnc 0 n p = (0, 0)
  set Hb := highMultiplicityParents n b (b - a) (2 * ω) l Y P
  set W : ℕ := ⌈ω⌉₊ + 1 with hWdef
  set C' : ℝ := C * (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - b))
  set sidx : ℤ × ℤ → ℤ := fun p => osStripIdx l (osAnc b n p)
  set Ks := Gu.image sidx
  let S1 := unitStripCells n b P l
  let near := nearStripCells l W Hb
  have hGu : Gu ⊆ P := by
    intro p hp
    exact (mem_filter.1 (mem_filter.1 hp).1).1
  have hB : ∀ k, ∑ p ∈ Gu.filter (fun p => sidx p = k), w p ≤ C' * (S1 k).card := by
    intro k
    refine mass_le_parent_card hbn hF (fun p hp => hGu (mem_filter.1 hp).1) ?_
    intro p hp
    obtain ⟨hpGu, hpk⟩ := mem_filter.1 hp
    have hpu := (mem_filter.1 hpGu).2
    change osAnc b n p ∈ unitStripCells n b P l k
    unfold unitStripCells
    refine mem_filter.2 ⟨mem_image_of_mem _ (hGu hpGu), ?_, hpk⟩
    rw [osAnc_comp (Nat.zero_le b) hbn]
    exact hpu
  have hC : ∀ k ∈ Ks, ((S1 k).card : ℝ) ≤ 2 * (near k).card := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨hpG, hpu⟩ := mem_filter.1 hp
    obtain ⟨-, hpX, hpM⟩ := mem_filter.1 hpG
    exact unitStrip_card_le_near hab hbn hl hω hY hX (p₀ := p) hpu hpX hpM
  have hD : ∑ k ∈ Ks, ((near k).card : ℝ) ≤ (2 * (W : ℝ) + 1) * Hb.card :=
    sum_nearStrip_card_le l W Hb Ks
  have hC'0 : 0 ≤ C' :=
    le_trans (by unfold osWinMass; exact sum_nonneg fun p _ => hF.1 p) (hF.2 b hbn (0, 0) 0)
  calc osUnitMass n G w = ∑ p ∈ Gu, w p := rfl
    _ = ∑ k ∈ Ks, ∑ p ∈ Gu.filter (fun p => sidx p = k), w p :=
        (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem sidx hp) w).symm
    _ ≤ ∑ k ∈ Ks, C' * (S1 k).card := sum_le_sum fun k _ => hB k
    _ ≤ ∑ k ∈ Ks, C' * (2 * (near k).card) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hC k hk) hC'0
    _ = 2 * C' * ∑ k ∈ Ks, ((near k).card : ℝ) := by
        rw [mul_sum]
        congr 1
        ext k
        ring
    _ ≤ 2 * C' * ((2 * (W : ℝ) + 1) * Hb.card) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by
        change 2 * C' * ((2 * (W : ℝ) + 1) * (Hb.card : ℝ)) =
          2 * (2 * ((⌈ω⌉₊ : ℝ) + 1) + 1) * C' * (Hb.card : ℝ)
        rw [hWdef]
        push_cast
        ring

end

end Kolmogorov.PointToSet
