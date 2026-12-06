/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm421

/-!
# Orponen–Shmerkin 2301.10199, §4.7: projections of the sets `K_θ`, cell form

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Lemmas 4.55, 4.61 and 4.82 (text l. 1735–1830,
1985–1997).

The projection `π_l(x, y) = x + l y` is read in cell units (`osPi`), and `|π_l(S)|_δ` is the number of
`δ`-bins `⌊π_l(p)⌋` met by `S` (`osBins`). The sets `K_θ` of §4.6 are subsets `S` of the unit cell whose
cells have high multiplicity (`M ≤ osMult ω' n n n l P p`, from `H_θ(K, δ^{-σ'}, [δ, 1])`) and low local
multiplicity (`osMult ω n b j l P p < 4 · 2^{σj}`, from the complement of `H_{θ,loc}`).

* `card_cell_bin_lt` (the core of Lemmas 4.55 and 4.82): a level-`a` cell (side `2^j`, `a + j = n`) meets
  one `δ`-bin in fewer than `4 · 2^{σj}` cells of `S`; `sum_cell_le_bins` is Lemma 4.55 in weight form.
* `card_bins_mul_le` (Lemma 4.61, "in particular"): `|π_l(S)|_δ · M ≤ (2ω' + 2) C 2^{t(n+1)}`.
* `card_bins_tube_mul_le` (Lemma 4.61): if `π_l(S)` lies in an interval of length `W 2^{n-a}`, then
  `|π_l(S)|_δ · M ≤ (2ω' + 2)(8 · 2^{σa} + 2 · 2^{te}) C 2^{t(n-a)}`. The paper uses one disc `B(x₀, 8)`;
  the windows of `H_{θ,loc}` have radius at most `1`, so the strip is covered by the two windows at the
  lowest and the highest cell of `S` and two boxes of `O(W)` rows at its ends (by regularity).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-! ### Integer helpers -/

theorem osk_abs_sub_lt_of_ediv_eq {a b d : ℤ} (hd : 0 < d) (h : a / d = b / d) : |a - b| < d := by
  have ha := Int.emod_add_mul_ediv a d
  have hb := Int.emod_add_mul_ediv b d
  have h1 := Int.emod_nonneg a hd.ne'
  have h2 := Int.emod_lt_of_pos a hd
  have h3 := Int.emod_nonneg b hd.ne'
  have h4 := Int.emod_lt_of_pos b hd
  rw [h] at ha
  rw [abs_lt]; constructor <;> nlinarith

/-- `|x − y| ≤ M L` gives `|x/L − y/L| ≤ M`. -/
theorem osk_abs_ediv_sub_le {x y L M : ℤ} (hL : 0 < L) (h : |x - y| ≤ M * L) : |x / L - y / L| ≤ M := by
  have h1 := Int.ediv_mul_le x hL.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hL
  have h3 := Int.ediv_mul_le y hL.ne'
  have h4 := Int.lt_ediv_add_one_mul_self y hL
  rw [abs_le] at h ⊢
  obtain ⟨h5, h6⟩ := h
  have e1 : (x / L - y / L) * L < (M + 1) * L := by nlinarith
  have e2 : (y / L - x / L) * L < (M + 1) * L := by nlinarith
  have f1 := lt_of_mul_lt_mul_right e1 hL.le
  have f2 := lt_of_mul_lt_mul_right e2 hL.le
  constructor <;> omega

/-- A finite set of integers in `(x, x + L]` has at most `L + 1` elements. -/
theorem osk_card_le_of_Ioc {T : Finset ℤ} {x L : ℝ} (hL : 0 ≤ L)
    (h : ∀ b ∈ T, x < b ∧ (b : ℝ) ≤ x + L) : (T.card : ℝ) ≤ L + 1 := by
  have hsub : T ⊆ Icc (⌊x⌋ + 1) ⌊x + L⌋ := by
    intro b hb
    obtain ⟨h1, h2⟩ := h b hb
    rw [mem_Icc]
    exact ⟨Int.floor_lt.2 h1, Int.le_floor.2 h2⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have e1 := Int.floor_le (x + L)
  have e2 := Int.lt_floor_add_one x
  have hle : ((⌊x + L⌋ + 1 - (⌊x⌋ + 1)).toNat : ℝ) ≤ L + 1 := by
    rcases le_or_gt 0 (⌊x + L⌋ + 1 - (⌊x⌋ + 1)) with h0 | h0
    · rw [show (((⌊x + L⌋ + 1 - (⌊x⌋ + 1)).toNat : ℕ) : ℝ) = ((⌊x + L⌋ + 1 - (⌊x⌋ + 1) : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg h0]
      push_cast; linarith
    · rw [Int.toNat_eq_zero.2 h0.le]; push_cast; linarith
  exact (Nat.cast_le.2 hc).trans hle

/-! ### Projections and bins -/

/-- `π_l(p) = p₁ + l p₂` in cell units. -/
def osPi (l : ℝ) (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + l * p.2

/-- The `δ`-bins `⌊π_l(p)⌋` met by `S`; `|π_l(S)|_δ` is its cardinality. -/
def osBins (l : ℝ) (S : Finset (ℤ × ℤ)) : Finset ℤ := S.image fun p => ⌊osPi l p⌋

theorem osPi_sub (l : ℝ) (p q : ℤ × ℤ) :
    osPi l q - osPi l p = ((q.1 - p.1 : ℤ) : ℝ) + l * ((q.2 - p.2 : ℤ) : ℝ) := by
  unfold osPi; push_cast; ring

theorem osLineNbr_iff (ω l : ℝ) (c q : ℤ × ℤ) : osLineNbr ω l c q ↔ |osPi l q - osPi l c| ≤ ω := by
  rw [osPi_sub]

/-- The multiplicity at level `n` (`b = n`) is the count of the strip in the window around `p`. -/
theorem osMult_self_eq (ω : ℝ) (n j : ℕ) (l : ℝ) (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    osMult ω n n j l P p = (P.filter fun q => osInWin p j q ∧ osLineNbr ω l p q).card := by
  unfold osMult osWin
  rw [image_osAnc_self, osAnc_self, filter_filter]

/-! ### Lemmas 4.55 and 4.82: one cell meets one bin in few cells -/

/-- **Core of Lemmas 4.55 and 4.82.** -/
theorem card_cell_bin_lt {ω σ l : ℝ} (hω : 1 ≤ ω) {n a j : ℕ} (haj : a + j = n)
    {P S : Finset (ℤ × ℤ)} (hSP : S ⊆ P) (hL : ∀ p ∈ S, (osMult ω n n j l P p : ℝ) < 4 * 2 ^ (σ * j))
    (B : ℤ × ℤ) (b : ℤ) :
    ((S.filter fun p => osAnc a n p = B ∧ ⌊osPi l p⌋ = b).card : ℝ) < 4 * 2 ^ (σ * j) := by
  rcases (S.filter fun p => osAnc a n p = B ∧ ⌊osPi l p⌋ = b).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  have hx' := mem_filter.1 hx
  refine lt_of_le_of_lt ?_ (hL x hx'.1)
  rw [osMult_self_eq]
  refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
  obtain ⟨hpS, hpB, hpb⟩ := mem_filter.1 hp
  have hnj : n - a = j := by omega
  have e := hpB.trans hx'.2.1.symm
  rw [osAnc_eq, osAnc_eq, hnj, Prod.ext_iff] at e
  have hd : (0 : ℤ) < 2 ^ j := by positivity
  have h1 := osk_abs_sub_lt_of_ediv_eq hd e.1
  have h2 := osk_abs_sub_lt_of_ediv_eq hd e.2
  refine mem_filter.2 ⟨hSP hpS, ⟨h1.le, h2.le⟩, ?_⟩
  rw [osLineNbr_iff]
  exact (Int.abs_sub_lt_one_of_floor_eq_floor (hpb.trans hx'.2.2.symm)).le.trans hω

/-- **Lemma 4.55** (weight form): the weight of `S` in a level-`a` cell is at most the number of bins
it meets times `4 · 2^{σj} C δ^t`. -/
theorem sum_cell_le_bins {ω σ l t C : ℝ} (hω : 1 ≤ ω) {n a j : ℕ} (haj : a + j = n)
    {P S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} (hC0 : 0 ≤ C) (hF : OSFrostW n t C P w) (hSP : S ⊆ P)
    (hL : ∀ p ∈ S, (osMult ω n n j l P p : ℝ) < 4 * 2 ^ (σ * j)) (B : ℤ × ℤ) :
    ∑ p ∈ S.filter (fun p => osAnc a n p = B), w p ≤
      (osBins l (S.filter fun p => osAnc a n p = B)).card *
        (4 * 2 ^ (σ * j) * (C * (2 : ℝ) ^ (-(t * n)))) := by
  classical
  set SB := S.filter fun p => osAnc a n p = B
  have hC : 0 ≤ C * (2 : ℝ) ^ (-(t * n)) := mul_nonneg hC0 (by positivity)
  rw [← sum_fiberwise_of_maps_to (s := SB) (t := osBins l SB) (g := fun p => ⌊osPi l p⌋)
    (fun p hp => mem_image_of_mem _ hp)]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b _ => ?_
  have hsub : SB.filter (fun p => ⌊osPi l p⌋ = b) ⊆ P := fun p hp =>
    hSP (mem_filter.1 (mem_filter.1 hp).1).1
  refine (hF.sum_le_card hsub).trans ?_
  have heq : SB.filter (fun p => ⌊osPi l p⌋ = b) = S.filter fun p => osAnc a n p = B ∧ ⌊osPi l p⌋ = b := by
    rw [filter_filter]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (card_cell_bin_lt hω haj hSP hL B b).le hC

/-! ### Lemma 4.61: few bins -/

/-- The strip of `p`: the cells of `P` in the unit window around `p` within `ω'` of the fibre of `π_l`. -/
def osStrip (ω' l : ℝ) (n : ℕ) (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  P.filter fun q => osInWin p n q ∧ osLineNbr ω' l p q

/-- Double counting: each bin of `S` carries a strip of `≥ M` cells, and a cell lies in the strips of at
most `2ω' + 2` bins. -/
theorem card_bins_mul_le_union {ω' l M : ℝ} (hω' : 0 ≤ ω') {n : ℕ} {P S : Finset (ℤ × ℤ)}
    (hH : ∀ p ∈ S, M ≤ (osMult ω' n n n l P p : ℝ)) :
    ((osBins l S).card : ℝ) * M ≤ (2 * ω' + 2) * (S.biUnion (osStrip ω' l n P)).card := by
  classical
  set Z := S.biUnion (osStrip ω' l n P)
  have hrep : ∀ b ∈ osBins l S, ∃ p ∈ S, ⌊osPi l p⌋ = b := fun b hb => by
    simpa [osBins] using hb
  choose! r hrS hrb using hrep
  have h1 : ∀ b ∈ osBins l S, M ≤ ((Z.filter fun q => q ∈ osStrip ω' l n P (r b)).card : ℝ) := by
    intro b hb
    have e : Z.filter (fun q => q ∈ osStrip ω' l n P (r b)) = osStrip ω' l n P (r b) := by
      ext q; simp only [mem_filter, Z, mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨r b, hrS b hb, h⟩, h⟩⟩
    rw [e]
    have := hH (r b) (hrS b hb)
    rwa [osMult_self_eq] at this
  have h2 : ∀ q ∈ Z, (((osBins l S).filter fun b => q ∈ osStrip ω' l n P (r b)).card : ℝ) ≤
      2 * ω' + 2 := by
    intro q _
    have := osk_card_le_of_Ioc (T := (osBins l S).filter fun b => q ∈ osStrip ω' l n P (r b))
      (x := osPi l q - ω' - 1) (L := 2 * ω' + 1) (by linarith) (fun b hb => by
        obtain ⟨hb, hq⟩ := mem_filter.1 hb
        have hq' := ((mem_filter.1 hq).2.2)
        rw [osLineNbr_iff, abs_le] at hq'
        have f1 := Int.floor_le (osPi l (r b))
        have f2 := Int.lt_floor_add_one (osPi l (r b))
        rw [hrb b hb] at f1 f2
        constructor <;> linarith)
    linarith
  calc ((osBins l S).card : ℝ) * M = ∑ b ∈ osBins l S, M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ osBins l S, ((Z.filter fun q => q ∈ osStrip ω' l n P (r b)).card : ℝ) :=
        sum_le_sum h1
    _ = ∑ q ∈ Z, (((osBins l S).filter fun b => q ∈ osStrip ω' l n P (r b)).card : ℝ) := by
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact sum_comm
    _ ≤ ∑ _q ∈ Z, (2 * ω' + 2) := sum_le_sum h2
    _ = (2 * ω' + 2) * Z.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Lemma 4.61**, "in particular": `|π_l(S)|_δ · M ≤ (2ω' + 2) C 2^{t(n+1)}` for `S` in the unit
cell. -/
theorem card_bins_mul_le {ω' l M t C : ℝ} (hω' : 0 ≤ ω') {n : ℕ} {P S : Finset (ℤ × ℤ)}
    (hR : OSRegW n t C P) (hU : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 < 2 ^ n) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ n))
    (hH : ∀ p ∈ S, M ≤ (osMult ω' n n n l P p : ℝ)) :
    ((osBins l S).card : ℝ) * M ≤ (2 * ω' + 2) * (C * (2 : ℝ) ^ (t * ((n + 1 : ℕ) : ℝ))) := by
  refine (card_bins_mul_le_union hω' hH).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (hR n le_rfl (0, 0) (n + 1))
  intro q hq
  obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hq
  obtain ⟨hqP, ⟨w1, w2⟩, _⟩ := mem_filter.1 hq
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := hU p hp
  rw [osWin, image_osAnc_self, mem_filter]
  refine ⟨hqP, ?_, ?_⟩ <;> simp only [sub_zero] <;> rw [abs_le] at w1 w2 ⊢ <;>
    rw [pow_succ] <;> constructor <;> linarith [w1.1, w1.2, w2.1, w2.2]

/-! ### Lemma 4.61 on a tube -/

/-- A cell and its level-`a` ancestor `Q`: `2^{n-a} Q ≤ q < 2^{n-a} Q + 2^{n-a}` coordinatewise. -/
theorem osAnc_real_bounds (a n : ℕ) (q : ℤ × ℤ) :
    ((2 : ℝ) ^ (n - a) * (osAnc a n q).1 ≤ q.1 ∧ (q.1 : ℝ) < 2 ^ (n - a) * (osAnc a n q).1 + 2 ^ (n - a)) ∧
    ((2 : ℝ) ^ (n - a) * (osAnc a n q).2 ≤ q.2 ∧ (q.2 : ℝ) < 2 ^ (n - a) * (osAnc a n q).2 + 2 ^ (n - a)) := by
  rw [osAnc_eq]
  have hD : (0 : ℤ) < 2 ^ (n - a) := by positivity
  have h1 := Int.ediv_mul_le q.1 hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self q.1 hD
  have h3 := Int.ediv_mul_le q.2 hD.ne'
  have h4 := Int.lt_ediv_add_one_mul_self q.2 hD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this; linarith
  · have := (Int.cast_lt (R := ℝ)).2 h2; push_cast at this; linarith
  · have := (Int.cast_le (R := ℝ)).2 h3; push_cast at this; linarith
  · have := (Int.cast_lt (R := ℝ)).2 h4; push_cast at this; linarith

/-- The cells of `P` whose level-`a` ancestor lies in `X`: at most `|X| C 2^{t(n-a)}` (regularity). -/
theorem card_filter_anc_mem_le {t C : ℝ} {n a : ℕ} {P : Finset (ℤ × ℤ)} (hR : OSRegW n t C P)
    (X : Finset (ℤ × ℤ)) :
    ((P.filter fun q => osAnc a n q ∈ X).card : ℝ) ≤ X.card * (C * 2 ^ (t * ((n - a : ℕ) : ℝ))) := by
  classical
  rw [card_eq_sum_card_fiberwise (s := P.filter fun q => osAnc a n q ∈ X) (t := X) (f := osAnc a n)
    (fun q hq => (mem_filter.1 hq).2)]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun Q _ => ?_
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (hR n le_rfl ((2 : ℤ) ^ (n - a) * Q.1, 2 ^ (n - a) * Q.2) (n - a))
  intro q hq
  obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
  rw [osWin, image_osAnc_self, mem_filter]
  refine ⟨(mem_filter.1 hq1).1, ?_⟩
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := osAnc_real_bounds a n q
  rw [hq2] at b1 b2 b3 b4
  constructor
  · have : |((q.1 : ℝ) - ((2 : ℤ) ^ (n - a) * Q.1 : ℤ))| ≤ (2 : ℝ) ^ (n - a) := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  · have : |((q.2 : ℝ) - ((2 : ℤ) ^ (n - a) * Q.2 : ℤ))| ≤ (2 : ℝ) ^ (n - a) := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact_mod_cast this


end

end Kolmogorov.PointToSet
