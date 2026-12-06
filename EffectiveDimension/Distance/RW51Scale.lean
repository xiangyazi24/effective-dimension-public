/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Energy

/-!
# Ren–Wang, Lemma 5.1: Steps 1–3 (spacing, base cases, choice of the intermediate scale)

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Lemma 5.1, Steps 1–3 (text l. 849–910).

Levels: `δ = 2^{-n}`, `Δ = 2^{-m}` with `m = μ L₀` (`ε = 1/L₀`), and the intermediate levels `μ k`.
For a multiset `P` (a `Finset ι` with positions `pos`):

* `rwD r n P pos` is `D_{2^{-r}}(P)`, the occupied level-`r` cells; `rwCnt r n P pos Q` is `|P ∩ Q|`;
* `RWUniform r n P pos`: all occupied level-`r` cells hold the same number of points up to a factor `2`;
* `RWItem1 μ r n P pos T`: item (1) of the lemma at level `r`,
  `|6(T^ρ) ∩ D_ρ(P)| ≤ Δ^{-ε} ρ |D_ρ(P)|` with `Δ^{-ε} = 2^μ`.

Results.

* `rw51_spacing` (Step 1): uniformity and item (1) make `P` a `(Δ, 1, 2·4^μ)`-set, and `renWang_lemma51_quadraticCount` is the weak
  estimate (23).
* `rw51_base_one` (Step 2, first base case): if `δ > Δ^{1+ε}` (`n < m + μ`), no tube satisfies the hypotheses.
* `rw51_scale` (Step 3): if `a > C_* 4^μ`, there is `1 ≤ k < L₀` with
  `C_* 2^μ |D_w| < a w^{-1} ≤ C_* 4^μ |D_w|` (`w = 2^{-μk}`, the paper's (24)–(25)), and inside every `Q ∈ D_w(P)`
  the points form a `(Δ/w, 1, 4·2^μ)`-set (conclusion (C2)).

The paper's factor `2` in (24) becomes a free constant `C_* ≥ 1`; Step 4 takes `C_*` large enough to absorb the
multiplicity of the tubelet cover.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

variable {ι : Type*}

/-- `D_{2^{-r}}(P)`: the occupied level-`r` cells. -/
def rwD (r n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  P.image fun i => osAnc r n (pos i)

/-- `|P ∩ Q|` for a level-`r` cell `Q`, with multiplicity. -/
def rwCnt (r n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (Q : ℤ × ℤ) : ℕ :=
  (P.filter fun i => osAnc r n (pos i) = Q).card

/-- All occupied level-`r` cells hold the same number of points up to a factor `2`. -/
def RWUniform (r n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) : Prop :=
  ∀ i ∈ P, ∀ i' ∈ P,
    rwCnt r n P pos (osAnc r n (pos i)) ≤ 2 * rwCnt r n P pos (osAnc r n (pos i'))

/-- Item (1) of Lemma 5.1 at level `r`: `|6(T^ρ) ∩ D_ρ(P)| ≤ 2^μ ρ |D_ρ(P)|` with `ρ = 2^{-r}`. -/
def RWItem1 (μ r n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (T : ℤ × ℤ) : Prop :=
  ((rwD r n P pos).filter fun Q => osNear r 6 Q (osAnc r n T)).card * 2 ^ r ≤
    2 ^ μ * (rwD r n P pos).card

theorem rw_card_eq_sum_cnt (r n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) :
    P.card = ∑ Q ∈ rwD r n P pos, rwCnt r n P pos Q :=
  card_eq_sum_card_fiberwise fun _ hi => mem_image_of_mem _ hi

/-- A uniform cell holds at most `2|P|/|D_r(P)|` points. -/
theorem rwD_card_mul_cnt_le {r n : ℕ} {P : Finset ι} {pos : ι → ℤ × ℤ} (hU : RWUniform r n P pos)
    {i : ι} (hi : i ∈ P) :
    (rwD r n P pos).card * rwCnt r n P pos (osAnc r n (pos i)) ≤ 2 * P.card := by
  conv_rhs => rw [rw_card_eq_sum_cnt r n P pos]
  rw [card_eq_sum_ones (rwD r n P pos), sum_mul, mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  obtain ⟨i', hi', rfl⟩ := mem_image.mp hQ
  simpa using hU i hi i' hi'

/-- A uniform cell holds at least `|P|/(2|D_r(P)|)` points. -/
theorem card_le_two_mul_rwD_cnt {r n : ℕ} {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hU : RWUniform r n P pos) {i : ι} (hi : i ∈ P) :
    P.card ≤ 2 * (rwD r n P pos).card * rwCnt r n P pos (osAnc r n (pos i)) := by
  rw [rw_card_eq_sum_cnt r n P pos, card_eq_sum_ones (rwD r n P pos), mul_sum, sum_mul]
  refine sum_le_sum fun Q hQ => ?_
  obtain ⟨i', hi', rfl⟩ := mem_image.mp hQ
  simpa using hU i' hi' i hi

/-- Points of a finer cell lie in its ancestor. -/
theorem card_filter_osAnc_le_rwCnt {ρ r n : ℕ} (hρr : ρ ≤ r) (hrn : r ≤ n) (P : Finset ι)
    (pos : ι → ℤ × ℤ) (R : ℤ × ℤ) :
    (P.filter fun i => osAnc r n (pos i) = R).card ≤ rwCnt ρ n P pos (osAnc ρ r R) := by
  unfold rwCnt
  apply card_le_card
  intro i
  simp only [mem_filter]
  rintro ⟨hi, h⟩
  exact ⟨hi, by rw [← h, osAnc_comp hρr hrn]⟩

/-- `|D_r(P)| ≤ 4^{r-ρ} |D_ρ(P)|`. -/
theorem rwD_card_le {ρ r n : ℕ} (hρr : ρ ≤ r) (hrn : r ≤ n) (P : Finset ι) (pos : ι → ℤ × ℤ) :
    (rwD r n P pos).card ≤ 4 ^ (r - ρ) * (rwD ρ n P pos).card := by
  calc (rwD r n P pos).card ≤ 4 ^ (r - ρ) * ((rwD r n P pos).image (osAnc ρ r)).card :=
        card_le_mul_card_image _ _ fun Q _ => card_filter_osAnc_eq_le _ Q
    _ ≤ _ := by
        gcongr
        intro Q hQ
        simp only [rwD, mem_image] at hQ ⊢
        obtain ⟨R, ⟨i, hi, rfl⟩, rfl⟩ := hQ
        exact ⟨i, hi, (osAnc_comp hρr hrn _).symm⟩

/-- At most `4^r` occupied level-`r` cells in the unit square. -/
theorem rwD_card_le_four_pow {r n : ℕ} (hrn : r ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) : (rwD r n P pos).card ≤ 4 ^ r := by
  have h0 : (rwD 0 n P pos).card ≤ 1 := by
    apply card_le_one.mpr
    intro Q hQ Q' hQ'
    simp only [rwD, mem_image] at hQ hQ'
    obtain ⟨i, hi, rfl⟩ := hQ
    obtain ⟨i', hi', rfl⟩ := hQ'
    have e : ∀ p : ℤ × ℤ, OSUnitCell n p → osAnc 0 n p = (0, 0) := by
      intro p ⟨h1, h2, h3, h4⟩
      rw [osAnc_eq, Nat.sub_zero, Int.ediv_eq_zero_of_lt h1 h2, Int.ediv_eq_zero_of_lt h3 h4]
    rw [e _ (hPu i hi), e _ (hPu i' hi')]
  calc (rwD r n P pos).card ≤ 4 ^ (r - 0) * (rwD 0 n P pos).card :=
        rwD_card_le (Nat.zero_le r) hrn P pos
    _ ≤ 4 ^ r * 1 := by rw [Nat.sub_zero]; gcongr
    _ = 4 ^ r := mul_one _

/-- A square near `T` has its ancestor near the ancestor of `T`. -/
theorem osNear_anc_six {ρ n : ℕ} (h : ρ + 3 ≤ n) {p T : ℤ × ℤ} (hp : OSUnitCell n p)
    (hT : OSSlopeOK n T) (hnear : osNear n 6 p T) : osNear ρ 6 (osAnc ρ n p) (osAnc ρ n T) := by
  have h8 : (8 : ℕ) ≤ 2 ^ (n - ρ) := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact osNear_ancestor (c := 1) (by omega) (by omega) hp hT hnear

/-- Item (1) and one square near `T` give `2^r ≤ 2^μ |D_r(P)|`. -/
theorem two_pow_le_of_item1 {μ r n : ℕ} (hrn : r + 3 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {T : ℤ × ℤ} (hT : OSSlopeOK n T)
    (h1 : RWItem1 μ r n P pos T) {i0 : ι} (hi0 : i0 ∈ P) (hnear : osNear n 6 (pos i0) T) :
    2 ^ r ≤ 2 ^ μ * (rwD r n P pos).card := by
  have hmem : osAnc r n (pos i0) ∈ (rwD r n P pos).filter fun Q => osNear r 6 Q (osAnc r n T) :=
    mem_filter.mpr ⟨mem_image_of_mem _ hi0, osNear_anc_six hrn (hPu i0 hi0) hT hnear⟩
  have hpos := card_pos.mpr ⟨_, hmem⟩
  calc 2 ^ r = 1 * 2 ^ r := (one_mul _).symm
    _ ≤ _ * 2 ^ r := Nat.mul_le_mul_right _ hpos
    _ ≤ _ := h1

/-- Uniformity and item (1): every occupied level-`r` cell holds `≤ 2·2^μ |P| / 2^r` points. -/
theorem rwCnt_le_of_item1 {μ r n : ℕ} (hrn : r + 3 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) (hU : RWUniform r n P pos) {T : ℤ × ℤ}
    (hT : OSSlopeOK n T) (h1 : RWItem1 μ r n P pos T) {i0 : ι} (hi0 : i0 ∈ P)
    (hnear : osNear n 6 (pos i0) T) {i : ι} (hi : i ∈ P) :
    (rwCnt r n P pos (osAnc r n (pos i)) : ℝ) ≤ 2 * 2 ^ μ * P.card / 2 ^ r := by
  have hD : ((2 : ℝ) ^ r) ≤ 2 ^ μ * (rwD r n P pos).card := by
    exact_mod_cast two_pow_le_of_item1 hrn hPu hT h1 hi0 hnear
  have hc : ((rwD r n P pos).card : ℝ) * rwCnt r n P pos (osAnc r n (pos i)) ≤ 2 * P.card := by
    exact_mod_cast rwD_card_mul_cnt_le hU hi
  rw [le_div_iff₀ (by positivity)]
  have hc0 : (0 : ℝ) ≤ rwCnt r n P pos (osAnc r n (pos i)) := Nat.cast_nonneg _
  calc (rwCnt r n P pos (osAnc r n (pos i)) : ℝ) * 2 ^ r
      ≤ rwCnt r n P pos (osAnc r n (pos i)) * (2 ^ μ * (rwD r n P pos).card) :=
        mul_le_mul_of_nonneg_left hD hc0
    _ = 2 ^ μ * ((rwD r n P pos).card * rwCnt r n P pos (osAnc r n (pos i))) := by ring
    _ ≤ 2 ^ μ * (2 * P.card) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- **Step 1.** Uniformity at the levels `μ k` and item (1) make `P` a `(Δ, 1, 2·4^μ)`-set. -/
theorem rw51_spacing {L0 μ n : ℕ} (hn : μ * L0 + 3 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    (hunif : ∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) {T : ℤ × ℤ} (hT : OSSlopeOK n T)
    (h1 : ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) {i0 : ι} (hi0 : i0 ∈ P)
    (hnear : osNear n 6 (pos i0) T) :
    ∀ r, r < μ * L0 → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ (2 * 4 ^ μ) * P.card / 2 ^ r := by
  intro r hr R
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h, zero_mul] at hr; omega
    · exact h
  set k := r / μ with hk
  have hkr : μ * k ≤ r := by rw [hk]; exact Nat.mul_div_le r μ
  have hrk : r < μ * k + μ := by
    rw [hk]
    have := Nat.lt_div_mul_add (a := r) hμpos
    linarith [Nat.mul_comm μ (r / μ)]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- `r < μ`: the trivial bound
    rw [hk0, mul_zero, zero_add] at hrk
    have hle : ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ P.card := by
      exact_mod_cast card_filter_le _ _
    rw [le_div_iff₀ (by positivity)]
    have h2r : (2 : ℝ) ^ r ≤ 2 * 4 ^ μ := by
      calc (2 : ℝ) ^ r ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) hrk.le
        _ ≤ 4 ^ μ := pow_le_pow_left₀ (by norm_num) (by norm_num) μ
        _ ≤ 2 * 4 ^ μ := by linarith [pow_pos (by norm_num : (0 : ℝ) < 4) μ]
    calc ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) * 2 ^ r ≤ P.card * (2 * 4 ^ μ) :=
          mul_le_mul hle h2r (by positivity) hP0
      _ = _ := by ring
  · have hkL : k ≤ L0 := by
      by_contra h
      have h := not_le.mp h
      have : μ * L0 < μ * k := Nat.mul_lt_mul_of_pos_left h hμpos
      omega
    rcases (P.filter fun i => osAnc r n (pos i) = R).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he, card_empty, Nat.cast_zero]; positivity
    obtain ⟨hiP, hiR⟩ := mem_filter.mp hi
    have hmono := card_filter_osAnc_le_rwCnt (n := n) hkr (by omega) P pos R
    rw [← hiR, osAnc_comp hkr (by omega)] at hmono
    have hcnt := rwCnt_le_of_item1 (r := μ * k) (by nlinarith) hPu (hunif k hk0 hkL) hT
      (h1 k hk0 hkL) hi0 hnear hiP
    rw [← hiR]
    have hpow : (2 : ℝ) ^ r < 2 ^ (μ * k) * 2 ^ μ := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) hrk
    rw [le_div_iff₀ (by positivity)]
    have hX : ((P.filter fun i' => osAnc r n (pos i') = osAnc r n (pos i)).card : ℝ) ≤
        2 * 2 ^ μ * P.card / 2 ^ (μ * k) := by
      calc _ ≤ (rwCnt (μ * k) n P pos (osAnc (μ * k) n (pos i)) : ℝ) := by exact_mod_cast hmono
        _ ≤ _ := hcnt
    rw [le_div_iff₀ (by positivity)] at hX
    have hX0 : (0 : ℝ) ≤ (P.filter fun i' => osAnc r n (pos i') = osAnc r n (pos i)).card :=
      Nat.cast_nonneg _
    calc ((P.filter fun i' => osAnc r n (pos i') = osAnc r n (pos i)).card : ℝ) * 2 ^ r
        ≤ (P.filter fun i' => osAnc r n (pos i') = osAnc r n (pos i)).card * (2 ^ (μ * k) * 2 ^ μ) :=
          mul_le_mul_of_nonneg_left hpow.le hX0
      _ = ((P.filter fun i' => osAnc r n (pos i') = osAnc r n (pos i)).card * 2 ^ (μ * k)) * 2 ^ μ :=
          by ring
      _ ≤ (2 * 2 ^ μ * P.card) * 2 ^ μ := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 2 * 4 ^ μ * P.card := by
          rw [show (4 : ℝ) ^ μ = 2 ^ μ * 2 ^ μ by rw [← mul_pow]; norm_num]; ring

/-- A positive count of rich cells needs a point satisfying `mem`. -/
theorem exists_mem_of_rwNcount_pos {m n : ℕ} {b : ℝ} (hb : 0 < b) {P : Finset ι}
    {pos : ι → ℤ × ℤ} {mem : ι → Prop} [DecidablePred mem] (h : 0 < rwNcount m n b P pos mem) :
    ∃ i ∈ P, mem i := by
  obtain ⟨Q, hQ⟩ := card_pos.mp h
  have hb' : b ≤ (rwCellCount m n P pos mem Q : ℝ) := (mem_filter.mp hQ).2
  have : 0 < rwCellCount m n P pos mem Q := by exact_mod_cast hb.trans_le hb'
  obtain ⟨i, hi⟩ := card_pos.mp this
  obtain ⟨hiP, -, hmi⟩ := mem_filter.mp hi
  exact ⟨i, hiP, hmi⟩

/-- `N_{Δ,b}(T)` is at most the number of level-`m` cells of `P` near `T^Δ`. -/
theorem rwNcount_le_near {m n : ℕ} (hmn : m + 3 ≤ n) {b : ℝ} (hb : 0 < b) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {T : ℤ × ℤ} (hT : OSSlopeOK n T) :
    rwNcount m n b P pos (fun i => osNear n 6 (pos i) T) ≤
      ((rwD m n P pos).filter fun Q => osNear m 6 Q (osAnc m n T)).card := by
  apply card_le_card
  intro Q hQ
  obtain ⟨hQD, hbQ⟩ := mem_filter.mp hQ
  have : 0 < rwCellCount m n P pos (fun i => osNear n 6 (pos i) T) Q := by
    exact_mod_cast hb.trans_le hbQ
  obtain ⟨i, hi⟩ := card_pos.mp this
  obtain ⟨hiP, hiQ, hni⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hQD, ?_⟩
  rw [← hiQ]
  exact osNear_anc_six hmn (hPu i hiP) hT hni

/-- A rich cell holds at least `b` points: `b |D_m(P)| ≤ 2 |P|` for a uniform `P`. -/
theorem rw_b_le_of_rich {m n : ℕ} {b : ℝ} {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hU : RWUniform m n P pos) {mem : ι → Prop} [DecidablePred mem]
    (h : 0 < rwNcount m n b P pos mem) :
    b * (rwD m n P pos).card ≤ 2 * P.card := by
  obtain ⟨Q, hQ⟩ := card_pos.mp h
  obtain ⟨hQD, hbQ⟩ := mem_filter.mp hQ
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hQD
  have hle : rwCellCount m n P pos mem (osAnc m n (pos i)) ≤ rwCnt m n P pos (osAnc m n (pos i)) :=
    card_le_card fun i' hi' => by
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hi'
      exact mem_filter.mpr ⟨h1, h2⟩
  have hc : ((rwD m n P pos).card : ℝ) * rwCnt m n P pos (osAnc m n (pos i)) ≤ 2 * P.card := by
    exact_mod_cast rwD_card_mul_cnt_le hU hi
  have hb2 : b ≤ rwCnt m n P pos (osAnc m n (pos i)) := hbQ.trans (by exact_mod_cast hle)
  calc b * (rwD m n P pos).card ≤ rwCnt m n P pos (osAnc m n (pos i)) * (rwD m n P pos).card :=
        mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg _)
    _ = _ := by ring
    _ ≤ _ := hc

/-- Item (1) at level `m` and item (2): `a b 2^m ≤ 2^{μ+1} |P|`. -/
theorem rw_ab_le {μ m n : ℕ} (hmn : m + 3 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) (hU : RWUniform m n P pos) {T : ℤ × ℤ}
    (hT : OSSlopeOK n T) (h1 : RWItem1 μ m n P pos T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hN : a ≤ rwNcount m n b P pos (fun i => osNear n 6 (pos i) T)) :
    a * b * 2 ^ m ≤ 2 * 2 ^ μ * P.card := by
  have hNpos : 0 < rwNcount m n b P pos (fun i => osNear n 6 (pos i) T) := by
    exact_mod_cast ha.trans_le hN
  have hbD := rw_b_le_of_rich hU hNpos
  have hle := rwNcount_le_near hmn hb hPu hT (P := P) (pos := pos)
  have hA : a * 2 ^ m ≤ 2 ^ μ * (rwD m n P pos).card := by
    calc a * 2 ^ m ≤ (((rwD m n P pos).filter fun Q => osNear m 6 Q (osAnc m n T)).card : ℝ) * 2 ^ m :=
          mul_le_mul_of_nonneg_right (hN.trans (by exact_mod_cast hle)) (by positivity)
      _ ≤ _ := by exact_mod_cast h1
  calc a * b * 2 ^ m = b * (a * 2 ^ m) := by ring
    _ ≤ b * (2 ^ μ * (rwD m n P pos).card) := mul_le_mul_of_nonneg_left hA hb.le
    _ = 2 ^ μ * (b * (rwD m n P pos).card) := by ring
    _ ≤ 2 ^ μ * (2 * P.card) := mul_le_mul_of_nonneg_left hbD (by positivity)
    _ = _ := by ring

/-- **Step 2, first base case.** If `δ > Δ^{1+ε}`, i.e. `n < m + μ`, the hypothesis
`a b > δ^{1-2ε} |P|` is incompatible with items (1)–(2). -/
theorem rw51_base_one {L0 μ n : ℕ} (hL0 : 2 ≤ L0) (hμ : 1 ≤ μ) (hn3 : μ * L0 + 3 ≤ n)
    (hn : n < μ * L0 + μ) {P : Finset ι} {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    (hU : RWUniform (μ * L0) n P pos) {T : ℤ × ℤ} (hT : OSSlopeOK n T)
    (h1 : RWItem1 μ (μ * L0) n P pos T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : (P.card : ℝ) < a * b * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0))
    (hN : a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) : False := by
  have hab' := rw_ab_le hn3 hPu hU hT h1 ha hb hN
  set x : ℝ := (n : ℝ) - 2 * n / L0 with hx
  have hL0r : (2 : ℝ) ≤ L0 := by exact_mod_cast hL0
  have hxle : x ≤ (μ * L0 : ℕ) - μ - 1 := by
    have hnr : (n : ℝ) ≤ (μ : ℝ) * L0 + μ - 1 := by
      have : n + 1 ≤ μ * L0 + μ := hn
      have : ((n : ℕ) : ℝ) + 1 ≤ ((μ * L0 + μ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hμr : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    rw [hx]
    push_cast
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_eq_mul_inv]
    have hL0pos : (0 : ℝ) < L0 := by linarith
    rw [← sub_nonneg]
    have key : ((μ : ℝ) * L0 - μ - 1 - (n - 2 * n * (L0 : ℝ)⁻¹)) * L0 =
        (μ * L0 - μ - 1) * L0 - n * L0 + 2 * n := by
      field_simp; ring
    have : 0 ≤ ((μ : ℝ) * L0 - μ - 1 - (n - 2 * n * (L0 : ℝ)⁻¹)) * L0 := by
      rw [key]; nlinarith
    have := (mul_nonneg_iff_of_pos_right hL0pos).mp this
    linarith
  -- `a b 2^m ≤ 2^{μ+1} |P| < 2^{μ+1} a b 2^x`, so `m < μ + 1 + x`
  have habpos : 0 < a * b := mul_pos ha hb
  have h2x : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hlt : a * b * 2 ^ (μ * L0) < a * b * (2 * 2 ^ μ * 2 ^ x) := by
    calc a * b * 2 ^ (μ * L0) ≤ 2 * 2 ^ μ * P.card := hab'
      _ < 2 * 2 ^ μ * (a * b * 2 ^ x) := mul_lt_mul_of_pos_left hab (by positivity)
      _ = a * b * (2 * 2 ^ μ * 2 ^ x) := by ring
  have hlt2 := lt_of_mul_lt_mul_left hlt habpos.le
  have e1 : (2 : ℝ) ^ (μ * L0) = (2 : ℝ) ^ (((μ * L0 : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
  have e2 : (2 : ℝ) * 2 ^ μ * 2 ^ x = (2 : ℝ) ^ ((1 : ℝ) + μ + x) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_natCast]
  rw [e1, e2, Real.rpow_lt_rpow_left_iff (by norm_num)] at hlt2
  linarith

/-- **Step 1, the weak estimate (23)**: `|T| a² b² ≤ C · 4^μ m |P|²`. -/
theorem renWang_lemma51_quadraticCount [DecidableEq ι] {L0 μ n : ℕ} (hn : μ * L0 + 5 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    (hunif : ∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos)
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc (μ * L0) n (pos i) ≠ osAnc (μ * L0) n (pos i') →
      2 ≤ osDist (osAnc (μ * L0) n (pos i)) (osAnc (μ * L0) n (pos i')))
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T)
    (h1 : ∀ T ∈ Tset, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) {a b : ℝ} (ha : 2 ≤ a)
    (hb : 0 < b)
    (hN : ∀ T ∈ Tset, a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) :
    (Tset.card : ℝ) * a ^ 2 * b ^ 2 ≤ 36 * 14586 * (2 * 4 ^ μ) * (μ * L0 : ℕ) * P.card ^ 2 := by
  rcases Tset.eq_empty_or_nonempty with he | ⟨T, hTm⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul, zero_mul]; positivity
  have hNpos : 0 < rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T) := by
    have := (show (0 : ℝ) < 2 by norm_num).trans_le (ha.trans (hN T hTm))
    exact_mod_cast this
  obtain ⟨i0, hi0, hnear⟩ := exists_mem_of_rwNcount_pos hb hNpos
  have hK := rw51_spacing (by omega) hPu hunif (hT T hTm) (h1 T hTm) hi0 hnear
  exact renWang_richTube_quadraticCount hn hPu hK hsep hT ha hb hN

/-- **Step 3, choice of the intermediate scale.** If `a > C_* 4^μ`, there is `1 ≤ k < L₀` with
`C_* 2^μ |D_w(P)| < a 2^{μk} ≤ C_* 4^μ |D_w(P)|` (`w = 2^{-μk}`, (24)–(25)), and inside each cell
`Q ∈ D_w(P)` the points form a `(Δ/w, 1, 4·2^μ)`-set (conclusion (C2)). -/
theorem rw51_scale {L0 μ n : ℕ} (hL0 : 1 ≤ L0) (hn : μ * L0 + 3 ≤ n) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    (hunif : ∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) {T : ℤ × ℤ} (hT : OSSlopeOK n T)
    (h1 : RWItem1 μ (μ * L0) n P pos T) {a b : ℝ} (hb : 0 < b)
    (hN : a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) {Cs : ℝ}
    (hCs : 1 ≤ Cs) (ha : Cs * 4 ^ μ < a) :
    ∃ k, 1 ≤ k ∧ k < L0 ∧
      Cs * 2 ^ μ * (rwD (μ * k) n P pos).card < a * 2 ^ (μ * k) ∧
      a * 2 ^ (μ * k) ≤ Cs * 4 ^ μ * (rwD (μ * k) n P pos).card ∧
      ∀ i0 ∈ P, ∀ r, μ * k ≤ r → r < μ * L0 → ∀ R : ℤ × ℤ,
        ((P.filter fun i => osAnc (μ * k) n (pos i) = osAnc (μ * k) n (pos i0) ∧
            osAnc r n (pos i) = R).card : ℝ) ≤
          4 * 2 ^ μ * rwCnt (μ * k) n P pos (osAnc (μ * k) n (pos i0)) / 2 ^ (r - μ * k) := by
  classical
  have hM : (0 : ℝ) < 2 ^ μ := by positivity
  have hCsM : 0 < Cs * 2 ^ μ := by positivity
  have hapos : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hle := rwNcount_le_near (m := μ * L0) (by omega) hb hPu hT (P := P) (pos := pos)
  have hA : a * 2 ^ (μ * L0) ≤ 2 ^ μ * (rwD (μ * L0) n P pos).card := by
    calc a * 2 ^ (μ * L0) ≤ (((rwD (μ * L0) n P pos).filter
            fun Q => osNear (μ * L0) 6 Q (osAnc (μ * L0) n T)).card : ℝ) * 2 ^ (μ * L0) :=
          mul_le_mul_of_nonneg_right (hN.trans (by exact_mod_cast hle)) (by positivity)
      _ ≤ _ := by exact_mod_cast h1
  set good : ℕ → Prop := fun k => Cs * 2 ^ μ * (rwD (μ * k) n P pos).card < a * 2 ^ (μ * k)
    with hgood
  have hg1 : good 1 := by
    simp only [hgood, mul_one]
    have hD : ((rwD μ n P pos).card : ℝ) ≤ 4 ^ μ := by
      exact_mod_cast rwD_card_le_four_pow (by nlinarith) hPu
    calc Cs * 2 ^ μ * (rwD μ n P pos).card ≤ Cs * 2 ^ μ * 4 ^ μ :=
          mul_le_mul_of_nonneg_left hD hCsM.le
      _ = (Cs * 4 ^ μ) * 2 ^ μ := by ring
      _ < a * 2 ^ μ := mul_lt_mul_of_pos_right ha hM
  set k := Nat.findGreatest good L0 with hk
  have hk1 : 1 ≤ k := Nat.le_findGreatest hL0 hg1
  have hkg : good k := Nat.findGreatest_spec hL0 hg1
  have hkL : k ≤ L0 := Nat.findGreatest_le L0
  have hng : ∀ k', k < k' → k' ≤ L0 → ¬ good k' := fun k' h h' => Nat.findGreatest_is_greatest h h'
  have hkL' : k < L0 := by
    rcases lt_or_eq_of_le hkL with h | h
    · exact h
    exfalso
    have hkg' := hkg
    simp only [hgood, h] at hkg'
    have : Cs * 2 ^ μ * (rwD (μ * L0) n P pos).card < Cs * 2 ^ μ * (rwD (μ * L0) n P pos).card :=
      calc _ < a * 2 ^ (μ * L0) := hkg'
        _ ≤ 2 ^ μ * (rwD (μ * L0) n P pos).card := hA
        _ = 1 * 2 ^ μ * (rwD (μ * L0) n P pos).card := by ring
        _ ≤ _ := by gcongr
    exact lt_irrefl _ this
  refine ⟨k, hk1, hkL', hkg, ?_, ?_⟩
  · -- the upper bound (25): `k + 1` is not good
    have hn1 := hng (k + 1) (Nat.lt_succ_self k) hkL'
    simp only [hgood, not_lt] at hn1
    have hD : ((rwD (μ * (k + 1)) n P pos).card : ℝ) ≤ 4 ^ μ * (rwD (μ * k) n P pos).card := by
      have := rwD_card_le (ρ := μ * k) (r := μ * (k + 1)) (n := n) (by nlinarith)
        (by nlinarith) P pos
      rw [show μ * (k + 1) - μ * k = μ by rw [Nat.mul_succ]; omega] at this
      exact_mod_cast this
    have e : (2 : ℝ) ^ (μ * (k + 1)) = 2 ^ (μ * k) * 2 ^ μ := by rw [← pow_add, Nat.mul_succ]
    rw [e] at hn1
    have : a * 2 ^ (μ * k) * 2 ^ μ ≤ Cs * 4 ^ μ * (rwD (μ * k) n P pos).card * 2 ^ μ :=
      calc a * 2 ^ (μ * k) * 2 ^ μ = a * (2 ^ (μ * k) * 2 ^ μ) := by ring
        _ ≤ Cs * 2 ^ μ * (rwD (μ * (k + 1)) n P pos).card := hn1
        _ ≤ Cs * 2 ^ μ * (4 ^ μ * (rwD (μ * k) n P pos).card) :=
            mul_le_mul_of_nonneg_left hD hCsM.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hM
  · -- conclusion (C2)
    intro i0 hi0 r hjr hrm R
    have hμ : 0 < μ := by
      rcases Nat.eq_zero_or_pos μ with h | h
      · rw [h, zero_mul] at hrm; omega
      · exact h
    set j := μ * k with hj
    set c := rwCnt j n P pos (osAnc j n (pos i0)) with hc
    set X := ((P.filter fun i => osAnc j n (pos i) = osAnc j n (pos i0) ∧
      osAnc r n (pos i) = R).card : ℝ) with hX
    have hX0 : 0 ≤ X := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hE : (0 : ℝ) < 2 ^ (r - j) := by positivity
    rw [le_div_iff₀ hE]
    by_cases hr : r < j + μ
    · have hXc : X ≤ c := by
        rw [hX, hc]; unfold rwCnt
        exact_mod_cast card_le_card fun i hi => by
          obtain ⟨h1, h2, -⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨h1, h2⟩
      have hEM : (2 : ℝ) ^ (r - j) ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) (by omega)
      calc X * 2 ^ (r - j) ≤ c * 2 ^ μ := mul_le_mul hXc hEM (by positivity) hc0
        _ ≤ 4 * 2 ^ μ * c := by nlinarith
    · push Not at hr
      rcases (P.filter fun i => osAnc j n (pos i) = osAnc j n (pos i0) ∧
          osAnc r n (pos i) = R).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · rw [hX, he, card_empty, Nat.cast_zero, zero_mul]; positivity
      obtain ⟨hiP, hij, hiR⟩ := mem_filter.mp hi
      set k' := r / μ with hk'
      have hk'r : μ * k' ≤ r := by rw [hk']; exact Nat.mul_div_le r μ
      have hrk' : r < μ * k' + μ := by
        rw [hk']
        have := Nat.lt_div_mul_add (a := r) hμ
        linarith [Nat.mul_comm μ (r / μ)]
      have hkk' : k < k' := by
        by_contra hcon
        have : μ * k' ≤ μ * k := Nat.mul_le_mul_left μ (not_lt.mp hcon)
        omega
      have hk'L : k' ≤ L0 := by
        by_contra hcon
        have : μ * L0 < μ * k' := Nat.mul_lt_mul_of_pos_left (not_le.mp hcon) hμ
        omega
      set ρ := μ * k' with hρ
      have hngk' := hng k' hkk' hk'L
      simp only [hgood, not_lt] at hngk'
      -- `X ≤ |P ∩ Q_ρ(i)|`
      have hXY : X ≤ rwCnt ρ n P pos (osAnc ρ n (pos i)) := by
        have hmono := card_filter_osAnc_le_rwCnt (n := n) hk'r (by omega) P pos R
        rw [← hiR, osAnc_comp hk'r (by omega)] at hmono
        have hmono' : ((P.filter fun i' => osAnc r n (pos i') = R).card : ℝ) ≤
            rwCnt ρ n P pos (osAnc ρ n (pos i)) := by rw [← hiR]; exact_mod_cast hmono
        refine le_trans ?_ hmono'
        rw [hX]
        exact_mod_cast card_le_card fun i' hi' => by
          obtain ⟨h1, -, h3⟩ := mem_filter.mp hi'
          exact mem_filter.mpr ⟨h1, h3⟩
      set Y := (rwCnt ρ n P pos (osAnc ρ n (pos i)) : ℝ) with hY
      set Dρ := ((rwD ρ n P pos).card : ℝ) with hDρ
      set Dj := ((rwD j n P pos).card : ℝ) with hDj
      have hY0 : 0 ≤ Y := Nat.cast_nonneg _
      have hDj0 : 0 ≤ Dj := Nat.cast_nonneg _
      have hDρpos : 0 < Dρ := by
        rw [hDρ]; exact_mod_cast card_pos.mpr ⟨_, mem_image_of_mem _ hiP⟩
      have hYD : Y * Dρ ≤ 4 * Dj * c := by
        have h1' : ((rwD ρ n P pos).card : ℝ) * rwCnt ρ n P pos (osAnc ρ n (pos i)) ≤ 2 * P.card := by
          exact_mod_cast rwD_card_mul_cnt_le (hunif k' (by omega) hk'L) hiP
        have h2' : (P.card : ℝ) ≤ 2 * (rwD j n P pos).card * rwCnt j n P pos (osAnc j n (pos i0)) := by
          exact_mod_cast card_le_two_mul_rwD_cnt (hunif k hk1 hkL) hi0
        rw [hY, hDρ, hDj, hc]; nlinarith
      have hDA : Dj * 2 ^ ρ ≤ Dρ * 2 ^ j := by
        have : Cs * 2 ^ μ * (Dj * 2 ^ ρ) ≤ Cs * 2 ^ μ * (Dρ * 2 ^ j) := by
          have hkg' : Cs * 2 ^ μ * Dj < a * 2 ^ j := hkg
          calc Cs * 2 ^ μ * (Dj * 2 ^ ρ) = (Cs * 2 ^ μ * Dj) * 2 ^ ρ := by ring
            _ ≤ (a * 2 ^ j) * 2 ^ ρ := mul_le_mul_of_nonneg_right hkg'.le (by positivity)
            _ = (a * 2 ^ ρ) * 2 ^ j := by ring
            _ ≤ (Cs * 2 ^ μ * Dρ) * 2 ^ j := mul_le_mul_of_nonneg_right hngk' (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_left this hCsM
      have hYA : Y * 2 ^ ρ ≤ 4 * c * 2 ^ j := by
        have : (Y * 2 ^ ρ) * Dρ ≤ (4 * c * 2 ^ j) * Dρ :=
          calc (Y * 2 ^ ρ) * Dρ = (Y * Dρ) * 2 ^ ρ := by ring
            _ ≤ (4 * Dj * c) * 2 ^ ρ := mul_le_mul_of_nonneg_right hYD (by positivity)
            _ = 4 * c * (Dj * 2 ^ ρ) := by ring
            _ ≤ 4 * c * (Dρ * 2 ^ j) := mul_le_mul_of_nonneg_left hDA (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right this hDρpos
      have hEB : (2 : ℝ) ^ (r - j) * 2 ^ j ≤ 2 ^ ρ * 2 ^ μ := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have : (X * 2 ^ (r - j)) * 2 ^ j ≤ (4 * 2 ^ μ * c) * 2 ^ j :=
        calc (X * 2 ^ (r - j)) * 2 ^ j ≤ Y * (2 ^ (r - j) * 2 ^ j) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hXY (by positivity)
          _ ≤ Y * (2 ^ ρ * 2 ^ μ) := mul_le_mul_of_nonneg_left hEB hY0
          _ = (Y * 2 ^ ρ) * 2 ^ μ := by ring
          _ ≤ (4 * c * 2 ^ j) * 2 ^ μ := mul_le_mul_of_nonneg_right hYA (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right this (by positivity)

end

end Kolmogorov.PointToSet
