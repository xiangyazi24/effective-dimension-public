/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Scale

/-!
# Ren–Wang, Lemma 5.1, Step 4: tubes as incidences between tubelets and rescaled tubes

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Lemma 5.1, Step 4 (text l. 912–961).

A level-`n` tube `T` (`δ = 2^{-n}`) splits at the intermediate level `j` (`w = 2^{-j}`) as
`T = 2^j 𝐓 + T̂`: the fat tube `𝐓 = rwFat n j T` is the level-`(n-j)` ancestor of `T` (width `δ/w`), and
`T̂ = rwHat j T ∈ [0, 2^j)²` is the rescaled level-`j` tube inside `𝐓`. A square `p` has rescaled cell
`(p₁ / 2^{n-j}, rwRow n j 𝐓 p)`, and `rw_split_expr` is the exact identity behind the rescaling:
the level-`n` incidence expression of `(p, T)` is `2^{n-j}` times the level-`j` expression of
(rescaled cell, `T̂`) up to an error `< 2^n`.

In column `x`, the tube `T` meets the tubelet `(𝐓, (x, rwYT j T x))`. Every point near `T` in that column lies in
this tubelet thickened by `8` (`rwInTubelet_of_osNear`), and the tubelet's cell is `1`-near `T̂`
(`osNear_rwYT`).

`rw51_incidence` is the first display of Step 4: with the scale `w` of Step 3 (`2·2^μ |D_w| < a w^{-1}`) and
item (1) at `w`, each `T ∈ T_{a,b}` satisfies `a/2 < Σ_x w_𝐓(x, rwYT j T x)`, where the weight `w_𝐓(u)` sums
`N_{Δ,b}` of the tubelet `(𝐓, u)` cut by the cells `Q ∈ D_w(P)`, keeping only cuts with `N_{Δ,b} ≥ 2`.
The cuts with `N_{Δ,b} ≤ 1` are disposed of by (24) and item (1), as in the paper.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

variable {ι : Type*}

/-- The fat tube: the level-`(n-j)` ancestor of `T`. -/
def rwFat (n j : ℕ) (T : ℤ × ℤ) : ℤ × ℤ := osAnc (n - j) n T

/-- The rescaled level-`j` tube of `T` inside its fat tube. -/
def rwHat (j : ℕ) (T : ℤ × ℤ) : ℤ × ℤ := (T.1 % 2 ^ j, T.2 % 2 ^ j)

/-- The rescaled row of `T` in column `x`. -/
def rwYT (j : ℕ) (T : ℤ × ℤ) (x : ℤ) : ℤ := ((rwHat j T).1 * x + (rwHat j T).2 * 2 ^ j) / 2 ^ j

theorem rwFat_eq {n j : ℕ} (hjn : j ≤ n) (T : ℤ × ℤ) : rwFat n j T = (T.1 / 2 ^ j, T.2 / 2 ^ j) := by
  rw [rwFat, osAnc_eq, show n - (n - j) = j by omega]

theorem rw_fat_hat {n j : ℕ} (hjn : j ≤ n) (T : ℤ × ℤ) :
    T = (2 ^ j * (rwFat n j T).1 + (rwHat j T).1, 2 ^ j * (rwFat n j T).2 + (rwHat j T).2) := by
  rw [rwFat_eq hjn]
  simp only [rwHat, Int.mul_ediv_add_emod]

theorem rwHat_bounds (j : ℕ) (T : ℤ × ℤ) :
    0 ≤ (rwHat j T).1 ∧ (rwHat j T).1 < 2 ^ j ∧ 0 ≤ (rwHat j T).2 ∧ (rwHat j T).2 < 2 ^ j := by
  have h : (0 : ℤ) < 2 ^ j := by positivity
  exact ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h, Int.emod_nonneg _ h.ne',
    Int.emod_lt_of_pos _ h⟩

theorem rwHat_slope (j : ℕ) (T : ℤ × ℤ) : OSSlopeOK j (rwHat j T) := by
  obtain ⟨h1, h2, -, -⟩ := rwHat_bounds j T
  exact ⟨by linarith [pow_pos (show (0 : ℤ) < 2 by norm_num) j], h2⟩

/-- Tubes with the same fat tube are determined by their rescaled tubes. -/
theorem rwHat_injOn {n j : ℕ} (hjn : j ≤ n) {T T' : ℤ × ℤ} (hf : rwFat n j T = rwFat n j T')
    (hh : rwHat j T = rwHat j T') : T = T' := by
  rw [rw_fat_hat hjn T, rw_fat_hat hjn T', hf, hh]

/-- **The rescaling identity.** -/
theorem rw_split_expr {n j : ℕ} (hjn : j ≤ n) (p T : ℤ × ℤ) :
    |(T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n) - 2 ^ (n - j) * ((rwHat j T).1 * (p.1 / 2 ^ (n - j)) +
      (rwHat j T).2 * 2 ^ j - rwRow n j (rwFat n j T) p * 2 ^ j)| < 2 ^ n := by
  set d : ℤ := 2 ^ (n - j) with hd
  set e : ℤ := 2 ^ j with he
  have hde : (2 : ℤ) ^ n = d * e := by rw [hd, he, ← pow_add]; congr 1; omega
  have hd0 : 0 < d := by positivity
  have he0 : 0 < e := by positivity
  set α := (rwHat j T).1 with hα
  set β := (rwHat j T).2 with hβ
  obtain ⟨hα0, hα1, -, -⟩ := rwHat_bounds j T
  have hfat := rwFat_eq hjn T
  set B1 := T.1 / e with hB1
  set B2 := T.2 / e with hB2
  have h1 : e * B1 + α = T.1 := Int.mul_ediv_add_emod T.1 e
  have h2 : e * B2 + β = T.2 := Int.mul_ediv_add_emod T.2 e
  set x := p.1 / d with hx
  set x' := p.1 % d with hx'
  have h3 : d * x + x' = p.1 := Int.mul_ediv_add_emod p.1 d
  have hx'0 : 0 ≤ x' := Int.emod_nonneg _ hd0.ne'
  have hx'1 : x' < d := Int.emod_lt_of_pos _ hd0
  set Z := p.2 * d - B1 * p.1 - B2 * (d * e) with hZ
  have hrow : rwRow n j (rwFat n j T) p = Z / d := by
    rw [rwRow, hfat, hde]
  set y := Z / d with hy
  set z := Z % d with hz
  have h4 : d * y + z = Z := Int.mul_ediv_add_emod Z d
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hd0.ne'
  have hz1 : z < d := Int.emod_lt_of_pos _ hd0
  rw [hrow, hde]
  have key : (T.1 * p.1 + T.2 * (d * e) - p.2 * (d * e)) - d * (α * x + β * e - y * e) =
      α * x' - e * z := by
    rw [hZ] at h4
    linear_combination (-p.1) * h1 + (-(d * e)) * h2 + (-α) * h3 + e * h4
  rw [key, abs_lt]
  have ha : 0 ≤ α * x' := mul_nonneg hα0 hx'0
  have hb : α * x' < e * d := by nlinarith
  have hc : 0 ≤ e * z := mul_nonneg he0.le hz0
  have hdd : e * z < e * d := by nlinarith
  constructor <;> nlinarith

/-- A square near `T` lies in the `8`-thickened tubelet of `T` in its column. -/
theorem rwInTubelet_of_osNear {n j : ℕ} (hjn : j ≤ n) {p T : ℤ × ℤ} (h : osNear n 6 p T) :
    rwInTubelet n j 8 (rwFat n j T, (p.1 / 2 ^ (n - j), rwYT j T (p.1 / 2 ^ (n - j)))) p := by
  refine ⟨rfl, ?_⟩
  show |rwRow n j (rwFat n j T) p - rwYT j T (p.1 / 2 ^ (n - j))| ≤ ((8 : ℕ) : ℤ)
  push_cast
  have hs := rw_split_expr hjn p T
  set d : ℤ := 2 ^ (n - j)
  set e : ℤ := 2 ^ j
  have hde : (2 : ℤ) ^ n = d * e := by rw [← pow_add]; congr 1; omega
  have hd0 : 0 < d := by positivity
  have he0 : 0 < e := by positivity
  unfold osNear at h
  set E := T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n
  set A := (rwHat j T).1 * (p.1 / d) + (rwHat j T).2 * e
  set y := rwRow n j (rwFat n j T) p
  set yT := rwYT j T (p.1 / d)
  have hyT : yT = A / e := rfl
  have hA1 := Int.ediv_mul_le A he0.ne'
  have hA2 := Int.lt_ediv_add_one_mul_self A he0
  rw [← hyT] at hA1 hA2
  -- `|d (A − y e)| < 7 d e`
  have hlt : |d * (A - y * e)| < 7 * (d * e) := by
    rw [hde] at hs h
    push_cast at h
    have e1 : d * (A - y * e) = E - (E - d * (A - y * e)) := by ring
    have : |d * (A - y * e)| ≤ |E| + |E - d * (A - y * e)| := by have h0 := abs_sub E (E - d * (A - y * e)); rwa [← e1] at h0
    linarith
  rw [abs_mul, abs_of_pos hd0] at hlt
  have hlt' : |A - y * e| < 7 * e := by
    by_contra hc; push Not at hc; nlinarith
  rw [abs_lt] at hlt'
  rw [abs_le]
  constructor
  · by_contra hc; push Not at hc
    have : (y + 8) * e ≤ yT * e := by
      have : y + 8 ≤ yT := by omega
      exact mul_le_mul_of_nonneg_right this he0.le
    nlinarith
  · by_contra hc; push Not at hc
    have : (yT + 8) * e ≤ y * e := by
      have : yT + 8 ≤ y := by omega
      exact mul_le_mul_of_nonneg_right this he0.le
    nlinarith

/-- The tubelet cell of `T` in column `x` is `1`-near the rescaled tube. -/
theorem osNear_rwYT (j : ℕ) (T : ℤ × ℤ) (x : ℤ) : osNear j 1 (x, rwYT j T x) (rwHat j T) := by
  unfold osNear
  have he0 : (0 : ℤ) < 2 ^ j := by positivity
  set A := (rwHat j T).1 * x + (rwHat j T).2 * 2 ^ j
  have h1 := Int.ediv_mul_le A he0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self A he0
  have hy : rwYT j T x = A / 2 ^ j := rfl
  simp only [hy]
  rw [abs_le]
  constructor <;> push_cast <;> nlinarith

/-- A square in a tubelet whose cell is `D`-near the rescaled tube `T̂` is `(D + c + 1)`-near `T`. -/
theorem osNear_of_rwInTubelet {n j c D : ℕ} (hjn : j ≤ n) {p T u : ℤ × ℤ}
    (hp : rwInTubelet n j c (rwFat n j T, u) p) (hu : osNear j D u (rwHat j T)) :
    osNear n (D + c + 1) p T := by
  obtain ⟨hx, hy⟩ := hp
  have hs := rw_split_expr hjn p T
  set d : ℤ := 2 ^ (n - j)
  set e : ℤ := 2 ^ j
  have hde : (2 : ℤ) ^ n = d * e := by rw [← pow_add]; congr 1; omega
  have hd0 : 0 < d := by positivity
  have he0 : 0 < e := by positivity
  unfold osNear at hu ⊢
  dsimp only at hx hy
  rw [hx] at hs
  set y := rwRow n j (rwFat n j T) p
  set E := T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n
  set A := (rwHat j T).1 * u.1 + (rwHat j T).2 * e
  have hsplit : A - y * e = (A - u.2 * e) + (u.2 - y) * e := by ring
  have hAu : |A - u.2 * e| ≤ D * e := by
    have : (rwHat j T).1 * u.1 + (rwHat j T).2 * 2 ^ j - u.2 * 2 ^ j = A - u.2 * e := rfl
    rw [← this]; exact_mod_cast hu
  have huy : |(u.2 - y) * e| ≤ c * e := by
    rw [abs_mul, abs_of_pos he0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hy he0.le
  have hAy : |A - y * e| ≤ (D + c) * e := by
    rw [hsplit]
    calc |(A - u.2 * e) + (u.2 - y) * e| ≤ |A - u.2 * e| + |(u.2 - y) * e| := abs_add_le _ _
      _ ≤ D * e + c * e := add_le_add hAu huy
      _ = _ := by ring
  have hdA : |d * (A - y * e)| ≤ (D + c) * (d * e) := by
    rw [abs_mul, abs_of_pos hd0]
    calc d * |A - y * e| ≤ d * ((D + c) * e) := mul_le_mul_of_nonneg_left hAy hd0.le
      _ = _ := by ring
  have : |E| ≤ |E - d * (A - y * e)| + |d * (A - y * e)| := by
    have := abs_sub_abs_le_abs_sub E (d * (A - y * e)); linarith
  rw [hde] at hs ⊢
  push_cast
  linarith

/-- The tubelet of a tube in a column of the unit square is admissible (`R = 0`). -/
theorem rwTubeletOK_of {n j : ℕ} (hjn : j ≤ n) {T : ℤ × ℤ} (hT : OSSlopeOK n T) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ j) : RWTubeletOK n j 0 (rwFat n j T, (x, rwYT j T x)) := by
  refine ⟨OSSlopeOK_ancestor (by omega) hT, ?_, ?_⟩
  · have he0 : (0 : ℤ) < 2 ^ j := by positivity
    obtain ⟨h1, -, h3, -⟩ := rwHat_bounds j T
    exact Int.ediv_nonneg (by positivity) he0.le |>.trans' (by simp)
  · have he0 : (0 : ℤ) < 2 ^ j := by positivity
    obtain ⟨h1, h2, h3, h4⟩ := rwHat_bounds j T
    set A := (rwHat j T).1 * x + (rwHat j T).2 * 2 ^ j
    have hA : A < 2 * 2 ^ j * 2 ^ j := by
      have : (rwHat j T).1 * x < 2 ^ j * 2 ^ j := by nlinarith
      nlinarith
    have h := Int.ediv_mul_le A he0.ne'
    have hy : rwYT j T x = A / 2 ^ j := rfl
    rw [hy]; push_cast
    nlinarith

/-! ### The tubelet weights and the incidence lower bound -/

/-- `N_{Δ,b}` of the `8`-thickened tubelet `τ` cut by the level-`j` cell `Q`. -/
def rwNQ (m n j : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (Q : ℤ × ℤ)
    (τ : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  rwNcount m n b (P.filter fun i => osAnc j n (pos i) = Q) pos (fun i => rwInTubelet n j 8 τ (pos i))

/-- The cut tubelets with `N_{Δ,b} ≥ 2` keep their weight; the others get weight `0`. -/
def rwG (m n j : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (Q : ℤ × ℤ)
    (τ : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  if 2 ≤ rwNQ m n j b P pos Q τ then (rwNQ m n j b P pos Q τ : ℝ) else 0

/-- The weight of the tubelet `(𝐓, u)`: the sum over the cells `Q ∈ D_w(P)` of its column. -/
def rwW (m n j : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (B u : ℤ × ℤ) : ℝ :=
  ∑ Q ∈ (rwD j n P pos).filter (fun Q => Q.1 = u.1), rwG m n j b P pos Q (B, u)

theorem rwG_nonneg (m n j : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (Q : ℤ × ℤ)
    (τ : (ℤ × ℤ) × (ℤ × ℤ)) : 0 ≤ rwG m n j b P pos Q τ := by
  unfold rwG; split_ifs <;> positivity

theorem rwW_nonneg (m n j : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (B u : ℤ × ℤ) :
    0 ≤ rwW m n j b P pos B u :=
  sum_nonneg fun _ _ => rwG_nonneg _ _ _ _ _ _ _ _

/-- The rich cells of `T` are rich for the tubelets of `T`, cut by their level-`j` cells. -/
theorem rwNcount_le_sum_rwNQ {m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {b : ℝ} {P : Finset ι}
    {pos : ι → ℤ × ℤ} (T : ℤ × ℤ) :
    rwNcount m n b P pos (fun i => osNear n 6 (pos i) T) ≤
      ∑ Q ∈ rwD j n P pos, rwNQ m n j b P pos Q (rwFat n j T, (Q.1, rwYT j T Q.1)) := by
  classical
  unfold rwNcount
  refine (card_le_card ?_).trans card_biUnion_le
  intro Q' hQ'
  obtain ⟨hQ'D, hbQ'⟩ := mem_filter.mp hQ'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ'D
  refine mem_biUnion.mpr ⟨osAnc j n (pos i), mem_image_of_mem _ hi, ?_⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩, rfl⟩, ?_⟩
  refine hbQ'.trans ?_
  have hsub : rwCellCount m n P pos (fun i => osNear n 6 (pos i) T) (osAnc m n (pos i)) ≤
      rwCellCount m n (P.filter fun i' => osAnc j n (pos i') = osAnc j n (pos i)) pos
        (fun i' => rwInTubelet n j 8 (rwFat n j T,
          ((osAnc j n (pos i)).1, rwYT j T (osAnc j n (pos i)).1)) (pos i'))
        (osAnc m n (pos i)) := by
    unfold rwCellCount
    apply card_le_card
    intro i' hi'
    obtain ⟨hi'P, hi'Q, hi'n⟩ := mem_filter.mp hi'
    have hj : osAnc j n (pos i') = osAnc j n (pos i) := by
      rw [← osAnc_comp hjm hmn, hi'Q, osAnc_comp hjm hmn]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi'P, hj⟩, hi'Q, ?_⟩
    have ht := rwInTubelet_of_osNear (by omega : j ≤ n) hi'n
    rw [← hj, osAnc_eq]
    exact ht
  exact_mod_cast hsub

/-- A cut tubelet with a point lies over a cell of `D_w(P)` near `T^w`. -/
theorem mem_near_of_rwNQ_pos {m n j : ℕ} (hjn : j + 4 ≤ n) {b : ℝ} (hb : 0 < b) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {T : ℤ × ℤ} (hT : OSSlopeOK n T)
    {Q : ℤ × ℤ} (hQ : Q ∈ rwD j n P pos)
    (h : 0 < rwNQ m n j b P pos Q (rwFat n j T, (Q.1, rwYT j T Q.1))) :
    Q ∈ (rwD j n P pos).filter fun Q => osNear j 6 Q (osAnc j n T) := by
  obtain ⟨i, hi, hmem⟩ := exists_mem_of_rwNcount_pos hb h
  obtain ⟨hiP, hiQ⟩ := mem_filter.mp hi
  have h10 : osNear n (1 + 8 + 1) (pos i) T :=
    osNear_of_rwInTubelet (by omega) hmem (osNear_rwYT j T Q.1)
  have h16 : (1 + 8 + 1 : ℕ) ≤ 1 * 2 ^ (n - j) := by
    calc (1 + 8 + 1 : ℕ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1 * 2 ^ (n - j) := (one_mul _).symm
  have := osNear_ancestor (by omega) h16 (hPu i hiP) hT h10
  rw [hiQ] at this
  exact mem_filter.mpr ⟨hQ, this⟩

/-- **Step 4, the incidence lower bound.** With the scale of Step 3 and item (1) at `w`, each `T ∈ T_{a,b}`
satisfies `a/2 < Σ_x w_𝐓(x, rwYT j T x)`. -/
theorem rw51_incidence {μ m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (hjn : j + 4 ≤ n)
    {P : Finset ι} {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {T : ℤ × ℤ}
    (hT : OSSlopeOK n T) (h1 : RWItem1 μ j n P pos T) {a b : ℝ} (hb : 0 < b)
    (hscale : 2 * 2 ^ μ * (rwD j n P pos).card < a * 2 ^ j)
    (hN : a ≤ rwNcount m n b P pos (fun i => osNear n 6 (pos i) T)) :
    a / 2 < ∑ x ∈ Ico (0 : ℤ) (2 ^ j), rwW m n j b P pos (rwFat n j T) (x, rwYT j T x) := by
  classical
  set B := rwFat n j T with hB
  set D := rwD j n P pos with hD
  set NQ : ℤ × ℤ → ℕ := fun Q => rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) with hNQ
  have hsum := rwNcount_le_sum_rwNQ (b := b) (P := P) (pos := pos) hjm hmn T
  -- split each `N_Q` into its kept part and an indicator
  have hsplit : ∀ Q, (NQ Q : ℝ) ≤ rwG m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) +
      (if 1 ≤ NQ Q then 1 else 0) := by
    intro Q
    unfold rwG
    simp only [hNQ]
    by_cases h2 : 2 ≤ rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1))
    · simp only [h2, ↓reduceIte]
      have : 1 ≤ rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) := by omega
      simp only [this, ↓reduceIte]; linarith
    · simp only [h2, ↓reduceIte, zero_add]
      by_cases h1' : 1 ≤ rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1))
      · simp only [h1', ↓reduceIte]
        have : rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) ≤ 1 := by omega
        exact_mod_cast this
      · simp only [h1', ↓reduceIte]
        have : rwNQ m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) = 0 := by omega
        rw [this, Nat.cast_zero]
  -- the indicator part is at most the number of cells near `T^w`
  have hind : ∑ Q ∈ D, (if 1 ≤ NQ Q then (1 : ℝ) else 0) ≤
      ((D.filter fun Q => osNear j 6 Q (osAnc j n T)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card fun Q hQ => by
      obtain ⟨hQD, hQ1⟩ := mem_filter.mp hQ
      exact mem_near_of_rwNQ_pos hjn hb hPu hT hQD hQ1
  have hnear : ((D.filter fun Q => osNear j 6 Q (osAnc j n T)).card : ℝ) < a / 2 := by
    have h1r : ((D.filter fun Q => osNear j 6 Q (osAnc j n T)).card : ℝ) * 2 ^ j ≤
        2 ^ μ * D.card := by exact_mod_cast h1
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have : ((D.filter fun Q => osNear j 6 Q (osAnc j n T)).card : ℝ) * 2 ^ j < a / 2 * 2 ^ j := by
      linarith
    exact lt_of_mul_lt_mul_right this h2j.le
  -- regroup the kept parts by columns
  have hcol : ∑ Q ∈ D, rwG m n j b P pos Q (B, (Q.1, rwYT j T Q.1)) =
      ∑ x ∈ Ico (0 : ℤ) (2 ^ j), rwW m n j b P pos B (x, rwYT j T x) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := Ico (0 : ℤ) (2 ^ j))]
    · refine sum_congr rfl fun x _ => ?_
      unfold rwW
      refine sum_congr rfl fun Q hQ => ?_
      rw [(mem_filter.mp hQ).2]
    · intro Q hQ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
      obtain ⟨h0, h1', -, -⟩ := OSUnitCell_ancestor (by omega : j ≤ n) (hPu i hi)
      exact mem_Ico.mpr ⟨h0, h1'⟩
  have hNr : a ≤ ∑ Q ∈ D, (NQ Q : ℝ) := by
    refine hN.trans ?_
    exact_mod_cast hsum
  have := sum_le_sum fun Q (_ : Q ∈ D) => hsplit Q
  rw [sum_add_distrib, hcol] at this
  linarith

end

end Kolmogorov.PointToSet
