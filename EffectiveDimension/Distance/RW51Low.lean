/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51High

/-!
# Ren–Wang, Lemma 5.1, Step 6: the low-frequency case

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Lemma 5.1, Step 6 (text l. 993–1067).

In the low-frequency alternative of `rw51_dichotomy`, `a|T|/4 ≤ A₀ S^{-1} Σ_T F(T)` with
`F(T) = Σ_{u ∼_D T̂} w_𝐓(u)`. We pass to the ancestors at level `n'` with `2^{n-n'} ≥ D + 9`:

* `rwH T Q'` (the paper's `g_T(Q)`): the cells `u` of the fat tube of `T`, `D`-near `T̂`, whose tubelet holds
  `≥ b` points of the level-`Δ` cell `Q'`; `F(T) ≤ Σ_{Q'} rwH T Q'` (`rwF_le_sum_rwH`), `rwH ≤ 2D + 3`
  (`rwH_le`), and `rwH T Q' ≥ k` puts `≥ kb/17` points of `Q'` on the ancestor of `T`
  (`rwH_rich`, `rw51_rich_ancestor`).
* Two dyadic pigeonholes (`exists_dyadic_class`): on `F(T)` and then on `rwH`.

The paper takes a subset `T''` with `|T''| ≥ |T|/2` on which `F(T) ≳ S a`; averaging alone does not give
this (`F` has no upper bound of the same size), so we pigeonhole `F` dyadically and keep the class value
`θ` as the new richness. The loss is the number `N_F` of classes, `O(m)`.

Main result `rw51_low`: there are `θ ≥ S a/(8A₀)`, a dyadic `1 ≤ k ≤ 2D + 3` and a set `T̃` of
level-`n'` ancestors, each `(θ/(4 N_G k), kb/17)`-rich for the ancestor multiset, with
`|T| · S a/(8A₀) ≤ 2 N_F θ N_G 4^{n-n'} |T̃|`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-! ### Dyadic pigeonholing -/

theorem le_sum_dyadic_aux {β y : ℝ} (hβ : 0 < β) (hy : β ≤ y) :
    ∀ N : ℕ, y < 2 ^ N * β → y ≤ ∑ i ∈ range N, (if 2 ^ i * β ≤ y then 2 ^ (i + 1) * β else 0)
  | 0, h => by rw [pow_zero, one_mul] at h; linarith
  | N + 1, h => by
    rw [sum_range_succ]
    by_cases hN : y < 2 ^ N * β
    · have h1 := le_sum_dyadic_aux hβ hy N hN
      have h2 : 0 ≤ (if 2 ^ N * β ≤ y then (2 : ℝ) ^ (N + 1) * β else 0) := by
        split_ifs <;> positivity
      linarith
    · push Not at hN
      have hnn : 0 ≤ ∑ i ∈ range N, (if 2 ^ i * β ≤ y then (2 : ℝ) ^ (i + 1) * β else 0) :=
        sum_nonneg fun i _ => by split_ifs <;> positivity
      simp only [hN, ↓reduceIte]; linarith

/-- `Σ f ≤ Σ_{f < β} f + Σ_{i < N} 2^{i+1} β #{f ≥ 2^i β}` when `f < 2^N β`. -/
theorem sum_le_dyadic {α : Type*} (s : Finset α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (hmax : ∀ x ∈ s, f x < 2 ^ N * β) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s.filter (fun x => f x < β), f x +
      ∑ i ∈ range N, 2 ^ (i + 1) * β * ((s.filter fun x => 2 ^ i * β ≤ f x).card : ℝ) := by
  have hpt : ∀ x ∈ s, f x ≤ (if f x < β then f x else 0) +
      ∑ i ∈ range N, (if 2 ^ i * β ≤ f x then 2 ^ (i + 1) * β else 0) := by
    intro x hx
    by_cases h : f x < β
    · simp only [h, ↓reduceIte]
      have : 0 ≤ ∑ i ∈ range N, (if 2 ^ i * β ≤ f x then (2 : ℝ) ^ (i + 1) * β else 0) :=
        sum_nonneg fun i _ => by split_ifs <;> positivity
      linarith
    · simp only [h, ↓reduceIte, zero_add]; push Not at h
      exact le_sum_dyadic_aux hβ h N (hmax x hx)
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, ((if f x < β then f x else 0) +
        ∑ i ∈ range N, (if 2 ^ i * β ≤ f x then 2 ^ (i + 1) * β else 0)) := sum_le_sum hpt
    _ = ∑ x ∈ s.filter (fun x => f x < β), f x +
          ∑ i ∈ range N, ∑ x ∈ s, (if 2 ^ i * β ≤ f x then 2 ^ (i + 1) * β else 0) := by
        rw [sum_add_distrib, sum_filter, sum_comm]
    _ = _ := by
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- **Dyadic pigeonhole**: one dyadic class carries a `1/(2N)` share of the mass above `β`. -/
theorem exists_dyadic_class {α : Type*} (s : Finset α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (hmax : ∀ x ∈ s, f x < 2 ^ N * β) {θ0 : ℝ} (hθ0 : 0 < θ0) (hsum : θ0 ≤ ∑ x ∈ s, f x)
    (hlow : ∑ x ∈ s.filter (fun x => f x < β), f x ≤ θ0 / 2) :
    ∃ i < N, θ0 ≤ 2 * N * (2 ^ (i + 1) * β * ((s.filter fun x => 2 ^ i * β ≤ f x).card : ℝ)) := by
  have hd := sum_le_dyadic s f hβ N hmax
  set g : ℕ → ℝ := fun i => 2 ^ (i + 1) * β * ((s.filter fun x => 2 ^ i * β ≤ f x).card : ℝ) with hg
  have hgs : θ0 / 2 ≤ ∑ i ∈ range N, g i := by linarith
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; rw [range_zero, sum_empty] at hgs; linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ∑ _i ∈ range N, θ0 / (2 * N) = θ0 / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne')
    (f := fun _ => θ0 / (2 * N)) (g := g) (by rw [hc]; exact hgs)
  refine ⟨i, mem_range.mp hi, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * N)
  have e : 2 * (N : ℝ) * (θ0 / (2 * N)) = θ0 := by field_simp
  rw [e] at h2
  exact h2

/-! ### The rich cells of a tube -/

variable {ι : Type*}

/-- The points of `P` in the level-`m` cell `Q'` lying in the `8`-thickened tubelet `τ`. -/
def rwCnt8 (m n j : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (Q' : ℤ × ℤ) (τ : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  (P.filter fun i => osAnc m n (pos i) = Q' ∧ rwInTubelet n j 8 τ (pos i)).card

/-- `g_T(Q')`: the cells `u` of the fat tube of `T`, `D`-near `T̂`, whose tubelet is `b`-rich in `Q'`. -/
def rwH (m n j D : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (T Q' : ℤ × ℤ) : ℕ :=
  ((rwU j).filter fun u => osNear j D u (rwHat j T) ∧
    b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ)).card

/-- A tubelet weight counts at most the `b`-rich level-`m` cells of the tubelet. -/
theorem rwW_le_rich [DecidableEq ι] {m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (b : ℝ) (P : Finset ι)
    (pos : ι → ℤ × ℤ) (B u : ℤ × ℤ) :
    rwW m n j b P pos B u ≤
      (((rwD m n P pos).filter fun Q' => b ≤ (rwCnt8 m n j P pos Q' (B, u) : ℝ)).card : ℝ) := by
  classical
  set R := (rwD m n P pos).filter fun Q' => b ≤ (rwCnt8 m n j P pos Q' (B, u) : ℝ) with hR
  have hg : ∀ Q, rwG m n j b P pos Q (B, u) ≤ ((R.filter fun Q' => osAnc j m Q' = Q).card : ℝ) := by
    intro Q
    have hle : rwNQ m n j b P pos Q (B, u) ≤ (R.filter fun Q' => osAnc j m Q' = Q).card := by
      unfold rwNQ rwNcount
      refine card_le_card fun Q' hQ' => ?_
      obtain ⟨hQ'img, hbQ⟩ := mem_filter.mp hQ'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ'img
      obtain ⟨hiP, hiQ⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hiP, hbQ.trans ?_⟩, ?_⟩
      · unfold rwCellCount rwCnt8
        exact_mod_cast card_le_card fun i' hi' => by
          obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi'
          exact mem_filter.mpr ⟨(mem_filter.mp h1).1, h2, h3⟩
      · rw [osAnc_comp hjm hmn]; exact hiQ
    unfold rwG
    split_ifs
    · exact_mod_cast hle
    · positivity
  calc rwW m n j b P pos B u
      ≤ ∑ Q ∈ rwD j n P pos, rwG m n j b P pos Q (B, u) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun Q _ _ => rwG_nonneg _ _ _ _ _ _ _ _
    _ ≤ ∑ Q ∈ rwD j n P pos, ((R.filter fun Q' => osAnc j m Q' = Q).card : ℝ) := sum_le_sum fun Q _ => hg Q
    _ = R.card := by
        rw [card_eq_sum_card_fiberwise (f := osAnc j m) (t := rwD j n P pos)]
        · push_cast; rfl
        · intro Q' hQ'
          obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hQ').1
          rw [osAnc_comp hjm hmn]; exact mem_image_of_mem _ hi

/-- `F(T) ≤ Σ_{Q'} g_T(Q')`. -/
theorem rwF_le_sum_rwH [DecidableEq ι] {m n j D : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (b : ℝ)
    (P : Finset ι) (pos : ι → ℤ × ℤ) (T : ℤ × ℤ) :
    rwF m n j D b P pos T ≤ ∑ Q' ∈ rwD m n P pos, (rwH m n j D b P pos T Q' : ℝ) := by
  classical
  unfold rwF
  calc ∑ u ∈ rwU j, rwW m n j b P pos (rwFat n j T) u * (if osNear j D u (rwHat j T) then 1 else 0)
      ≤ ∑ u ∈ rwU j, (((rwD m n P pos).filter fun Q' =>
          b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ)).card : ℝ) *
          (if osNear j D u (rwHat j T) then 1 else 0) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (rwW_le_rich hjm hmn b P pos _ u)
          (by split_ifs <;> norm_num)
    _ = ∑ u ∈ rwU j, ∑ Q' ∈ rwD m n P pos, (if osNear j D u (rwHat j T) ∧
          b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun u _ => ?_
        rw [natCast_card_filter, sum_mul]
        refine sum_congr rfl fun Q' _ => ?_
        by_cases h1 : osNear j D u (rwHat j T) <;>
          by_cases h2 : b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) <;> simp [h1, h2]
    _ = ∑ Q' ∈ rwD m n P pos, ∑ u ∈ rwU j, (if osNear j D u (rwHat j T) ∧
          b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) then (1 : ℝ) else 0) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun Q' _ => ?_
        unfold rwH; rw [natCast_card_filter]

/-- `g_T(Q') ≤ 2D + 3`: the cells all lie in one column, within `D` rows of `T̂`. -/
theorem rwH_le {m n j D : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {b : ℝ} (hb : 0 < b) (P : Finset ι)
    (pos : ι → ℤ × ℤ) (T Q' : ℤ × ℤ) : (rwH m n j D b P pos T Q' : ℝ) ≤ 2 * D + 3 := by
  classical
  set H := (rwU j).filter fun u => osNear j D u (rwHat j T) ∧
    b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) with hH
  set x0 := (osAnc j m Q').1
  have hcol : ∀ u ∈ H, u.1 = x0 := by
    intro u hu
    obtain ⟨-, -, hbu⟩ := mem_filter.mp hu
    have hpos : 0 < rwCnt8 m n j P pos Q' (rwFat n j T, u) := by
      have := hb.trans_le hbu; exact_mod_cast this
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    obtain ⟨-, hiQ, hin, -⟩ := mem_filter.mp hi
    have e := osAnc_comp hjm hmn (pos i)
    rw [hiQ] at e
    show u.1 = (osAnc j m Q').1
    rw [e, osAnc_eq]; exact hin.symm
  have h2j : (0 : ℤ) < 2 ^ j := by positivity
  have hS := card_int_le_of_abs_mul_sub_lt (S := H.image Prod.snd) (k := 2 ^ j)
    (c := (rwHat j T).1 * x0 + (rwHat j T).2 * 2 ^ j) (L := ((D : ℤ) + 1) * 2 ^ j) h2j.ne'
    (by positivity) (fun A hA => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
      obtain ⟨-, hnear, -⟩ := mem_filter.mp hu
      unfold osNear at hnear
      rw [hcol u hu] at hnear
      rw [abs_sub_comm]
      calc _ ≤ (D : ℤ) * 2 ^ j := hnear
        _ < _ := by nlinarith)
  have hinj : (H.image Prod.snd).card = H.card :=
    card_image_of_injOn fun u hu u' hu' h =>
      Prod.ext ((hcol u (mem_coe.mp hu)).trans (hcol u' (mem_coe.mp hu')).symm) h
  rw [hinj] at hS
  have hk : |((2 ^ j : ℤ) : ℝ)| = 2 ^ j := by push_cast; exact abs_of_pos (by positivity)
  rw [hk] at hS
  have e : 2 * ((((D : ℤ) + 1) * 2 ^ j : ℤ) : ℝ) / 2 ^ j = 2 * D + 2 := by
    push_cast; field_simp
  rw [e] at hS
  show (H.card : ℝ) ≤ 2 * D + 3
  linarith

/-- `g_T(Q') ≥ k` puts `≥ kb/17` points of `Q'` within `D + 9` of `T`. -/
theorem rwH_rich {m n j D : ℕ} (hjn : j ≤ n) {b : ℝ} (hb : 0 ≤ b) (P : Finset ι) (pos : ι → ℤ × ℤ)
    (T Q' : ℤ × ℤ) {k : ℝ} (hk : k ≤ rwH m n j D b P pos T Q') :
    k * b ≤ 17 * ((P.filter fun i => osAnc m n (pos i) = Q' ∧ osNear n (D + 9) (pos i) T).card : ℝ) := by
  classical
  set H := (rwU j).filter fun u => osNear j D u (rwHat j T) ∧
    b ≤ (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) with hH
  have h1 : k * b ≤ ∑ u ∈ H, (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) := by
    calc k * b ≤ (H.card : ℝ) * b := mul_le_mul_of_nonneg_right hk hb
      _ = ∑ _u ∈ H, b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun u hu => (mem_filter.mp hu).2.2
  have h2 : ∑ u ∈ H, (rwCnt8 m n j P pos Q' (rwFat n j T, u) : ℝ) = ∑ i ∈ P,
      ((H.filter fun u => osAnc m n (pos i) = Q' ∧ rwInTubelet n j 8 (rwFat n j T, u) (pos i)).card : ℝ) := by
    unfold rwCnt8
    simp_rw [natCast_card_filter]
    exact sum_comm
  have h3 : ∀ i ∈ P, ((H.filter fun u => osAnc m n (pos i) = Q' ∧
      rwInTubelet n j 8 (rwFat n j T, u) (pos i)).card : ℝ) ≤
      if osAnc m n (pos i) = Q' ∧ osNear n (D + 9) (pos i) T then 17 else 0 := by
    intro i _
    set G := H.filter fun u => osAnc m n (pos i) = Q' ∧ rwInTubelet n j 8 (rwFat n j T, u) (pos i)
    rcases G.eq_empty_or_nonempty with he | ⟨u0, hu0⟩
    · rw [he, card_empty, Nat.cast_zero]; split_ifs <;> norm_num
    obtain ⟨hu0H, hQ, hin0⟩ := mem_filter.mp hu0
    have hnear : osNear n (D + 9) (pos i) T :=
      osNear_of_rwInTubelet (c := 8) hjn hin0 (mem_filter.mp hu0H).2.1
    simp only [hQ, hnear, and_self, ↓reduceIte]
    set r := rwRow n j (rwFat n j T) (pos i)
    have hle : G.card ≤ (Icc (r - 8) (r + 8)).card := by
      refine card_le_card_of_injOn (fun u => u.2) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
      · obtain ⟨-, -, -, hrow⟩ := mem_filter.mp (mem_coe.mp hu)
        rw [abs_le] at hrow
        rw [coe_Icc, Set.mem_Icc]; constructor <;> push_cast at hrow <;> linarith
      · obtain ⟨-, -, hc, -⟩ := mem_filter.mp (mem_coe.mp hu)
        obtain ⟨-, -, hc', -⟩ := mem_filter.mp (mem_coe.mp hu')
        exact Prod.ext (hc.symm.trans hc') h
    rw [Int.card_Icc] at hle
    have : G.card ≤ 17 := by omega
    exact_mod_cast this
  calc k * b ≤ ∑ i ∈ P, ((H.filter fun u => osAnc m n (pos i) = Q' ∧
        rwInTubelet n j 8 (rwFat n j T, u) (pos i)).card : ℝ) := h2 ▸ h1
    _ ≤ ∑ i ∈ P, (if osAnc m n (pos i) = Q' ∧ osNear n (D + 9) (pos i) T then (17 : ℝ) else 0) :=
        sum_le_sum h3
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- Points near `T` with thickness `D + 9 ≤ 2^{n-n'}` are `6`-near the ancestor of `T`. -/
theorem rw51_rich_ancestor {m n n' D : ℕ} (hmn' : m ≤ n') (hn'n : n' ≤ n) (hD : D + 9 ≤ 2 ^ (n - n'))
    {P : Finset ι} {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {T : ℤ × ℤ}
    (hT : OSSlopeOK n T) (Q' : ℤ × ℤ) :
    (P.filter fun i => osAnc m n (pos i) = Q' ∧ osNear n (D + 9) (pos i) T).card ≤
      rwCellCount m n' P (fun i => osAnc n' n (pos i))
        (fun i => osNear n' 6 (osAnc n' n (pos i)) (osAnc n' n T)) Q' := by
  unfold rwCellCount
  refine card_le_card fun i hi => ?_
  obtain ⟨hiP, hiQ, hnear⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hiP, by rw [osAnc_comp hmn' hn'n]; exact hiQ, ?_⟩
  exact osNear_ancestor (c := 1) hn'n (by rw [one_mul]; exact hD) (hPu i hiP) hT hnear

/-- The bounded tube weights: `F(T) ≤ 3·4^j·4^m`. -/
theorem rwF_le [DecidableEq ι] {m n j D : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (b : ℝ) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) (T : ℤ × ℤ) :
    rwF m n j D b P pos T ≤ 3 * 4 ^ j * 4 ^ m := by
  have hD : ((rwD m n P pos).card : ℝ) ≤ 4 ^ m := by exact_mod_cast rwD_card_le_four_pow hmn hPu
  unfold rwF
  calc ∑ u ∈ rwU j, rwW m n j b P pos (rwFat n j T) u * (if osNear j D u (rwHat j T) then 1 else 0)
      ≤ ∑ _u ∈ rwU j, (4 : ℝ) ^ m := sum_le_sum fun u _ => by
        have h0 := rwW_nonneg m n j b P pos (rwFat n j T) u
        have h1 := (rwW_le hjm hmn b P pos (rwFat n j T) u).trans hD
        split_ifs <;> nlinarith
    _ = (rwU j).card * 4 ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * 4 ^ j * 4 ^ m := mul_le_mul_of_nonneg_right (card_rwU_le j) (by positivity)

/-- **Step 6, the low-frequency case.** From `a|T|/4 ≤ A₀ S^{-1} Σ_T F(T)`: a class value `θ ≥ S a/(8A₀)`,
a dyadic `1 ≤ k ≤ 2D + 3` and a set `T̃` of level-`n'` ancestors of tubes of `T`, each with
`N_{Δ, kb/17}(T̃) ≥ θ/(4 N_G k)` for the ancestor multiset, and `|T| S a/(8A₀) ≤ 2 N_F θ N_G 4^{n-n'} |T̃|`. -/
theorem rw51_low [DecidableEq ι] {m n j D n' NF NG : ℕ} (hjm : j ≤ m) (hmn' : m ≤ n') (hn'n : n' ≤ n)
    (hD : D + 9 ≤ 2 ^ (n - n')) {P : Finset ι} {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T) {a b S : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : 0 < S) (hlow : a * Tset.card / 4 ≤ rwA0 / S * ∑ T ∈ Tset, rwF m n j D b P pos T)
    (hNF : 3 * 4 ^ j * 4 ^ m < 2 ^ NF * (S * a / (8 * rwA0))) (hNG : 2 * D + 3 < 2 ^ NG) :
    ∃ θ k : ℝ, ∃ Tt : Finset (ℤ × ℤ),
      S * a / (8 * rwA0) ≤ θ ∧ 1 ≤ k ∧ k ≤ 2 * D + 3 ∧
      (∀ T' ∈ Tt, ∃ T ∈ Tset, osAnc n' n T = T') ∧
      (∀ T' ∈ Tt, θ / (4 * NG * k) ≤ (rwNcount m n' (k * b / 17) P (fun i => osAnc n' n (pos i))
          (fun i => osNear n' 6 (osAnc n' n (pos i)) T') : ℝ)) ∧
      (Tset.card : ℝ) * (S * a / (8 * rwA0)) ≤ 2 * NF * θ * (NG * (4 ^ (n - n') * Tt.card)) := by
  classical
  have hmn : m ≤ n := hmn'.trans hn'n
  have hA0 := rwA0_pos
  set β := S * a / (8 * rwA0) with hβdef
  have hβ : 0 < β := by positivity
  -- the empty case
  rcases Tset.eq_empty_or_nonempty with he | hne
  · refine ⟨β, 1, ∅, le_rfl, le_rfl, by linarith, by simp, by simp, ?_⟩
    rw [he]; simp
  have hTpos : (0 : ℝ) < Tset.card := by exact_mod_cast card_pos.mpr hne
  -- the total weight
  have hsum : 2 * β * Tset.card ≤ ∑ T ∈ Tset, rwF m n j D b P pos T := by
    have h1 : S / rwA0 * (a * Tset.card / 4) ≤ S / rwA0 * (rwA0 / S * ∑ T ∈ Tset, rwF m n j D b P pos T) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have e1 : S / rwA0 * (rwA0 / S * ∑ T ∈ Tset, rwF m n j D b P pos T) =
        ∑ T ∈ Tset, rwF m n j D b P pos T := by field_simp
    have e2 : S / rwA0 * (a * Tset.card / 4) = 2 * β * Tset.card := by rw [hβdef]; field_simp; ring
    linarith
  -- first pigeonhole: the class of `F`
  obtain ⟨iF, hiF, hF⟩ := exists_dyadic_class Tset (fun T => rwF m n j D b P pos T) hβ NF
    (fun T _ => (rwF_le hjm hmn b hPu T).trans_lt hNF) (by positivity) hsum
    (by
      calc ∑ T ∈ Tset.filter (fun T => rwF m n j D b P pos T < β), rwF m n j D b P pos T
          ≤ ∑ _T ∈ Tset.filter (fun T => rwF m n j D b P pos T < β), β :=
            sum_le_sum fun T hT => (mem_filter.mp hT).2.le
        _ = (Tset.filter (fun T => rwF m n j D b P pos T < β)).card * β := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ Tset.card * β := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_le_card (filter_subset _ _)) hβ.le
        _ = 2 * β * Tset.card / 2 := by ring)
  set θ := 2 ^ iF * β with hθdef
  have hθβ : β ≤ θ := le_mul_of_one_le_left hβ.le (one_le_pow₀ (by norm_num))
  have hθ : 0 < θ := hβ.trans_le hθβ
  set C := Tset.filter fun T => θ ≤ rwF m n j D b P pos T with hCdef
  have hTC : (Tset.card : ℝ) * β ≤ 2 * NF * θ * C.card := by
    have : 2 * β * Tset.card ≤ 2 * NF * (2 ^ (iF + 1) * β * C.card) := hF
    rw [pow_succ] at this
    nlinarith
  -- second pigeonhole, for each tube of `C`
  have hNG1 : 1 ≤ NG := by
    by_contra h; push Not at h; interval_cases NG; omega
  set Pk : ℤ × ℤ → ℕ → Prop := fun T i => θ ≤ 2 * NG * (2 ^ (i + 1) * 1 *
      (((rwD m n P pos).filter fun Q' => 2 ^ i * 1 ≤ (rwH m n j D b P pos T Q' : ℝ)).card : ℝ))
    with hPk
  have hex : ∀ T ∈ C, ∃ i < NG, Pk T i := by
    intro T hTC'
    have hFT := (mem_filter.mp hTC').2
    refine exists_dyadic_class (rwD m n P pos) (fun Q' => (rwH m n j D b P pos T Q' : ℝ)) one_pos NG
      (fun Q' _ => ?_) hθ (hFT.trans (rwF_le_sum_rwH hjm hmn b P pos T)) ?_
    · have h1 := rwH_le (D := D) hjm hmn hb P pos T Q'
      have h2 : (2 * D + 3 : ℝ) < 2 ^ NG := by exact_mod_cast hNG
      linarith
    · have : ∑ Q' ∈ (rwD m n P pos).filter (fun Q' => (rwH m n j D b P pos T Q' : ℝ) < 1),
          (rwH m n j D b P pos T Q' : ℝ) = 0 :=
        sum_eq_zero fun Q' hQ' => by
          have h := (mem_filter.mp hQ').2
          have : rwH m n j D b P pos T Q' = 0 := by
            have : rwH m n j D b P pos T Q' < 1 := by exact_mod_cast h
            omega
          rw [this, Nat.cast_zero]
      rw [this]; positivity
  set iT : ℤ × ℤ → ℕ := fun T => if h : ∃ i < NG, Pk T i then h.choose else 0 with hiT
  have hiT_spec : ∀ T ∈ C, iT T < NG ∧ Pk T (iT T) := by
    intro T hTC'
    have h := hex T hTC'
    simp only [hiT, h, ↓reduceDIte]
    exact h.choose_spec
  -- pigeonhole over the tubes
  have hfib : ∃ i0 ∈ range NG, (C.card : ℝ) / NG ≤ (C.filter fun T => iT T = i0).card := by
    have hs : ∑ i ∈ range NG, ((C.filter fun T => iT T = i).card : ℝ) = C.card := by
      rw [card_eq_sum_card_fiberwise (f := iT) (t := range NG)
        (fun T hT => mem_range.mpr (hiT_spec T hT).1)]
      push_cast; rfl
    have hNGR : (0 : ℝ) < NG := by exact_mod_cast hNG1
    refine exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) ?_
    rw [hs, sum_const, card_range, nsmul_eq_mul]; field_simp; rfl
  obtain ⟨i0, -, hi0⟩ := hfib
  set k : ℝ := 2 ^ i0 with hkdef
  set Ck := C.filter fun T => iT T = i0 with hCkdef
  set Tt := Ck.image (osAnc n' n) with hTtdef
  have hCpos : (0 : ℝ) < C.card := by
    by_contra h; push Not at h
    have h0 : (C.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hTC
    nlinarith [mul_pos hTpos hβ]
  have hCkne : Ck.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < Ck.card := lt_of_lt_of_le (by positivity) hi0
    exact_mod_cast this
  -- the rich cells of a tube of `Ck`
  have hrich : ∀ T ∈ Ck, θ / (4 * NG * k) ≤
      (((rwD m n P pos).filter fun Q' => k ≤ (rwH m n j D b P pos T Q' : ℝ)).card : ℝ) := by
    intro T hT
    obtain ⟨hTC', hTi⟩ := mem_filter.mp hT
    have hP := (hiT_spec T hTC').2
    simp only [hPk, hTi, mul_one] at hP
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ] at hP
    simp only [hkdef]
    nlinarith
  refine ⟨θ, k, Tt, hθβ, one_le_pow₀ (by norm_num), ?_, ?_, ?_, ?_⟩
  · -- `k ≤ 2D + 3`
    obtain ⟨T, hT⟩ := hCkne
    have h := hrich T hT
    have hc : (0 : ℝ) < (((rwD m n P pos).filter fun Q' => k ≤ (rwH m n j D b P pos T Q' : ℝ)).card) :=
      lt_of_lt_of_le (by positivity) h
    obtain ⟨Q', hQ'⟩ := card_pos.mp (by exact_mod_cast hc)
    exact (mem_filter.mp hQ').2.trans (rwH_le hjm hmn hb P pos T Q')
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    exact ⟨T, (mem_filter.mp (mem_filter.mp hT).1).1, rfl⟩
  · intro T' hT'
    obtain ⟨T, hTk, rfl⟩ := mem_image.mp hT'
    have hTs := (mem_filter.mp (mem_filter.mp hTk).1).1
    refine (hrich T hTk).trans ?_
    unfold rwNcount
    refine Nat.cast_le.mpr (card_le_card fun Q' hQ' => ?_)
    obtain ⟨hQ'D, hkQ⟩ := mem_filter.mp hQ'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ'D
    refine mem_filter.mpr ⟨?_, ?_⟩
    · have e : (fun i => osAnc m n' ((fun i => osAnc n' n (pos i)) i)) = fun i => osAnc m n (pos i) :=
        funext fun i => osAnc_comp hmn' hn'n (pos i)
      rw [e]; exact mem_image_of_mem _ hi
    · have h1 := rwH_rich (by omega : j ≤ n) hb.le P pos T _ hkQ
      have h2 := rw51_rich_ancestor (D := D) hmn' hn'n hD hPu (hT T hTs) (osAnc m n (pos i))
      have h2R : ((P.filter fun i' => osAnc m n (pos i') = osAnc m n (pos i) ∧
          osNear n (D + 9) (pos i') T).card : ℝ) ≤ (rwCellCount m n' P (fun i => osAnc n' n (pos i))
          (fun i => osNear n' 6 (osAnc n' n (pos i)) (osAnc n' n T)) (osAnc m n (pos i)) : ℝ) := by
        exact_mod_cast h2
      show k * b / 17 ≤ (rwCellCount m n' P (fun i => osAnc n' n (pos i))
          (fun i => osNear n' 6 (osAnc n' n (pos i)) (osAnc n' n T)) (osAnc m n (pos i)) : ℝ)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 17)]
      linarith
  · -- the count
    have h1 : (C.card : ℝ) ≤ NG * Ck.card := by
      have hNGR : (0 : ℝ) < NG := by exact_mod_cast hNG1
      rw [div_le_iff₀ hNGR] at hi0; linarith
    have h2 : (Ck.card : ℝ) ≤ 4 ^ (n - n') * Tt.card := by
      have := card_le_mul_card_image (f := osAnc n' n) Ck (4 ^ (n - n'))
        (fun U _ => card_filter_osAnc_eq_le Ck U)
      exact_mod_cast this
    calc (Tset.card : ℝ) * β ≤ 2 * NF * θ * C.card := hTC
      _ ≤ 2 * NF * θ * (NG * Ck.card) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * NF * θ * (NG * (4 ^ (n - n') * Tt.card)) := by gcongr

end

end Kolmogorov.PointToSet
