/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Tubelet
import EffectiveDimension.Distance.RWHighLowOS

/-!
# Ren–Wang, Lemma 5.1, Step 4: Proposition 2.6 on the fat tubes

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Lemma 5.1, Step 4 (text l. 935–961).

* `rw_high_low_os_x`: `rw_high_low_os` needs only the `x`-range of the squares (the rescaled tubelet cells have
  rows in `[0, 2·2^j]`).
* `rw_high_low_j`: the same at level `j` with `K = 1` and Gaussian width `ρ = S w`, in the paper's shape
  `I₁ ≤ A₀ S^{-1} (I_D + e^{-D²/(20S²)} (Σ w) |T|) + B₀ (S w^{-1} Σ w² |T|)^{1/2}`. Here the thickness `D` of the
  low-frequency term is free; Step 6 takes `D ≈ S √m`, so that the Gaussian tail is negligible.
* `rw51_dichotomy`: summing over the fat tubes `𝐓` and using `rw51_incidence`, either the low-frequency term
  carries `a|T|/4` or the high-frequency term carries `a|T|/8` (the tail is absorbed under `htail`).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- **Proposition 2.6** with only the `x`-range of the squares. -/
theorem rw_high_low_os_x {n K D : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ 2 ^ n) {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p)
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T) :
    4 * Real.pi * 2 ^ n * Real.exp (-(5 + ((K : ℝ) + 1) ^ 2)) *
        ∑ p ∈ P, w p * ((Tset.filter (osNear n K p)).card : ℝ) ≤
      Real.pi / ((1 / 2 ^ n) ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * ((1 / 2 ^ n) ^ 2 + 4 * ρ ^ 2)) *
          (∑ p ∈ P, w p * ((Tset.filter (osNear n D p)).card : ℝ) +
            Real.exp (-((D : ℝ) * (1 / 2 ^ n)) ^ 2 / (4 * ((1 / 2 ^ n) ^ 2 + 4 * ρ ^ 2))) *
            (∑ p ∈ P, w p) * Tset.card) +
        2 * Real.sqrt (32 * Real.pi * 4 ^ n * ∑ p ∈ P, w p ^ 2) *
          Real.sqrt (8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) * 2 ^ n * Tset.card) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hδ : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have hδ1 : (1 : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one h2]; exact one_le_pow₀ (by norm_num)
  have hP' : ∀ p ∈ P, 0 ≤ (p.1 : ℝ) * (1 / 2 ^ n) ∧ (p.1 : ℝ) * (1 / 2 ^ n) ≤ 1 := by
    intro p hp
    obtain ⟨h0, h1⟩ := hP p hp
    have h0' : (0 : ℝ) ≤ p.1 := by exact_mod_cast h0
    have h1' : (p.1 : ℝ) ≤ 2 ^ n := by exact_mod_cast h1
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one h2]; exact h1'
  have hT' : ∀ T ∈ Tset, |(T.1 : ℝ) * (1 / 2 ^ n)| ≤ 1 := by
    intro T hTm
    obtain ⟨h0, h1⟩ := hT T hTm
    have h0' : -(2 : ℝ) ^ n ≤ T.1 := by exact_mod_cast h0
    have h1' : (T.1 : ℝ) ≤ 2 ^ n := by exact_mod_cast h1.le
    rw [mul_one_div, abs_div, abs_of_pos h2, div_le_one h2, abs_le]
    exact ⟨h0', h1'⟩
  have h := rw_high_low_sqrt (K := (K : ℝ)) (D := (D : ℝ)) hδ hδ1 hρ (Nat.cast_nonneg D) hP' hw hT'
  rw [rwInc_dyadic, rwInc_dyadic] at h
  have e1 : 4 * Real.pi / (1 / 2 ^ n) = 4 * Real.pi * 2 ^ n := by field_simp
  have e2 : 32 * Real.pi / (1 / 2 ^ n) ^ 2 = 32 * Real.pi * 4 ^ n := by
    rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  have e3 : ρ / (1 / 2 ^ n) = ρ * 2 ^ n := by field_simp
  have e4 : 8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) / (1 / 2 ^ n) =
      8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) * 2 ^ n := by field_simp
  rw [e1, e2, e3, e4] at h
  exact h

/-- The low-frequency constant `A₀ = e⁹ √(10π) / 4`. -/
def rwA0 : ℝ := Real.exp 9 * Real.sqrt (10 * Real.pi) / 4

/-- The high-frequency constant `B₀ = e⁹ √(40960 π³) / (2π)`. -/
def rwB0 : ℝ := Real.exp 9 * Real.sqrt (40960 * Real.pi ^ 3) / (2 * Real.pi)

theorem rwA0_pos : 0 < rwA0 := by unfold rwA0; positivity
theorem rwB0_pos : 0 < rwB0 := by unfold rwB0; positivity

/-- **Proposition 2.6 at level `j`** with `K = 1` and Gaussian width `S 2^{-j}`, `S ≥ 1`. -/
theorem rw_high_low_j {j D : ℕ} {S : ℝ} (hS : 1 ≤ S) {U : Finset (ℤ × ℤ)}
    (hU : ∀ u ∈ U, 0 ≤ u.1 ∧ u.1 ≤ 2 ^ j) {w : ℤ × ℤ → ℝ} (hw : ∀ u, 0 ≤ w u)
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK j T) :
    ∑ u ∈ U, w u * ((Tset.filter (osNear j 1 u)).card : ℝ) ≤
      rwA0 / S * (∑ u ∈ U, w u * ((Tset.filter (osNear j D u)).card : ℝ) +
          Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * (∑ u ∈ U, w u) * Tset.card) +
        rwB0 * Real.sqrt (S * 2 ^ j * (∑ u ∈ U, w u ^ 2) * Tset.card) := by
  set δ : ℝ := 1 / 2 ^ j with hδ
  set ρ : ℝ := S / 2 ^ j with hρ
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hδ0 : 0 < δ := by positivity
  have hS0 : 0 < S := by linarith
  have hρ0 : 0 < ρ := by positivity
  have hρδ : ρ = S * δ := by rw [hρ, hδ]; ring
  have hδρ : δ ≤ ρ := by rw [hρδ]; nlinarith
  have h := rw_high_low_os_x (K := 1) (D := D) hρ0 hU hw hT
  set I1 := ∑ u ∈ U, w u * ((Tset.filter (osNear j 1 u)).card : ℝ)
  set ID := ∑ u ∈ U, w u * ((Tset.filter (osNear j D u)).card : ℝ)
  set W := ∑ u ∈ U, w u
  set W2 := ∑ u ∈ U, w u ^ 2
  have hID : 0 ≤ ID := sum_nonneg fun u _ => mul_nonneg (hw u) (Nat.cast_nonneg _)
  have hW : 0 ≤ W := sum_nonneg fun u _ => hw u
  have hW2 : 0 ≤ W2 := sum_nonneg fun u _ => sq_nonneg _
  have hTc : (0 : ℝ) ≤ Tset.card := Nat.cast_nonneg _
  set L : ℝ := 4 * Real.pi * 2 ^ j * Real.exp (-(5 + (((1 : ℕ) : ℝ) + 1) ^ 2)) with hL
  -- the first coefficient
  have hc1 : Real.pi / (δ ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2)) ≤
      Real.pi * Real.sqrt (10 * Real.pi) * 2 ^ j / S := by
    have hs : Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2)) ≤ Real.sqrt (10 * Real.pi) * ρ := by
      rw [show Real.sqrt (10 * Real.pi) * ρ = Real.sqrt (10 * Real.pi * ρ ^ 2) by
        rw [Real.sqrt_mul' _ (sq_nonneg ρ), Real.sqrt_sq hρ0.le]]
      apply Real.sqrt_le_sqrt
      have : δ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hδ0.le hδρ 2
      nlinarith [Real.pi_pos]
    have hq : Real.pi / (δ ^ 2 / 4 + ρ ^ 2) ≤ Real.pi / ρ ^ 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [sq_nonneg δ])
    calc Real.pi / (δ ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2))
        ≤ Real.pi / ρ ^ 2 * (Real.sqrt (10 * Real.pi) * ρ) :=
          mul_le_mul hq hs (Real.sqrt_nonneg _) (by positivity)
      _ = Real.pi * Real.sqrt (10 * Real.pi) / ρ := by field_simp
      _ = _ := by rw [hρ]; field_simp
  -- the tail exponent
  have hexp : Real.exp (-((D : ℝ) * δ) ^ 2 / (4 * (δ ^ 2 + 4 * ρ ^ 2))) ≤
      Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) := by
    apply Real.exp_le_exp.mpr
    rw [hρδ, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hD2 : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg _
    have : (D : ℝ) ^ 2 * (4 * (δ ^ 2 + 4 * (S * δ) ^ 2)) ≤ (D * δ) ^ 2 * (20 * S ^ 2) := by
      have hS2 : 1 ≤ S ^ 2 := by nlinarith
      have : 4 * (δ ^ 2 + 4 * (S * δ) ^ 2) ≤ δ ^ 2 * (20 * S ^ 2) := by nlinarith [sq_nonneg δ]
      calc (D : ℝ) ^ 2 * (4 * (δ ^ 2 + 4 * (S * δ) ^ 2)) ≤ (D : ℝ) ^ 2 * (δ ^ 2 * (20 * S ^ 2)) :=
            mul_le_mul_of_nonneg_left this hD2
        _ = _ := by ring
    exact this
  -- the high-frequency term
  have hhigh : 2 * Real.sqrt (32 * Real.pi * 4 ^ j * W2) *
      Real.sqrt (8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ j)) * 2 ^ j * Tset.card) ≤
      2 * 2 ^ j * Real.sqrt (40960 * Real.pi ^ 3) * Real.sqrt (S * 2 ^ j * W2 * Tset.card) := by
    have hρj : ρ * 2 ^ j = S := by rw [hρ]; field_simp
    rw [hρj, mul_assoc 2 (Real.sqrt _), ← Real.sqrt_mul (by positivity)]
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hle : 32 * Real.pi * 4 ^ j * W2 * (8 * Real.pi ^ 2 * (40 + 120 * S) * 2 ^ j * Tset.card) ≤
        (2 ^ j) ^ 2 * (40960 * Real.pi ^ 3) * (S * 2 ^ j * W2 * Tset.card) := by
      rw [h4]
      have hS' : 40 + 120 * S ≤ 160 * S := by linarith
      have hX : 0 ≤ 32 * Real.pi * (2 ^ j) ^ 2 * W2 * (8 * Real.pi ^ 2) * 2 ^ j * Tset.card := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hS' hX]
    calc 2 * Real.sqrt (32 * Real.pi * 4 ^ j * W2 *
          (8 * Real.pi ^ 2 * (40 + 120 * S) * 2 ^ j * Tset.card))
        ≤ 2 * Real.sqrt ((2 ^ j) ^ 2 * (40960 * Real.pi ^ 3) * (S * 2 ^ j * W2 * Tset.card)) := by
          gcongr
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]
          ring
  have hL0 : 0 < L := by rw [hL]; positivity
  have hE : Real.exp (-(5 + (((1 : ℕ) : ℝ) + 1) ^ 2)) = (Real.exp 9)⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  have hLA : L * (rwA0 / S) = Real.pi * Real.sqrt (10 * Real.pi) * 2 ^ j / S := by
    rw [hL, rwA0, hE]
    field_simp
  have hLB : L * rwB0 = 2 * 2 ^ j * Real.sqrt (40960 * Real.pi ^ 3) := by
    rw [hL, rwB0, hE]
    field_simp
    ring
  have hmain : L * I1 ≤ L * (rwA0 / S * (ID + Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * W * Tset.card) +
      rwB0 * Real.sqrt (S * 2 ^ j * W2 * Tset.card)) := by
    have hX : 0 ≤ ID + Real.exp (-((D : ℝ) * δ) ^ 2 / (4 * (δ ^ 2 + 4 * ρ ^ 2))) * W * Tset.card := by
      positivity
    calc L * I1 ≤ _ := h
      _ ≤ Real.pi * Real.sqrt (10 * Real.pi) * 2 ^ j / S *
            (ID + Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * W * Tset.card) +
          2 * 2 ^ j * Real.sqrt (40960 * Real.pi ^ 3) * Real.sqrt (S * 2 ^ j * W2 * Tset.card) := by
          refine add_le_add (mul_le_mul hc1 ?_ hX (by positivity)) hhigh
          gcongr
      _ = _ := by
          linear_combination (-(ID + Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * W * Tset.card)) * hLA +
            (-Real.sqrt (S * 2 ^ j * W2 * Tset.card)) * hLB
  exact le_of_mul_le_mul_left hmain hL0

/-! ### Summing over the fat tubes -/

variable {ι : Type*}

/-- The tubelet cells of a fat tube: columns `[0, 2^j)`, rows `[0, 2·2^j]`. -/
def rwU (j : ℕ) : Finset (ℤ × ℤ) := Ico (0 : ℤ) (2 ^ j) ×ˢ Icc (0 : ℤ) (2 * 2 ^ j)

/-- The weighted count of tubelets of the fat tube of `T` whose cells are `K`-near `T̂`. -/
def rwF (m n j K : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (T : ℤ × ℤ) : ℝ :=
  ∑ u ∈ rwU j, rwW m n j b P pos (rwFat n j T) u * (if osNear j K u (rwHat j T) then 1 else 0)

theorem card_rwU_le (j : ℕ) : ((rwU j).card : ℝ) ≤ 3 * 4 ^ j := by
  unfold rwU
  rw [card_product, Int.card_Ico, Int.card_Icc]
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have e1 : ((2 : ℤ) ^ j - 0).toNat = 2 ^ j := by
    rw [sub_zero]; exact_mod_cast Int.toNat_natCast (2 ^ j)
  have e2 : ((2 : ℤ) * 2 ^ j + 1 - 0).toNat = 2 * 2 ^ j + 1 := by
    rw [sub_zero]; exact_mod_cast Int.toNat_natCast (2 * 2 ^ j + 1)
  rw [e1, e2, h4]
  push_cast
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-- A tubelet weight is at most `|D_Δ(P)|`. -/
theorem rwW_le [DecidableEq ι] {m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (b : ℝ) (P : Finset ι)
    (pos : ι → ℤ × ℤ) (B u : ℤ × ℤ) :
    rwW m n j b P pos B u ≤ (rwD m n P pos).card := by
  classical
  have hg : ∀ Q τ, rwG m n j b P pos Q τ ≤ ((rwD m n (P.filter fun i => osAnc j n (pos i) = Q)
      pos).card : ℝ) := by
    intro Q τ
    unfold rwG
    have : rwNQ m n j b P pos Q τ ≤ (rwD m n (P.filter fun i => osAnc j n (pos i) = Q) pos).card :=
      card_filter_le _ _
    split_ifs
    · exact_mod_cast this
    · positivity
  have hsub : ∀ Q, rwD m n (P.filter fun i => osAnc j n (pos i) = Q) pos ⊆
      (rwD m n P pos).filter (fun Q' => osAnc j m Q' = Q) := by
    intro Q Q' hQ'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ'
    obtain ⟨hiP, hiQ⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ hiP, by rw [osAnc_comp hjm hmn, hiQ]⟩
  calc rwW m n j b P pos B u
      ≤ ∑ Q ∈ rwD j n P pos, rwG m n j b P pos Q (B, u) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun Q _ _ => rwG_nonneg _ _ _ _ _ _ _ _
    _ ≤ ∑ Q ∈ rwD j n P pos, (((rwD m n P pos).filter (fun Q' => osAnc j m Q' = Q)).card : ℝ) :=
        sum_le_sum fun Q _ => (hg Q _).trans (by exact_mod_cast card_le_card (hsub Q))
    _ = (rwD m n P pos).card := by
        rw [card_eq_sum_card_fiberwise (f := osAnc j m) (t := rwD j n P pos)]
        · push_cast; rfl
        · intro Q' hQ'
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ'
          rw [osAnc_comp hjm hmn]; exact mem_image_of_mem _ hi

/-- Regrouping the tubes by fat tubes. -/
theorem sum_rwF_eq {m n j K : ℕ} (hjn : j ≤ n) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ)
    (Tset : Finset (ℤ × ℤ)) :
    ∑ T ∈ Tset, rwF m n j K b P pos T =
      ∑ B ∈ Tset.image (rwFat n j), ∑ u ∈ rwU j, rwW m n j b P pos B u *
        ((((Tset.filter fun T => rwFat n j T = B).image (rwHat j)).filter (osNear j K u)).card : ℝ) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := rwFat n j) (t := Tset.image (rwFat n j))
    (fun T hT => mem_image_of_mem _ hT)]
  refine sum_congr rfl fun B _ => ?_
  unfold rwF
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hcard : ((((Tset.filter fun T => rwFat n j T = B).image (rwHat j)).filter
      (osNear j K u)).card : ℝ) = ∑ T ∈ Tset.filter (fun T => rwFat n j T = B),
        (if osNear j K u (rwHat j T) then (1 : ℝ) else 0) := by
    rw [filter_image, card_image_of_injOn, ← sum_boole]
    all_goals intro T hT T' hT' h
    obtain ⟨h0, -⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨h0', -⟩ := mem_filter.mp (mem_coe.mp hT')
    obtain ⟨-, h1⟩ := mem_filter.mp h0
    obtain ⟨-, h1'⟩ := mem_filter.mp h0'
    exact rwHat_injOn hjn (h1.trans h1'.symm) h
  rw [hcard, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [(mem_filter.mp hT).2]

/-- The fibres of the fat-tube map partition `Tset`. -/
theorem sum_card_fat_eq {n j : ℕ} (hjn : j ≤ n) (Tset : Finset (ℤ × ℤ)) :
    ∑ B ∈ Tset.image (rwFat n j), (((Tset.filter fun T => rwFat n j T = B).image (rwHat j)).card : ℝ) =
      Tset.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := rwFat n j) (t := Tset.image (rwFat n j))
    (fun T hT => mem_image_of_mem _ hT)]
  push_cast
  refine sum_congr rfl fun B _ => ?_
  rw [card_image_of_injOn]
  intro T hT T' hT' h
  exact rwHat_injOn hjn ((mem_filter.mp (mem_coe.mp hT)).2.trans (mem_filter.mp (mem_coe.mp hT')).2.symm) h

/-- The tubelets of `T` in its columns are `1`-near `T̂`. -/
theorem sum_col_le_rwF {m n j : ℕ} (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (T : ℤ × ℤ) :
    ∑ x ∈ Ico (0 : ℤ) (2 ^ j), rwW m n j b P pos (rwFat n j T) (x, rwYT j T x) ≤
      rwF m n j 1 b P pos T := by
  classical
  unfold rwF
  rw [← sum_image (f := fun u => rwW m n j b P pos (rwFat n j T) u) (g := fun x => (x, rwYT j T x))
    (fun x _ x' _ h => (Prod.mk.inj h).1)]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (Ico (0 : ℤ) (2 ^ j)).image (fun x => (x, rwYT j T x)) ⊆
      (rwU j).filter fun u => osNear j 1 u (rwHat j T) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx0, hx1⟩ := mem_Ico.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, ?_⟩, osNear_rwYT j T x⟩
    have he0 : (0 : ℤ) < 2 ^ j := by positivity
    obtain ⟨h1, h2, h3, h4⟩ := rwHat_bounds j T
    set A := (rwHat j T).1 * x + (rwHat j T).2 * 2 ^ j
    have hA0 : 0 ≤ A := by positivity
    have hA : A < 2 * 2 ^ j * 2 ^ j := by
      have : (rwHat j T).1 * x < 2 ^ j * 2 ^ j := by nlinarith
      nlinarith
    have hlo := Int.ediv_nonneg hA0 he0.le
    have hhi := Int.ediv_mul_le A he0.ne'
    have hy : rwYT j T x = A / 2 ^ j := rfl
    refine mem_Icc.mpr ⟨by rw [hy]; exact hlo, ?_⟩
    rw [hy]; nlinarith
  exact sum_le_sum_of_subset_of_nonneg this fun u _ _ => rwW_nonneg _ _ _ _ _ _ _ _

/-- **Step 4, the dichotomy.** Summing `rw51_incidence` over `T` and applying `rw_high_low_j` on every fat tube:
either the low-frequency incidences carry `a|T|/4`, or the high-frequency term carries `a|T|/8`. -/
theorem rw51_dichotomy [DecidableEq ι] {μ m n j D : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) (hjn : j + 4 ≤ n)
    {P : Finset ι} {pos : ι → ℤ × ℤ} (hPu : ∀ i ∈ P, OSUnitCell n (pos i))
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T)
    (h1 : ∀ T ∈ Tset, RWItem1 μ j n P pos T) {a b : ℝ} (ha : 2 ≤ a) (hb : 0 < b)
    (hscale : 2 * 2 ^ μ * (rwD j n P pos).card < a * 2 ^ j)
    (hN : ∀ T ∈ Tset, a ≤ rwNcount m n b P pos (fun i => osNear n 6 (pos i) T)) {S : ℝ}
    (hS : 1 ≤ S) (htail : rwA0 / S * Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * (3 * 4 ^ j * 4 ^ m) ≤ 1 / 4) :
    a * Tset.card / 4 ≤ rwA0 / S * ∑ T ∈ Tset, rwF m n j D b P pos T ∨
      a * Tset.card / 8 ≤ rwB0 * Real.sqrt (S * 2 ^ j *
        (∑ B ∈ Tset.image (rwFat n j), ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2) * Tset.card) := by
  classical
  set Fat := Tset.image (rwFat n j) with hFat
  set H : ℤ × ℤ → Finset (ℤ × ℤ) := fun B => (Tset.filter fun T => rwFat n j T = B).image (rwHat j)
    with hH
  set wB : ℤ × ℤ → ℤ × ℤ → ℝ := fun B u => rwW m n j b P pos B u with hwB
  have hw0 : ∀ B u, 0 ≤ wB B u := fun B u => rwW_nonneg _ _ _ _ _ _ _ _
  set X : ℤ × ℤ → ℝ := fun B => ∑ u ∈ rwU j, wB B u ^ 2 with hX
  -- the incidence lower bound, summed
  have hlow : a / 2 * Tset.card ≤ ∑ T ∈ Tset, rwF m n j 1 b P pos T := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun T hTm =>
      (rw51_incidence hjm hmn hjn hPu (hT T hTm) (h1 T hTm) hb hscale (hN T hTm)).le.trans
        (sum_col_le_rwF b P pos T)
  rw [sum_rwF_eq (by omega)] at hlow
  -- high–low on each fat tube
  have hfat : ∀ B ∈ Fat, ∑ u ∈ rwU j, wB B u * ((H B).filter (osNear j 1 u)).card ≤
      rwA0 / S * (∑ u ∈ rwU j, wB B u * ((H B).filter (osNear j D u)).card +
        Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) * (∑ u ∈ rwU j, wB B u) * (H B).card) +
      rwB0 * Real.sqrt (S * 2 ^ j * X B * (H B).card) := by
    intro B _
    refine rw_high_low_j hS (fun u hu => ?_) (hw0 B) (fun T hTm => ?_)
    · obtain ⟨hx, -⟩ := mem_product.mp hu
      obtain ⟨h0, h1'⟩ := mem_Ico.mp hx
      exact ⟨h0, h1'.le⟩
    · obtain ⟨T', -, rfl⟩ := mem_image.mp hTm
      exact rwHat_slope j T'
  have hsum := sum_le_sum hfat
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  rw [sum_add_distrib] at hsum
  -- the tail
  have hWB : ∀ B, ∑ u ∈ rwU j, wB B u ≤ 3 * 4 ^ j * 4 ^ m := by
    intro B
    have hD : ((rwD m n P pos).card : ℝ) ≤ 4 ^ m := by exact_mod_cast rwD_card_le_four_pow hmn hPu
    calc ∑ u ∈ rwU j, wB B u ≤ ∑ _u ∈ rwU j, (4 : ℝ) ^ m :=
          sum_le_sum fun u _ => (rwW_le hjm hmn b P pos B u).trans hD
      _ = (rwU j).card * 4 ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * 4 ^ j * 4 ^ m := mul_le_mul_of_nonneg_right (card_rwU_le j) (by positivity)
  have hcardH := sum_card_fat_eq (by omega : j ≤ n) Tset
  set E := Real.exp (-(D : ℝ) ^ 2 / (20 * S ^ 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have htail' : rwA0 / S * ∑ B ∈ Fat, E * (∑ u ∈ rwU j, wB B u) * (H B).card ≤ Tset.card / 4 := by
    calc rwA0 / S * ∑ B ∈ Fat, E * (∑ u ∈ rwU j, wB B u) * (H B).card
        ≤ rwA0 / S * ∑ B ∈ Fat, E * (3 * 4 ^ j * 4 ^ m) * (H B).card := by
          gcongr with B _
          · exact div_nonneg rwA0_pos.le (by linarith)
          · exact hWB B
      _ = (rwA0 / S * E * (3 * 4 ^ j * 4 ^ m)) * ∑ B ∈ Fat, ((H B).card : ℝ) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun B _ => by ring
      _ ≤ 1 / 4 * Tset.card := by rw [hcardH]; exact mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Cauchy–Schwarz for the high-frequency term
  have hCS : ∑ B ∈ Fat, Real.sqrt (S * 2 ^ j * X B * (H B).card) ≤
      Real.sqrt (S * 2 ^ j * (∑ B ∈ Fat, X B) * Tset.card) := by
    have hX0 : ∀ B, 0 ≤ X B := fun B => sum_nonneg fun u _ => sq_nonneg _
    have hS0 : 0 ≤ S * 2 ^ j := by positivity
    calc ∑ B ∈ Fat, Real.sqrt (S * 2 ^ j * X B * (H B).card)
        = Real.sqrt (S * 2 ^ j) * ∑ B ∈ Fat, Real.sqrt (X B) * Real.sqrt ((H B).card) := by
          rw [mul_sum]; refine sum_congr rfl fun B _ => ?_
          rw [mul_assoc, Real.sqrt_mul hS0, Real.sqrt_mul (hX0 B)]
      _ ≤ Real.sqrt (S * 2 ^ j) * (Real.sqrt (∑ B ∈ Fat, X B) *
            Real.sqrt (∑ B ∈ Fat, ((H B).card : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Fat hX0 fun B => Nat.cast_nonneg _)
            (Real.sqrt_nonneg _)
      _ = _ := by
          rw [hcardH, mul_assoc, ← Real.sqrt_mul (sum_nonneg fun B _ => hX0 B),
            ← Real.sqrt_mul hS0]
  have hlowD : ∑ B ∈ Fat, ∑ u ∈ rwU j, wB B u * ((H B).filter (osNear j D u)).card =
      ∑ T ∈ Tset, rwF m n j D b P pos T := (sum_rwF_eq (by omega) b P pos Tset).symm
  rw [hlowD] at hsum
  have hfin : a / 2 * Tset.card ≤ rwA0 / S * ∑ T ∈ Tset, rwF m n j D b P pos T + Tset.card / 4 +
      rwB0 * Real.sqrt (S * 2 ^ j * (∑ B ∈ Fat, X B) * Tset.card) := by
    have hB0 := rwB0_pos
    have := mul_le_mul_of_nonneg_left hCS hB0.le
    have hlow' : a / 2 * Tset.card ≤
        ∑ B ∈ Fat, ∑ u ∈ rwU j, wB B u * ((H B).filter (osNear j 1 u)).card := hlow
    rw [mul_add] at hsum
    linarith
  have hT4 : (Tset.card : ℝ) / 4 ≤ a * Tset.card / 8 := by
    have : (0 : ℝ) ≤ Tset.card := Nat.cast_nonneg _
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  linarith

end

end Kolmogorov.PointToSet
