/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaAdditive
import Mathlib.Algebra.BigOperators.Fin

/-!
# Plünnecke–Ruzsa with several summands at scale δ

O'Regan–Shmerkin–Wang (arXiv:2511.21656), Proposition 2.2, in the form in which the paper uses it
(Proposition 4.1 and Theorem 1.2): one expansion bound `α` for all summands. If
`|X + Yᵢ|_δ ≤ α |X|_δ` for `i < k`, then `|Y₁ + ⋯ + Y_k|_δ ≤ (k+1)(2kα)^k |X|_δ`.

The finite inequality comes from Mathlib's Plünnecke–Ruzsa inequality applied to the union of the
summands; the δ-version transfers it through the integer cells of `DeltaAdditive`.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Pointwise

section Finite

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem finset_sum_fin_subset_nsmul {k : ℕ} (Y : Fin k → Finset G) (B : Finset G)
    (hY : ∀ i, Y i ⊆ B) : ∑ i, Y i ⊆ k • B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, succ_nsmul']
    exact add_subset_add (hY 0) (ih _ fun i => hY i.succ)

theorem card_add_biUnion_le {k : ℕ} (X : Finset G) (Y : Fin k → Finset G) :
    #(X + univ.biUnion Y) ≤ ∑ i, #(X + Y i) := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 hy
  exact mem_biUnion.2 ⟨i, mem_univ _, add_mem_add hx hi⟩

/-- **Plünnecke–Ruzsa with distinct summands, uniform form.** If `|X + Yᵢ| ≤ a` for every
`i < k`, then `|Y₀ + ⋯ + Y_{k-1}| · |X|^k ≤ (ka)^k |X|`. -/
theorem card_sum_mul_pow_le {k : ℕ} {X : Finset G} (hX : X.Nonempty)
    (Y : Fin k → Finset G) {a : ℕ} (h : ∀ i, #(X + Y i) ≤ a) :
    #(∑ i, Y i) * #X ^ k ≤ (k * a) ^ k * #X := by
  set B := univ.biUnion Y
  have hXpos : (0 : ℚ≥0) < #X := by exact_mod_cast hX.card_pos
  have hB : #(X + B) ≤ k * a :=
    (card_add_biUnion_le X Y).trans ((sum_le_sum fun i _ => h i).trans (by simp))
  have hsub : (#(∑ i, Y i) : ℚ≥0) ≤ #(k • B) := by
    exact_mod_cast card_le_card
      (finset_sum_fin_subset_nsmul Y B fun i => subset_biUnion_of_mem Y (mem_univ i))
  have hP : (#(∑ i, Y i) : ℚ≥0) ≤ (#(X + B) / #X : ℚ≥0) ^ k * #X :=
    hsub.trans (pluennecke_ruzsa_inequality_nsmul_add hX B k)
  have : (#(∑ i, Y i) : ℚ≥0) * #X ^ k ≤ ((k * a : ℕ) : ℚ≥0) ^ k * #X := by
    calc (#(∑ i, Y i) : ℚ≥0) * #X ^ k ≤ (#(X + B) / #X : ℚ≥0) ^ k * #X * #X ^ k := by gcongr
      _ = (#(X + B) : ℚ≥0) ^ k * #X := by
        rw [div_pow]; field_simp
      _ ≤ ((k * a : ℕ) : ℚ≥0) ^ k * #X := by gcongr
  exact_mod_cast this

end Finite

/-! ### Transfer to scale δ -/

variable {δ : ℝ}

/-- The cell of a `k`-fold sum is the sum of the cells plus a shift in `[0, k]`. -/
theorem floor_sum_mem {k : ℕ} (Y : Fin k → Set ℝ) {T : Fin k → Finset ℤ}
    (hT : ∀ i, ∀ y ∈ Y i, ⌊y / δ⌋ ∈ T i) :
    ∀ a ∈ ∑ i, Y i, ∃ s ∈ ∑ i, T i, ∃ j : ℕ, j ≤ k ∧ ⌊a / δ⌋ = s + j := by
  induction k with
  | zero =>
    intro a ha
    simp only [univ_eq_empty, sum_empty, Set.mem_zero] at ha
    subst ha
    exact ⟨0, by simp, 0, le_rfl, by simp⟩
  | succ k ih =>
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    obtain ⟨y, hy, b, hb, rfl⟩ := Set.mem_add.1 ha
    obtain ⟨s, hs, j, hj, hb'⟩ := ih (fun i => Y i.succ) (fun i => hT i.succ) b hb
    have hy' := hT 0 y hy
    refine ⟨⌊y / δ⌋ + s, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]; exact add_mem_add hy' hs
    rcases floor_div_add_mem δ y b with h | h
    · exact ⟨j, by omega, by rw [h, hb']; ring⟩
    · exact ⟨j + 1, by omega, by rw [h, hb']; push_cast; ring⟩

theorem ncard_le_of_subset_shifts {S : Set ℤ} (T : Finset ℤ) (k : ℕ)
    (h : ∀ a ∈ S, ∃ s ∈ T, ∃ j : ℕ, j ≤ k ∧ a = s + j) : S.ncard ≤ (k + 1) * #T := by
  have hsub : S ⊆ ↑((range (k + 1)).biUnion fun j => T.image fun s => s + (j : ℤ)) := by
    intro a ha
    obtain ⟨s, hs, j, hj, rfl⟩ := h a ha
    simp only [coe_biUnion, coe_range, Set.mem_Iio, coe_image, Set.mem_iUnion, Set.mem_image,
      mem_coe]
    exact ⟨j, by omega, s, hs, rfl⟩
  calc S.ncard ≤ #((range (k + 1)).biUnion fun j => T.image fun s => s + (j : ℤ)) := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ ∑ j ∈ range (k + 1), #(T.image fun s => s + (j : ℤ)) := card_biUnion_le
    _ ≤ ∑ _j ∈ range (k + 1), #T := sum_le_sum fun j _ => card_image_le
    _ = (k + 1) * #T := by simp

/-- **O'Regan–Shmerkin–Wang, Proposition 2.2** (uniform form, at scale δ). If `X` is nonempty,
all sets are bounded, and `|X + Yᵢ|_δ ≤ α |X|_δ` for each `i < k`, then
`|Y₀ + ⋯ + Y_{k−1}|_δ ≤ (k+1) (2kα)^k |X|_δ`. -/
theorem deltaCount_sum_le (hδ : 0 < δ) {k : ℕ} {X : Set ℝ} (hX : Bornology.IsBounded X)
    (hXne : X.Nonempty) (Y : Fin k → Set ℝ) (hY : ∀ i, Bornology.IsBounded (Y i)) {α : ℝ}
    (hα : 0 ≤ α) (h : ∀ i, (deltaCount δ (X + Y i) : ℝ) ≤ α * deltaCount δ X) :
    (deltaCount δ (∑ i, Y i) : ℝ) ≤ (k + 1) * (2 * k * α) ^ k * deltaCount δ X := by
  have fX := deltaCells_finite_of_bounded hδ hX
  have fY := fun i => deltaCells_finite_of_bounded hδ (hY i)
  set Xf := fX.toFinset
  set T : Fin k → Finset ℤ := fun i => (fY i).toFinset
  have hXf : Xf.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨⌊x / δ⌋, fX.mem_toFinset.2 ⟨x, hx, rfl⟩⟩
  have hcX : (#Xf : ℝ) = deltaCount δ X := by
    simp [Xf, deltaCount, Set.ncard_eq_toFinset_card _ fX]
  have hXpos : (0 : ℝ) < #Xf := by exact_mod_cast hXf.card_pos
  -- step 1: expansion of the cell sets
  have hexp : ∀ i, (#(Xf + T i) : ℝ) ≤ 2 * α * #Xf := by
    intro i
    have hfin := deltaCells_add_finite fX (fY i)
    have e1 : #(Xf + T i) = (deltaCells δ X + deltaCells δ (Y i)).ncard :=
      (ncard_add_eq_card fX (fY i)).symm
    have e2 := ncard_add_deltaCells_le (δ := δ) (A := X) (B := Y i) hfin
    rw [e1, hcX]
    calc ((deltaCells δ X + deltaCells δ (Y i)).ncard : ℝ) ≤
          ((2 * deltaCount δ (X + Y i) : ℕ) : ℝ) := by exact_mod_cast e2
      _ ≤ 2 * α * deltaCount δ X := by push_cast; nlinarith [h i]
  set a := ⌊2 * α * #Xf⌋₊
  have ha : ∀ i, #(Xf + T i) ≤ a := fun i => Nat.le_floor (hexp i)
  have hab : (a : ℝ) ≤ 2 * α * #Xf := Nat.floor_le (by positivity)
  -- step 2: the finite inequality
  have h2 := card_sum_mul_pow_le hXf T ha
  have hST : (#(∑ i, T i) : ℝ) ≤ (2 * k * α) ^ k * #Xf := by
    have h2' : (#(∑ i, T i) : ℝ) * (#Xf : ℝ) ^ k ≤ ((k : ℝ) * a) ^ k * #Xf := by exact_mod_cast h2
    have h3 : ((k : ℝ) * a) ^ k ≤ (2 * k * α) ^ k * (#Xf : ℝ) ^ k := by
      rw [← mul_pow]; gcongr ?_ ^ _
      have := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have h4 := h2'.trans (mul_le_mul_of_nonneg_right h3 hXpos.le)
    have hpow : 0 < (#Xf : ℝ) ^ k := pow_pos hXpos k
    nlinarith
  -- step 3: cells of the sum
  have hcells := floor_sum_mem (δ := δ) Y (T := T)
    (fun i y hy => (fY i).mem_toFinset.2 ⟨y, hy, rfl⟩)
  have h3 : deltaCount δ (∑ i, Y i) ≤ (k + 1) * #(∑ i, T i) := by
    refine ncard_le_of_subset_shifts _ k ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hcells a ha
  calc (deltaCount δ (∑ i, Y i) : ℝ) ≤ ((k + 1) * #(∑ i, T i) : ℕ) := by exact_mod_cast h3
    _ ≤ (k + 1) * ((2 * k * α) ^ k * #Xf) := by push_cast; gcongr
    _ = (k + 1) * (2 * k * α) ^ k * deltaCount δ X := by rw [hcX]; ring

end Kolmogorov.PointToSet
