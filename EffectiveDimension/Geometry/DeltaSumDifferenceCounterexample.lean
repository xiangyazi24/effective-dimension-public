/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaAdditive
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Asymmetric sum and difference counts

O'Regan–Shmerkin–Wang, Corollary 2.4: the square of the size of the
second set cannot serve as denominator. Use base-seven words on the
digits 0, 1, 3, and enlarge the second set by an interval and translates
of the word set.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Pointwise

private def words (D : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => ((words D n) ×ˢ D).image fun p => 7 * p.1 + p.2

private theorem mem_words_succ {D : Finset ℤ} {n : ℕ} {z : ℤ} :
    z ∈ words D (n+1) ↔ ∃ a ∈ words D n, ∃ b ∈ D, 7*a+b=z := by
  simp only [words, mem_image, mem_product]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, h⟩
    exact ⟨a,ha,b,hb,h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨(a,b),⟨ha,hb⟩,h⟩

private theorem words_add_subset (D : Finset ℤ) (n : ℕ) :
    words D n + words D n ⊆ words (D+D) n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_words_succ.mp ha
    obtain ⟨y,hy,v,hv,rfl⟩ := mem_words_succ.mp hb
    exact mem_words_succ.mpr
      ⟨x+y, ih (add_mem_add hx hy), u+v, add_mem_add hu hv, by ring⟩

private theorem words_sub_subset (D : Finset ℤ) (n : ℕ) :
    words (D-D) n ⊆ words D n - words D n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_words_succ.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp (ih ha)
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
    exact mem_sub.mpr ⟨7*x+u, mem_words_succ.mpr ⟨x,hx,u,hu,rfl⟩,
      7*y+v, mem_words_succ.mpr ⟨y,hy,v,hv,rfl⟩, by ring⟩

private theorem words_card_le (D : Finset ℤ) (n : ℕ) :
    (words D n).card ≤ D.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, pow_succ]
    exact card_image_le.trans (by rw [card_product]; gcongr)

private theorem words_card_eq (D : Finset ℤ)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a-b < 7) (n : ℕ) :
    (words D n).card = D.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, card_image_of_injOn, card_product, ih, pow_succ]
    intro p hp q hq he
    have hp' := (mem_product.mp hp).2
    have hq' := (mem_product.mp hq).2
    have h₁ := hD p.2 hp' q.2 hq'
    have h₂ := hD q.2 hq' p.2 hp'
    change 7*p.1+p.2 = 7*q.1+q.2 at he
    have h : p.1 = q.1 := by omega
    exact Prod.ext h (by omega)

private def digits : Finset ℤ := {0,1,3}

private theorem digits_add_card : (digits + digits).card = 6 := by
  have h : digits + digits = {0,1,2,3,4,6} := by
    ext z
    simp only [digits, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, 0, by simp, by norm_num⟩
      · exact ⟨0, by simp, 1, by simp, by norm_num⟩
      · exact ⟨1, by simp, 1, by simp, by norm_num⟩
      · exact ⟨0, by simp, 3, by simp, by norm_num⟩
      · exact ⟨1, by simp, 3, by simp, by norm_num⟩
      · exact ⟨3, by simp, 3, by simp, by norm_num⟩
  rw [h]
  decide

private theorem digits_sub_eq : digits - digits = Icc (-3 : ℤ) 3 := by
  ext z
  simp only [digits, mem_sub, mem_insert, mem_singleton, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
  · rintro ⟨hl,hu⟩
    have hz : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 3, by simp, by norm_num⟩
    · exact ⟨1, by simp, 3, by simp, by norm_num⟩
    · exact ⟨0, by simp, 1, by simp, by norm_num⟩
    · exact ⟨0, by simp, 0, by simp, by norm_num⟩
    · exact ⟨1, by simp, 0, by simp, by norm_num⟩
    · exact ⟨3, by simp, 1, by simp, by norm_num⟩
    · exact ⟨3, by simp, 0, by simp, by norm_num⟩

private theorem words_bounds (D : Finset ℤ)
    (hD : ∀ d ∈ D, -3 ≤ d ∧ d ≤ 3) (n : ℕ) :
    ∀ z ∈ words D n, -(7:ℤ)^n < 2*z ∧ 2*z < (7:ℤ)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_words_succ.mp hz
    have := ih a ha
    have := hD b hb
    rw [pow_succ]
    omega

private theorem words_nonneg (n : ℕ) : ∀ z ∈ words digits n, 0 ≤ z := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_words_succ.mp hz
    have ha' := ih a ha
    simp only [digits, mem_insert, mem_singleton] at hb
    omega

private def translates (m : ℕ) (S : Finset ℤ) : Finset ℤ :=
  ((Ico (0:ℤ) (m:ℤ)) ×ˢ S).image fun p => p.2 - p.1*(m:ℤ)

private theorem translates_card_le (m : ℕ) (S : Finset ℤ) :
    (translates m S).card ≤ m*S.card := by
  unfold translates
  exact card_image_le.trans (by rw [card_product, Int.card_Ico]; simp)

private theorem translates_add_subset (m : ℕ) (S T : Finset ℤ) :
    S + translates m T ⊆ translates m (S+T) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨hi,ht⟩ := mem_product.mp hp
  exact mem_image.mpr ⟨(p.1,a+p.2),mem_product.mpr ⟨hi,add_mem_add ha ht⟩,by ring⟩

private theorem card_difference_translates (n : ℕ) :
    (7:ℕ)^n * (7:ℕ)^n ≤
      (words digits n - translates (7^n) (words digits n)).card := by
  let m : ℕ := 7^n
  let D := words (digits-digits) n
  let F := ((Ico (0:ℤ) (m:ℤ)) ×ˢ D).image fun p => p.2+p.1*(m:ℤ)
  have hD : D.card = m := by
    dsimp [D,m]
    rw [digits_sub_eq, words_card_eq, Int.card_Icc]
    · norm_num
    · intro a ha b hb
      simp only [mem_Icc] at ha hb
      omega
  have hb : ∀ z ∈ D, -(m:ℤ) < 2*z ∧ 2*z < (m:ℤ) := by
    intro z hz
    have hh := words_bounds (digits-digits) (by
      rw [digits_sub_eq]
      exact fun _ h => mem_Icc.mp h) n z hz
    simpa [m] using hh
  have hF : F.card = m*m := by
    dsimp [F]
    rw [card_image_of_injOn, card_product, hD, Int.card_Ico]
    · simp
    · intro p hp q hq he
      have hp' := hb p.2 (mem_product.mp hp).2
      have hq' := hb q.2 (mem_product.mp hq).2
      have hm : (0:ℤ) < (m:ℤ) := by dsimp [m]; positivity
      have h : p.1=q.1 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · have hh : (p.1+1)*(m:ℤ) ≤ q.1*(m:ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) hm.le
          linarith
        · have hh : (q.1+1)*(m:ℤ) ≤ p.1*(m:ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) hm.le
          linarith
      exact Prod.ext h (by simpa [h] using he)
  have hsub : F ⊆ words digits n - translates m (words digits n) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hd⟩ := mem_product.mp hp
    obtain ⟨a,ha,b,hb',he⟩ := mem_sub.mp (words_sub_subset digits n hd)
    have ht : b-p.1*(m:ℤ) ∈ translates m (words digits n) :=
      mem_image.mpr ⟨(p.1,b),mem_product.mpr ⟨hi,hb'⟩,rfl⟩
    exact mem_sub.mpr ⟨a,ha,_,ht,by rw [← he]; ring⟩
  exact hF ▸ card_le_card hsub

private theorem int_count_counterexample (C : ℕ) :
    ∃ X Y : Finset ℤ, C*(X+Y).card^3 < (X-Y).card*Y.card^2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (27*(C:ℝ)) (by norm_num : (1:ℝ) < 7/6)
  have hg : 27*C*6^n < 7^n := by
    rw [div_pow, lt_div_iff₀ (by positivity)] at hn
    exact_mod_cast hn
  let m : ℕ := 7^n
  let L : ℕ := m*6^n
  let X := words digits n
  let Y := Ico (0:ℤ) (L:ℤ) ∪ translates m X
  have hm : 0 < m := by dsimp [m]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hmL : m ≤ L := by
    dsimp [L]
    have hpow : 0 < (6:ℕ)^n := by positivity
    have hp : 1 ≤ (6:ℕ)^n := by omega
    nlinarith
  have hY : L ≤ Y.card := by
    have h := card_le_card (subset_union_left : Ico (0:ℤ) (L:ℤ) ⊆ Y)
    rwa [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  have hX : ∀ z ∈ X, 0 ≤ z ∧ z < (m:ℤ) := by
    intro z hz
    have h := words_bounds digits (by
      intro d hd
      simp only [digits,mem_insert,mem_singleton] at hd
      omega) n z hz
    have hz' := words_nonneg n z hz
    have hm' : (0:ℤ) < (m:ℤ) := by exact_mod_cast hm
    have h' : 2*z < (m:ℤ) := by simpa [m] using h.2
    omega
  have hXX : (X+X).card ≤ 6^n :=
    (card_le_card (words_add_subset digits n)).trans (by
      simpa [digits_add_card] using words_card_le (digits+digits) n)
  have hXY : (X+Y).card ≤ 3*L := by
    have hs : X+Y ⊆ Ico (0:ℤ) ((L+m:ℕ):ℤ) ∪ translates m (X+X) := by
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      rcases mem_union.mp hb with hb | hb
      · apply mem_union.mpr
        left
        have ha' := hX a ha
        simp only [mem_Ico] at hb ⊢
        push_cast
        omega
      · exact mem_union.mpr (Or.inr (translates_add_subset m X X (add_mem_add ha hb)))
    calc (X+Y).card ≤ (Ico (0:ℤ) ((L+m:ℕ):ℤ) ∪ translates m (X+X)).card := card_le_card hs
      _ ≤ (Ico (0:ℤ) ((L+m:ℕ):ℤ)).card + (translates m (X+X)).card := card_union_le _ _
      _ ≤ L+m + m*(X+X).card := by rw [Int.card_Ico,sub_zero,Int.toNat_natCast]; gcongr; exact translates_card_le _ _
      _ ≤ L+m+L := by dsimp [L]; gcongr
      _ ≤ 3*L := by omega
  have hDiff : m*m ≤ (X-Y).card :=
    (card_difference_translates n).trans (card_le_card (sub_subset_sub (by rfl) subset_union_right))
  have hg' : 27*C*6^n < m := hg
  have hmain : C*(3*L)^3 < (m*m)*L^2 := by
    have hmul : (27*C*6^n)*m*L^2 < m*m*L^2 := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hg' hm) (by positivity)
    convert hmul using 1
    dsimp [L]
    ring
  exact ⟨X,Y, (by gcongr : C*(X+Y).card^3 ≤ C*(3*L)^3) |>.trans_lt
    (hmain.trans_le (by gcongr))⟩

private def realSet (S : Finset ℤ) : Set ℝ := (fun z : ℤ => (z:ℝ)) '' (S : Set ℤ)

private theorem realSet_count (S : Finset ℤ) :
    deltaCount 1 (realSet S) = S.card := by
  have h : deltaCells 1 (realSet S) = (S : Set ℤ) := by
    ext z
    simp [deltaCells, realSet]
  rw [deltaCount,h,Set.ncard_coe_finset]

private theorem realSet_add (S T : Finset ℤ) :
    realSet S + realSet T = realSet (S+T) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,add_mem_add ha hb,by push_cast; rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (show x ∈ S+T from hx)
    exact ⟨(a:ℝ),⟨a,ha,rfl⟩,(b:ℝ),⟨b,hb,rfl⟩,by push_cast; rfl⟩

private theorem realSet_sub (S T : Finset ℤ) :
    realSet S - realSet T = realSet (S-T) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a-b,sub_mem_sub ha hb,by push_cast; rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp (show x ∈ S-T from hx)
    exact ⟨(a:ℝ),⟨a,ha,rfl⟩,(b:ℝ),⟨b,hb,rfl⟩,by push_cast; rfl⟩

/-- O'Regan–Shmerkin–Wang, Corollary 2.4 is false as printed: no uniform
constant bounds the difference count times the square of the second count
by the cube of the sum count, even for bounded finite sets at scale one. -/
theorem osw_corollary24_printed_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ X Y : Set ℝ,
      X.Nonempty → Y.Nonempty → Bornology.IsBounded X → Bornology.IsBounded Y →
      (deltaCount δ (X-Y) : ℝ)*(deltaCount δ Y : ℝ)^2 ≤ C*(deltaCount δ (X+Y) : ℝ)^3 := by
  rintro ⟨C,-,hC⟩
  obtain ⟨N,hN⟩ := exists_nat_gt C
  obtain ⟨S,T,hST⟩ := int_count_counterexample N
  have hS : (realSet S).Finite := S.finite_toSet.image _
  have hT : (realSet T).Finite := T.finite_toSet.image _
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simp at hST
    · exact h
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · subst T
      simp at hST
    · exact h
  obtain ⟨s,hs⟩ := hSne
  obtain ⟨t,ht⟩ := hTne
  have h := hC 1 (by norm_num) le_rfl (realSet S) (realSet T)
    ⟨(s:ℝ),s,hs,rfl⟩ ⟨(t:ℝ),t,ht,rfl⟩ hS.isBounded hT.isBounded
  rw [realSet_add,realSet_sub,realSet_count,realSet_count,realSet_count] at h
  have hST' : (N:ℝ)*((S+T).card:ℝ)^3 < ((S-T).card:ℝ)*(T.card:ℝ)^2 := by
    exact_mod_cast hST
  exact (not_lt_of_ge h) ((mul_le_mul_of_nonneg_right hN.le (by positivity)).trans_lt hST')

end Kolmogorov.PointToSet
