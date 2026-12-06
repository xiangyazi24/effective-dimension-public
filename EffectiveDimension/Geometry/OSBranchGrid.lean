/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchDict

/-! A square grid with a prescribed initial and final interval of no branching,
for Orponen–Shmerkin, Proposition 8.1. -/

namespace Kolmogorov.PointToSet
noncomputable section
open Finset

/-- A square array of (2^d) points per side with integer spacing (2^h),
used in the counterexample to Orponen–Shmerkin, Proposition 8.1. -/
def osBranchGrid (d h : ℕ) : Finset (ℤ × ℤ) :=
  (Ico (0 : ℤ) (2^d) ×ˢ Ico (0 : ℤ) (2^d)).image
    (fun p => (p.1 * 2^h, p.2 * 2^h))

private theorem grid_scale_inj (h : ℕ) :
    Function.Injective (fun p : ℤ × ℤ => (p.1 * 2^h, p.2 * 2^h)) := by
  intro p q H
  have hpos : (0 : ℤ) < 2^h := by positivity
  have h1 := congrArg Prod.fst H
  have h2 := congrArg Prod.snd H
  simp only at h1 h2
  exact Prod.ext (by nlinarith) (by nlinarith)

private theorem grid_mem {d h : ℕ} {p : ℤ × ℤ} :
    p ∈ osBranchGrid d h ↔ ∃ u v : ℤ,
      0 ≤ u ∧ u < 2^d ∧ 0 ≤ v ∧ v < 2^d ∧ p = (u*2^h,v*2^h) := by
  simp only [osBranchGrid, mem_image, mem_product, mem_Ico]
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    exact ⟨u,v,hu.1,hu.2,hv.1,hv.2,rfl⟩
  · rintro ⟨u,v,hu,hU,hv,hV,rfl⟩
    exact ⟨(u,v), ⟨⟨hu,hU⟩,hv,hV⟩,rfl⟩

private theorem grid_zero (d h : ℕ) : (0,0) ∈ osBranchGrid d h := by
  exact grid_mem.mpr ⟨0,0,le_rfl,by positivity,le_rfl,by positivity,by simp⟩

private theorem grid_card (d h : ℕ) : (osBranchGrid d h).card = 4^d := by
  rw [osBranchGrid, card_image_of_injective _ (grid_scale_inj h), card_product,
    Int.card_Ico, sub_zero]
  have e : ((2 : ℤ)^d).toNat = 2^d := by
    rw [show (2 : ℤ)^d = ((2^d : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  rw [e, ← mul_pow]
  norm_num

private theorem grid_unit {A D M : ℕ} (h : A+D ≤ M) {p : ℤ × ℤ}
    (hp : p ∈ osBranchGrid D (M-(A+D))) : OSUnitCell M p := by
  obtain ⟨u,v,hu,hU,hv,hV,rfl⟩ := grid_mem.mp hp
  have hpos : (0 : ℤ) < 2^(M-(A+D)) := by positivity
  have he : (2 : ℤ)^D * 2^(M-(A+D)) = 2^(M-A) := by rw [← pow_add]; congr 1; omega
  have hle : (2 : ℤ)^(M-A) ≤ 2^M := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · exact (mul_lt_mul_of_pos_right hU hpos).trans_le (by rw [he]; exact hle)
  · exact (mul_lt_mul_of_pos_right hV hpos).trans_le (by rw [he]; exact hle)

private theorem grid_div {d h i : ℕ} (hi : i ≤ d+h) :
    (osBranchGrid d h).image (osAnc (d+h-i) (d+h)) =
      osBranchGrid (d-(i-h)) (h-i) := by
  have hsub : d+h-(d+h-i) = i := by omega
  ext p
  simp only [mem_image, grid_mem, osAnc_eq, hsub]
  by_cases hh : i ≤ h
  · have hp : (2 : ℤ)^i ≠ 0 := by positivity
    have eq (u : ℤ) : u * 2^h / 2^i = u * 2^(h-i) := by
      have he : (2 : ℤ)^h = 2^(h-i)*2^i := by rw [← pow_add]; congr 1; omega
      rw [he, ← mul_assoc, Int.mul_ediv_cancel _ hp]
    have hi0 : i-h = 0 := by omega
    simp only [hi0, Nat.sub_zero]
    constructor
    · rintro ⟨q,⟨u,v,hu,hU,hv,hV,rfl⟩,rfl⟩
      exact ⟨u,v,hu,hU,hv,hV,by simp [eq]⟩
    · rintro ⟨u,v,hu,hU,hv,hV,rfl⟩
      exact ⟨(u*2^h,v*2^h),⟨u,v,hu,hU,hv,hV,rfl⟩,by simp [eq]⟩
  · have hp : (0 : ℤ) < 2^(i-h) := by positivity
    have eq (u : ℤ) : u * 2^h / 2^i = u / 2^(i-h) := by
      have he : (2 : ℤ)^i = 2^h * 2^(i-h) := by rw [← pow_add]; congr 1; omega
      rw [he, ← Int.ediv_ediv_of_nonneg (by positivity), Int.mul_ediv_cancel _ (by positivity)]
    have he : (2 : ℤ)^(d-(i-h)) * 2^(i-h) = 2^d := by
      rw [← pow_add]; congr 1; omega
    have hi0 : h-i = 0 := by omega
    simp only [hi0, pow_zero, mul_one]
    constructor
    · rintro ⟨q,⟨u,v,hu,hU,hv,hV,rfl⟩,rfl⟩
      refine ⟨u / 2^(i-h), v / 2^(i-h), Int.ediv_nonneg hu hp.le, ?_,
        Int.ediv_nonneg hv hp.le, ?_, by simp [eq]⟩
      · apply Int.ediv_lt_of_lt_mul hp
        simpa [he] using hU
      · apply Int.ediv_lt_of_lt_mul hp
        simpa [he] using hV
    · rintro ⟨u,v,hu,hU,hv,hV,rfl⟩
      have hU' : u*2^(i-h) < (2 : ℤ)^d := he ▸ mul_lt_mul_of_pos_right hU hp
      have hV' : v*2^(i-h) < (2 : ℤ)^d := he ▸ mul_lt_mul_of_pos_right hV hp
      refine ⟨(u*2^(i-h)*2^h,v*2^(i-h)*2^h),
        ⟨u*2^(i-h),v*2^(i-h),by positivity,hU',by positivity,hV',rfl⟩,?_⟩
      simp only [eq, Int.mul_ediv_cancel _ hp.ne']

/-- Prefix grids at every scale, for Orponen–Shmerkin, Proposition 8.1. -/
theorem osBranchGrid_anc {A D M l : ℕ} (h : A+D ≤ M) (hl : l ≤ M) :
    (osBranchGrid D (M-(A+D))).image (osAnc l M) =
      osBranchGrid (min (l-A) D) (l-(A+D)) := by
  by_cases ha : l < A
  · have hzero : min (l-A) D = 0 := by omega
    have hh : l-(A+D) = 0 := by omega
    rw [hzero, hh]
    have hg : osBranchGrid 0 0 = {(0,0)} := by
      ext p; simp only [grid_mem, pow_zero, mul_one, mem_singleton]
      constructor
      · rintro ⟨u,v,hu,hU,hv,hV,rfl⟩
        exact Prod.ext (by omega) (by omega)
      · rintro rfl; exact ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
    rw [hg]
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨u,v,hu,hU,hv,hV,rfl⟩ := grid_mem.mp hq
      have he : (2 : ℤ)^D * 2^(M-(A+D)) = 2^(M-A) := by rw [← pow_add]; congr 1; omega
      have H : (2 : ℤ)^(M-A) ≤ 2^(M-l) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hhpos : (0 : ℤ) < 2^(M-(A+D)) := by positivity
      have hu' := (mul_lt_mul_of_pos_right hU hhpos).trans_le (show (2 : ℤ)^D * 2^(M-(A+D)) ≤ 2^(M-l) by rw [he]; exact H)
      have hv' := (mul_lt_mul_of_pos_right hV hhpos).trans_le (show (2 : ℤ)^D * 2^(M-(A+D)) ≤ 2^(M-l) by rw [he]; exact H)
      rw [mem_singleton, osAnc_eq, Int.ediv_eq_zero_of_lt (by positivity) hu',
        Int.ediv_eq_zero_of_lt (by positivity) hv']
    · intro hp
      rw [mem_singleton] at hp
      subst p
      exact mem_image.mpr ⟨(0,0),grid_zero _ _,by simp [osAnc_eq]⟩
  · have hA : A ≤ l := by omega
    have hi : M-l ≤ D+(M-(A+D)) := by omega
    have h2 : D-((M-l)-(M-(A+D))) = min (l-A) D := by omega
    have h3 : M-(A+D)-(M-l) = l-(A+D) := by omega
    have H := grid_div (d := D) (h := M-(A+D)) (i := M-l) hi
    rw [h2,h3] at H
    rw [← H]
    apply Finset.image_congr
    intro p _
    have hE : M-l = D+(M-(A+D))-(D+(M-(A+D))-(M-l)) := by omega
    simp only [osAnc_eq, ← hE]

private theorem grid_children_eq_filter {a b M : ℕ} (hab : a ≤ b) (hbM : b ≤ M)
    (P : Finset (ℤ × ℤ)) (Q : ℤ × ℤ) :
    osChildren a b M P Q = (P.image (osAnc b M)).filter (fun p => osAnc a b p = Q) := by
  ext p
  simp only [osChildren, mem_image, mem_filter]
  constructor
  · rintro ⟨q,⟨hq,hQ⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,by rw [osAnc_comp hab hbM,hQ]⟩
  · rintro ⟨⟨q,hq,rfl⟩,hQ⟩
    exact ⟨q,⟨hq,by simpa only [osAnc_comp hab hbM] using hQ⟩,rfl⟩

private theorem grid_flat_child {i M : ℕ} (hi : i < M) (P : Finset (ℤ × ℤ))
    (hc : (P.image (osAnc i M)).card = (P.image (osAnc (i+1) M)).card)
    {Q : ℤ × ℤ} (hQ : Q ∈ P.image (osAnc i M)) :
    (osChildren i (i+1) M P Q).card = 1 := by
  have hcomp : (P.image (osAnc (i+1) M)).image (osAnc i (i+1)) = P.image (osAnc i M) := by
    rw [image_image]
    exact Finset.image_congr fun p _ => osAnc_comp (Nat.le_succ i) (by omega) p
  have hinj : Set.InjOn (osAnc i (i+1)) (P.image (osAnc (i+1) M) : Set (ℤ × ℤ)) :=
    card_image_iff.mp (by rw [hcomp]; exact hc)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hQ
  rw [grid_children_eq_filter (Nat.le_succ i) (by omega), card_eq_one]
  refine ⟨osAnc (i+1) M p, ?_⟩
  ext q
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hq,hQ⟩
    apply hinj hq (mem_image_of_mem _ hp)
    rwa [osAnc_comp (Nat.le_succ i) (show i+1 ≤ M by omega)]
  · rintro rfl
    exact ⟨mem_image_of_mem _ hp,osAnc_comp (Nat.le_succ i) (by omega) p⟩

private theorem grid_full_child {A D M i : ℕ} (h : A+D ≤ M)
    (hAi : A ≤ i) (hi : i < A+D) {Q : ℤ × ℤ}
    (hQ : Q ∈ (osBranchGrid D (M-(A+D))).image (osAnc i M)) :
    (osChildren i (i+1) M (osBranchGrid D (M-(A+D))) Q).card = 4 := by
  have h1 : min (i-A) D = i-A := by omega
  have h2 : min (i+1-A) D = i+1-A := by omega
  have h3 : i-(A+D) = 0 := by omega
  have h4 : i+1-(A+D) = 0 := by omega
  rw [osBranchGrid_anc h (by omega), h1,h3] at hQ
  obtain ⟨u,v,hu,hU,hv,hV,hq⟩ := grid_mem.mp hQ
  have hQ' : Q = (u,v) := by simpa using hq
  rw [hQ']
  rw [grid_children_eq_filter (Nat.le_succ i) (by omega),
    osBranchGrid_anc h (by omega), h2,h4]
  have he : (2 : ℤ)^(i+1-A) = 2^(i-A)*2 := by
    rw [show i+1-A = i-A+1 by omega,pow_succ]
  have hset : (osBranchGrid (i+1-A) 0).filter (fun p => osAnc i (i+1) p = (u,v)) =
      Ico (2*u) (2*u+2) ×ˢ Ico (2*v) (2*v+2) := by
    ext p
    rcases p with ⟨p1,p2⟩
    have hh : i+1-i = 1 := by omega
    simp only [mem_filter, grid_mem, pow_zero, mul_one, osAnc_eq, hh,pow_one,
      Prod.mk.injEq, mem_product, mem_Ico]
    constructor
    · rintro ⟨⟨x,y,hx,hX,hy,hY,hpx,hpy⟩,hdivx,hdivy⟩
      rw [hpx] at hdivx
      rw [hpy] at hdivy
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · have := (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mp hdivx.ge
        omega
      · have := (Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 2)).mp (show x/2 < u+1 by omega)
        omega
      · have := (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mp hdivy.ge
        omega
      · have := (Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 2)).mp (show y/2 < v+1 by omega)
        omega
    · rintro ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩
      refine ⟨⟨p1,p2,by omega,?_,by omega,?_,rfl,rfl⟩,?_,?_⟩
      · rw [he]; omega
      · rw [he]; omega
      · apply le_antisymm
        · have := (Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 2)).mpr (show p1 < (u+1)*2 by omega)
          omega
        · apply (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mpr
          omega
      · apply le_antisymm
        · have := (Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 2)).mpr (show p2 < (v+1)*2 by omega)
          omega
        · apply (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mpr
          omega
  rw [hset,card_product,Int.card_Ico,Int.card_Ico]
  simp

/-- A middle-branching grid realizes the required branching counts of
Orponen–Shmerkin, Proposition 8.1. -/
theorem osBranchGrid_uniform {A D M : ℕ} (h : A+D ≤ M) :
    OSUniformOn id (fun i => if A ≤ i ∧ i < A+D then 4 else 1)
      0 M M (osBranchGrid D (M-(A+D))) := by
  intro i _ hi Q hQ
  simp only [id_eq] at *
  split_ifs with H
  · exact grid_full_child h H.1 H.2 hQ
  · apply grid_flat_child hi _ _ hQ
    rw [osBranchGrid_anc h hi.le, osBranchGrid_anc h (by omega), grid_card, grid_card]
    congr 1
    omega

/-- The branching profile of the middle-branching grid in Proposition 8.1. -/
theorem osBranchGrid_logf (A D : ℕ) (x : ℕ) :
    osLogf 1 (fun i => if A ≤ i ∧ i < A+D then 4 else 1) x =
      2 * ((min (x-A) D : ℕ) : ℝ) := by
  induction x with
  | zero => simp [osLogf]
  | succ x ih =>
    have H := osLogf_succ_sub 1 (fun i => if A ≤ i ∧ i < A+D then 4 else 1) x
    rw [ih] at H
    split_ifs at H with h
    · have hE : min (x+1-A) D = min (x-A) D+1 := by omega
      have hl : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      simp only [Nat.cast_ofNat, Nat.cast_one, div_one, hl] at H
      rw [hE, Nat.cast_add, Nat.cast_one]; linarith
    · have hE : min (x+1-A) D = min (x-A) D := by omega
      simp only [Nat.cast_one, Real.logb_one, zero_div] at H
      rw [hE]; linarith

/-- Unit-square containment for the grids in Orponen–Shmerkin, Proposition 8.1. -/
theorem osBranchGrid_unit {A D M : ℕ} (h : A+D ≤ M) :
    ∀ p ∈ osBranchGrid D (M-(A+D)), OSUnitCell M p := fun _ hp => grid_unit h hp

/-- Nonemptiness of the grids in Orponen–Shmerkin, Proposition 8.1. -/
theorem osBranchGrid_nonempty (D H : ℕ) : (osBranchGrid D H).Nonempty :=
  ⟨(0,0),grid_zero _ _⟩

end
end Kolmogorov.PointToSet
