/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchGrid

/-!
# Orponen–Shmerkin, Proposition 8.1: obstruction to the common error constant

A grid branches only in the middle of the scale range. The initial and final flat
portions force any structured block to include the entire branching portion.
Nonconcentration at the endpoint and regularity at the midpoint then conflict.
-/

namespace Kolmogorov.PointToSet

noncomputable section
open Finset

/-- The exact conclusions of Proposition 8.1 in zero-based block indices.
At positive `ℓ`, taking base-two logarithms of the printed product bounds
and dividing by `ℓ` gives precisely the length and weighted-sum bounds below. -/
def OSProp81Partition (ℓ m : ℕ) (s t ε τ : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∃ (n : ℕ) (e : ℕ → ℕ) (S : Finset ℕ) (σ : ℕ → ℝ),
    e 0 = 0 ∧ e n = m ∧ (∀ j < n, e j < e (j+1)) ∧ S ⊆ range n ∧
    (∀ j < n, s ≤ σ j ∧ σ j ≤ 2) ∧
    (∀ j ∈ S, τ * m ≤ (e (j+1) : ℝ) - e j) ∧
    (∑ j ∈ range n \ S, ((e (j+1) : ℝ) - e j)) ≤ ε * m ∧
    (∀ j ∈ S,
      OSBetween (ℓ * e j) (ℓ * e (j+1)) (ℓ*m) (σ j)
        (2 ^ ((ℓ : ℝ) * ε * ((e (j+1) : ℝ) - e j))) P ∧
      (s < σ j → OSRegBetween (ℓ * e j) (ℓ * e (j+1)) (ℓ*m) (σ j)
        (2 ^ ((ℓ : ℝ) * ε * ((e (j+1) : ℝ) - e j))) P)) ∧
    (t - ε) * m ≤ ∑ j ∈ S, σ j * ((e (j+1) : ℝ) - e j) ∧
    (∀ j, j+1 < n → j ∉ S → j+1 ∈ S)

/-- The literal quantifier order in Proposition 8.1. -/
def OSProp81Statement : Prop :=
  ∀ s t : ℝ, 0 < s → s < 1 → s < t → t ≤ 2 → ∀ ε : ℝ, 0 < ε →
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧ ∀ ℓ : ℕ, 0 < ℓ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ),
        (∀ p ∈ P, OSUnitCell (ℓ*m) p) →
        OSUniformOn (ℓ * ·) Nf 0 m (ℓ*m) P →
        IsDyadicNonconcentrated (ℓ*m) t (2 ^ ((ℓ : ℝ) * ε * m)) P →
        OSProp81Partition ℓ m s t ε τ P

private theorem os81_no_partition_profile {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ}
    (hf : ∀ x, f x = 2 * ((min (x - 24*k) (13*k) : ℕ) : ℝ))
    {n : ℕ} {e : ℕ → ℕ} {S : Finset ℕ} {σ : ℕ → ℝ}
    (he0 : e 0 = 0) (hen : e n = 100*k)
    (he : ∀ j < n, e j < e (j+1)) (hS : S ⊆ range n)
    (hs : ∀ j < n, (1/5 : ℝ) ≤ σ j)
    (hb : (∑ j ∈ range n \ S, ((e (j+1) : ℝ) - e j)) ≤ (2/25 : ℝ) * (100*k))
    (hlo : ∀ j ∈ S, ∀ x, e j ≤ x → x ≤ e (j+1) →
      σ j * ((x : ℝ) - e j) - (2/25 : ℝ) * ((e (j+1) : ℝ) - e j) ≤ f x - f (e j))
    (hmid : ∀ j ∈ S, (1/5 : ℝ) < σ j →
      f ((e j + e (j+1))/2) - f (e j) ≤ σ j * ((e (j+1) : ℝ) - e j)/2 +
        (2/25 : ℝ) * ((e (j+1) : ℝ) - e j))
    (hweight : (8/25 - 2/25 : ℝ) * (100*k) ≤ ∑ j ∈ S, σ j * ((e (j+1) : ℝ) - e j)) :
    False := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmono : ∀ a b, a ≤ b → b ≤ n → e a ≤ e b := by
    intro a b hab hbn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (he b (by omega)).le
  have hlen : ∀ j < n, 0 < (e (j+1) : ℝ) - e j := by
    intro j hj
    exact sub_pos.mpr (by exact_mod_cast he j hj)
  have hsum : ∑ j ∈ range n, ((e (j+1) : ℝ) - e j) = (100 : ℝ)*k := by
    rw [sum_range_sub (fun i => (e i : ℝ)) n, hen, he0]; push_cast; ring
  have hsplit := sum_sdiff hS (f := fun j => (e (j+1) : ℝ) - e j)
  have hne : S.Nonempty := by
    by_contra h
    have hz : S = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [hz, sum_empty] at hweight
    linarith
  let j := S.min' hne
  have hj : j ∈ S := min'_mem _ _
  have hjn := mem_range.mp (hS hj)
  have hpre : range j ⊆ range n \ S := by
    intro i hi
    have hij := mem_range.mp hi
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun h => by
      have := min'_le S i h
      omega⟩
  have hprelen : (e j : ℝ) ≤ 8*k := by
    have H := sum_le_sum_of_subset_of_nonneg (f := fun i => (e (i+1) : ℝ) - e i) hpre
      (fun i hi _ => (hlen i (mem_range.mp (mem_sdiff.mp hi).1)).le)
    rw [sum_range_sub (fun i => (e i : ℝ)) j, he0, Nat.cast_zero, sub_zero] at H
    linarith
  have ha : e j ≤ 8*k := by exact_mod_cast hprelen
  have hflat0 : ∀ x ≤ 24*k, f x = 0 := by
    intro x hx
    rw [hf, Nat.sub_eq_zero_of_le hx, zero_min]; norm_num
  have hflat1 : ∀ x ≥ 37*k, f x = 26*k := by
    intro x hx
    rw [hf, min_eq_right (by omega)]; push_cast; ring
  have hfirst : 48*k ≤ e (j+1) := by
    have hσ := hs j hjn
    have hfa := hflat0 (e j) (by omega)
    by_cases H : e (j+1) ≤ 24*k
    · exfalso
      have hh := hlo j hj (e (j+1)) (he j hjn).le le_rfl
      rw [hflat0 _ H, hfa] at hh
      nlinarith [mul_le_mul_of_nonneg_right hσ (hlen j hjn).le, hlen j hjn]
    · have hh := hlo j hj (24*k) (by omega) (by omega)
      rw [hflat0 _ le_rfl, hfa] at hh
      have haR : (e j : ℝ) ≤ 24*k := by exact_mod_cast (show e j ≤ 24*k by omega)
      push_cast at hh
      have hmul := mul_le_mul_of_nonneg_right hσ (show 0 ≤ 24*(k:ℝ)-e j by linarith)
      have : (48 : ℝ)*k ≤ e (j+1) := by linarith
      exact_mod_cast this
  have hsingle : S = {j} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hj)
    intro i hi
    have hji := min'_le S i hi
    have hin := mem_range.mp (hS hi)
    by_cases h : i = j
    · simp [h]
    · exfalso
      have hAi : 37*k ≤ e i := by
        have := hmono (j+1) i (by omega) (by omega)
        omega
      have hBi : 37*k ≤ e (i+1) := hAi.trans (he i hin).le
      have hh := hlo i hi (e (i+1)) (he i hin).le le_rfl
      rw [hflat1 _ hBi, hflat1 _ hAi] at hh
      nlinarith [mul_le_mul_of_nonneg_right (hs i hin) (hlen i hin).le, hlen i hin]
  rw [hsingle, sum_singleton] at hsplit hweight
  rw [hsingle] at hb
  have hL : (92 : ℝ)*k ≤ (e (j+1) : ℝ) - e j := by
    rw [hsum] at hsplit
    linarith
  have hbnd : (92 : ℝ)*k ≤ e (j+1) := by linarith [Nat.cast_nonneg (α := ℝ) (e j)]
  have hbndN : 92*k ≤ e (j+1) := by exact_mod_cast hbnd
  have hmidN : 37*k ≤ (e j + e (j+1))/2 := by omega
  have hmax : (e (j+1) : ℝ) - e j ≤ 100*k := by
    have H := hmono (j+1) n (by omega) le_rfl
    rw [hen] at H
    have H' : (e (j+1) : ℝ) ≤ 100*k := by exact_mod_cast H
    linarith [Nat.cast_nonneg (α := ℝ) (e j)]
  have hσ : (1/5 : ℝ) < σ j := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (hlen j hjn).le
    linarith
  have hm := hmid j hj hσ
  have hl := hlo j hj (e (j+1)) (he j hjn).le le_rfl
  rw [hflat1 _ hmidN, hflat0 _ (by omega)] at hm
  rw [hflat1 _ (by omega), hflat0 _ (by omega)] at hl
  linarith


private theorem uniform_child_exp {m : ℕ} {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hne : P.Nonempty) (hU : OSUniformOn id Nf 0 m m P)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {Q : ℤ × ℤ}
    (hQ : Q ∈ P.image (osAnc a m)) :
    ((osChildren a b m P Q).card : ℝ) =
      2 ^ (osLogf 1 Nf b - osLogf 1 Nf a) := by
  have he := card_osChildren_of_uniform (k := id) monotone_id rfl hU hab hbm hQ
  simp only [id_eq] at he
  rw [he,prod_eq_rpow_logf (ℓ := 1) (by norm_num) hab
    (fun r hr => one_le_Nf_of_uniform hne hU (hr.trans_le hbm))]
  simp

private theorem uniform_fiber_exp {m : ℕ} {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hne : P.Nonempty) (hU : OSUniformOn id Nf 0 m m P)
    {a x b : ℕ} (hax : a ≤ x) (hxb : x ≤ b) (hbm : b ≤ m) {p : ℤ × ℤ}
    (hp : p ∈ P) :
    (((osChildren a b m P (osAnc a m p)).filter
      (fun q => osAnc x b q = osAnc x m p)).card : ℝ) =
      2 ^ (osLogf 1 Nf b - osLogf 1 Nf x) := by
  have hx := hxb.trans hbm
  have he : (osChildren a b m P (osAnc a m p)).filter
      (fun q => osAnc x b q = osAnc x m p) =
      osChildren x b m P (osAnc x m p) := by
    ext q
    simp only [mem_filter,osChildren,mem_image]
    constructor
    · rintro ⟨⟨r,⟨hr,-⟩,rfl⟩,h⟩
      exact ⟨r,⟨hr,by simpa only [osAnc_comp hxb hbm] using h⟩,rfl⟩
    · rintro ⟨r,⟨hr,h⟩,rfl⟩
      have ha : osAnc a m r = osAnc a m p := by
        rw [← osAnc_comp hax hx r,h,osAnc_comp hax hx]
      exact ⟨⟨r,⟨hr,ha⟩,rfl⟩,by rwa [osAnc_comp hxb hbm]⟩
  rw [he]
  exact uniform_child_exp hne hU hxb hbm (mem_image_of_mem _ hp)

private theorem uniform_between_log_lower {m : ℕ} {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hne : P.Nonempty) (hU : OSUniformOn id Nf 0 m m P)
    {a x b : ℕ} (hax : a ≤ x) (hxb : x ≤ b) (hbm : b ≤ m) {σ E : ℝ}
    (h : OSBetween a b m σ (2^E) P) :
    σ*((x : ℝ)-a)-E ≤ osLogf 1 Nf x - osLogf 1 Nf a := by
  obtain ⟨p,hp⟩ := hne
  have H := h (osAnc a m p) (mem_image_of_mem _ hp) x hax hxb (osAnc x m p)
  rw [uniform_fiber_exp ⟨p,hp⟩ hU hax hxb hbm hp,
    uniform_child_exp ⟨p,hp⟩ hU (hax.trans hxb) hbm (mem_image_of_mem _ hp),
    side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    Real.rpow_le_rpow_left_iff one_lt_two, Nat.cast_sub hax] at H
  linarith

private theorem uniform_reg_log_mid {m : ℕ} {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hne : P.Nonempty) (hU : OSUniformOn id Nf 0 m m P)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {σ E : ℝ}
    (h : OSRegBetween a b m σ (2^E) P) :
    osLogf 1 Nf ((a+b)/2) - osLogf 1 Nf a ≤ σ*((b : ℝ)-a)/2+E := by
  obtain ⟨p,hp⟩ := hne
  have H := h.2 (osAnc a m p) (mem_image_of_mem _ hp)
  rw [uniform_child_exp ⟨p,hp⟩ hU (show a ≤ (a+b)/2 by omega)
    (show (a+b)/2 ≤ m by omega) (mem_image_of_mem _ hp),
    side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num),
    Real.rpow_le_rpow_left_iff one_lt_two, Nat.cast_sub hab] at H
  linarith

private theorem uniform_nonconc_of_log_lower {m : ℕ} {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hne : P.Nonempty) (hcell : ∀ p ∈ P, OSUnitCell m p)
    (hU : OSUniformOn id Nf 0 m m P) {t E : ℝ} (ht : 0 ≤ t)
    (hlo : ∀ x ≤ m, t*x-E ≤ osLogf 1 Nf x) :
    IsDyadicNonconcentrated m t (2^E) P := by
  refine ⟨hne,ht,by positivity,?_⟩
  intro x hx Q
  change (((P.filter fun p => osAnc x m p = Q).card : ℕ) : ℝ) ≤
    2^E * FrostmanDyadic.side x ^ t * P.card
  by_cases hQ : Q ∈ P.image (osAnc x m)
  · have hA := card_filter_of_uniform (k := id) monotone_id rfl (m-x) x (by omega)
      (hU.mono_lo (Nat.zero_le x)) Q hQ
    have hB := card_eq_prod_of_uniform (k := id) monotone_id rfl rfl hcell hne hU
    simp only [id_eq] at hA hB
    rw [hA,hB,range_eq_Ico,
      prod_eq_rpow_logf (ℓ := 1) (by norm_num) hx (fun r hr => one_le_Nf_of_uniform hne hU hr),
      prod_eq_rpow_logf (ℓ := 1) (by norm_num) (Nat.zero_le m) (fun r hr => one_le_Nf_of_uniform hne hU hr),
      side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      Real.rpow_le_rpow_left_iff one_lt_two, osLogf_zero]
    simp only [Nat.cast_one, one_mul, sub_zero]
    linarith [hlo x hx]
  · have he : P.filter (fun p => osAnc x m p = Q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hpQ⟩ := mem_filter.mp hp
      exact hQ (hpQ ▸ mem_image_of_mem _ hp)
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (FrostmanDyadic.side_pos x).le _)) (Nat.cast_nonneg _)

/-- Arbitrarily fine middle-branching grids contradict Orponen–Shmerkin,
Proposition 8.1, with the identical error constant in hypothesis and conclusion. -/
theorem os_prop81_grid_counterexample (k : ℕ) (hk : 0 < k) (τ : ℝ) :
    ∃ (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ),
      (∀ p ∈ P, OSUnitCell (100*k) p) ∧
      OSUniformOn id Nf 0 (100*k) (100*k) P ∧
      IsDyadicNonconcentrated (100*k) (8/25) (2^((2/25 : ℝ)*(100*k))) P ∧
      ¬ OSProp81Partition 1 (100*k) (1/5) (8/25) (2/25) τ P := by
  let P := osBranchGrid (13*k) (100*k-(24*k+13*k))
  let Nf : ℕ → ℕ := fun i => if 24*k ≤ i ∧ i < 24*k+13*k then 4 else 1
  have hAD : 24*k+13*k ≤ 100*k := by omega
  have hne : P.Nonempty := osBranchGrid_nonempty _ _
  have hu : OSUniformOn id Nf 0 (100*k) (100*k) P := osBranchGrid_uniform hAD
  have hc : ∀ p ∈ P, OSUnitCell (100*k) p := osBranchGrid_unit hAD
  have hprof : ∀ x, osLogf 1 Nf x = 2*((min (x-24*k) (13*k) : ℕ) : ℝ) :=
    osBranchGrid_logf _ _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : ∀ x ≤ 100*k, (8/25 : ℝ)*x-(2/25 : ℝ)*(100*k) ≤ osLogf 1 Nf x := by
    intro x hx
    rw [hprof]
    by_cases h1 : x ≤ 24*k
    · rw [Nat.sub_eq_zero_of_le h1,zero_min]
      have h1' : (x : ℝ) ≤ 24*k := by exact_mod_cast h1
      push_cast
      linarith
    · by_cases h2 : x ≤ 37*k
      · rw [min_eq_left (by omega),Nat.cast_sub (by omega)]
        have h1' : (24 : ℝ)*k ≤ x := by exact_mod_cast (show 24*k ≤ x by omega)
        push_cast
        linarith
      · rw [min_eq_right (by omega)]
        have hx' : (x : ℝ) ≤ 100*k := by exact_mod_cast hx
        push_cast
        linarith
  refine ⟨P,Nf,hc,hu,uniform_nonconc_of_log_lower hne hc hu (by norm_num) hlow,?_⟩
  rintro ⟨n,e,S,σ,he0,hen,he,hS,hσ,_,hb,hB,hW,_⟩
  simp only [one_mul,Nat.cast_one] at hB
  have hmono : ∀ a b, a ≤ b → b ≤ n → e a ≤ e b := by
    intro a b hab hbn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (he b (by omega)).le
  have hem : ∀ j ∈ S, e (j+1) ≤ 100*k := by
    intro j hj
    have hjn := mem_range.mp (hS hj)
    rw [← hen]
    exact hmono (j+1) n (by omega) le_rfl
  apply os81_no_partition_profile hk hprof he0 hen he hS (fun j hj => (hσ j hj).1) _ _ _ _
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb
  · intro j hj x hax hxb
    exact uniform_between_log_lower hne hu hax hxb (hem j hj) (hB j hj).1
  · intro j hj h
    exact uniform_reg_log_mid hne hu (he j (mem_range.mp (hS hj))).le (hem j hj) ((hB j hj).2 h)
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hW

/-- Orponen–Shmerkin, Proposition 8.1 as printed is false. -/
theorem os_prop81_as_printed_false : ¬ OSProp81Statement := by
  intro h
  obtain ⟨τ,_,_,hτ⟩ := h (1/5) (8/25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (2/25) (by norm_num)
  obtain ⟨m₀,hm₀⟩ := hτ 1 (by norm_num)
  obtain ⟨P,Nf,hc,hu,hp,hn⟩ := os_prop81_grid_counterexample (m₀+1) (by omega) τ
  apply hn
  have H := hm₀ (100*(m₀+1)) (by omega) P Nf
  apply H
  · simpa only [one_mul] using hc
  · have hfun : (fun x : ℕ => 1*x) = id := by
      funext x
      simp
    rw [hfun,one_mul]
    exact hu
  · simpa only [one_mul,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hp

end
end Kolmogorov.PointToSet
