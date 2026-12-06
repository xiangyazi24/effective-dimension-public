/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSUniformCoarse
import EffectiveDimension.Distance.OSProp37Smooth

/-!
# Orponen–Shmerkin 2301.10199, Corollaries 2.17 and 2.20 for slope sets

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Corollary 2.17 and Corollary 2.20, as used in the
proof of Theorem 4.21 (text l. 1303–1378).

Slope sets are finite sets `E ⊆ ℤ` (the slopes `k δ`); `osEmb k = (k, 0)` puts them on the first axis
of the cell grid of `OSMultiscale`, where uniform subsets and coarse nonconcentration are available.
* `IsDeltaSetZ.dyadic`, `IsDyadicNonconcentrated.deltaSetZ`: a `(δ, s, C)`-set of slopes is dyadically
  `(s, C)`-nonconcentrated, and dyadic `(s, C)`-nonconcentration gives a `(δ, s, 6C)`-set.
* `os_slope_uniform`: a `(2^{-n}, s, C)`-set `E` has a subset `E₂` with `|E| ≤ D |E₂|`,
  `D = (4T + 2)^{⌈(n-j)/T⌉}`, such that every `E' ⊆ E₂` with `|E₂| ≤ C₂ |E'|` has a
  `(2^{-j}, s, 6 C D C₂)`-set of level-`j` parents. This is Corollary 2.17 (uniformity on the scales
  `2^{-j}, 2^{-j-T}, …, 2^{-n}`) followed by Corollary 2.20.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A slope cell `k` as the cell `(k, 0)`. -/
def osEmb (k : ℤ) : ℤ × ℤ := (k, 0)

theorem osEmb_injective : Function.Injective osEmb := fun a b h => by
  simpa [osEmb] using congrArg Prod.fst h

theorem osAnc_osEmb (m n : ℕ) (k : ℤ) : osAnc m n (osEmb k) = osEmb (k / 2 ^ (n - m)) := by
  rw [osAnc_eq]; simp [osEmb]

theorem card_desc_image_osEmb (m n : ℕ) (E : Finset ℤ) (u : ℤ) :
    (dyadicDescendants m n (E.image osEmb) (osEmb u)).card =
      (E.filter fun k => k / 2 ^ (n - m) = u).card := by
  classical
  rw [dyadicDescendants, filter_image, card_image_of_injective _ osEmb_injective]
  congr 1
  ext k
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  change osAnc m n (osEmb k) = osEmb u ↔ _
  rw [osAnc_osEmb]
  exact osEmb_injective.eq_iff

theorem dyadicDescendants_image_osEmb_eq_empty (m n : ℕ) (E : Finset ℤ) {Q : ℤ × ℤ}
    (hQ : Q.2 ≠ 0) : dyadicDescendants m n (E.image osEmb) Q = ∅ := by
  classical
  rw [dyadicDescendants, filter_eq_empty_iff]
  intro R hR h
  obtain ⟨k, -, rfl⟩ := mem_image.mp hR
  change osAnc m n (osEmb k) = Q at h
  rw [osAnc_osEmb] at h
  exact hQ (h ▸ rfl)

/-- `2^{-n} · 2^{n-m} = 2^{-m}`. -/
theorem two_rpow_neg_mul_two_pow {m n : ℕ} (hm : m ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ)) * (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) = (2 : ℝ) ^ (-(m : ℝ)) := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1; push_cast [Nat.cast_sub hm]; ring

theorem two_rpow_neg_natCast_eq (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2 : ℝ) ^ m := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- Bounds for the level-`m` parent `u = k / 2^{n-m}` of a slope cell `k`. -/
theorem ediv_two_pow_bounds {m n : ℕ} (hm : m ≤ n) (k : ℤ) :
    ((k / 2 ^ (n - m) : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ k * (2 : ℝ) ^ (-(n : ℝ)) ∧
      (k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) < (((k / 2 ^ (n - m) : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℝ)) := by
  have hK : (0 : ℤ) < 2 ^ (n - m) := by positivity
  obtain ⟨h1, h2⟩ := ediv_real_bounds (x := k) hK
  have e := two_rpow_neg_mul_two_pow hm
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  constructor
  · rw [← e]; nlinarith
  · rw [← e]; nlinarith

theorem IsDeltaSetZ.nonneg_const {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s C : ℝ} {A : Finset ℤ}
    (h : IsDeltaSetZ δ s C A) : 0 ≤ C := by
  have h1 := h.one_le hδ hδ1
  by_contra hC; push Not at hC
  have : C * δ ^ s * A.card ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC.le (by positivity))
      (Nat.cast_nonneg _)
  linarith

/-- A `(2^{-n}, s, C)`-set of slopes is dyadically `(s, C)`-nonconcentrated. -/
theorem IsDeltaSetZ.dyadic {s C : ℝ} (hs : 0 ≤ s) {n : ℕ} {E : Finset ℤ}
    (hE : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s C E) :
    IsDyadicNonconcentrated n s C (E.image osEmb) := by
  classical
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hδ1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hC := hE.nonneg_const hδ hδ1
  refine ⟨hE.1.image _, hs, hC, fun m hm Q => ?_⟩
  rw [card_image_of_injective _ osEmb_injective]
  by_cases hQ : Q.2 = 0
  · obtain ⟨u, rfl⟩ : ∃ u, Q = osEmb u := ⟨Q.1, by ext <;> simp [osEmb, hQ]⟩
    rw [card_desc_image_osEmb]
    have hρ1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    have hρδ : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [neg_le_neg_iff]; exact_mod_cast hm)
    have h := hE.2 ((u : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) _ hρδ hρ1
    have hsub : (E.filter fun k => k / 2 ^ (n - m) = u) ⊆ E.filter fun k : ℤ =>
        |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - u * (2 : ℝ) ^ (-(m : ℝ))| < (2 : ℝ) ^ (-(m : ℝ)) := by
      intro k hk
      rw [mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      obtain ⟨b1, b2⟩ := ediv_two_pow_bounds hm k
      rw [hk.2] at b1 b2
      rw [abs_lt]; constructor <;> nlinarith
    refine le_trans (by exact_mod_cast card_le_card hsub) (h.trans (le_of_eq ?_))
    rw [FrostmanDyadic.side, two_rpow_neg_natCast_eq]
  · rw [dyadicDescendants_image_osEmb_eq_empty m n E hQ, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ FrostmanDyadic.side m := by unfold FrostmanDyadic.side; positivity
    positivity

/-- Dyadic `(s, C)`-nonconcentration at level `j` gives a `(2^{-j}, s, 6C)`-set. -/
theorem IsDyadicNonconcentrated.deltaSetZ {s C : ℝ} (hs1 : s ≤ 1) {j : ℕ} {F : Finset ℤ}
    (hF : IsDyadicNonconcentrated j s C (F.image osEmb)) :
    IsDeltaSetZ ((2 : ℝ) ^ (-(j : ℝ))) s (6 * C) F := by
  classical
  obtain ⟨hne, hs, hC, hbd⟩ := hF
  refine ⟨by simpa using hne, fun x r hr hr1 => ?_⟩
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
  have hr0 : 0 < r := hδ.trans_le hr
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (one_le_one_div hr0 hr1) (by norm_num : (1 : ℝ) < 2)
  -- `2^{-m-1} < r ≤ 2^{-m}` and `m ≤ j`
  set ρ : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hρdef
  have hρ : ρ * 2 ^ m = 1 := by
    rw [hρdef, two_rpow_neg_natCast_eq, ← mul_pow]; norm_num
  have hρpos : 0 < ρ := by positivity
  have hrρ : r ≤ ρ := by
    have : r * 2 ^ m ≤ 1 := by
      rw [le_div_iff₀ hr0] at hm1; linarith
    nlinarith
  have hρr : ρ ≤ 2 * r := by
    have : 1 < r * 2 ^ (m + 1) := by rw [div_lt_iff₀ hr0] at hm2; linarith
    rw [pow_succ] at this; nlinarith
  have hmj : m ≤ j := by
    have h1 : (2 : ℝ) ^ m ≤ 2 ^ j := by
      have e : (2 : ℝ) ^ (-(j : ℝ)) * 2 ^ j = 1 := by
        rw [two_rpow_neg_natCast_eq, ← mul_pow]; norm_num
      have : 1 / r ≤ 2 ^ j := by
        rw [div_le_iff₀ hr0]; nlinarith
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  set v : ℤ := ⌊x * 2 ^ m⌋ with hv
  -- the filter lies in three level-`m` classes
  have hsub : (F.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) - x| < r) ⊆
      (Icc (v - 1) (v + 1)).biUnion fun u => F.filter fun k => k / 2 ^ (j - m) = u := by
    intro k hk
    rw [mem_filter, abs_lt] at hk
    obtain ⟨hkF, h1, h2⟩ := hk
    obtain ⟨b1, b2⟩ := ediv_two_pow_bounds hmj k
    set u := k / 2 ^ (j - m)
    rw [mem_biUnion]
    refine ⟨u, ?_, mem_filter.2 ⟨hkF, rfl⟩⟩
    have f1 := Int.floor_le (x * 2 ^ m)
    have f2 := Int.lt_floor_add_one (x * 2 ^ m)
    rw [← hv] at f1 f2
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    -- `u < x 2^m + 1` and `u > x 2^m - 2`
    have c1 : (u : ℝ) < x * 2 ^ m + 1 := by
      have : (u : ℝ) * ρ < x + ρ := by linarith
      have := mul_lt_mul_of_pos_right this hp
      rw [mul_assoc, hρ, add_mul, hρ] at this; linarith
    have c2 : x * 2 ^ m - 2 < u := by
      have : x - ρ < ((u : ℝ) + 1) * ρ := by linarith
      have := mul_lt_mul_of_pos_right this hp
      rw [mul_assoc, hρ, sub_mul, hρ] at this; linarith
    have d1 : u < v + 2 := by
      have : (u : ℝ) < v + 2 := by linarith
      exact_mod_cast this
    have d2 : v - 2 < u := by
      have : (v : ℝ) - 2 < u := by linarith
      exact_mod_cast this
    rw [mem_Icc]; constructor <;> omega
  have hcls : ∀ u : ℤ, ((F.filter fun k => k / 2 ^ (j - m) = u).card : ℝ) ≤
      C * ρ ^ s * F.card := fun u => by
    have h := hbd m hmj (osEmb u)
    rw [card_desc_image_osEmb, card_image_of_injective _ osEmb_injective, FrostmanDyadic.side,
      ← two_rpow_neg_natCast_eq] at h
    exact h
  have hρs : ρ ^ s ≤ 2 * r ^ s := by
    calc ρ ^ s ≤ (2 * r) ^ s := Real.rpow_le_rpow hρpos.le hρr hs
      _ = 2 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ 2 * r ^ s := by
        gcongr
        calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          _ = 2 := Real.rpow_one 2
  calc ((F.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) - x| < r).card : ℝ)
      ≤ ((Icc (v - 1) (v + 1)).biUnion fun u => F.filter fun k => k / 2 ^ (j - m) = u).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ u ∈ Icc (v - 1) (v + 1), ((F.filter fun k => k / 2 ^ (j - m) = u).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _u ∈ Icc (v - 1) (v + 1), C * ρ ^ s * F.card := sum_le_sum fun u _ => hcls u
    _ = 3 * (C * ρ ^ s * F.card) := by
        rw [sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1; norm_num [show v + 1 + 1 - (v - 1) = 3 by ring]
    _ ≤ 3 * (C * (2 * r ^ s) * F.card) := by gcongr
    _ = 6 * C * r ^ s * F.card := by ring

/-- Subsets of density `1/D` of a nonconcentrated set are nonconcentrated with constant `C D`. -/
theorem IsDyadicNonconcentrated.subset_dense {n : ℕ} {s C D : ℝ} {P P' : Finset (ℤ × ℤ)}
    (hP : IsDyadicNonconcentrated n s C P) (hsub : P' ⊆ P) (hne : P'.Nonempty) (hD : 0 ≤ D)
    (hd : (P.card : ℝ) ≤ D * P'.card) : IsDyadicNonconcentrated n s (C * D) P' := by
  obtain ⟨-, hs, hC, hbd⟩ := hP
  refine ⟨hne, hs, mul_nonneg hC hD, fun m hm Q => ?_⟩
  have h1 : (dyadicDescendants m n P' Q).card ≤ (dyadicDescendants m n P Q).card :=
    card_le_card (filter_subset_filter _ hsub)
  have hside : 0 ≤ C * FrostmanDyadic.side m ^ s := by
    have : 0 ≤ FrostmanDyadic.side m := by unfold FrostmanDyadic.side; positivity
    exact mul_nonneg hC (Real.rpow_nonneg this s)
  calc ((dyadicDescendants m n P' Q).card : ℝ) ≤ (dyadicDescendants m n P Q).card := by
        exact_mod_cast h1
    _ ≤ C * FrostmanDyadic.side m ^ s * P.card := hbd m hm Q
    _ ≤ C * FrostmanDyadic.side m ^ s * (D * P'.card) := mul_le_mul_of_nonneg_left hd hside
    _ = C * D * FrostmanDyadic.side m ^ s * P'.card := by ring

/-- The scales `j, j + T, j + 2T, …, n`. -/
def osSlopeGrid (j T n : ℕ) (i : ℕ) : ℕ := min (j + i * T) n

/-- The number of steps of `osSlopeGrid`. -/
def osSlopeSteps (j T n : ℕ) : ℕ := (n - j + T - 1) / T

theorem osSlopeGrid_mono (j T n : ℕ) : Monotone (osSlopeGrid j T n) := fun a b h => by
  unfold osSlopeGrid
  have : a * T ≤ b * T := Nat.mul_le_mul_right T h
  omega

theorem osSlopeGrid_steps {j T n : ℕ} (hT : 1 ≤ T) (hj : j ≤ n) :
    osSlopeGrid j T n (osSlopeSteps j T n) = n := by
  unfold osSlopeGrid osSlopeSteps
  have h := Nat.lt_div_mul_add (a := n - j + T - 1) (b := T) (by omega)
  omega

theorem osSlopeGrid_zero {j T n : ℕ} (hj : j ≤ n) : osSlopeGrid j T n 0 = j := by
  unfold osSlopeGrid; omega

theorem osSlopeGrid_step_le (j T n i : ℕ) :
    osSlopeGrid j T n (i + 1) - osSlopeGrid j T n i ≤ T := by
  unfold osSlopeGrid
  have : (i + 1) * T = i * T + T := by ring
  omega

/-- **OS Corollaries 2.17 and 2.20 for slopes.** -/
theorem os_slope_uniform {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {n j T : ℕ} (hT : 1 ≤ T)
    (hj : j ≤ n) {E : Finset ℤ} (hE : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s C E) :
    ∃ E₂ ⊆ E, E₂.Nonempty ∧
      (E.card : ℝ) ≤ ((4 * T + 2 : ℝ) ^ osSlopeSteps j T n) * E₂.card ∧
      ∀ E' ⊆ E₂, E'.Nonempty → ∀ C₂ : ℝ, 0 ≤ C₂ → (E₂.card : ℝ) ≤ C₂ * E'.card →
        IsDeltaSetZ ((2 : ℝ) ^ (-(j : ℝ))) s
          (6 * (C * (4 * T + 2 : ℝ) ^ osSlopeSteps j T n * C₂)) (E'.image fun k => k / 2 ^ (n - j)) := by
  classical
  set D : ℝ := (4 * T + 2 : ℝ) ^ osSlopeSteps j T n with hDdef
  have hD : 0 ≤ D := by positivity
  have hk := osSlopeGrid_mono j T n
  have hkn := osSlopeGrid_steps hT hj
  have hdy := hE.dyadic hs0
  obtain ⟨P', hP'sub, hP'ne, Nf, hU, hcard⟩ := os_uniform_subset hk hkn (hE.1.image osEmb)
  have hprod : (∏ i ∈ range (osSlopeSteps j T n),
      (4 * ((osSlopeGrid j T n (i + 1) - osSlopeGrid j T n i : ℕ) : ℝ) + 2)) ≤ D := by
    refine le_trans (prod_le_prod₀ (g := fun _ => (4 * T + 2 : ℝ)) (fun i _ => by positivity)
      fun i _ => ?_) (by rw [prod_const, card_range])
    have := osSlopeGrid_step_le j T n i
    have : ((osSlopeGrid j T n (i + 1) - osSlopeGrid j T n i : ℕ) : ℝ) ≤ T := by exact_mod_cast this
    linarith
  set E₂ := E.filter fun k => osEmb k ∈ P' with hE₂
  have hE₂img : E₂.image osEmb = P' := by
    ext q
    simp only [hE₂, mem_image, mem_filter]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩; exact hk
    · intro hq
      obtain ⟨k, hkE, rfl⟩ := mem_image.mp (hP'sub hq)
      exact ⟨k, ⟨hkE, hq⟩, rfl⟩
  have hE₂card : E₂.card = P'.card := by
    rw [← hE₂img, card_image_of_injective _ osEmb_injective]
  have hEcard : (E.card : ℝ) ≤ D * E₂.card := by
    have h1 : ((E.image osEmb).card : ℝ) ≤ _ := hcard
    rw [card_image_of_injective _ osEmb_injective] at h1
    rw [hE₂card]
    exact h1.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  have hE₂ne : E₂.Nonempty := by
    rw [← card_pos, hE₂card]; exact card_pos.2 hP'ne
  refine ⟨E₂, filter_subset _ _, hE₂ne, hEcard, fun E' hE' hE'ne C₂ hC₂ hdense => ?_⟩
  have hP' : IsDyadicNonconcentrated n s (C * D) P' := by
    refine hdy.subset_dense hP'sub hP'ne hD ?_
    rw [card_image_of_injective _ osEmb_injective, ← hE₂card]; exact hEcard
  have hsub'' : E'.image osEmb ⊆ P' := hE₂img ▸ image_subset_image hE'
  have hdense' : (P'.card : ℝ) ≤ C₂ * (E'.image osEmb).card := by
    rw [card_image_of_injective _ osEmb_injective, ← hE₂card]; exact hdense
  have h := os_coarse_nonconc_subset_of_uniform hk hkn hU hP' hsub'' (hE'ne.image _) hC₂ hdense'
    (Nat.zero_le _)
  rw [osSlopeGrid_zero hj, image_image] at h
  have e : (osAnc j n ∘ osEmb) = osEmb ∘ fun k => k / 2 ^ (n - j) := by
    funext k; simp only [Function.comp_apply, osAnc_osEmb]
  rw [e, ← image_image] at h
  exact h.deltaSetZ hs1

end

end Kolmogorov.PointToSet
