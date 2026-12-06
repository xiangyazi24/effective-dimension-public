/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSRenorm
import EffectiveDimension.Distance.RW67Reg
import EffectiveDimension.Distance.OSThm421

/-!
# Orponen–Shmerkin 2301.10199, proof of Theorem 5.2: regularity of the blow-ups

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Lemma 5.15, Corollary 5.16 and Remark 4.3
(text l. 1111–1120, 2289–2356).

* `OSRegW.of_upper`: the scale-invariant upper bound of Definition 4.2(ii) in the form of
  `OSRegular` (cells of `P` at level `l'` inside a level-`l` cell) gives the window form `OSRegW`
  with constant `9C`.
* `OSRegW.mono_set`, `OSRegW.resc`: subsets and blow-ups `S_q` of level-`N` cells of `P` keep the
  constant (Remark 4.3, upper bound part of (5.17)).
* `OSRegW.image_swap`, `OSRegW.image_refl`: the transpose `(x, y) ↦ (y, x)` and the map
  `(x, y) ↦ (y, 2^n - 1 - x)` keep the constant. They turn the projections along tubes of slope
  `θ ≤ 0`, resp. `θ ≥ 0`, into the projections `π_l`, `l ∈ [0, 1)`, of Corollary 4.9.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem ediv_le_ediv_add_one_of_le {x c : ℤ} {D : ℤ} (hD : 0 < D) (h : x ≤ c + D) :
    x / D ≤ c / D + 1 := by
  have := Int.ediv_le_ediv hD h
  rwa [show c + D = c + 1 * D by ring, Int.add_mul_ediv_right _ _ hD.ne'] at this

theorem ediv_sub_one_le_ediv_of_le {x c : ℤ} {D : ℤ} (hD : 0 < D) (h : c - D ≤ x) :
    c / D - 1 ≤ x / D := by
  have := Int.ediv_le_ediv hD h
  rwa [show c - D = c + (-1) * D by ring, Int.add_mul_ediv_right _ _ hD.ne'] at this

/-- Definition 4.2(ii) in cell form gives the window form, with constant `9C`. -/
theorem OSRegW.of_upper {n : ℕ} {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p)
    (hup : ∀ l l', l ≤ l' → l' ≤ n → ∀ Q : ℤ × ℤ,
      ((((P.filter fun p => osAnc l n p = Q).image (osAnc l' n)).card : ℕ) : ℝ) ≤
        C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))) :
    OSRegW n t (9 * C) P := by
  classical
  intro a ha c j
  unfold osWin
  rcases le_or_gt j a with hja | hja
  · set l := a - j
    set D : ℤ := 2 ^ j
    have hD : 0 < D := by positivity
    set R : ℤ × ℤ → ℤ × ℤ := fun d => (c.1 / D + d.1, c.2 / D + d.2)
    have hsub : (P.image (osAnc a n)).filter (osInWin c j) ⊆
        (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).biUnion
          fun d => (P.filter fun p => osAnc l n p = R d).image (osAnc a n) := by
      intro V hV
      obtain ⟨hV1, hw1, hw2⟩ := mem_filter.mp hV
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hV1
      have hanc : osAnc l n p = ((osAnc a n p).1 / D, (osAnc a n p).2 / D) := by
        rw [← osAnc_comp (show l ≤ a by omega) ha, osAnc_eq]
        simp only [D, show a - l = j by omega]
      rw [abs_le] at hw1 hw2
      refine mem_biUnion.mpr ⟨((osAnc a n p).1 / D - c.1 / D, (osAnc a n p).2 / D - c.2 / D),
        ?_, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩, rfl⟩⟩
      · have a1 := ediv_le_ediv_add_one_of_le hD (show (osAnc a n p).1 ≤ c.1 + D by linarith)
        have a2 := ediv_sub_one_le_ediv_of_le hD (show c.1 - D ≤ (osAnc a n p).1 by linarith)
        have a3 := ediv_le_ediv_add_one_of_le hD (show (osAnc a n p).2 ≤ c.2 + D by linarith)
        have a4 := ediv_sub_one_le_ediv_of_le hD (show c.2 - D ≤ (osAnc a n p).2 by linarith)
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · rw [hanc]; simp [R]
    have hcard := card_le_card hsub
    have h2 := card_biUnion_le (s := Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1)
      (t := fun d => (P.filter fun p => osAnc l n p = R d).image (osAnc a n))
    have h3 : ∀ d ∈ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1,
        (((P.filter fun p => osAnc l n p = R d).image (osAnc a n)).card : ℝ) ≤
          C * (2 : ℝ) ^ (t * (j : ℝ)) := fun d _ => by
      have := hup l a (by omega) ha (R d)
      rwa [show a - l = j by omega] at this
    have h9 : (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).card = 9 := by rfl
    calc (((P.image (osAnc a n)).filter (osInWin c j)).card : ℝ)
        ≤ ∑ d ∈ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1,
            (((P.filter fun p => osAnc l n p = R d).image (osAnc a n)).card : ℝ) := by
          exact_mod_cast hcard.trans h2
      _ ≤ ∑ _d ∈ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1, C * (2 : ℝ) ^ (t * (j : ℝ)) := sum_le_sum h3
      _ = 9 * C * (2 : ℝ) ^ (t * (j : ℝ)) := by rw [sum_const, h9]; simp; ring
  · have hP0 : P.filter (fun p => osAnc 0 n p = (0, 0)) = P := by
      refine filter_true_of_mem fun p hp => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp
      exact (osAnc_zero_eq_zero_iff n p).mpr ⟨⟨h1, h2⟩, h3, h4⟩
    have h1 := hup 0 a (Nat.zero_le _) ha (0, 0)
    rw [hP0, Nat.sub_zero] at h1
    have h2 : (2 : ℝ) ^ (t * (a : ℝ)) ≤ (2 : ℝ) ^ (t * (j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hja.le) ht)
    have h3 : (((P.image (osAnc a n)).filter (osInWin c j)).card : ℝ) ≤
        (P.image (osAnc a n)).card := by exact_mod_cast card_le_card (filter_subset _ _)
    have h4 : C * (2 : ℝ) ^ (t * (j : ℝ)) ≤ 9 * C * (2 : ℝ) ^ (t * (j : ℝ)) := by
      have : 0 ≤ C * (2 : ℝ) ^ (t * (j : ℝ)) := by positivity
      linarith
    calc _ ≤ _ := h3
      _ ≤ C * (2 : ℝ) ^ (t * (a : ℝ)) := h1
      _ ≤ C * (2 : ℝ) ^ (t * (j : ℝ)) := mul_le_mul_of_nonneg_left h2 hC
      _ ≤ _ := h4

theorem OSRegW.mono_set {n : ℕ} {t C : ℝ} {P S : Finset (ℤ × ℤ)} (h : OSRegW n t C P)
    (hSP : S ⊆ P) : OSRegW n t C S := fun a ha c j =>
  le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (image_subset_image hSP)))
    (h a ha c j)

/-- **Remark 4.3** (upper bound): the blow-up `S_q` of level-`N` cells of `P` inside the
level-`m` cell `q`. -/
theorem OSRegW.resc {n m N : ℕ} (hmN : m ≤ N) (hNn : N ≤ n) {t C : ℝ} {P S : Finset (ℤ × ℤ)}
    (h : OSRegW n t C P) (hS : S ⊆ P.image (osAnc N n)) (q : ℤ × ℤ) :
    OSRegW (N - m) t C (S.image (osResc m N q)) := by
  classical
  have h1 := (h.mono_set (filter_subset (fun p => osAnc N n p ∈ S) P)).renorm
    (j := N - m) (b := N) (by omega) hNn q
  have e : osRenP n N (N - m) q (P.filter fun p => osAnc N n p ∈ S) = S.image (osResc m N q) := by
    unfold osRenP
    have e1 : (P.filter fun p => osAnc N n p ∈ S).image (osAnc N n) = S := by
      ext x; constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hp).2
      · intro hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hS hx)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, hx⟩)
    rw [e1]
    refine image_congr fun x _ => Prod.ext ?_ ?_ <;> simp [osShift, osResc]
  rwa [e] at h1

/-- Images under a map commuting with the dyadic ancestors and moving windows to windows. -/
theorem OSRegW.image_of_comm {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P)
    (φ : ℤ × ℤ → ℤ × ℤ) (ψ : ℕ → ℤ × ℤ → ℤ × ℤ)
    (hcomm : ∀ a ≤ n, ∀ p, osAnc a n (φ p) = ψ a (osAnc a n p))
    (hwin : ∀ a ≤ n, ∀ (c : ℤ × ℤ) (j : ℕ), ∃ c' : ℤ × ℤ, ∀ q, osInWin c j (ψ a q) ↔ osInWin c' j q) :
    OSRegW n t C (P.image φ) := by
  classical
  intro a ha c j
  obtain ⟨c', hc'⟩ := hwin a ha c j
  unfold osWin
  have e : (P.image φ).image (osAnc a n) = (P.image (osAnc a n)).image (ψ a) := by
    rw [image_image, image_image]; exact image_congr fun p _ => hcomm a ha p
  rw [e, filter_image]
  refine le_trans (Nat.cast_le.mpr card_image_le) (le_trans ?_ (h a ha c' j))
  unfold osWin
  refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, (hc' x).mp hx.2⟩

/-- `(M D - 1 - x) / D = M - 1 - x / D`. -/
theorem ediv_refl {D : ℤ} (hD : 0 < D) (M x : ℤ) : (M * D - 1 - x) / D = M - 1 - x / D := by
  have hx := Int.mul_ediv_add_emod x D
  have hr0 := Int.emod_nonneg x hD.ne'
  have hr1 := Int.emod_lt_of_pos x hD
  have e : M * D - 1 - x = (D - 1 - x % D) + (M - 1 - x / D) * D := by
    linear_combination hx
  rw [e, Int.add_mul_ediv_right _ _ hD.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- The transpose `(x, y) ↦ (y, x)`. -/
def osSwap (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1)

/-- The map `(x, y) ↦ (y, 2^n - 1 - x)`. -/
def osSwapRefl (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, 2 ^ n - 1 - p.1)

theorem osSwap_injective : Function.Injective osSwap := fun p q h => by
  simp only [osSwap, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1

theorem osSwapRefl_injective (n : ℕ) : Function.Injective (osSwapRefl n) := fun p q h => by
  simp only [osSwapRefl, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.1

theorem OSRegW.image_swap {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P) :
    OSRegW n t C (P.image osSwap) := by
  refine h.image_of_comm osSwap (fun _ => osSwap) (fun a _ p => ?_) (fun a _ c j => ⟨osSwap c, fun q => ?_⟩)
  · simp [osSwap, osAnc_eq]
  · simp only [osInWin, osSwap]; exact and_comm

theorem OSRegW.image_refl {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P) :
    OSRegW n t C (P.image (osSwapRefl n)) := by
  refine h.image_of_comm (osSwapRefl n) (fun a => osSwapRefl a) (fun a ha p => ?_)
    (fun a _ c j => ⟨(2 ^ a - 1 - c.2, c.1), fun q => ?_⟩)
  · have hD : (0 : ℤ) < 2 ^ (n - a) := by positivity
    have e : (2 : ℤ) ^ n = 2 ^ a * 2 ^ (n - a) := by rw [← pow_add]; congr 1; omega
    simp only [osSwapRefl, osAnc_eq, Prod.mk.injEq, true_and]
    rw [e, ediv_refl hD]
  · simp only [osInWin, osSwapRefl]
    rw [and_comm, show (2 : ℤ) ^ a - 1 - q.1 - c.2 = -(q.1 - (2 ^ a - 1 - c.2)) by ring, abs_neg]

theorem osSwap_unit {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) : osAnc 0 n (osSwap p) = (0, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact (osAnc_zero_eq_zero_iff n _).mpr ⟨⟨h3, h4⟩, h1, h2⟩

theorem osSwapRefl_unit {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) :
    osAnc 0 n (osSwapRefl n p) = (0, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact (osAnc_zero_eq_zero_iff n _).mpr ⟨⟨h3, h4⟩, by simp [osSwapRefl]; omega,
    by simp [osSwapRefl]; omega⟩

end

end Kolmogorov.PointToSet
