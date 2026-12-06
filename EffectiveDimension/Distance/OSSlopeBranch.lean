/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSBranchScale
import EffectiveDimension.Distance.OSLemma314

/-!
# Orponen–Shmerkin 2301.10199, a uniform slope set with a branching scale

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.5 (text l. 1442–1520): Corollary 2.17 on the
scales `2^{-jT}`, the branching function `β` of the uniform subset, Lemma 2.24, Corollary 2.13 and
Lemma 2.26.

`os_slope_branch`: let `E ⊆ [0, 2^n)` be a `(2^{-n}, s, C)`-set of slopes and `n ≤ T m < n + T`.
Written at level `T m` (as `E · 2^{Tm - n}`), `E` has a `{2^{-jT}}`-uniform subset `E_u` with
`|E| ≤ (4T + 2)^m |E_u|`. If the branching error `log₂(C 2^T (4T+2)^m) / T` is small against `ζ m`,
there is `h = T m̄` with `ζ n / 12 ≤ h`, `3 h < n + T`, such that, writing `E_a` for the level-`2h`
parents of `E_u`:
* the fibres of `E_u` over `E_a`, and of `E_a` over its level-`h` parents, have constant sizes;
* every `E' ⊆ E_a` with `|E_a| ≤ D |E'|` is a `(2^{-2h}, s, 6 C 2^T (4T+2)^m D)`-set
  (Corollary 2.20);
* the renormalisation of `E_a` inside every level-`h` cell is a `(2^{-h}, s - ζ, 6 · 2^T)`-set
  (Lemma 2.26 at the branching scale of Corollary 2.13).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The slope `k` of level `n` as the cell `(k 2^d, 0)` of level `n + d`. -/
def osRefEmb (d : ℕ) (k : ℤ) : ℤ × ℤ := osEmb (k * 2 ^ d)

theorem osRefEmb_injective (d : ℕ) : Function.Injective (osRefEmb d) := fun a b h =>
  mul_right_cancel₀ (by positivity : (2 : ℤ) ^ d ≠ 0) (osEmb_injective h)

theorem osAnc_osRefEmb {c n d N : ℕ} (hc : c ≤ n) (hN : N = n + d) (k : ℤ) :
    osAnc c N (osRefEmb d k) = osEmb (k / 2 ^ (n - c)) := by
  rw [osRefEmb, osAnc_osEmb, hN, show n + d - c = (n - c) + d by omega, mul_two_pow_ediv_two_pow]

/-- **OS §4.5**: a uniform subset of a slope set, with a branching scale. -/
theorem os_slope_branch {s C ζ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hζ : 0 < ζ) (hζs : ζ ≤ s)
    (hC1 : 1 ≤ C) {n T m : ℕ} (hT : 1 ≤ T) (hTm : n ≤ T * m) (hTm' : T * m < n + T)
    (hnT : 2 * T ≤ n) {E : Finset ℤ} (hE : ∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n)
    (hEd : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s C E)
    (hm : 6 * (Real.logb 2 (C * 2 ^ T * (4 * T + 2) ^ m) / T) + 24 ≤ ζ * m) :
    ∃ h : ℕ, ζ * n / 12 ≤ h ∧ 3 * h < n + T ∧ 2 * h < n ∧
    ∃ Eu ⊆ E, Eu.Nonempty ∧ (E.card : ℝ) ≤ (4 * T + 2) ^ m * Eu.card ∧
      (∃ K : ℕ, ∀ R ∈ Eu.image (· / 2 ^ (n - 2 * h)),
        (Eu.filter (· / 2 ^ (n - 2 * h) = R)).card = K) ∧
      (∃ K : ℕ, ∀ R ∈ (Eu.image (· / 2 ^ (n - 2 * h))).image (· / 2 ^ h),
        ((Eu.image (· / 2 ^ (n - 2 * h))).filter (· / 2 ^ h = R)).card = K) ∧
      (∀ E' ⊆ Eu.image (· / 2 ^ (n - 2 * h)), E'.Nonempty → ∀ D : ℝ, 0 ≤ D →
        ((Eu.image (· / 2 ^ (n - 2 * h))).card : ℝ) ≤ D * E'.card →
        IsDeltaSetZ ((2 : ℝ) ^ (-((2 * h : ℕ) : ℝ))) s
          (6 * (C * 2 ^ T * (4 * T + 2) ^ m * D)) E') ∧
      ∀ R ∈ (Eu.image (· / 2 ^ (n - 2 * h))).image (· / 2 ^ h),
        IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) (s - ζ) (6 * 2 ^ T)
          (((Eu.image (· / 2 ^ (n - 2 * h))).filter (· / 2 ^ h = R)).image
            (· - R * 2 ^ h)) := by
  classical
  set d := T * m - n with hd
  have hdT : d ≤ T := by omega
  have hN : T * m = n + d := by omega
  set C₁ : ℝ := C * 2 ^ T * (4 * T + 2) ^ m with hC₁
  have h2T : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have h4T : (1 : ℝ) ≤ (4 * T + 2) ^ m := one_le_pow₀ (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith)
  have hC₁1 : 1 ≤ C₁ := by
    have : (1 : ℝ) ≤ C * 2 ^ T := by nlinarith
    nlinarith
  -- the refined slope set at level `T m`
  have hF : IsDeltaSetZ ((2 : ℝ) ^ (-((T * m : ℕ) : ℝ))) s (C * 2 ^ T) (E.image (· * 2 ^ d)) := by
    have h1 := hEd.refine (d := d) hs0.le hs1
    rw [← hN] at h1
    exact IsDeltaSetZ.mono_const (by positivity) h1
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hdT) (by linarith))
  have hFe := hF.dyadic hs0.le
  have hP0 : (E.image (· * 2 ^ d)).image osEmb = E.image (osRefEmb d) := by
    rw [image_image]; rfl
  have hk : Monotone (T * ·) := fun a b h => Nat.mul_le_mul_left T h
  obtain ⟨P', hP'sub, hP'ne, Nf, hU, hcard⟩ := os_uniform_subset hk rfl hFe.1
  have hprod : (∏ i ∈ range m, (4 * ((T * (i + 1) - T * i : ℕ) : ℝ) + 2)) = (4 * T + 2) ^ m := by
    have e : ∀ i, T * (i + 1) - T * i = T := fun i => by rw [Nat.mul_succ]; omega
    simp only [e, prod_const, card_range]
  have hP'nc : IsDyadicNonconcentrated (T * m) s C₁ P' :=
    hFe.subset_dense hP'sub hP'ne (by positivity) (by rw [← hprod]; exact hcard)
  have hcell : ∀ p ∈ P', OSUnitCell (T * m) p := by
    intro p hp
    have hp' := hP'sub hp
    rw [hP0] at hp'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp'
    obtain ⟨h0, h1⟩ := hE k hk
    have h2 : (0 : ℤ) < 2 ^ d := by positivity
    show 0 ≤ k * 2 ^ d ∧ k * 2 ^ d < 2 ^ (T * m) ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 2 ^ (T * m)
    refine ⟨by positivity, ?_, le_rfl, by positivity⟩
    rw [hN, pow_add]; exact mul_lt_mul_of_pos_right h1 h2
  have hTpos : 0 < T := hT
  have hlow : ∀ i, i ≤ m → s * i - Real.logb 2 C₁ / T ≤ osLogf T Nf i := fun i hi =>
    os_logf_lower hTpos hP'ne hcell hU hP'nc hi
  have hup : ∀ i, i ≤ m → osLogf T Nf i ≤ 2 * i := by
    intro i
    induction i with
    | zero => intro _; simp [osLogf_zero]
    | succ i ih =>
      intro hi
      have h1 := (osLogf_inc hTpos hP'ne hU (i := i) (by omega)).2
      have h2 := ih (by omega)
      push_cast; linarith
  have hEerr : 0 ≤ Real.logb 2 C₁ / T :=
    div_nonneg (Real.logb_nonneg one_lt_two hC₁1) (Nat.cast_nonneg _)
  obtain ⟨mb, hmb1, hmb2, hmb3⟩ := exists_branch_scale hζ hζs (hζs.trans hs1) hEerr hm hlow hup
  set h := T * mb with hh
  have h3 : 3 * h < n + T := by
    have : 3 * (T * mb) ≤ T * m := by
      have := Nat.mul_le_mul_left T hmb2; linarith [this]
    omega
  have h2n : 2 * h < n := by omega
  have hζh : ζ * n / 12 ≤ h := by
    have hhR : (h : ℝ) = T * mb := by rw [hh]; push_cast; ring
    have hTmR : (n : ℝ) ≤ T * m := by exact_mod_cast hTm
    have h1 := mul_le_mul_of_nonneg_left hmb1 (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
    have h2 := mul_le_mul_of_nonneg_left hTmR hζ.le
    rw [hhR]; nlinarith
  have e2 : T * (2 * mb) = 2 * h := by rw [hh]; ring
  have e3 : T * (2 * mb) - T * mb = h := by rw [e2]; omega
  refine ⟨h, hζh, h3, h2n, ?_⟩
  -- the uniform subset as a set of slopes
  set Eu := E.filter fun k => osRefEmb d k ∈ P' with hEu
  have hEuimg : Eu.image (osRefEmb d) = P' := by
    ext q
    simp only [hEu, mem_image, mem_filter]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩; exact hk
    · intro hq
      have hq' := hP'sub hq
      rw [hP0] at hq'
      obtain ⟨k, hkE, rfl⟩ := mem_image.mp hq'
      exact ⟨k, ⟨hkE, hq⟩, rfl⟩
  have hEucard : Eu.card = P'.card := by
    rw [← hEuimg, card_image_of_injective _ (osRefEmb_injective d)]
  have hEcard : E.card = ((E.image (· * 2 ^ d)).image osEmb).card := by
    rw [hP0, card_image_of_injective _ (osRefEmb_injective d)]
  have hEune : Eu.Nonempty := by rw [← card_pos, hEucard]; exact card_pos.2 hP'ne
  -- translations between `P'` and `Eu`
  have hfilt : ∀ c, c ≤ n → ∀ R : ℤ, P'.filter (fun p => osAnc c (T * m) p = osEmb R) =
      (Eu.filter fun k => k / 2 ^ (n - c) = R).image (osRefEmb d) := by
    intro c hc R
    rw [← hEuimg, filter_image]
    congr 1
    refine filter_congr fun k _ => ?_
    rw [osAnc_osRefEmb hc hN, osEmb_injective.eq_iff]
  have himg : ∀ c, c ≤ n → P'.image (osAnc c (T * m)) =
      (Eu.image (· / 2 ^ (n - c))).image osEmb := by
    intro c hc
    rw [← hEuimg, image_image, image_image]
    exact image_congr fun k _ => by simp only [Function.comp_apply, osAnc_osRefEmb hc hN]
  have hfcard : ∀ c, c ≤ n → ∀ R : ℤ, (P'.filter (fun p => osAnc c (T * m) p = osEmb R)).card =
      (Eu.filter fun k => k / 2 ^ (n - c) = R).card := fun c hc R => by
    rw [hfilt c hc R, card_image_of_injective _ (osRefEmb_injective d)]
  have hmem : ∀ c, c ≤ n → ∀ R ∈ Eu.image (· / 2 ^ (n - c)),
      osEmb R ∈ P'.image (osAnc c (T * m)) := fun c hc R hR => by
    rw [himg c hc]; exact mem_image_of_mem _ hR
  -- fibre sizes
  set q2 : ℤ → ℤ := (· / 2 ^ (n - 2 * h)) with hq2
  set K := ∏ i ∈ Ico (2 * mb) m, Nf i with hK
  have hU2 : ∀ R ∈ Eu.image q2, (Eu.filter (q2 · = R)).card = K := by
    intro R hR
    have h1 := card_filter_of_uniform hk rfl (m - 2 * mb) (2 * mb) (by omega)
      (hU.mono_lo (Nat.zero_le _)) (osEmb R) (by
        show osEmb R ∈ P'.image (osAnc (T * (2 * mb)) (T * m))
        rw [e2]; exact hmem _ h2n.le R hR)
    have h2 : (P'.filter fun p => osAnc (T * (2 * mb)) (T * m) p = osEmb R).card = K := h1
    rw [e2, hfcard _ h2n.le] at h2
    exact h2
  have hK0 : 0 < K := by
    obtain ⟨k, hk⟩ := hEune
    rw [← hU2 (q2 k) (mem_image_of_mem _ hk)]
    exact card_pos.2 ⟨k, mem_filter.2 ⟨hk, rfl⟩⟩
  have hEuK : Eu.card = K * (Eu.image q2).card := by
    rw [← card_filter_mem_of_const_fibre hU2 subset_rfl]
    congr 1
    exact (filter_true_of_mem fun k hk => mem_image_of_mem _ hk).symm
  set Ea := Eu.image q2 with hEa
  have hq2h : ∀ k : ℤ, q2 k / 2 ^ h = k / 2 ^ (n - h) := fun k => by
    rw [hq2]; simp only
    rw [ediv_two_pow_ediv_two_pow]; congr 2; omega
  refine ⟨Eu, filter_subset _ _, hEune, ?_, ⟨K, hU2⟩, ?_, ?_, ?_⟩
  · -- density of the uniform subset
    rw [hEcard, hEucard, ← hprod]; exact hcard
  · -- fibres of `Ea` over level `h`
    set K₁ := ∏ i ∈ Ico mb m, Nf i
    refine ⟨K₁ / K, fun R hR => ?_⟩
    have hRh : R ∈ Eu.image (· / 2 ^ (n - h)) := by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hR
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
      exact mem_image.2 ⟨k, hk, (hq2h k).symm⟩
    have h1 := card_filter_of_uniform hk rfl (m - mb) mb (by omega)
      (hU.mono_lo (Nat.zero_le _)) (osEmb R) (hmem _ (by omega) R hRh)
    have h1' : (Eu.filter fun k => k / 2 ^ (n - h) = R).card = K₁ := by
      rw [← hfcard _ (by omega)]; exact h1
    have h2 := card_filter_mem_of_const_fibre hU2 (filter_subset (· / 2 ^ h = R) Ea)
    have e : (Eu.filter fun k => q2 k ∈ Ea.filter (· / 2 ^ h = R)) =
        Eu.filter fun k => k / 2 ^ (n - h) = R := by
      refine filter_congr fun k hk => ?_
      rw [mem_filter, hq2h]
      exact ⟨fun h => h.2, fun h => ⟨mem_image_of_mem _ hk, h⟩⟩
    rw [e, h1'] at h2
    exact (Nat.div_eq_of_eq_mul_right hK0 h2).symm
  · -- coarse nonconcentration (Corollary 2.20)
    intro E' hE' hE'ne D hD hdense
    set E4 := Eu.filter fun k => q2 k ∈ E' with hE4
    have hE4card : E4.card = K * E'.card := card_filter_mem_of_const_fibre hU2 hE'
    have hP4sub : E4.image (osRefEmb d) ⊆ P' := hEuimg ▸ image_subset_image (filter_subset _ _)
    have hE4img : E4.image q2 = E' := by
      ext R
      simp only [hE4, mem_image, mem_filter]
      constructor
      · rintro ⟨k, ⟨-, hk⟩, rfl⟩; exact hk
      · intro hR
        obtain ⟨k, hk, rfl⟩ := mem_image.mp (hE' hR)
        exact ⟨k, ⟨hk, hR⟩, rfl⟩
    have hP4ne : (E4.image (osRefEmb d)).Nonempty := by
      rw [image_nonempty, ← image_nonempty (f := q2), hE4img]; exact hE'ne
    have hdense' : (P'.card : ℝ) ≤ D * (E4.image (osRefEmb d)).card := by
      rw [card_image_of_injective _ (osRefEmb_injective d), ← hEucard, hEuK, hE4card]
      push_cast
      have hK0' : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    have h1 := os_coarse_nonconc_subset_of_uniform hk rfl hU hP'nc hP4sub hP4ne hD hdense'
      (j := 2 * mb) (by omega)
    have e4 : (E4.image (osRefEmb d)).image (osAnc (T * (2 * mb)) (T * m)) = E'.image osEmb := by
      rw [← hE4img, image_image, image_image, e2]
      exact image_congr fun k _ => by
        simp only [Function.comp_apply, osAnc_osRefEmb h2n.le hN]; rfl
    have h2 : IsDyadicNonconcentrated (T * (2 * mb)) s (C₁ * D) (E'.image osEmb) := by
      rw [← e4]; exact h1
    have h3 := h2.deltaSetZ hs1
    rw [e2] at h3
    exact h3
  · -- branching (Lemma 2.26)
    intro R hR
    have hRh : R ∈ Eu.image (· / 2 ^ (n - h)) := by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hR
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
      exact mem_image.2 ⟨k, hk, (hq2h k).symm⟩
    have hR' : osEmb R ∈ P'.image (osAnc (T * mb) (T * m)) := hmem _ (by omega) R hRh
    have hlow' : ∀ x, mb ≤ x → x ≤ 2 * mb →
        osLogf T Nf mb + (s - ζ) * ((x : ℝ) - mb) - 0 ≤ osLogf T Nf x := fun x h1 h2 => by
      have := hmb3 x h1 (by omega); linarith
    have h1 := os_renorm_nonconc_of_logf hTpos hP'ne hU (a := mb) (b := 2 * mb) (by omega)
      (by omega) (by linarith) hlow' hR'
    rw [e3, hfilt h (by omega), image_image, image_image] at h1
    have e5 : ((Eu.filter fun k => k / 2 ^ (n - h) = R).image
        ((osResc (T * mb) (T * (2 * mb)) (osEmb R) ∘ osAnc (T * (2 * mb)) (T * m)) ∘ osRefEmb d)) =
        (((Ea.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)).image osEmb) := by
      rw [hEa, filter_image, image_image, image_image]
      have e6 : (Eu.filter fun k => q2 k / 2 ^ h = R) = Eu.filter fun k => k / 2 ^ (n - h) = R :=
        filter_congr fun k _ => by rw [hq2h]
      simp only [Function.comp_def] at e6 ⊢
      rw [e6]
      refine image_congr fun k _ => ?_
      rw [e2, osAnc_osRefEmb h2n.le hN, show T * mb = h from rfl]
      simp only [osResc, osEmb, show 2 * h - h = h by omega, hq2]
      ext <;> simp; ring
    rw [e5] at h1
    have h2 := h1.deltaSetZ (by linarith)
    refine h2.mono_const (by positivity) ?_
    have : (2 : ℝ) ^ ((T : ℝ) * (s - ζ + 0)) ≤ 2 ^ T := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
        nlinarith)
    linarith

end

end Kolmogorov.PointToSet
