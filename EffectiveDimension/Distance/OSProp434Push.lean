/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp434
import EffectiveDimension.Distance.OSSlopeBranch

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.34: tools for the coarse scale

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.5 (text l. 1470–1660) and Notation 4.49.

* `OSBranchCounter`: the configuration that Proposition 4.34 produces at the scale `δ̄ = 2^{-2h}`
  (Notation 4.49): regular Frostman weights, a `(δ̄, s)`-set of slopes `E` whose renormalisations
  `E_I`, `I ∈ D_{2^{-h}}(E)`, are `(2^{-h}, s - ζ)`-sets, and the counter assumption (4.35), all with
  constants `δ̄^{-κ}`.
* `osUnitMass_high_push`: high multiplicity at the coarse level `a` passes to the configuration pushed
  forward to level `a` (Lemma 4.6 with `R = 1`), the slope moving to its level-`a` parent.
* `os_slope_reuniform`: the final refinement `E''` of the proof (text l. 1645–1660): a subset `E` of
  density `1/D` in a set `E_b` whose level-`h` fibres have constant size and `(2^{-h}, s', C')`-sets
  as renormalisations has a further subset `E''` with `|E| ≤ (4h + 2)^2 |E''|` whose renormalisations
  are `(2^{-h}, s', C' D (4h + 2)^2)`-sets.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Proposition 4.34 / Notation 4.49**: the configuration at the scale `2^{-2h}`. -/
def OSBranchCounter (ω s ζ σ t κ : ℝ) (h : ℕ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (E : Finset ℤ) : Prop :=
  OSFrostW (2 * h) t ((2 : ℝ) ^ (κ * (2 * h : ℕ))) P w ∧
  OSRegW (2 * h) t ((2 : ℝ) ^ (κ * (2 * h : ℕ))) P ∧
  (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ (2 * h)) ∧
  IsDeltaSetZ ((2 : ℝ) ^ (-((2 * h : ℕ) : ℝ))) s ((2 : ℝ) ^ (κ * (2 * h : ℕ))) E ∧
  (∀ R ∈ E.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) (s - ζ)
    ((2 : ℝ) ^ (κ * (2 * h : ℕ))) ((E.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h))) ∧
  ∀ k ∈ E, (2 : ℝ) ^ (-(κ * (2 * h : ℕ))) < osUnitMass (2 * h)
    (osHigh ω (2 * h) (2 * h) (2 * h) (k * (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ)))
      ((2 : ℝ) ^ (σ * (2 * h : ℕ))) P) w

/-- **Lemma 4.6** at `R = 1`: coarse high multiplicity survives the push forward to level `a`. -/
theorem osUnitMass_high_push {ω : ℝ} {n a : ℕ} (han : a ≤ n) (t : ℝ) {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {l l' M : ℝ} (hl : |l - l'| ≤ (2 : ℝ) ^ (-(a : ℝ))) :
    osUnitMass n (osHigh ω n a a l M P) w ≤
      osUnitMass a (osHigh (ω + 1) a a a l' M (osRenP n a a 0 P)) (osRenW t n a a 0 P w) := by
  classical
  set G := (osHigh ω n a a l M P).filter fun p => osAnc 0 n p = (0, 0) with hG
  have hGP : G ⊆ P := fun p hp => (mem_filter.1 (mem_filter.1 hp).1).1
  have hGB : ∀ p ∈ G, osAnc (a - a) n p = 0 := fun p hp => by
    rw [Nat.sub_self]; exact (mem_filter.1 hp).2
  have hS : ∀ p ∈ G, osAnc a n p - osShift a 0 ∈ osHigh (ω + 1) a a a l' M (osRenP n a a 0 P) := by
    intro p hp
    obtain ⟨hpH, -⟩ := mem_filter.1 hp
    obtain ⟨hpP, hM⟩ := mem_filter.1 hpH
    refine mem_filter.2 ⟨mem_image.2 ⟨osAnc a n p, mem_image_of_mem _ hpP, rfl⟩, ?_⟩
    exact hM.trans (by exact_mod_cast osMult_le_renorm hl 0 p)
  have h := osUnitMass_renorm_ge (le_refl a) han (t := t) hw 0 hGP hGB hS
  have e : (2 : ℝ) ^ (t * ((a - a : ℕ) : ℝ)) = 1 := by simp
  rw [e, one_mul] at h
  exact h

/-- Slopes and their level-`a` parents are `2^{-a}`-close. -/
theorem abs_slope_sub_parent_le {a n : ℕ} (han : a ≤ n) (k : ℤ) :
    |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - ((k / 2 ^ (n - a) : ℤ) : ℝ) * (2 : ℝ) ^ (-(a : ℝ))| ≤
      (2 : ℝ) ^ (-(a : ℝ)) := by
  obtain ⟨h1, h2⟩ := ediv_two_pow_bounds han k
  rw [abs_le]; constructor <;> nlinarith

/-- **The refinement `E''`** at the end of the proof of Proposition 4.34. -/
theorem os_slope_reuniform {s' C' D : ℝ} {h : ℕ} {Eb E : Finset ℤ} (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hsub : E ⊆ Eb) (hne : E.Nonempty) {K : ℕ}
    (hK : ∀ R ∈ Eb.image (· / 2 ^ h), (Eb.filter (· / 2 ^ h = R)).card = K)
    (hbr : ∀ R ∈ Eb.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s' C'
      ((Eb.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)))
    (hdense : (Eb.card : ℝ) ≤ D * E.card) :
    ∃ E'' ⊆ E, E''.Nonempty ∧ (E.card : ℝ) ≤ (4 * h + 2) ^ 2 * E''.card ∧
      ∀ R ∈ E''.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s'
        (C' * (D * (4 * h + 2) ^ 2)) ((E''.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)) := by
  classical
  have hk : Monotone (h * ·) := fun a b hab => Nat.mul_le_mul_left h hab
  have hkn : h * 2 = 2 * h := mul_comm h 2
  obtain ⟨P'', hP''sub, hP''ne, Nf, hU, hcard⟩ := os_uniform_subset hk hkn (hne.image osEmb)
  have hprod : (∏ i ∈ range 2, (4 * ((h * (i + 1) - h * i : ℕ) : ℝ) + 2)) = (4 * h + 2) ^ 2 := by
    have e : ∀ i, h * (i + 1) - h * i = h := fun i => by rw [Nat.mul_succ]; omega
    simp only [e, prod_const, card_range]
  set E'' := E.filter fun k => osEmb k ∈ P'' with hE''
  have hE''img : E''.image osEmb = P'' := by
    ext q
    simp only [hE'', mem_image, mem_filter]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩; exact hk
    · intro hq
      obtain ⟨k, hkE, rfl⟩ := mem_image.mp (hP''sub hq)
      exact ⟨k, ⟨hkE, hq⟩, rfl⟩
  have hE''card : E''.card = P''.card := by
    rw [← hE''img, card_image_of_injective _ osEmb_injective]
  have hE''ne : E''.Nonempty := by rw [← card_pos, hE''card]; exact card_pos.2 hP''ne
  have hanc : ∀ k : ℤ, osAnc (h * 1) (2 * h) (osEmb k) = osEmb (k / 2 ^ h) := fun k => by
    rw [osAnc_osEmb, show 2 * h - h * 1 = h by omega]
  set N1 := Nf 1
  have hfib : ∀ R ∈ E''.image (· / 2 ^ h), (E''.filter (· / 2 ^ h = R)).card = N1 := by
    intro R hR
    have hQ : osEmb R ∈ P''.image (osAnc (h * 1) (2 * h)) := by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hR
      rw [← hE''img, image_image]
      exact mem_image.2 ⟨k, hk, by simp only [Function.comp_apply, hanc]⟩
    have h1 : (P''.filter fun p => osAnc (h * 1) (2 * h) p = osEmb R).card =
        ∏ i ∈ Ico 1 2, Nf i :=
      card_filter_of_uniform hk hkn 1 1 (by norm_num) (hU.mono_lo (by norm_num)) (osEmb R) hQ
    rw [Nat.Ico_succ_singleton, prod_singleton, ← hE''img, filter_image,
      card_image_of_injective _ osEmb_injective] at h1
    refine Eq.trans ?_ h1
    congr 1
    exact filter_congr fun k _ => by rw [hanc, osEmb_injective.eq_iff]
  have hE''N : E''.card = N1 * (E''.image (· / 2 ^ h)).card := by
    rw [← card_filter_mem_of_const_fibre hfib subset_rfl]
    congr 1
    exact (filter_true_of_mem fun k hk => mem_image_of_mem _ hk).symm
  have hEbK : Eb.card = K * (Eb.image (· / 2 ^ h)).card := by
    rw [← card_filter_mem_of_const_fibre hK subset_rfl]
    congr 1
    exact (filter_true_of_mem fun k hk => mem_image_of_mem _ hk).symm
  have hEc : (E.card : ℝ) ≤ (4 * h + 2) ^ 2 * E''.card := by
    have h1 : ((E.image osEmb).card : ℝ) ≤ _ := hcard
    rw [card_image_of_injective _ osEmb_injective, hprod] at h1
    rw [hE''card]; exact h1
  have hsubimg : E''.image (· / 2 ^ h) ⊆ Eb.image (· / 2 ^ h) :=
    image_subset_image ((filter_subset _ _).trans hsub)
  have hDb : 0 < (Eb.image (· / 2 ^ h)).card := by
    obtain ⟨k, hk⟩ := hE''ne
    exact card_pos.2 ⟨_, hsubimg (mem_image_of_mem _ hk)⟩
  -- the constant fibre size of `Eb` against that of `E''`
  have hKle : (K : ℝ) ≤ D * (4 * h + 2) ^ 2 * N1 := by
    have h1 : (K : ℝ) * (Eb.image (· / 2 ^ h)).card ≤
        D * (4 * h + 2) ^ 2 * N1 * (Eb.image (· / 2 ^ h)).card := by
      have h2 : ((E''.image (· / 2 ^ h)).card : ℝ) ≤ (Eb.image (· / 2 ^ h)).card := by
        exact_mod_cast card_le_card hsubimg
      have h3 : (Eb.card : ℝ) = K * (Eb.image (· / 2 ^ h)).card := by exact_mod_cast hEbK
      have h4 : (E''.card : ℝ) = N1 * (E''.image (· / 2 ^ h)).card := by exact_mod_cast hE''N
      have hN1 : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
      have h5 : D * (4 * h + 2) ^ 2 * N1 * ((E''.image (· / 2 ^ h)).card : ℝ) ≤
          D * (4 * h + 2) ^ 2 * N1 * (Eb.image (· / 2 ^ h)).card :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc (K : ℝ) * (Eb.image (· / 2 ^ h)).card = Eb.card := h3.symm
        _ ≤ D * E.card := hdense
        _ ≤ D * ((4 * h + 2) ^ 2 * E''.card) := mul_le_mul_of_nonneg_left hEc hD
        _ = D * (4 * h + 2) ^ 2 * N1 * (E''.image (· / 2 ^ h)).card := by rw [h4]; ring
        _ ≤ _ := h5
    have hpos : (0 : ℝ) < (Eb.image (· / 2 ^ h)).card := by exact_mod_cast hDb
    exact le_of_mul_le_mul_right h1 hpos
  refine ⟨E'', filter_subset _ _, hE''ne, hEc, fun R hR => ?_⟩
  have hRb := hsubimg hR
  have hinj : Function.Injective (fun k : ℤ => k - R * 2 ^ h) := sub_left_injective
  refine (hbr R hRb).subset_dense (by positivity) hC'
    (image_subset_image (filter_subset_filter _ ((filter_subset _ _).trans hsub))) ?_ ?_
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hR
    exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hk, rfl⟩)⟩
  · rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj, hK R hRb, hfib R hR]
    exact hKle

end

end Kolmogorov.PointToSet
