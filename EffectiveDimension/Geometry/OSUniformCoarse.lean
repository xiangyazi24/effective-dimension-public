/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchDict

/-!
# Orponen–Shmerkin 2301.10199, Lemma 2.18 and Corollary 2.20

Source: T. Orponen, P. Shmerkin, *Projections, Furstenberg sets, and the ABC sum-product problem*,
arXiv:2301.10199, §2.4 (text l. 582–623).

`P` is a finite set of level-`N` dyadic cells (`δ = 2^{-N}`), `a ≤ N` a coarser level (`Δ = 2^{-a}`).
If every level-`a` cell of `P` contains the same number `K` of cells of `P`, then nonconcentration of
`P` at level `N` passes to its level-`a` image with the same constant (`os_coarse_nonconc`,
Lemma 2.18; the paper's `O_d(1)` comes from balls and is not needed for dyadic cells), and so does a
dense subset `P' ⊆ P` with `|P| ≤ C₂ |P'|`, with the constant `C₁ C₂` (`os_coarse_nonconc_subset`,
Corollary 2.20). For a uniform set the fibres are constant (`card_filter_of_uniform`), which gives
the "in particular" parts (`os_coarse_nonconc_of_uniform`, `os_coarse_nonconc_subset_of_uniform`).

**Lemma 2.26** (renormalisation): for a level-`ℓ a` cell `R` of a uniform `P`, the renormalised set
`S_R(P ∩ R)` at level `ℓ b` is a `(2^{-ℓ(b-a)}, σ, 2^{ℓ(σ+E)})`-set when the branching function
`f = osLogf ℓ Nf` satisfies `f x ≥ f a + σ (x - a) - E` on `[a, b]` (`os_renorm_nonconc_of_logf`).
Lemma 2.24 is `os_logf_lower`, `os_between_of_logf` and `os_regBetween_of_logf` (`OSBranchDict`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Counting through a coarse level with constant fibres. -/
theorem card_descendants_eq_mul_of_constFibre {a N m : ℕ} (hma : m ≤ a) (haN : a ≤ N)
    {P : Finset (ℤ × ℤ)} {K : ℕ}
    (hK : ∀ q ∈ P.image (osAnc a N), (P.filter fun p => osAnc a N p = q).card = K)
    (Q : ℤ × ℤ) :
    (dyadicDescendants m N P Q).card =
      (dyadicDescendants m a (P.image (osAnc a N)) Q).card * K := by
  unfold dyadicDescendants
  rw [card_eq_sum_card_fiberwise (f := osAnc a N)
    (t := (P.image (osAnc a N)).filter fun R => dyadicAncestor m a R = Q)]
  · rw [sum_congr rfl (g := fun _ => K)]
    · simp
    intro q hq
    rw [mem_filter] at hq
    rw [← hK q hq.1, filter_filter]
    congr 1
    apply filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← hq.2, ← h]
      exact (osAnc_comp hma haN p).symm
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe, mem_filter]
    refine ⟨mem_image_of_mem _ hp.1, ?_⟩
    rw [← hp.2]
    exact osAnc_comp hma haN p

theorem card_eq_image_mul_of_constFibre {a N : ℕ} {P : Finset (ℤ × ℤ)} {K : ℕ}
    (hK : ∀ q ∈ P.image (osAnc a N), (P.filter fun p => osAnc a N p = q).card = K) :
    P.card = (P.image (osAnc a N)).card * K := by
  rw [card_eq_sum_card_image (osAnc a N) P, sum_congr rfl (g := fun _ => K)]
  · simp
  intro q hq
  rw [← hK q hq]

/-- **OS Lemma 2.18.** Constant fibres at level `a` carry nonconcentration from level `N` to `a`. -/
theorem os_coarse_nonconc {a N : ℕ} (haN : a ≤ N) {s C : ℝ} {P : Finset (ℤ × ℤ)} {K : ℕ}
    (hP : IsDyadicNonconcentrated N s C P)
    (hK : ∀ q ∈ P.image (osAnc a N), (P.filter fun p => osAnc a N p = q).card = K) :
    IsDyadicNonconcentrated a s C (P.image (osAnc a N)) := by
  obtain ⟨hne, hs, hC, hbd⟩ := hP
  refine ⟨hne.image _, hs, hC, fun m hma Q => ?_⟩
  have hKpos : 0 < K := by
    obtain ⟨p, hp⟩ := hne
    rw [← hK _ (mem_image_of_mem _ hp)]
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  have h1 := hbd m (hma.trans haN) Q
  rw [card_descendants_eq_mul_of_constFibre hma haN hK Q, card_eq_image_mul_of_constFibre hK]
    at h1
  push_cast at h1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
  nlinarith

/-- **OS Corollary 2.20.** A subset `P' ⊆ P` with `|P| ≤ C₂ |P'|` has a `(Δ, s, C₁ C₂)`-image at
level `a`, when `P` has constant fibres at level `a`. -/
theorem os_coarse_nonconc_subset {a N : ℕ} (haN : a ≤ N) {s C₁ C₂ : ℝ} {P P' : Finset (ℤ × ℤ)}
    {K : ℕ} (hP : IsDyadicNonconcentrated N s C₁ P)
    (hK : ∀ q ∈ P.image (osAnc a N), (P.filter fun p => osAnc a N p = q).card = K)
    (hsub : P' ⊆ P) (hne' : P'.Nonempty) (hC₂ : 0 ≤ C₂) (hdense : (P.card : ℝ) ≤ C₂ * P'.card) :
    IsDyadicNonconcentrated a s (C₁ * C₂) (P'.image (osAnc a N)) := by
  have hcoarse := os_coarse_nonconc haN hP hK
  obtain ⟨-, hs, hC₁, hbd⟩ := hcoarse
  refine ⟨hne'.image _, hs, mul_nonneg hC₁ hC₂, fun m hma Q => ?_⟩
  have hKpos : 0 < K := by
    obtain ⟨p, hp⟩ := hne'
    rw [← hK _ (mem_image_of_mem _ (hsub hp))]
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hsub hp, rfl⟩⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
  -- `|P'| ≤ K |P'_a|`
  have hP'K : (P'.card : ℝ) ≤ (P'.image (osAnc a N)).card * K := by
    have : P'.card ≤ (P'.image (osAnc a N)).card * K := by
      rw [card_eq_sum_card_image (osAnc a N) P']
      calc ∑ q ∈ P'.image (osAnc a N), (P'.filter fun p => osAnc a N p = q).card
          ≤ ∑ _q ∈ P'.image (osAnc a N), K := by
            apply sum_le_sum
            intro q hq
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
            rw [← hK _ (mem_image_of_mem _ (hsub hp))]
            apply card_le_card
            intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨hsub hx.1, hx.2⟩
        _ = _ := by simp
    exact_mod_cast this
  have hPa : ((P.image (osAnc a N)).card : ℝ) ≤ C₂ * (P'.image (osAnc a N)).card := by
    have e := card_eq_image_mul_of_constFibre hK
    have e' : (P.card : ℝ) = (P.image (osAnc a N)).card * K := by exact_mod_cast e
    have : ((P.image (osAnc a N)).card : ℝ) * K ≤ C₂ * (P'.image (osAnc a N)).card * K := by
      nlinarith
    exact le_of_mul_le_mul_right this hK'
  have hsubD : (dyadicDescendants m a (P'.image (osAnc a N)) Q).card ≤
      (dyadicDescendants m a (P.image (osAnc a N)) Q).card :=
    card_le_card (filter_subset_filter _ (image_subset_image hsub))
  have h1 := hbd m hma Q
  have hside : 0 ≤ C₁ * FrostmanDyadic.side m ^ s := by
    have : 0 ≤ FrostmanDyadic.side m := by unfold FrostmanDyadic.side; positivity
    exact mul_nonneg hC₁ (Real.rpow_nonneg this s)
  calc ((dyadicDescendants m a (P'.image (osAnc a N)) Q).card : ℝ)
      ≤ (dyadicDescendants m a (P.image (osAnc a N)) Q).card := by exact_mod_cast hsubD
    _ ≤ C₁ * FrostmanDyadic.side m ^ s * (P.image (osAnc a N)).card := h1
    _ ≤ C₁ * FrostmanDyadic.side m ^ s * (C₂ * (P'.image (osAnc a N)).card) :=
        mul_le_mul_of_nonneg_left hPa hside
    _ = C₁ * C₂ * FrostmanDyadic.side m ^ s * (P'.image (osAnc a N)).card := by ring

/-- **OS Lemma 2.18, uniform case.** -/
theorem os_coarse_nonconc_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hU : OSUniformOn k Nf 0 n N P) {s C : ℝ}
    (hP : IsDyadicNonconcentrated N s C P) {j : ℕ} (hj : j ≤ n) :
    IsDyadicNonconcentrated (k j) s C (P.image (osAnc (k j) N)) := by
  have hkj : k j ≤ N := hkn ▸ hk hj
  exact os_coarse_nonconc hkj hP
    (card_filter_of_uniform hk hkn (n - j) j (by omega) (hU.mono_lo (Nat.zero_le j)))

/-- **OS Corollary 2.20, uniform case.** -/
theorem os_coarse_nonconc_subset_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k)
    (hkn : k n = N) {P P' : Finset (ℤ × ℤ)} (hU : OSUniformOn k Nf 0 n N P) {s C₁ C₂ : ℝ}
    (hP : IsDyadicNonconcentrated N s C₁ P) (hsub : P' ⊆ P) (hne' : P'.Nonempty) (hC₂ : 0 ≤ C₂)
    (hdense : (P.card : ℝ) ≤ C₂ * P'.card) {j : ℕ} (hj : j ≤ n) :
    IsDyadicNonconcentrated (k j) s (C₁ * C₂) (P'.image (osAnc (k j) N)) := by
  have hkj : k j ≤ N := hkn ▸ hk hj
  exact os_coarse_nonconc_subset hkj hP
    (card_filter_of_uniform hk hkn (n - j) j (by omega) (hU.mono_lo (Nat.zero_le j)))
    hsub hne' hC₂ hdense

/-- **OS Lemma 2.26**, second claim: superlinearity of the branching function on `[a, b]` makes the
renormalisation `S_R(P ∩ R)` of a level-`ℓ a` cell `R` of `P` a `(2^{-ℓ(b-a)}, σ, 2^{ℓ(σ+E)})`-set. -/
theorem os_renorm_nonconc_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {a b : ℕ} (hab : a ≤ b)
    (hbn : b ≤ n) {σ E : ℝ} (hσ : 0 ≤ σ)
    (hlow : ∀ x, a ≤ x → x ≤ b → osLogf ℓ Nf a + σ * ((x : ℝ) - a) - E ≤ osLogf ℓ Nf x)
    {R : ℤ × ℤ} (hR : R ∈ P.image (osAnc (ℓ * a) (ℓ * n))) :
    IsDyadicNonconcentrated (ℓ * b - ℓ * a) σ ((2 : ℝ) ^ ((ℓ : ℝ) * (σ + E)))
      (((P.filter fun p => osAnc (ℓ * a) (ℓ * n) p = R).image (osAnc (ℓ * b) (ℓ * n))).image
        (osResc (ℓ * a) (ℓ * b) R)) := by
  have hB := os_between_of_logf hℓ hne hU hab hbn hσ hlow
  have han : ℓ * a ≤ ℓ * n := Nat.mul_le_mul_left ℓ (hab.trans hbn)
  have hBf := hB.filter (m := ℓ * a) le_rfl han R
  obtain ⟨p, hp, hpR⟩ := mem_image.mp hR
  exact hBf.nonconc_resc (Nat.mul_le_mul_left ℓ hab) hσ (by positivity)
    (fun q hq => (mem_filter.mp hq).2) ⟨p, mem_filter.mpr ⟨hp, hpR⟩⟩

end

end Kolmogorov.PointToSet
