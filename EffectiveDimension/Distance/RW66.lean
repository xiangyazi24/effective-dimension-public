/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RW64Decomp
import EffectiveDimension.Geometry.OSBranchDict

/-!
# Ren–Wang, Lemma 6.6: the blocks of Proposition 6.4 as point sets

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Lemma 6.6 (text l. 1267–1310). `P` is a uniform set of
level-`ℓ n` cells with branching function `f = osLogf ℓ Nf`, and `[c, d]` is a block of `rw_prop_64`.
For a level-`ℓ c` cell `Q` of `P`, the rescaled set `P_Q = S_Q(P ∩ Q)` at level `ℓ d` (`osBlockResc`)
is

* for a type (a) block (`ε`-linear with slope `σ ≥ 0`): `(σ, 2^{ℓ(σ + ε(d - c))})`-regular between the
  levels `ℓ c` and `ℓ d`. This is `os_regBetween_of_logf` (OS Lemma 8.3), rescaled by
  `OSRegBetween.filter`, `OSBetween.nonconc_resc` and `OSRegBetween.card_mid_resc`;
* for a type (b) block (`RWTent`, `u ≥ 2 - s`): of size exactly `2^{ℓ(f d - f c)}`, and semi-well-spaced
  in the sense of RW Proposition 4.6 / Corollary 4.7 with constant `2^{2ℓ}` (`rw_lemma_66b`): every
  level-`l` cell of `P_Q` holds at most `2^{2ℓ} max(2^{-l(2-s)} |P_Q|, 2^{-ls} / 2^{-(ℓ(d-c))s})`
  of its points.

RW state the second bound with the loss `Δ^{-(d-c)ε-3}`; our tents satisfy (27) without error
(see `RW64Decomp`), so the only loss is the rounding of the level `l` to a multiple of `ℓ`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- RW's semi-well-spaced condition (hypothesis of Proposition 4.6), unrescaled, between the levels
`a ≤ b`: inside a level-`a` cell `Q`, a level-`l` cell holds at most
`C max(2^{-(l-a)(2-s)} |P ∩ Q|_b, 2^{-(l-a)s} / 2^{-(b-a)s})` level-`b` cells of `P`. -/
def OSSemiSpaced (a b N : ℕ) (s C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ Q ∈ P.image (osAnc a N), ∀ l, a ≤ l → l ≤ b → ∀ R : ℤ × ℤ,
    (((osChildren a b N P Q).filter fun x => osAnc l b x = R).card : ℝ) ≤
      C * max (FrostmanDyadic.side (l - a) ^ (2 - s) * (osChildren a b N P Q).card)
        (FrostmanDyadic.side (l - a) ^ s / FrostmanDyadic.side (b - a) ^ s)

theorem OSSemiSpaced.filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) {s C : ℝ}
    {P : Finset (ℤ × ℤ)} (h : OSSemiSpaced a b N s C P) (R : ℤ × ℤ) :
    OSSemiSpaced a b N s C (P.filter fun p => osAnc m N p = R) := by
  intro Q hQ l hl1 hl2 R'
  rw [osChildren_filter hma haN P R Q hQ]
  exact h Q (image_filter_subset _ _ _ _ _ hQ) l hl1 hl2 R'

/-- **Lemma 6.6, type (b), unrescaled.** A tent `[i, j]` of the branching function with `u ≥ 2 - s`
makes `P` semi-well-spaced between the levels `ℓ i` and `ℓ j`, with constant `2^{2ℓ}`. -/
theorem os_semiSpaced_of_tent {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i j : ℕ} (hjn : j ≤ n)
    {s u : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 2 - s ≤ u) (hT : RWTent (osLogf ℓ Nf) s u i j) :
    OSSemiSpaced (ℓ * i) (ℓ * j) (ℓ * n) s ((2 : ℝ) ^ (2 * (ℓ : ℝ))) P := by
  have hij : i ≤ j := hT.1.le
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  intro Q hQ l hl1 hl2 R
  set x := l / ℓ with hx
  have hxl : ℓ * x ≤ l := by rw [mul_comm]; exact Nat.div_mul_le_self l ℓ
  have hlx : l < ℓ * x + ℓ := by
    have := Nat.lt_div_mul_add (a := l) hℓ
    rw [← hx] at this; linarith [mul_comm x ℓ]
  have hix : i ≤ x := (Nat.le_div_iff_mul_le hℓ).mpr (by rw [mul_comm]; exact hl1)
  have hxj : x ≤ j := Nat.div_le_of_le_mul hl2
  have hfilt := card_filter_osChildren_le (k := (ℓ * ·)) hk rfl hU hix hxj hjn hxl hl2 Q R
  have htot := card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU hij hjn hQ
  set f := osLogf ℓ Nf with hf
  have hT' := hT.2.2.2 x hix hxj
  have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hcast : (((l - ℓ * i : ℕ)) : ℝ) = l - ℓ * i := by push_cast [hl1]; ring
  have hcast2 : (((ℓ * j - ℓ * i : ℕ)) : ℝ) = ℓ * ((j : ℝ) - i) := by
    rw [Nat.cast_sub (Nat.mul_le_mul_left ℓ hij)]; push_cast; ring
  have hlxR : (l : ℝ) < ℓ * x + ℓ := by exact_mod_cast hlx
  have hxlR : (ℓ : ℝ) * x ≤ l := by exact_mod_cast hxl
  have hixR : (i : ℝ) ≤ x := by exact_mod_cast hix
  have hxjR : (x : ℝ) ≤ j := by exact_mod_cast hxj
  have hA : (((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter fun c => osAnc l (ℓ * j) c = R).card
      : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (f j - f x)) := by
    calc _ ≤ ((∏ r ∈ Ico x j, Nf r : ℕ) : ℝ) := by exact_mod_cast hfilt
      _ = _ := prod_eq_rpow_logf hℓ hxj (fun r hr => h1 r (by omega))
  rw [htot, prod_eq_rpow_logf hℓ hij (fun r hr => h1 r (by omega)), side_rpow_eq_two_rpow,
    side_rpow_eq_two_rpow, side_rpow_eq_two_rpow, hcast, hcast2]
  refine hA.trans ?_
  have hC0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (ℓ : ℝ)) := by positivity
  rcases min_cases (f i + u * ((x : ℝ) - i)) (f j - s * ((j : ℝ) - x)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at hT'
    have ha : (ℓ : ℝ) * (u * ((x : ℝ) - i)) ≤ ℓ * (f x - f i) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ'
    have hb : (2 - s) * ((l : ℝ) - ℓ * i) ≤ (2 - s) * (ℓ * ((x : ℝ) - i) + ℓ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have hc : (2 - s) * (ℓ * ((x : ℝ) - i)) ≤ u * (ℓ * ((x : ℝ) - i)) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg hℓ' (by linarith))
    have hd : (2 - s) * (ℓ : ℝ) ≤ 2 * ℓ := by nlinarith
    calc (2 : ℝ) ^ ((ℓ : ℝ) * (f j - f x))
        ≤ (2 : ℝ) ^ (2 * (ℓ : ℝ) + (-((2 - s) * ((l : ℝ) - ℓ * i)) + ℓ * (f j - f i))) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith
      _ = (2 : ℝ) ^ (2 * (ℓ : ℝ)) *
            ((2 : ℝ) ^ (-((2 - s) * ((l : ℝ) - ℓ * i))) * (2 : ℝ) ^ ((ℓ : ℝ) * (f j - f i))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC0
  · rw [hm] at hT'
    have ha : (ℓ : ℝ) * (f j - f x) ≤ ℓ * (s * ((j : ℝ) - x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ'
    have hb : s * (l : ℝ) ≤ s * (ℓ * x + ℓ) := mul_le_mul_of_nonneg_left hlxR.le hs
    have hd : s * (ℓ : ℝ) ≤ 2 * ℓ := by nlinarith
    calc (2 : ℝ) ^ ((ℓ : ℝ) * (f j - f x))
        ≤ (2 : ℝ) ^ (2 * (ℓ : ℝ) + (-(s * ((l : ℝ) - ℓ * i)) - -(s * (ℓ * ((j : ℝ) - i))))) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith
      _ = (2 : ℝ) ^ (2 * (ℓ : ℝ)) *
            ((2 : ℝ) ^ (-(s * ((l : ℝ) - ℓ * i))) / (2 : ℝ) ^ (-(s * (ℓ * ((j : ℝ) - i))))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hC0

/-- **Semi-well-spacing, rescaled.** For `P` inside the level-`a` cell `R`, the rescaled level-`b`
cells `S_R(P)` satisfy the spacing hypothesis of `rw_cor_47` at level `b - a`. -/
theorem OSSemiSpaced.desc_resc {a b N : ℕ} (hab : a ≤ b) {s C : ℝ} (hC : 0 ≤ C)
    {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} (hR : ∀ p ∈ P, osAnc a N p = R)
    (h : OSSemiSpaced a b N s C P) :
    ∀ l ≤ b - a, ∀ Q' : ℤ × ℤ,
      ((dyadicDescendants l (b - a) ((P.image (osAnc b N)).image (osResc a b R)) Q').card : ℝ) ≤
        C * max (FrostmanDyadic.side l ^ (2 - s) *
            ((P.image (osAnc b N)).image (osResc a b R)).card)
          (FrostmanDyadic.side l ^ s / FrostmanDyadic.side (b - a) ^ s) := by
  classical
  intro l hl Q'
  have hch := osChildren_root (b := b) hR
  have hinj := osResc_injective a b R
  have hX : ((P.image (osAnc b N)).image (osResc a b R)).card = (P.image (osAnc b N)).card :=
    card_image_of_injective _ hinj
  unfold dyadicDescendants
  change ((((P.image (osAnc b N)).image (osResc a b R)).filter
    (fun x => osAnc l (b - a) x = Q')).card : ℝ) ≤ _
  rw [filter_image, card_image_of_injective _ hinj, hX]
  have hcomm : ∀ x, osAnc l (b - a) (osResc a b R x) = osResc a (a + l) R (osAnc (a + l) b x) :=
    fun x => osAnc_osResc (by omega) R x
  by_cases hex : ∃ x ∈ P.image (osAnc b N), osAnc l (b - a) (osResc a b R x) = Q'
  · obtain ⟨x0, hx0m, hx0⟩ := hex
    have hRimg : R ∈ P.image (osAnc a N) := by
      obtain ⟨p, hp, -⟩ := mem_image.mp hx0m; exact mem_image.mpr ⟨p, hp, hR p hp⟩
    have hfe : (P.image (osAnc b N)).filter (fun x => osAnc l (b - a) (osResc a b R x) = Q') =
        (P.image (osAnc b N)).filter (fun x => osAnc (a + l) b x = osAnc (a + l) b x0) := by
      apply filter_congr
      intro x _
      rw [hcomm, ← hx0, hcomm]
      exact (osResc_injective a (a + l) R).eq_iff
    rw [hfe]
    have := h R hRimg (a + l) (by omega) (by omega) (osAnc (a + l) b x0)
    rw [hch] at this
    simpa only [show a + l - a = l by omega] using this
  · push Not at hex
    rw [filter_false_of_mem hex, card_empty, Nat.cast_zero]
    have h1 : (0 : ℝ) ≤ FrostmanDyadic.side l ^ s :=
      Real.rpow_nonneg (by unfold FrostmanDyadic.side; positivity) _
    have h2 : (0 : ℝ) ≤ FrostmanDyadic.side (b - a) ^ s :=
      Real.rpow_nonneg (by unfold FrostmanDyadic.side; positivity) _
    exact mul_nonneg hC ((div_nonneg h1 h2).trans (le_max_right _ _))

/-- The rescaled block `S_R(P ∩ R)` of `P` between the levels `a` (the cell `R`) and `b`. -/
def osBlockResc (a b N : ℕ) (P : Finset (ℤ × ℤ)) (R : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (osChildren a b N P R).image (osResc a b R)

/-- **Ren–Wang, Lemma 6.6, type (b).** Let `P` be uniform with branching function `f = osLogf ℓ Nf`,
`[c, d]` a tent of `f` with `0 ≤ s ≤ 2 ≤ u + s`, and `Q` a level-`ℓ c` cell of `P`. Then
`P_Q = S_Q(P ∩ Q)` (level `ℓ (d - c)`) has exactly `2^{ℓ(f d - f c)}` cells and satisfies the spacing
hypothesis of `rw_cor_47` with constant `2^{2ℓ}`. -/
theorem rw_lemma_66b {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {c d : ℕ} (hdn : d ≤ n) {s u : ℝ} (hs : 0 ≤ s)
    (hs2 : s ≤ 2) (hu : 2 - s ≤ u) (hT : RWTent (osLogf ℓ Nf) s u c d) {Q : ℤ × ℤ}
    (hQ : Q ∈ P.image (osAnc (ℓ * c) (ℓ * n))) :
    (∀ x ∈ osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q, OSUnitCell (ℓ * d - ℓ * c) x) ∧
      (osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q).Nonempty ∧
      ((osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q).card : ℝ) =
        (2 : ℝ) ^ ((ℓ : ℝ) * (osLogf ℓ Nf d - osLogf ℓ Nf c)) ∧
      ∀ l ≤ ℓ * d - ℓ * c, ∀ Q' : ℤ × ℤ,
        ((dyadicDescendants l (ℓ * d - ℓ * c) (osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q) Q').card
            : ℝ) ≤ (2 : ℝ) ^ (2 * (ℓ : ℝ)) *
          max (FrostmanDyadic.side l ^ (2 - s) *
              (osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q).card)
            (FrostmanDyadic.side l ^ s / FrostmanDyadic.side (ℓ * d - ℓ * c) ^ s) := by
  classical
  have hcd : c ≤ d := hT.1.le
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have hne : P.Nonempty := by obtain ⟨p, hp, -⟩ := mem_image.mp hQ; exact ⟨p, hp⟩
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  have hab : ℓ * c ≤ ℓ * d := Nat.mul_le_mul_left ℓ hcd
  have hbN : ℓ * d ≤ ℓ * n := Nat.mul_le_mul_left ℓ hdn
  set P' := P.filter fun p => osAnc (ℓ * c) (ℓ * n) p = Q with hP'
  have hX : osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q =
      (P'.image (osAnc (ℓ * d) (ℓ * n))).image (osResc (ℓ * c) (ℓ * d) Q) := rfl
  have hcard : ((osBlockResc (ℓ * c) (ℓ * d) (ℓ * n) P Q).card : ℝ) =
      (2 : ℝ) ^ ((ℓ : ℝ) * (osLogf ℓ Nf d - osLogf ℓ Nf c)) := by
    unfold osBlockResc
    rw [card_image_of_injective _ (osResc_injective _ _ Q),
      card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU hcd hdn hQ]
    exact prod_eq_rpow_logf hℓ hcd (fun r hr => h1 r (by omega))
  refine ⟨fun x hx => ?_, ?_, hcard, ?_⟩
  · rw [hX] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    refine osResc_unitCell ?_
    rw [osAnc_comp hab hbN]
    exact (mem_filter.mp hp).2
  · rw [hX]
    obtain ⟨p, hp, hpQ⟩ := mem_image.mp hQ
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, hpQ⟩))⟩
  · rw [hX]
    have hsp := (os_semiSpaced_of_tent hℓ hne hU hdn hs hs2 hu hT).filter (m := ℓ * c) le_rfl
      (hab.trans hbN) Q
    exact hsp.desc_resc hab (by positivity) (fun p hp => (mem_filter.mp hp).2)

end

end Kolmogorov.PointToSet
