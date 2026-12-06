/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangProp46SemiWellSpaced

/-!
# Ren–Wang, Corollary 4.7

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Corollary 4.7 (text l. 612–622).

A `(δ, s, C, M)`-nice configuration with `|P| ≳ δ^{-t}`, `s ≤ t ≤ 2 - s` and the spacing condition
`|P ∩ Q| ≤ C max(ρ^{2-s} |P|, (ρ/δ)^s)` for every `ρ`-square `Q` has `|T| ≳_ε δ^{-(s+t)/2 + 36ε} M`
(`rw_cor_47`, with `ε = 1/L0` and `4C ≤ δ^{-ε²}`).

`Δ` is the last level where the first term of the maximum wins (`rw47_spacing`): the two terms compare as
`ρ^{2-2s} |P| δ^s` against `1`, which is monotone in `ρ`. Above `Δ` this is (14); below `Δ` it is (15), at `Δ` itself
through the next level (constant `4C`). Then `rw_prop_46` applies, and each term of its minimum is
`≥ δ^{-(s+t)/2} M / C`, using `M ≥ δ^{-s}/C` (the nonconcentration of one tube family at scale `δ`).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem rw47_desc_self_le {n : ℕ} (P : Finset (ℤ × ℤ)) (Q : ℤ × ℤ) :
    ((dyadicDescendants n n P Q).card : ℝ) ≤ 1 := by
  have : dyadicDescendants n n P Q ⊆ {Q} := by
    intro R hR
    have h := (mem_filter.mp hR).2
    have e : dyadicAncestor n n R = R := osAnc_self n R
    rw [mem_singleton, ← h, e]
  exact_mod_cast (card_le_card this).trans (card_singleton Q).le

/-- **The level `Δ` of Corollary 4.7.** -/
theorem rw47_spacing {n : ℕ} {s C : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) {P : Finset (ℤ × ℤ)}
    (hsp : ∀ r ≤ n, ∀ Q, ((dyadicDescendants r n P Q).card : ℝ) ≤
      C * max (FrostmanDyadic.side r ^ (2 - s) * P.card)
        (FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s)) :
    ∃ l ≤ n, RWSemiWellSpaced n l s (4 * C) P := by
  classical
  have hsd : ∀ r, 0 < FrostmanDyadic.side r := FrostmanDyadic.side_pos
  have hsn : 0 < FrostmanDyadic.side n ^ s := Real.rpow_pos_of_pos (hsd n) _
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  set h : ℕ → Prop := fun r => 1 ≤ FrostmanDyadic.side r ^ (2 - 2 * s) * P.card * FrostmanDyadic.side n ^ s
    with hh
  -- the comparison of the two terms
  have hsplit : ∀ r, FrostmanDyadic.side r ^ (2 - s) =
      FrostmanDyadic.side r ^ s * FrostmanDyadic.side r ^ (2 - 2 * s) := by
    intro r
    rw [← Real.rpow_add (hsd r)]; ring_nf
  have hfirst : ∀ r, h r → FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s ≤
      FrostmanDyadic.side r ^ (2 - s) * P.card := by
    intro r hr
    rw [div_le_iff₀ hsn, hsplit r]
    have h0 : 0 ≤ FrostmanDyadic.side r ^ s := Real.rpow_nonneg (hsd r).le _
    calc FrostmanDyadic.side r ^ s = FrostmanDyadic.side r ^ s * 1 := (mul_one _).symm
      _ ≤ FrostmanDyadic.side r ^ s *
          (FrostmanDyadic.side r ^ (2 - 2 * s) * P.card * FrostmanDyadic.side n ^ s) := by gcongr
      _ = _ := by ring
  have hsecond : ∀ r, ¬ h r → FrostmanDyadic.side r ^ (2 - s) * P.card ≤
      FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s := by
    intro r hr
    simp only [hh, not_le] at hr
    rw [le_div_iff₀ hsn, hsplit r]
    have h0 : 0 ≤ FrostmanDyadic.side r ^ s := Real.rpow_nonneg (hsd r).le _
    calc FrostmanDyadic.side r ^ s * FrostmanDyadic.side r ^ (2 - 2 * s) * P.card *
          FrostmanDyadic.side n ^ s =
        FrostmanDyadic.side r ^ s *
          (FrostmanDyadic.side r ^ (2 - 2 * s) * P.card * FrostmanDyadic.side n ^ s) := by ring
      _ ≤ FrostmanDyadic.side r ^ s * 1 := by gcongr
      _ = _ := mul_one _
  have hanti : ∀ r r', r ≤ r' → h r' → h r := by
    intro r r' hrr' hr'
    simp only [hh] at hr' ⊢
    refine hr'.trans ?_
    have := rw46_side_rpow_anti (s := 2 - 2 * s) (by linarith) hrr'
    gcongr
  set l := Nat.findGreatest h n with hl
  have hln : l ≤ n := Nat.findGreatest_le n
  refine ⟨l, hln, ?_, ?_⟩
  · intro r hr Q
    by_cases hlh : h l
    · calc ((dyadicDescendants r n P Q).card : ℝ) ≤ C * max (FrostmanDyadic.side r ^ (2 - s) * P.card)
            (FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s) := hsp r (hr.trans hln) Q
        _ = C * (FrostmanDyadic.side r ^ (2 - s) * P.card) := by
            rw [max_eq_left (hfirst r (hanti r l hr hlh))]
        _ ≤ 4 * C * FrostmanDyadic.side r ^ (2 - s) * P.card := by
            have : 0 ≤ FrostmanDyadic.side r ^ (2 - s) * P.card :=
              mul_nonneg (Real.rpow_nonneg (hsd r).le _) hP0
            nlinarith
    · have hl0 : l = 0 := by
        by_contra hne
        exact hlh (Nat.findGreatest_of_ne_zero hl.symm hne)
      have hr0 : r = 0 := by omega
      subst hr0
      have hside : FrostmanDyadic.side 0 ^ (2 - s) = 1 := by
        rw [side_rpow_eq_two_rpow]; simp
      rw [hside]
      have : ((dyadicDescendants 0 n P Q).card : ℝ) ≤ P.card := by
        exact_mod_cast card_le_card (filter_subset _ _)
      nlinarith
  · intro r hlr hrn Q
    rcases eq_or_lt_of_le hlr with hrl | hrl
    · rw [← hrl]
      rcases eq_or_lt_of_le hln with hln' | hln'
      · rw [hln']
        calc ((dyadicDescendants n n P Q).card : ℝ) ≤ 1 := rw47_desc_self_le P Q
          _ ≤ 4 * C := by linarith
          _ = 4 * C * FrostmanDyadic.side n ^ s / FrostmanDyadic.side n ^ s := by field_simp
      · have hnot : ¬ h (l + 1) := Nat.findGreatest_is_greatest (by rw [← hl]; omega) (by omega)
        have hX : ∀ Q', ((dyadicDescendants (l + 1) n P Q').card : ℝ) ≤
            C * (FrostmanDyadic.side (l + 1) ^ s / FrostmanDyadic.side n ^ s) := by
          intro Q'
          refine (hsp (l + 1) (by omega) Q').trans ?_
          rw [max_eq_right (hsecond _ hnot)]
        have h4 := card_desc_le_finer (by omega : l ≤ l + 1) (by omega : l + 1 ≤ n) P Q hX
        have hanti' : FrostmanDyadic.side (l + 1) ^ s ≤ FrostmanDyadic.side l ^ s :=
          rw46_side_rpow_anti hs (by omega)
        calc ((dyadicDescendants l n P Q).card : ℝ)
            ≤ 4 ^ (l + 1 - l) * (C * (FrostmanDyadic.side (l + 1) ^ s / FrostmanDyadic.side n ^ s)) := h4
          _ = 4 * C * FrostmanDyadic.side (l + 1) ^ s / FrostmanDyadic.side n ^ s := by
              rw [show l + 1 - l = 1 by omega, pow_one]; ring
          _ ≤ 4 * C * FrostmanDyadic.side l ^ s / FrostmanDyadic.side n ^ s := by gcongr
    · have hnot : ¬ h r := Nat.findGreatest_is_greatest hrl hrn
      calc ((dyadicDescendants r n P Q).card : ℝ) ≤ C * max (FrostmanDyadic.side r ^ (2 - s) * P.card)
            (FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s) := hsp r hrn Q
        _ = C * (FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s) := by
            rw [max_eq_right (hsecond r hnot)]
        _ ≤ 4 * C * FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s := by
            have : 0 ≤ FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s :=
              div_nonneg (Real.rpow_nonneg (hsd r).le _) hsn.le
            rw [mul_div_assoc]; nlinarith

/-- `M ≥ δ^{-s}/C` for an `(n, s, C)`-set of `M` tubes. -/
theorem rw47_two_pow_le {n : ℕ} {s C : ℝ} {S : Finset (ℤ × ℤ)} (hS : IsDyadicNonconcentrated n s C S) :
    (2 : ℝ) ^ (s * n) ≤ C * S.card := by
  obtain ⟨T0, hT0⟩ := hS.1
  have h := hS.2.2.2 n le_rfl T0
  have hmem : T0 ∈ dyadicDescendants n n S T0 := by
    refine mem_filter.mpr ⟨hT0, ?_⟩
    exact osAnc_self n T0
  have h1 : (1 : ℝ) ≤ (dyadicDescendants n n S T0).card := by exact_mod_cast card_pos.mpr ⟨T0, hmem⟩
  rw [side_rpow_eq_two_rpow] at h
  have e : (2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (-(s * n)) = 1 := by
    rw [← rw46_rpow_add, add_neg_cancel, Real.rpow_zero]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (s * n) := by positivity
  calc (2 : ℝ) ^ (s * n) = (2 : ℝ) ^ (s * n) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (s * n) * (C * (2 : ℝ) ^ (-(s * n)) * S.card) := by gcongr; linarith
    _ = ((2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (-(s * n))) * (C * S.card) := by ring
    _ = C * S.card := by rw [e, one_mul]

/-- **Corollary 4.7 of Ren–Wang**: `|T| ≳_ε δ^{-(s+t)/2 + 36ε} M`. -/
theorem rw_cor_47 {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (s t C : ℝ) (M : ℕ) (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
    0 ≤ s → s ≤ 1 → s ≤ t → s + t ≤ 2 → 1 ≤ C → 4 * C ≤ (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2) →
    (∀ p ∈ P, OSUnitCell n p) → P.Nonempty →
    (∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) →
    (2 : ℝ) ^ (t * n) ≤ C * P.card →
    (∀ r ≤ n, ∀ Q, ((dyadicDescendants r n P Q).card : ℝ) ≤
      C * max (FrostmanDyadic.side r ^ (2 - s) * P.card)
        (FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s)) →
    c * (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * (2 : ℝ) ^ ((s + t) * n / 2) * M ≤ (P.biUnion Tf).card := by
  obtain ⟨c, hc0, hprop⟩ := rw_prop_46 hL0
  refine ⟨c, hc0, ?_⟩
  intro n s t C M P Tf hs hs1 hst hst2 hC hCn hP hne hTf hPt hsp
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨l, hln, hsp'⟩ := rw47_spacing hs hs1 hC hsp
  have h46 := hprop n l s (4 * C) M P Tf hs hs1 (by linarith) hCn hln hP hne
    (fun p hp => ⟨(hTf p hp).1.mono_const (by linarith), (hTf p hp).2⟩) hsp'
  set m := min (min ((M : ℝ) * P.card) ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)))
    ((2 : ℝ) ^ n * M) with hm
  obtain ⟨p0, hp0⟩ := hne
  have hMs : (2 : ℝ) ^ (s * n) ≤ C * M := by
    have := rw47_two_pow_le (hTf p0 hp0).1
    rwa [(hTf p0 hp0).2.1] at this
  set E : ℝ := (2 : ℝ) ^ ((s + t) * n / 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) < C := by linarith
  -- `E M ≤ C · m`
  have hEm : E * M ≤ C * m := by
    have h1 : E * M ≤ C * ((M : ℝ) * P.card) := by
      have : E ≤ (2 : ℝ) ^ (t * n) := rw46_rpow_mono (by nlinarith)
      calc E * M ≤ (2 : ℝ) ^ (t * n) * M := by gcongr
        _ ≤ (C * P.card) * M := by gcongr
        _ = C * ((M : ℝ) * P.card) := by ring
    have h2 : E * M ≤ C * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)) := by
      have hsq : ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (P.card : ℝ) * (M : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hM0, ← Real.rpow_mul_natCast hP0]
        norm_num; ring
      have hE2 : E ^ 2 = (2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (t * n) := by
        rw [hE, rw46_rpow_sq, ← rw46_rpow_add]; congr 1; ring
      have key : (E * M) ^ 2 ≤ (C * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, hsq, hE2]
        calc (2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (t * n) * (M : ℝ) ^ 2 ≤ (C * M) * (C * P.card) * (M : ℝ) ^ 2 := by
              gcongr
          _ = C ^ 2 * ((P.card : ℝ) * (M : ℝ) ^ 3) := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp key
    have h3 : E * M ≤ C * ((2 : ℝ) ^ n * M) := by
      have : E ≤ (2 : ℝ) ^ n := by
        rw [hE, ← Real.rpow_natCast]; exact rw46_rpow_mono (by nlinarith)
      calc E * M ≤ (2 : ℝ) ^ n * M := by gcongr
        _ = 1 * ((2 : ℝ) ^ n * M) := (one_mul _).symm
        _ ≤ C * ((2 : ℝ) ^ n * M) := by gcongr
    rw [hm, mul_min_of_nonneg _ _ hC0.le, mul_min_of_nonneg _ _ hC0.le]
    exact le_min (le_min h1 h2) h3
  -- `C ≤ 2^{n/L0}`
  have hCL : C ≤ (2 : ℝ) ^ ((n : ℝ) / L0) := by
    have h4 : C ≤ 4 * C := by linarith
    have hL2 : (2 : ℝ) ≤ L0 := by exact_mod_cast hL0
    have hL : (L0 : ℝ) ≤ (L0 : ℝ) ^ 2 := by nlinarith
    exact h4.trans (hCn.trans (rw46_rpow_mono (div_le_div_of_nonneg_left hn0 hL0r hL)))
  have hexp : (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * (2 : ℝ) ^ ((n : ℝ) / L0) = (2 : ℝ) ^ (-(35 * n : ℝ) / L0) := by
    rw [← rw46_rpow_add]; congr 1; ring
  calc c * (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * E * M = c * (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * (E * M) := by ring
    _ ≤ c * (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * (C * m) := by gcongr
    _ ≤ c * (2 : ℝ) ^ (-(36 * n : ℝ) / L0) * ((2 : ℝ) ^ ((n : ℝ) / L0) * m) := by
        have : 0 ≤ m := le_min (le_min (by positivity) (by positivity)) (by positivity)
        gcongr
    _ = c * (2 : ℝ) ^ (-(35 * n : ℝ) / L0) * m := by rw [← hexp]; ring
    _ ≤ _ := h46

end

end Kolmogorov.PointToSet
