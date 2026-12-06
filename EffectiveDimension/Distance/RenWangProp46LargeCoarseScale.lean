/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangProp44BlockCounting
import EffectiveDimension.Geometry.RWBoundedMultiplicity
import EffectiveDimension.Geometry.OSMultiscale

/-!
# Ren–Wang, Proposition 4.6: spacing conditions and the case `Δ > δ^{8ε}`

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 4.6 (text l. 602–610) and the first case of its proof
(l. 694–713).

At `δ = 2^{-n}`, `Δ = 2^{-l}`:

* `RWSemiWellSpaced n l s C P`: the spacing conditions (14) `|P ∩ Q| ≤ C ρ^{2-s} |P|` for dyadic `ρ ≥ Δ` and
  (15) `|P ∩ Q| ≤ C (ρ/δ)^s` for `δ ≤ ρ ≤ Δ`, on dyadic squares `Q` of side `ρ`;
* `card_desc_le_finer`: a level-`r` square holds at most `4^{l-r}` level-`l` squares;
* `RWSemiWellSpaced.mono`, `.subset`, `.lower`: the constant, subsets with `|P| ≤ Λ|P'|`, and moving `Δ` up
  (the cost of rounding `l`);
* `RWSemiWellSpaced.katzTao`: `P` is Katz–Tao `(δ, s, 4^l C)` (the paper's `(δ, s, δ^{-17ε})` when `Δ > δ^{8ε}`);
  `.katzTao_cell`: inside one `Δ`-square `P` is Katz–Tao `(δ, s, C)` (used for (17));
* `nonconc_coarse_of_blocks_le`: `nonconc_coarse_of_blocks` reading the spacing only at levels `≤ l` (the paper's
  "`P^Δ` is a `(Δ, 2 - s)`-set" from (14));
* `rw46_caseA`: the first case, `|P| M ≤ 64 (1 + 10800 n 16^l C²) |T|`, via Lemma 4.11 (`rw_lemma_411`).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem rw46_side_rpow_anti {s : ℝ} (hs : 0 ≤ s) {r r' : ℕ} (h : r ≤ r') :
    FrostmanDyadic.side r' ^ s ≤ FrostmanDyadic.side r ^ s := by
  rw [side_rpow_eq_two_rpow, side_rpow_eq_two_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (r : ℝ) ≤ r' := by exact_mod_cast h
  nlinarith

/-- A level-`r` square holds at most `4^{l-r}` level-`l` squares, each with at most `X` points. -/
theorem card_desc_le_finer {r l n : ℕ} (hrl : r ≤ l) (hln : l ≤ n) (P : Finset (ℤ × ℤ)) (R : ℤ × ℤ)
    {X : ℝ} (hX : ∀ Q, ((dyadicDescendants l n P Q).card : ℝ) ≤ X) :
    ((dyadicDescendants r n P R).card : ℝ) ≤ 4 ^ (l - r) * X := by
  classical
  have hX0 : 0 ≤ X := (Nat.cast_nonneg _).trans (hX R)
  set D := dyadicDescendants r n P R with hD
  set I := D.image (osAnc l n) with hI
  have hIc : I.card ≤ 4 ^ (l - r) := by
    have : I ⊆ osChildren r l n P R := fun Q hQ => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
      exact mem_image.mpr ⟨p, hp, rfl⟩
    exact (card_le_card this).trans (card_osChildren_le hrl hln P R)
  have h1 : D.card = ∑ Q ∈ I, (D.filter (fun p => osAnc l n p = Q)).card :=
    card_eq_sum_card_image _ _
  have h2 : ∀ Q ∈ I, ((D.filter (fun p => osAnc l n p = Q)).card : ℝ) ≤ X := by
    intro Q _
    refine le_trans ?_ (hX Q)
    have : D.filter (fun p => osAnc l n p = Q) ⊆ dyadicDescendants l n P Q := by
      intro p hp
      simp only [hD, dyadicDescendants, mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    exact_mod_cast card_le_card this
  have hIr : (I.card : ℝ) ≤ 4 ^ (l - r) := by exact_mod_cast hIc
  calc ((D.card : ℕ) : ℝ) = ∑ Q ∈ I, ((D.filter (fun p => osAnc l n p = Q)).card : ℝ) := by
        rw [h1]; push_cast; rfl
    _ ≤ ∑ _Q ∈ I, X := sum_le_sum h2
    _ = I.card * X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 ^ (l - r) * X := mul_le_mul_of_nonneg_right hIr hX0

/-- **Spacing (14)–(15)** at `δ = 2^{-n}`, `Δ = 2^{-l}`. -/
def RWSemiWellSpaced (n l : ℕ) (s C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  (∀ r ≤ l, ∀ Q, ((dyadicDescendants r n P Q).card : ℝ) ≤
      C * FrostmanDyadic.side r ^ (2 - s) * P.card) ∧
  ∀ r, l ≤ r → r ≤ n → ∀ Q, ((dyadicDescendants r n P Q).card : ℝ) ≤
      C * FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s

theorem RWSemiWellSpaced.mono {n l : ℕ} {s C C' : ℝ} {P : Finset (ℤ × ℤ)} (h : RWSemiWellSpaced n l s C P)
    (hCC' : C ≤ C') : RWSemiWellSpaced n l s C' P := by
  refine ⟨fun r hr Q => (h.1 r hr Q).trans ?_, fun r hr hrn Q => (h.2 r hr hrn Q).trans ?_⟩
  · have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le (2 - s)
    have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    gcongr
  · have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le s
    have := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
    gcongr

/-- A subset `P' ⊆ P` with `|P| ≤ Λ |P'|` keeps the spacing with constant `Λ C`. -/
theorem RWSemiWellSpaced.subset {n l : ℕ} {s C Λ : ℝ} {P P' : Finset (ℤ × ℤ)}
    (h : RWSemiWellSpaced n l s C P) (hsub : P' ⊆ P) (hΛ : 1 ≤ Λ) (hC : 0 ≤ C)
    (hcard : (P.card : ℝ) ≤ Λ * P'.card) : RWSemiWellSpaced n l s (Λ * C) P' := by
  have hd : ∀ r Q, ((dyadicDescendants r n P' Q).card : ℝ) ≤ (dyadicDescendants r n P Q).card := by
    intro r Q; exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  refine ⟨fun r hr Q => (hd r Q).trans ((h.1 r hr Q).trans ?_), fun r hr hrn Q =>
    (hd r Q).trans ((h.2 r hr hrn Q).trans ?_)⟩
  · have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le (2 - s)
    calc C * FrostmanDyadic.side r ^ (2 - s) * P.card
        ≤ C * FrostmanDyadic.side r ^ (2 - s) * (Λ * P'.card) := by gcongr
      _ = Λ * C * FrostmanDyadic.side r ^ (2 - s) * P'.card := by ring
  · have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le s
    have := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
    gcongr
    nlinarith

/-- **Moving `Δ` up** (`l' ≤ l`): the spacing holds with constant `4^{l-l'} C`. -/
theorem RWSemiWellSpaced.lower {n l l' : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)} (h : RWSemiWellSpaced n l s C P)
    (hl' : l' ≤ l) (hln : l ≤ n) (hs : 0 ≤ s) (hC : 0 ≤ C) :
    RWSemiWellSpaced n l' s (4 ^ (l - l') * C) P := by
  have h4 : (1 : ℝ) ≤ 4 ^ (l - l') := one_le_pow₀ (by norm_num)
  refine ⟨fun r hr Q => (h.1 r (hr.trans hl') Q).trans ?_, fun r hr hrn Q => ?_⟩
  · have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le (2 - s)
    have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have : C * FrostmanDyadic.side r ^ (2 - s) * P.card ≤
        (4 ^ (l - l') * C) * FrostmanDyadic.side r ^ (2 - s) * P.card := by gcongr; nlinarith
    exact this
  have hsn := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
  rcases le_or_gt l r with hlr | hrl
  · refine (h.2 r hlr hrn Q).trans ?_
    have := Real.rpow_nonneg (FrostmanDyadic.side_pos r).le s
    gcongr; nlinarith
  · have hfin := card_desc_le_finer hrl.le hln P Q (fun Q' => h.2 l le_rfl hln Q')
    refine hfin.trans ?_
    have h44 : (4 : ℝ) ^ (l - r) ≤ 4 ^ (l - l') := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsd := rw46_side_rpow_anti hs hrl.le
    have hsl := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le s
    calc (4 : ℝ) ^ (l - r) * (C * FrostmanDyadic.side l ^ s / FrostmanDyadic.side n ^ s)
        ≤ 4 ^ (l - l') * (C * FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s) := by
          gcongr
      _ = 4 ^ (l - l') * C * FrostmanDyadic.side r ^ s / FrostmanDyadic.side n ^ s := by ring

/-- `P` is Katz–Tao `(δ, s, 4^l C)`. -/
theorem RWSemiWellSpaced.katzTao {n l : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)} (h : RWSemiWellSpaced n l s C P)
    (hln : l ≤ n) (hs : 0 ≤ s) (hC : 0 ≤ C) : IsDyadicKatzTao n s (4 ^ l * C) P := by
  intro m hm Q
  have hsn := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
  have hsm := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s
  have h4 : (1 : ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
  rcases le_or_gt l m with hlm | hml
  · refine (h.2 m hlm hm Q).trans ?_
    gcongr; nlinarith
  · have hfin := card_desc_le_finer hml.le hln P Q (fun Q' => h.2 l le_rfl hln Q')
    refine hfin.trans ?_
    have h44 : (4 : ℝ) ^ (l - m) ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsd := rw46_side_rpow_anti hs hml.le
    have hsl := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le s
    calc (4 : ℝ) ^ (l - m) * (C * FrostmanDyadic.side l ^ s / FrostmanDyadic.side n ^ s)
        ≤ 4 ^ l * (C * FrostmanDyadic.side m ^ s / FrostmanDyadic.side n ^ s) := by gcongr
      _ = 4 ^ l * C * FrostmanDyadic.side m ^ s / FrostmanDyadic.side n ^ s := by ring

/-- Inside one `Δ`-square, `P` is Katz–Tao `(δ, s, C)`. -/
theorem RWSemiWellSpaced.katzTao_cell {n l : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)}
    (h : RWSemiWellSpaced n l s C P) (hln : l ≤ n) (hs : 0 ≤ s) (Q : ℤ × ℤ) :
    IsDyadicKatzTao n s C (P.filter fun p => osAnc l n p = Q) := by
  intro m hm R
  have hsub : dyadicDescendants m n (P.filter fun p => osAnc l n p = Q) R ⊆ dyadicDescendants m n P R :=
    filter_subset_filter _ (filter_subset _ _)
  have hcard : ((dyadicDescendants m n (P.filter fun p => osAnc l n p = Q) R).card : ℝ) ≤
      (dyadicDescendants m n P R).card := by exact_mod_cast card_le_card hsub
  rcases le_or_gt l m with hlm | hml
  · exact hcard.trans (h.2 m hlm hm R)
  · have hsub' : dyadicDescendants m n (P.filter fun p => osAnc l n p = Q) R ⊆ dyadicDescendants l n P Q := by
      intro p hp
      simp only [dyadicDescendants, mem_filter] at hp ⊢
      exact hp.1
    have h1 : ((dyadicDescendants m n (P.filter fun p => osAnc l n p = Q) R).card : ℝ) ≤
        (dyadicDescendants l n P Q).card := by exact_mod_cast card_le_card hsub'
    refine h1.trans ((h.2 l le_rfl hln Q).trans ?_)
    have hsn := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
    have hsd := rw46_side_rpow_anti hs hml.le
    have hC : 0 ≤ C := by
      have := h.2 l le_rfl hln Q
      have h0 : (0 : ℝ) ≤ (dyadicDescendants l n P Q).card := Nat.cast_nonneg _
      by_contra hneg; push Not at hneg
      have hsl := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos l) s
      have : C * FrostmanDyadic.side l ^ s / FrostmanDyadic.side n ^ s < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hsl) hsn
      linarith
    gcongr

/-- **`nonconc_coarse_of_blocks`, reading the spacing at levels `≤ n'` only.** -/
theorem nonconc_coarse_of_blocks_le {n' N : ℕ} (hn'N : n' ≤ N) {t C A : ℝ} {P0 Q1 : Finset (ℤ × ℤ)}
    {Pb : ℤ × ℤ → Finset (ℤ × ℤ)} {k : ℕ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hcount : ∀ l ≤ n', ∀ Z, ((dyadicDescendants l N P0 Z).card : ℝ) ≤
      C * FrostmanDyadic.side l ^ t * P0.card)
    (hQ1 : Q1.Nonempty) (hA : 0 ≤ A) (hmass : (P0.card : ℝ) ≤ A * ∑ Q ∈ Q1, ((Pb Q).card : ℝ))
    (hPb : ∀ Q ∈ Q1, Pb Q ⊆ P0.filter (fun p => osAnc n' N p = Q) ∧ 2 ^ k ≤ (Pb Q).card ∧
      (Pb Q).card < 2 * 2 ^ k) :
    IsDyadicNonconcentrated n' t (2 * A * C) Q1 := by
  refine ⟨hQ1, ht, by positivity, fun l hl Z => ?_⟩
  set D := dyadicDescendants l n' Q1 Z with hD
  have hDQ : D ⊆ Q1 := filter_subset _ _
  have hdisj : (D : Set (ℤ × ℤ)).PairwiseDisjoint Pb := by
    intro Q hQ Q' hQ' hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    have a := (mem_filter.mp ((hPb Q (hDQ hQ)).1 hp)).2
    have b := (mem_filter.mp ((hPb Q' (hDQ hQ')).1 hp')).2
    rw [← a, ← b]
  have hsub : D.biUnion Pb ⊆ dyadicDescendants l N P0 Z := by
    intro p hp
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp hp
    have hp' := mem_filter.mp ((hPb Q (hDQ hQ)).1 hpQ)
    refine mem_filter.mpr ⟨hp'.1, ?_⟩
    have hQZ : osAnc l n' Q = Z := (mem_filter.mp hQ).2
    show osAnc l N p = Z
    rw [← osAnc_comp hl hn'N, hp'.2, hQZ]
  have h1 : (2 : ℝ) ^ k * D.card ≤ ((dyadicDescendants l N P0 Z).card : ℝ) := by
    have : 2 ^ k * D.card ≤ (dyadicDescendants l N P0 Z).card := by
      calc 2 ^ k * D.card = ∑ _Q ∈ D, 2 ^ k := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Q ∈ D, (Pb Q).card := sum_le_sum fun Q hQ => (hPb Q (hDQ hQ)).2.1
        _ = (D.biUnion Pb).card := (card_biUnion hdisj).symm
        _ ≤ _ := card_le_card hsub
    exact_mod_cast this
  have h2 := hcount l hl Z
  have hsum : ∑ Q ∈ Q1, ((Pb Q).card : ℝ) ≤ 2 * 2 ^ k * Q1.card := by
    have : ∑ Q ∈ Q1, (Pb Q).card ≤ ∑ _Q ∈ Q1, 2 * 2 ^ k := sum_le_sum fun Q hQ => (hPb Q hQ).2.2.le
    rw [sum_const, smul_eq_mul] at this
    have h' : ((∑ Q ∈ Q1, (Pb Q).card : ℕ) : ℝ) ≤ ((Q1.card * (2 * 2 ^ k) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; linarith
  have hsd : 0 ≤ FrostmanDyadic.side l ^ t := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le t
  have h3 : (2 : ℝ) ^ k * D.card ≤ (2 : ℝ) ^ k * (2 * A * C * FrostmanDyadic.side l ^ t * Q1.card) := by
    calc (2 : ℝ) ^ k * D.card ≤ C * FrostmanDyadic.side l ^ t * P0.card := h1.trans h2
      _ ≤ C * FrostmanDyadic.side l ^ t * (A * (2 * 2 ^ k * Q1.card)) := by
          gcongr; exact hmass.trans (mul_le_mul_of_nonneg_left hsum hA)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- **Ren–Wang, Proposition 4.6, first case** (`Δ > δ^{8ε}`): Katz–Tao spacing and Lemma 4.11 give
`|P| M ≤ 64 (1 + 10800 n 16^l C²) |T|`. -/
theorem rw46_caseA {n l : ℕ} (hln : l ≤ n) {s C : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) {M : ℕ}
    {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell n p)
    (hTf : ∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hsp : RWSemiWellSpaced n l s C P) :
    (P.card : ℝ) * M ≤ 64 * (1 + 10800 * n * (16 ^ l * C ^ 2)) * (P.biUnion Tf).card := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hMpos : 0 < M := by rw [← (hTf p₀ hp₀).2.1]; exact (hTf p₀ hp₀).1.1.card_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  set K : ℝ := 4 ^ l * C with hK
  have h4 : (1 : ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ K := by nlinarith
  have hKT := hsp.katzTao hln hs (by linarith)
  have hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s K (Tf p) :=
    fun p hp => (hTf p hp).1.mono_const (by nlinarith)
  obtain ⟨P', hP'P, T', hT'sub, hPP', hT'big, hmult⟩ := rw_lemma_411 hP
    (fun p hp => (hTf p hp).2.2) hs hs1 hK1 hKT hTnc (m₀ := M) (M := M) hMr
    (fun p hp => by rw [(hTf p hp).2.1]) (fun p hp => by rw [(hTf p hp).2.1])
  rw [div_self hMr.ne', one_pow, mul_one] at hmult
  set B : ℝ := 16 * (1 + 10800 * n * K ^ 2) with hB
  have hKsq : K ^ 2 = 16 ^ l * C ^ 2 := by
    rw [hK, mul_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
  -- double counting on `P'`
  have hdc := sum_card_filter_mem_biUnion (P := P') T'
  have hsubT : P'.biUnion T' ⊆ P.biUnion Tf := by
    intro T hT
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT
    exact mem_biUnion.mpr ⟨p, hP'P hp, hT'sub p hTp⟩
  have hL : ∑ p ∈ P', ((T' p).card : ℝ) ≤ B * (P.biUnion Tf).card := by
    have e : ∑ p ∈ P', ((T' p).card : ℝ) =
        ∑ T ∈ P'.biUnion T', ((P'.filter fun p => T ∈ T' p).card : ℝ) := by
      exact_mod_cast hdc.symm
    rw [e]
    calc ∑ T ∈ P'.biUnion T', ((P'.filter fun p => T ∈ T' p).card : ℝ)
        ≤ ∑ _T ∈ P'.biUnion T', B := sum_le_sum fun T _ => hmult T
      _ = (P'.biUnion T').card * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (P.biUnion Tf).card * B := by
          have : ((P'.biUnion T').card : ℝ) ≤ (P.biUnion Tf).card := by
            exact_mod_cast card_le_card hsubT
          have hB0 : 0 ≤ B := by positivity
          exact mul_le_mul_of_nonneg_right this hB0
      _ = B * (P.biUnion Tf).card := by ring
  have hR : (P'.card : ℝ) * M ≤ 2 * ∑ p ∈ P', ((T' p).card : ℝ) := by
    rw [mul_sum]
    calc (P'.card : ℝ) * M = ∑ _p ∈ P', (M : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P', 2 * ((T' p).card : ℝ) := sum_le_sum fun p hp => by
          have := hT'big p hp
          rw [(hTf p (hP'P hp)).2.1] at this
          exact this
  have hT0 : (0 : ℝ) ≤ (P.biUnion Tf).card := Nat.cast_nonneg _
  calc (P.card : ℝ) * M ≤ 2 * P'.card * M := by nlinarith
    _ ≤ 4 * (B * (P.biUnion Tf).card) := by nlinarith
    _ = 64 * (1 + 10800 * n * (16 ^ l * C ^ 2)) * (P.biUnion Tf).card := by rw [hB, hKsq]; ring

end

end Kolmogorov.PointToSet
