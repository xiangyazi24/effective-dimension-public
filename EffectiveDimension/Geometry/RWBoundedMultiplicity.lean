/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSElementaryIncidence

/-!
# Ren–Wang, Lemma 4.11: bounded multiplicity for Katz–Tao point sets

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Lemma 4.11 (text l. 657–690).

Let `δ = 2^{-n}`, let `P` be a set of squares with Katz–Tao spacing `|P ∩ Q| ≤ K (w/δ)^s` for every dyadic
`w`-square `Q` (`IsDyadicKatzTao`), and for `p ∈ P` let `T(p)` be a `(δ, s, K)`-set of tubes through `p` with
`m₀ ≤ |T(p)| ≤ M`. Then there are `P' ⊆ P` with `|P'| ≥ |P|/2` and `T'(p) ⊆ T(p)` with `|T'(p)| ≥ |T(p)|/2` for
`p ∈ P'` such that every tube lies in `T'(p)` for at most `B = 16 (M/m₀)² (1 + 10800 n K²)` points `p ∈ P'`
(`rw_lemma_411`). The source has `|T(p)| ∼ M` and `B = C₁ K² |log δ|`.

Proof as printed: `T_bad` (multiplicity `> B`) has `|T_bad| ≤ M|P|/B` by Markov; if more than half the points
kept more than half their tubes in `T_bad`, Cauchy–Schwarz and the pair bound `|T(p) ∩ T(q)| ≲ K M d(p,q)^{-s}`
(`card_inter_le`) summed over dyadic annuli (`sum_dist_rpow_le`, here `≤ 18 n K` by Katz–Tao spacing) give
`|T_bad| ≳ M|P| / (K² n)`, a contradiction.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Katz–Tao spacing at scale `δ = 2^{-n}`: every dyadic square of side `w = 2^{-m}` contains at most
`K (w/δ)^s` points. -/
def IsDyadicKatzTao (n : ℕ) (s K : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ m ≤ n, ∀ Q : ℤ × ℤ, ((dyadicDescendants m n P Q).card : ℝ) ≤
    K * FrostmanDyadic.side m ^ s / FrostmanDyadic.side n ^ s

/-- A Katz–Tao `(δ, s, K)`-set is a `(δ, s, K δ^{-s} / |P|)`-set. -/
theorem IsDyadicKatzTao.nonconc {n : ℕ} {s K : ℝ} {P : Finset (ℤ × ℤ)} (h : IsDyadicKatzTao n s K P)
    (hne : P.Nonempty) (hs : 0 ≤ s) (hK : 0 ≤ K) :
    IsDyadicNonconcentrated n s (K / (FrostmanDyadic.side n ^ s * P.card)) P := by
  have hP : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hsn : 0 < FrostmanDyadic.side n ^ s := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) _
  refine ⟨hne, hs, by positivity, fun m hm Q => (h m hm Q).trans (le_of_eq ?_)⟩
  field_simp

/-- **The pair sum for Katz–Tao points.** `Σ_{p,q} |T(p) ∩ T(q)| ≤ Σ_p |T(p)| + 10800 n K² M |P|`. -/
theorem sum_sum_inter_le_katzTao {n : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    {s K M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hK : 1 ≤ K) (hKT : IsDyadicKatzTao n s K P)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s K (Tf p)) (hM : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ M) :
    ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) ≤
      ∑ p ∈ P, ((Tf p).card : ℝ) + 10800 * n * K ^ 2 * M * P.card := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have hnc := hKT.nonconc hne hs (by linarith)
  have hP0 : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hsn : 0 < FrostmanDyadic.side n ^ s := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) _
  have hrow : ∀ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) ≤
      (Tf p).card + 10800 * n * K ^ 2 * M := by
    intro p hp
    have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hM p hp)
    rw [← add_sum_erase P _ hp, inter_self]
    gcongr
    calc ∑ q ∈ P.erase p, ((Tf p ∩ Tf q).card : ℝ)
        ≤ ∑ q ∈ P.erase p, 600 * (K * M) * (osDist p q : ℝ) ^ (-s) := by
          apply sum_le_sum
          intro q hq
          have hqP := mem_of_mem_erase hq
          have h := card_inter_le (hP p hp) (hP q hqP) (ne_of_mem_erase hq).symm (hT p hp)
            (hT q hqP) hs hs1 zero_le_one le_rfl (t := s) (by ring) hK (hTnc p hp) (hM p hp)
          rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h
          exact h
      _ = 600 * (K * M) * ∑ q ∈ P.erase p, (osDist p q : ℝ) ^ (-s) := by rw [mul_sum]
      _ ≤ 600 * (K * M) * (18 * n * (K / (FrostmanDyadic.side n ^ s * P.card)) *
            FrostmanDyadic.side n ^ s * P.card) := by
          have hKM : 0 ≤ 600 * (K * M) := by positivity
          gcongr
          exact sum_dist_rpow_le hP hs hs1 hnc (hP p hp)
      _ = 10800 * n * K ^ 2 * M := by field_simp; ring
  calc _ ≤ ∑ p ∈ P, (((Tf p).card : ℝ) + 10800 * n * K ^ 2 * M) := sum_le_sum hrow
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring

/-- Double counting: `Σ_{T ∈ ⋃ T(p)} |{p : T ∈ T(p)}| = Σ_p |T(p)|`. -/
theorem sum_card_filter_mem_biUnion {P : Finset (ℤ × ℤ)} (Tf : ℤ × ℤ → Finset (ℤ × ℤ)) :
    ∑ T ∈ P.biUnion Tf, (P.filter (fun p => T ∈ Tf p)).card = ∑ p ∈ P, (Tf p).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_biUnion_of_mem Tf hp)]

/-- **Ren–Wang, Lemma 4.11.** -/
theorem rw_lemma_411 {n : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    {s K m₀ M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hK : 1 ≤ K) (hKT : IsDyadicKatzTao n s K P)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s K (Tf p)) (hm0 : 0 < m₀)
    (hm : ∀ p ∈ P, m₀ ≤ ((Tf p).card : ℝ)) (hM : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ M) :
    ∃ P' ⊆ P, ∃ T' : ℤ × ℤ → Finset (ℤ × ℤ), (∀ p, T' p ⊆ Tf p) ∧ (P.card : ℝ) ≤ 2 * P'.card ∧
      (∀ p ∈ P', ((Tf p).card : ℝ) ≤ 2 * (T' p).card) ∧
      ∀ T, ((P'.filter (fun p => T ∈ T' p)).card : ℝ) ≤
        16 * (M / m₀) ^ 2 * (1 + 10800 * n * K ^ 2) := by
  classical
  set A : ℝ := 1 + 10800 * n * K ^ 2 with hA
  set B : ℝ := 16 * (M / m₀) ^ 2 * A with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set mult : ℤ × ℤ → ℕ := fun T => (P.filter (fun p => T ∈ Tf p)).card with hmult
  set T' : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (Tf p).filter (fun T => (mult T : ℝ) ≤ B) with hT'
  set P' := P.filter (fun p => ((Tf p).card : ℝ) ≤ 2 * (T' p).card) with hP'
  refine ⟨P', filter_subset _ _, T', fun p => filter_subset _ _, ?_,
    fun p hp => (mem_filter.mp hp).2, fun T => ?_⟩
  swap
  · by_cases hTB : (mult T : ℝ) ≤ B
    · calc ((P'.filter (fun p => T ∈ T' p)).card : ℝ) ≤ mult T := by
            refine Nat.cast_le.mpr (card_le_card fun p hp => ?_)
            rw [mem_filter] at hp ⊢
            exact ⟨(mem_filter.mp hp.1).1, (mem_filter.mp hp.2).1⟩
        _ ≤ B := hTB
    · have e : P'.filter (fun p => T ∈ T' p) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p _ hTp
        exact hTB (mem_filter.mp hTp).2
      rw [e, card_empty, Nat.cast_zero]
      exact hB0
  by_contra hcon
  push Not at hcon
  set P'' := P.filter (fun p => ¬ ((Tf p).card : ℝ) ≤ 2 * (T' p).card) with hP''
  have hsplit : (P'.card : ℝ) + P''.card = P.card := by
    rw [hP', hP'']
    exact_mod_cast card_filter_add_card_filter_not (s := P)
      (fun p => ((Tf p).card : ℝ) ≤ 2 * (T' p).card)
  have hbig : (P.card : ℝ) < 2 * P''.card := by linarith
  have hPpos : (0 : ℝ) < P.card := by
    have : (0 : ℝ) ≤ P'.card := Nat.cast_nonneg _
    linarith
  have hP''ne : P''.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < P''.card := by linarith
    exact_mod_cast this
  obtain ⟨p₀, hp₀⟩ := hP''ne
  have hMpos : 0 < M := hm0.trans_le ((hm p₀ (mem_filter.mp hp₀).1).trans (hM p₀ (mem_filter.mp hp₀).1))
  set Uf : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (Tf p).filter (fun T => ¬ (mult T : ℝ) ≤ B) with hUf
  have hUbig : ∀ p ∈ P'', m₀ / 2 < (Uf p).card := by
    intro p hp
    have h1 := (mem_filter.mp hp).2
    have h2 : ((T' p).card : ℝ) + (Uf p).card = (Tf p).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := Tf p) (fun T => (mult T : ℝ) ≤ B)
    have h3 := hm p (mem_filter.mp hp).1
    push Not at h1
    linarith
  set I := ∑ p ∈ P'', ((Uf p).card : ℝ) with hI
  have hIlow : (P.card : ℝ) * m₀ / 4 < I := by
    have h := sum_lt_sum_of_nonempty ⟨p₀, hp₀⟩ hUbig
    rw [sum_const, nsmul_eq_mul] at h
    nlinarith
  -- the union lies in `T_bad`, which is small by Markov
  have hV : ((P''.biUnion Uf).card : ℝ) * B ≤ M * P.card := by
    set Tbad := (P.biUnion Tf).filter (fun T => ¬ (mult T : ℝ) ≤ B)
    have hsub : P''.biUnion Uf ⊆ Tbad := by
      intro T hT
      rw [mem_biUnion] at hT
      obtain ⟨p, hp, hTp⟩ := hT
      rw [mem_filter] at hTp ⊢
      exact ⟨mem_biUnion.mpr ⟨p, (mem_filter.mp hp).1, hTp.1⟩, hTp.2⟩
    have h1 : ((P''.biUnion Uf).card : ℝ) ≤ Tbad.card := by exact_mod_cast card_le_card hsub
    have h2 : (Tbad.card : ℝ) * B ≤ ∑ T ∈ Tbad, (mult T : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun T hT => (not_le.mp (mem_filter.mp hT).2).le
    have h3 : ∑ T ∈ Tbad, (mult T : ℝ) ≤ ∑ T ∈ P.biUnion Tf, (mult T : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h4 : ∑ T ∈ P.biUnion Tf, (mult T : ℝ) = ∑ p ∈ P, ((Tf p).card : ℝ) := by
      exact_mod_cast sum_card_filter_mem_biUnion (P := P) Tf
    have h5 : ∑ p ∈ P, ((Tf p).card : ℝ) ≤ M * P.card := by
      calc _ ≤ ∑ p ∈ P, M := sum_le_sum hM
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    calc ((P''.biUnion Uf).card : ℝ) * B ≤ Tbad.card * B := by gcongr
      _ ≤ _ := h2.trans (h3.trans (h4.le.trans h5))
  -- the pair sum
  have hS : ∑ p ∈ P'', ∑ q ∈ P'', ((Uf p ∩ Uf q).card : ℝ) ≤ M * P.card * A := by
    calc ∑ p ∈ P'', ∑ q ∈ P'', ((Uf p ∩ Uf q).card : ℝ)
        ≤ ∑ p ∈ P'', ∑ q ∈ P'', ((Tf p ∩ Tf q).card : ℝ) :=
          sum_le_sum fun p _ => sum_le_sum fun q _ => by
            exact_mod_cast card_le_card (inter_subset_inter (filter_subset _ _) (filter_subset _ _))
      _ ≤ ∑ p ∈ P, ∑ q ∈ P'', ((Tf p ∩ Tf q).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) :=
          sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _
      _ ≤ ∑ p ∈ P, ((Tf p).card : ℝ) + 10800 * n * K ^ 2 * M * P.card :=
          sum_sum_inter_le_katzTao hP hT hs hs1 hK hKT hTnc hM
      _ ≤ M * P.card + 10800 * n * K ^ 2 * M * P.card := by
          gcongr
          calc _ ≤ ∑ p ∈ P, M := sum_le_sum hM
            _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = M * P.card * A := by rw [hA]; ring
  have hCS := sq_sum_card_le_inter P'' Uf
  have hS0 : 0 ≤ ∑ p ∈ P'', ∑ q ∈ P'', ((Uf p ∩ Uf q).card : ℝ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have key : I ^ 2 * B ≤ (M * P.card) ^ 2 * A := by
    calc I ^ 2 * B ≤ ((P''.biUnion Uf).card : ℝ) *
          (∑ p ∈ P'', ∑ q ∈ P'', ((Uf p ∩ Uf q).card : ℝ)) * B := by gcongr
      _ = ((P''.biUnion Uf).card : ℝ) * B *
          (∑ p ∈ P'', ∑ q ∈ P'', ((Uf p ∩ Uf q).card : ℝ)) := by ring
      _ ≤ M * P.card * (M * P.card * A) := by
          have hVB : 0 ≤ ((P''.biUnion Uf).card : ℝ) * B := by positivity
          calc _ ≤ ((P''.biUnion Uf).card : ℝ) * B * (M * P.card * A) := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have hBm : B * m₀ ^ 2 = 16 * M ^ 2 * A := by rw [hB]; field_simp
  have key2 : I ^ 2 * 16 * (M ^ 2 * A) ≤ (P.card * m₀) ^ 2 * (M ^ 2 * A) := by
    have := mul_le_mul_of_nonneg_right key (sq_nonneg m₀)
    nlinarith
  have hMA : 0 < M ^ 2 * A := by positivity
  have key3 : I ^ 2 * 16 ≤ (P.card * m₀) ^ 2 := le_of_mul_le_mul_right key2 hMA
  have hpm : 0 < (P.card : ℝ) * m₀ / 4 := by positivity
  nlinarith

end

end Kolmogorov.PointToSet
