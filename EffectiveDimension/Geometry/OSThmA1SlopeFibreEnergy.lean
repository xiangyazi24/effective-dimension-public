/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1RescalingIncidence

/-!
# Orponen–Shmerkin, Appendix A: more tools for Theorem A.1

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A (text l. 2229–2870).

* `card_slope_block_le`, `osFib_le_nc` (Corollary A.4): tubes through one square with slopes in one
  `Δ`-interval, in particular inside one `Δ`-tube: at most `64 C Δ^s |T(p)|`.
* `nonconc_slopes` (Lemma A.3): the slope set of a `(δ, s, C)`-set of tubes through a square is a
  one-dimensional `(δ, s, 448 C)`-set, and the slope map is at most `7`-to-`1`.
* `sum_dist_rpow_le_two`: the dyadic annulus sum `Σ_{q ≠ p} D(p, q)^{-t} ≤ 36 n C δ^t |P|` for `t ≤ 2`.
* `cells_close_on_tube`: two squares meeting one tube satisfy `|Δy| < |Δx| + 4`.
* `exists_good_squares`: the Chebyshev + Lemma A.5 argument of (A.19)–(A.20): if a set `B` of tubes is
  much smaller than the Lemma A.5 lower bound, then for at least half of the squares at most half of
  their tubes lie in `B`.
* `exists_markov_subset`: a Markov selection used for (A.24).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Corollary A.4 (slope blocks).** Tubes through `p` whose slope index lies in one level-`j` block. -/
theorem card_slope_block_le {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated n s C S) {j : ℕ} (hj : j ≤ n) (u : ℤ) :
    ((S.filter fun T => T.1 / 2 ^ (n - j) = u).card : ℝ) ≤
      64 * C * FrostmanDyadic.side j ^ s * S.card := by
  classical
  set D : ℤ := 2 ^ (n - j) with hD
  have hD0 : 0 < D := by positivity
  have hsub : S.filter (fun T => T.1 / D = u) ⊆
      S.filter (fun T => u * D ≤ T.1 ∧ T.1 ≤ u * D + ((2 ^ (n - j) : ℕ) : ℤ)) := by
    intro T hT
    obtain ⟨hTS, hTu⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨hTS, ?_, ?_⟩
    · have := Int.ediv_mul_le T.1 hD0.ne'; rw [hTu] at this; linarith
    · have := Int.lt_ediv_add_one_mul_self T.1 hD0; rw [hTu] at this; push_cast; linarith
  have hw := card_slopeWindow_le_nc hp hS hs0 hC hnc (u * D) (2 ^ (n - j))
  have hsj : FrostmanDyadic.side j = FrostmanDyadic.side n * 2 ^ (n - j) := by
    have := side_eq_mul_two_pow (n := n) (k := n - j) (Nat.sub_le _ _)
    rwa [show n - (n - j) = j by omega] at this
  have hpow1 : (1 : ℝ) ≤ 2 ^ (n - j) := one_le_pow₀ (by norm_num)
  have hside := FrostmanDyadic.side_pos n
  have hwin : 2 * (2 * (((2 ^ (n - j) : ℕ) : ℝ)) + 6) * FrostmanDyadic.side n ≤
      16 * FrostmanDyadic.side j := by
    rw [hsj]; push_cast; nlinarith
  have hpow : (2 * (2 * (((2 ^ (n - j) : ℕ) : ℝ)) + 6) * FrostmanDyadic.side n) ^ s ≤
      16 * FrostmanDyadic.side j ^ s := by
    calc _ ≤ (16 * FrostmanDyadic.side j) ^ s := Real.rpow_le_rpow (by positivity) hwin hs0
      _ = 16 ^ s * FrostmanDyadic.side j ^ s :=
          Real.mul_rpow (by norm_num) (FrostmanDyadic.side_pos j).le
      _ ≤ 16 * FrostmanDyadic.side j ^ s := by
          have h16 : (16 : ℝ) ^ s ≤ 16 := by
            calc (16 : ℝ) ^ s ≤ 16 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 16 := Real.rpow_one _
          exact mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg (FrostmanDyadic.side_pos j).le _)
  calc ((S.filter fun T => T.1 / D = u).card : ℝ)
      ≤ (S.filter (fun T => u * D ≤ T.1 ∧ T.1 ≤ u * D + ((2 ^ (n - j) : ℕ) : ℤ))).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ 4 * C * (2 * (2 * (((2 ^ (n - j) : ℕ) : ℝ)) + 6) * FrostmanDyadic.side n) ^ s * S.card := hw
    _ ≤ 4 * C * (16 * FrostmanDyadic.side j ^ s) * S.card := by gcongr
    _ = 64 * C * FrostmanDyadic.side j ^ s * S.card := by ring

/-- **Corollary A.4.** Tubes of `T(p)` inside one `Δ`-tube: `|T(p) ∩ U| ≤ 64 C Δ^s |T(p)|`. -/
theorem osFib_le_nc {m n : ℕ} (hmn : m ≤ n) {p : ℤ × ℤ} (hp : OSUnitCell n p) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated n s C S) (U : ℤ × ℤ) :
    (osFib m n S U : ℝ) ≤ 64 * C * FrostmanDyadic.side m ^ s * S.card := by
  classical
  have hsub : S.filter (fun T => osAnc m n T = U) ⊆ S.filter (fun T => T.1 / 2 ^ (n - m) = U.1) := by
    intro T hT
    obtain ⟨hTS, hTU⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨hTS, ?_⟩
    rw [← hTU, osAnc_eq]
  calc (osFib m n S U : ℝ) ≤ (S.filter (fun T => T.1 / 2 ^ (n - m) = U.1)).card := by
        unfold osFib; exact_mod_cast card_le_card hsub
    _ ≤ _ := card_slope_block_le hp hS hs0 hs1 hC hnc hmn U.1

/-- **Lemma A.3.** The slope set of a `(δ, s, C)`-set of tubes through one square is a one-dimensional
`(δ, s, 448 C)`-set, and the slope map is at most `7`-to-`1`. -/
theorem nonconc_slopes {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated n s C S) :
    S.card ≤ 7 * (S.image Prod.fst).card ∧
      IsDyadicNonconcentrated n s (448 * C) ((S.image Prod.fst).image fun a => (a, (0 : ℤ))) := by
  classical
  have h7 : S.card ≤ 7 * (S.image Prod.fst).card :=
    card_le_mul_card_image S 7 fun u _ => card_slopeFibre_le hp S hS u
  refine ⟨h7, ?_, hs0, by linarith, fun j hj R => ?_⟩
  · obtain ⟨hne, -⟩ := hnc
    exact (hne.image _).image _
  rw [card_image_line]
  have h1 := card_desc_line_le (m := j) (k := n) (S.image Prod.fst) R
  have h2 : (S.image Prod.fst).filter (fun a => a / 2 ^ (n - j) = R.1) ⊆
      (S.filter fun T => T.1 / 2 ^ (n - j) = R.1).image Prod.fst := by
    intro a ha
    obtain ⟨ha, haR⟩ := mem_filter.mp ha
    obtain ⟨T, hT, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨T, mem_filter.mpr ⟨hT, haR⟩, rfl⟩
  have h3 := card_slope_block_le hp hS hs0 hs1 hC hnc hj R.1
  have h7' : (S.card : ℝ) ≤ 7 * (S.image Prod.fst).card := by exact_mod_cast h7
  have hsp : 0 ≤ FrostmanDyadic.side j ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos j).le _
  calc ((dyadicDescendants j n ((S.image Prod.fst).image fun a => (a, (0 : ℤ))) R).card : ℝ)
      ≤ (S.filter fun T => T.1 / 2 ^ (n - j) = R.1).card := by
        exact_mod_cast h1.trans ((card_le_card h2).trans card_image_le)
    _ ≤ 64 * C * FrostmanDyadic.side j ^ s * S.card := h3
    _ ≤ 64 * C * FrostmanDyadic.side j ^ s * (7 * (S.image Prod.fst).card) := by
        gcongr
    _ = 448 * C * FrostmanDyadic.side j ^ s * (S.image Prod.fst).card := by ring

/-- Two squares meeting one tube: `|Δy| < |Δx| + 4`. -/
theorem cells_close_on_tube {n : ℕ} {q q' U : ℤ × ℤ} (hq' : OSUnitCell n q') (hU : OSSlopeOK n U)
    (h : osMeets n q U) (h' : osMeets n q' U) : |q'.2 - q.2| < |q'.1 - q.1| + 4 := by
  obtain ⟨a, ha1, ha2, hd⟩ := slope_displacement hq' hU h h'
  have haa : |a| ≤ 1 := abs_slope_le_one hU ha1 ha2
  have key : |((q'.2 - q.2 : ℤ) : ℝ)| < |((q'.1 - q.1 : ℤ) : ℝ)| + 4 := by
    have e : ((q'.2 - q.2 : ℤ) : ℝ) = (((q'.2 - q.2 : ℤ) : ℝ) - a * ((q'.1 - q.1 : ℤ) : ℝ)) +
        a * ((q'.1 - q.1 : ℤ) : ℝ) := by ring
    rw [e]
    calc _ ≤ |((q'.2 - q.2 : ℤ) : ℝ) - a * ((q'.1 - q.1 : ℤ) : ℝ)| + |a * ((q'.1 - q.1 : ℤ) : ℝ)| :=
          abs_add_le _ _
      _ < 4 + 1 * |((q'.1 - q.1 : ℤ) : ℝ)| := by
          rw [abs_mul]; have := mul_le_mul_of_nonneg_right haa (abs_nonneg ((q'.1 - q.1 : ℤ) : ℝ))
          linarith
      _ = _ := by ring
  have : ((|q'.2 - q.2| : ℤ) : ℝ) < ((|q'.1 - q.1| + 4 : ℤ) : ℝ) := by
    push_cast at key ⊢; exact key
  exact_mod_cast this

/-- **Dyadic annuli.** For a normalized `(δ,t,C)`-family `P` of squares in `[0,1)²` and `0 ≤ t ≤ 2`,
`Σ_{q ≠ p} D(p,q)^{-t} ≤ 36 n C δ^t |P|`. -/
theorem sum_dist_rpow_le_two {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ q ∈ P, OSUnitCell n q) {t C : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2) (hnc : IsDyadicNonconcentrated n t C P) {p : ℤ × ℤ}
    (hp : OSUnitCell n p) :
    ∑ q ∈ P.erase p, (osDist p q : ℝ) ^ (-t) ≤
      36 * n * C * (FrostmanDyadic.side n) ^ t * P.card := by
  have hC : 0 ≤ C := hnc.2.2.1
  have hsd := FrostmanDyadic.side_pos n
  set g : ℤ × ℤ → ℕ := fun q => Nat.log 2 (osDist p q).toNat
  have hmaps : ∀ q ∈ P.erase p, g q ∈ range n := by
    intro q hq
    have hqP := mem_of_mem_erase hq
    have hpq : p ≠ q := (ne_of_mem_erase hq).symm
    have h1 := osDist_pos hpq
    have h2 := osDist_lt hp (hP q hqP)
    rw [mem_range]
    apply Nat.log_lt_of_lt_pow (by omega)
    have : ((osDist p q).toNat : ℤ) < ((2 ^ n : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ range n, ∑ q ∈ (P.erase p).filter (fun q => g q = k), (osDist p q : ℝ) ^ (-t) ≤
      36 * C * (FrostmanDyadic.side n) ^ t * P.card := by
    intro k hk
    have hkn : k + 1 ≤ n := mem_range.mp hk
    set F := (P.erase p).filter (fun q => g q = k)
    -- each term is at most `(2^k)^{-t}`
    have hterm : ∀ q ∈ F, (osDist p q : ℝ) ^ (-t) ≤ ((2 : ℝ) ^ k) ^ (-t) := by
      intro q hq
      have hq' := mem_filter.mp hq
      have hpq : p ≠ q := (ne_of_mem_erase hq'.1).symm
      have h1 := osDist_pos hpq
      have hle : 2 ^ k ≤ (osDist p q).toNat := by
        rw [← hq'.2]; exact Nat.pow_log_le_self 2 (by omega)
      have hle' : ((2 : ℝ) ^ k) ≤ (osDist p q : ℝ) := by
        have : ((2 ^ k : ℕ) : ℤ) ≤ osDist p q := by
          have := (Int.toNat_of_nonneg h1.le); omega
        exact_mod_cast this
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle' (by linarith)
    -- the count
    have hcount : (F.card : ℝ) ≤ ((2 : ℕ) + 1 : ℝ) ^ 2 *
        (C * (FrostmanDyadic.side (n - (k + 1))) ^ t * P.card) := by
      apply card_le_of_box (m := n - (k + 1)) (Nat.sub_le _ _) hnc
        ((filter_subset _ _).trans (erase_subset _ _)) (p.1 - 2 ^ (k + 1) + 1) (p.2 - 2 ^ (k + 1) + 1) 2
      intro q hq
      have hq' := mem_filter.mp hq
      have hpq : p ≠ q := (ne_of_mem_erase hq'.1).symm
      have h1 := osDist_pos hpq
      have hlt : (osDist p q).toNat < 2 ^ (k + 1) := by
        rw [← hq'.2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hlt' : osDist p q < 2 ^ (k + 1) := by
        have : ((osDist p q).toNat : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
        push_cast at this; omega
      have ha : |q.1 - p.1| < 2 ^ (k + 1) := lt_of_le_of_lt (le_max_left _ _) hlt'
      have hb : |q.2 - p.2| < 2 ^ (k + 1) := lt_of_le_of_lt (le_max_right _ _) hlt'
      rw [abs_lt] at ha hb
      rw [show n - (n - (k + 1)) = k + 1 by omega]
      push_cast
      refine ⟨by omega, by omega, by omega, by omega⟩
    rw [side_eq_mul_two_pow hkn, Real.mul_rpow hsd.le (by positivity)] at hcount
    calc ∑ q ∈ F, (osDist p q : ℝ) ^ (-t) ≤ ∑ _q ∈ F, ((2 : ℝ) ^ k) ^ (-t) := sum_le_sum hterm
      _ = F.card * ((2 : ℝ) ^ k) ^ (-t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((2 : ℕ) + 1 : ℝ) ^ 2 * (C * ((FrostmanDyadic.side n) ^ t * ((2 : ℝ) ^ (k + 1)) ^ t) * P.card))
            * ((2 : ℝ) ^ k) ^ (-t) := by gcongr
      _ = 9 * C * (FrostmanDyadic.side n) ^ t * P.card * (((2 : ℝ) ^ (k + 1)) ^ t * ((2 : ℝ) ^ k) ^ (-t)) := by
          push_cast; ring
      _ ≤ 9 * C * (FrostmanDyadic.side n) ^ t * P.card * 4 := by
          gcongr
          rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), mul_comm, ← mul_assoc,
            Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity), one_mul]
          calc (2 : ℝ) ^ t ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
            _ = 4 := by norm_num
      _ = 36 * C * (FrostmanDyadic.side n) ^ t * P.card := by ring
  calc ∑ k ∈ range n, ∑ q ∈ (P.erase p).filter (fun q => g q = k), (osDist p q : ℝ) ^ (-t)
      ≤ ∑ _k ∈ range n, 36 * C * (FrostmanDyadic.side n) ^ t * P.card := sum_le_sum hfib
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Exceptional tubes** ((A.19)–(A.20)). Let `Q` be a `(Δ, t, C_Q)`-set of squares and `F(q)`
`(Δ, s, C_F)`-sets of tubes meeting `q` with `m ≤ |F(q)| ≤ R m`. If `B` is a set of tubes with
`16 · 21600 k C_Q C_F R Δ^s |B| < m`, then for at least half of the squares, at most half of `F(q)`
lies in `B`. -/
theorem exists_good_squares {k : ℕ} (hk : 1 ≤ k) {s t CQ CF R mlo : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hst : s ≤ t) (ht1 : t ≤ 1) (hCF : 1 ≤ CF) (hR : 1 ≤ R) (hm : 0 < mlo)
    {Q : Finset (ℤ × ℤ)} {F : ℤ × ℤ → Finset (ℤ × ℤ)} (hQ : ∀ q ∈ Q, OSUnitCell k q)
    (hF : ∀ q ∈ Q, ∀ U ∈ F q, OSSlopeOK k U ∧ osMeets k q U)
    (hQnc : IsDyadicNonconcentrated k t CQ Q) (hFnc : ∀ q ∈ Q, IsDyadicNonconcentrated k s CF (F q))
    (hlo : ∀ q ∈ Q, mlo ≤ ((F q).card : ℝ)) (hhi : ∀ q ∈ Q, ((F q).card : ℝ) ≤ R * mlo)
    (B : Finset (ℤ × ℤ))
    (hB : 16 * 21600 * k * CQ * CF * R * FrostmanDyadic.side k ^ s * B.card < mlo) :
    ∃ Q' ⊆ Q, (Q.card : ℝ) ≤ 2 * Q'.card ∧
      ∀ q ∈ Q', ((F q).card : ℝ) ≤ 2 * ((F q).filter fun U => U ∉ B).card := by
  classical
  set Qg := Q.filter fun q => ((F q).card : ℝ) ≤ 2 * ((F q).filter fun U => U ∉ B).card
  by_cases hQg : (Q.card : ℝ) ≤ 2 * Qg.card
  · exact ⟨Qg, filter_subset _ _, hQg, fun q hq => (mem_filter.mp hq).2⟩
  exfalso
  push Not at hQg
  set Qb := Q.filter fun q => ¬ ((F q).card : ℝ) ≤ 2 * ((F q).filter fun U => U ∉ B).card
  have hsplit : (Qg.card : ℝ) + Qb.card = Q.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := Q) _
  have hQb2 : (Q.card : ℝ) ≤ 2 * Qb.card := by linarith
  have hQne := hQnc.1
  have hQbne : Qb.Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < Q.card := by exact_mod_cast hQne.card_pos
    by_contra h; push Not at h; have : (Qb.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h
    linarith
  have hQbnc : IsDyadicNonconcentrated k t (2 * CQ) Qb :=
    hQnc.of_subset (filter_subset _ _) hQbne hQb2
  set G : ℤ × ℤ → Finset (ℤ × ℤ) := fun q => (F q).filter fun U => U ∈ B
  have hGsplit : ∀ q, ((G q).card : ℝ) + ((F q).filter fun U => U ∉ B).card = (F q).card := by
    intro q; exact_mod_cast card_filter_add_card_filter_not (s := F q) _
  have hGbig : ∀ q ∈ Qb, ((F q).card : ℝ) ≤ 2 * (G q).card := by
    intro q hq
    have h := (mem_filter.mp hq).2; push Not at h
    have := hGsplit q; linarith
  have hGne : ∀ q ∈ Qb, (G q).Nonempty := by
    intro q hq
    have hq' := (mem_filter.mp hq).1
    rw [← card_pos]
    have := hGbig q hq; have := hlo q hq'
    by_contra h; push Not at h
    have : ((G q).card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h
    linarith
  have hA5 := os_lemma_A5 (P := Qb) (Tf := G) hk hs0 hs1 hst ht1 (by linarith : 1 ≤ 2 * CF)
    (by linarith : 1 ≤ 2 * R) (by linarith : 0 < mlo / 2)
    (fun q hq => hQ q (mem_filter.mp hq).1)
    (fun q hq U hU => hF q (mem_filter.mp hq).1 U (mem_filter.mp hU).1) hQbnc
    (fun q hq => (hFnc q (mem_filter.mp hq).1).of_subset (filter_subset _ _) (hGne q hq)
      (hGbig q hq))
    (fun q hq => by have := hGbig q hq; have := hlo q (mem_filter.mp hq).1; linarith)
    (fun q hq => by
      have := hhi q (mem_filter.mp hq).1
      have : ((G q).card : ℝ) ≤ (F q).card := by exact_mod_cast card_le_card (filter_subset _ _)
      linarith)
  have hUB : (Qb.biUnion G).card ≤ B.card := card_le_card (biUnion_subset.mpr fun q _ U hU =>
    (mem_filter.mp hU).2)
  have hUB' : ((Qb.biUnion G).card : ℝ) ≤ B.card := by exact_mod_cast hUB
  have hsp : 0 ≤ FrostmanDyadic.side k ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos k).le _
  have hCQ : 0 ≤ CQ := hQnc.2.2.1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : 21600 * (k : ℝ) * (2 * CQ) * (2 * CF) * (2 * R) * FrostmanDyadic.side k ^ s *
      ((Qb.biUnion G).card : ℝ) ≤ 8 * 21600 * k * CQ * CF * R * FrostmanDyadic.side k ^ s * B.card := by
    have h0 : 0 ≤ 8 * 21600 * (k : ℝ) * CQ * CF * R * FrostmanDyadic.side k ^ s := by
      have : 0 ≤ CF := by linarith
      have : 0 ≤ R := by linarith
      positivity
    calc _ = 8 * 21600 * (k : ℝ) * CQ * CF * R * FrostmanDyadic.side k ^ s *
          ((Qb.biUnion G).card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUB' h0
  linarith

/-- **Markov selection.** If the weights `w ≤ W` on `A` sum to at least `H > 0`, then the elements with
`w ≥ H / (2|A|)` number at least `H / (2W)`. -/
theorem exists_markov_subset {ι : Type*} (A : Finset ι) (w : ι → ℝ) (W H : ℝ)
    (hW : ∀ i ∈ A, w i ≤ W) (hH : H ≤ ∑ i ∈ A, w i) (hH0 : 0 < H) :
    ∃ A' ⊆ A, H ≤ 2 * W * A'.card ∧ ∀ i ∈ A', H ≤ 2 * A.card * w i := by
  classical
  set A' := A.filter fun i => H ≤ 2 * A.card * w i
  refine ⟨A', filter_subset _ _, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have hsplit := sum_filter_add_sum_filter_not A (fun i => H ≤ 2 * A.card * w i) w
  have hA : (0 : ℝ) < A.card := by
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hH; linarith
    · exact_mod_cast h.card_pos
  have hrest : ∑ i ∈ A.filter (fun i => ¬ H ≤ 2 * A.card * w i), w i ≤ H / 2 := by
    calc ∑ i ∈ A.filter (fun i => ¬ H ≤ 2 * A.card * w i), w i
        ≤ ∑ _i ∈ A.filter (fun i => ¬ H ≤ 2 * A.card * w i), H / (2 * A.card) := by
          apply sum_le_sum; intro i hi
          have h := (mem_filter.mp hi).2; push Not at h
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = (A.filter (fun i => ¬ H ≤ 2 * A.card * w i)).card * (H / (2 * A.card)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ A.card * (H / (2 * A.card)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
            (div_nonneg hH0.le (by positivity))
      _ = H / 2 := by field_simp
  have hA' : ∑ i ∈ A', w i ≤ W * A'.card := by
    calc ∑ i ∈ A', w i ≤ ∑ _i ∈ A', W := sum_le_sum fun i hi => hW i (filter_subset _ _ hi)
      _ = W * A'.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

end

end Kolmogorov.PointToSet
