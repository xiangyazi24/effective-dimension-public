/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSIncidenceCount
import Mathlib.Algebra.Order.Chebyshev

/-!
# Orponen–Shmerkin, Proposition 2.13: the elementary incidence bound

Source: Orponen–Shmerkin, arXiv:2106.03338v3, Proposition 2.13 and Corollary 2.14.

Let `δ = 2⁻ⁿ`, `0 ≤ s ≤ 1`, `0 ≤ θ ≤ 1` and `t = sθ + (1-θ)` (so `θ = (1-t)/(1-s)` when `s < 1`).
Let `P` be a normalized `(δ,t,C_P)`-family of squares in `[0,1)²` and, for `p ∈ P`, let `T(p)` be a
normalized `(δ,s,C_T)`-family of at most `M` tubes through `p` with slopes in `[-1,1)`. With
`I = Σ_p |T(p)|` and `𝒯 = ⋃_p T(p)`,

  `I² ≤ |𝒯| (I + 10800 n C_P (C_T M)^θ (δ^s)^θ |P|²)`   (`os_incidence_bound`).

This is (2.5) without the leading factor `δ` printed there (see the errata). The proof is the
Cauchy–Schwarz inequality, the pair bound `card_inter_le` and a dyadic annulus sum (`sum_dist_rpow_le`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Cauchy–Schwarz for incidences.** `(Σ_p |T(p)|)² ≤ |⋃_p T(p)| · Σ_{p,q} |T(p) ∩ T(q)|`. -/
theorem sq_sum_card_le_inter {ι β : Type*} [DecidableEq β] (P : Finset ι) (Tf : ι → Finset β) :
    (∑ p ∈ P, ((Tf p).card : ℝ)) ^ 2 ≤
      ((P.biUnion Tf).card : ℝ) * ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) := by
  set U := P.biUnion Tf
  set f : ι → β → ℝ := fun p T => if T ∈ Tf p then 1 else 0
  have hsub : ∀ p ∈ P, Tf p ⊆ U := fun p hp => subset_biUnion_of_mem Tf hp
  have h1 : ∀ p ∈ P, ((Tf p).card : ℝ) = ∑ T ∈ U, f p T := by
    intro p hp
    simp only [f]
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hsub p hp)]
  have h2 : ∀ p ∈ P, ∀ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) = ∑ T ∈ U, f p T * f q T := by
    intro p hp q _
    have : ∀ T, f p T * f q T = if T ∈ Tf p ∩ Tf q then 1 else 0 := by
      intro T; simp only [f, mem_inter]; split_ifs <;> simp_all
    simp_rw [this]
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans (hsub p hp))]
  rw [sum_congr rfl h1, sum_comm]
  have h3 : ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) = ∑ T ∈ U, (∑ p ∈ P, f p T) ^ 2 := by
    calc ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ)
        = ∑ p ∈ P, ∑ q ∈ P, ∑ T ∈ U, f p T * f q T :=
          sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => h2 p hp q hq))
      _ = ∑ T ∈ U, (∑ p ∈ P, f p T) ^ 2 := by
          simp_rw [sq, sum_mul_sum]
          conv_rhs => rw [sum_comm]
          exact sum_congr rfl (fun p _ => sum_comm)
  rw [h3]
  exact sq_sum_le_card_mul_sum_sq

/-- **Dyadic annuli.** For a normalized `(δ,t,C)`-family `P` of squares in `[0,1)²` and `0 ≤ t ≤ 1`,
`Σ_{q ≠ p} D(p,q)^{-t} ≤ 18 n C δ^t |P|`. -/
theorem sum_dist_rpow_le {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ q ∈ P, OSUnitCell n q) {t C : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hnc : IsDyadicNonconcentrated n t C P) {p : ℤ × ℤ}
    (hp : OSUnitCell n p) :
    ∑ q ∈ P.erase p, (osDist p q : ℝ) ^ (-t) ≤
      18 * n * C * (FrostmanDyadic.side n) ^ t * P.card := by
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
      18 * C * (FrostmanDyadic.side n) ^ t * P.card := by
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
      _ ≤ 9 * C * (FrostmanDyadic.side n) ^ t * P.card * 2 := by
          gcongr
          rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), mul_comm, ← mul_assoc,
            Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity), one_mul]
          calc (2 : ℝ) ^ t ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
            _ = 2 := by simp
      _ = 18 * C * (FrostmanDyadic.side n) ^ t * P.card := by ring
  calc ∑ k ∈ range n, ∑ q ∈ (P.erase p).filter (fun q => g q = k), (osDist p q : ℝ) ^ (-t)
      ≤ ∑ _k ∈ range n, 18 * C * (FrostmanDyadic.side n) ^ t * P.card := sum_le_sum hfib
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Proposition 2.13** (without the stray factor `δ`). -/
theorem os_incidence_bound {n : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    {s t θ CP CT M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t = s * θ + (1 - θ)) (hCT : 1 ≤ CT) (hPnc : IsDyadicNonconcentrated n t CP P)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s CT (Tf p)) (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ M) :
    (∑ p ∈ P, ((Tf p).card : ℝ)) ^ 2 ≤ ((P.biUnion Tf).card : ℝ) *
      (∑ p ∈ P, ((Tf p).card : ℝ) +
        10800 * n * CP * (CT * M) ^ θ * ((FrostmanDyadic.side n) ^ s) ^ θ * (P.card : ℝ) ^ 2) := by
  have hsd := FrostmanDyadic.side_pos n
  have hδ := osSide_mul_two_pow n
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  have ht1 : t ≤ 1 := by rw [ht]; nlinarith
  have hCP : 0 ≤ CP := hPnc.2.2.1
  set K : ℝ := 600 * (CT * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ)
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by nlinarith) _)) (by positivity)
  have hrow : ∀ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) ≤
      (Tf p).card + K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card) := by
    intro p hp
    rw [← add_sum_erase P _ hp, inter_self]
    gcongr
    calc ∑ q ∈ P.erase p, ((Tf p ∩ Tf q).card : ℝ)
        ≤ ∑ q ∈ P.erase p, K * (osDist p q : ℝ) ^ (-t) := by
          apply sum_le_sum
          intro q hq
          have hqP := mem_of_mem_erase hq
          exact card_inter_le (hP p hp) (hP q hqP) (ne_of_mem_erase hq).symm (hT p hp) (hT q hqP)
            hs hs1 hθ0 hθ1 ht hCT (hTnc p hp) (hM p hp)
      _ = K * ∑ q ∈ P.erase p, (osDist p q : ℝ) ^ (-t) := by rw [mul_sum]
      _ ≤ K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card) := by
          gcongr; exact sum_dist_rpow_le hP ht0 ht1 hPnc (hP p hp)
  have hsum : ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) ≤
      ∑ p ∈ P, ((Tf p).card : ℝ) + P.card * (K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card)) := by
    calc _ ≤ ∑ p ∈ P, (((Tf p).card : ℝ) + K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card)) :=
          sum_le_sum hrow
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hid : K * (FrostmanDyadic.side n) ^ t = 600 * (CT * M) ^ θ * ((FrostmanDyadic.side n) ^ s) ^ θ := by
    simp only [K]
    rw [ht, Real.rpow_add hsd, Real.rpow_mul hsd.le]
    have : ((2 : ℝ) ^ n) ^ (1 - θ) * (FrostmanDyadic.side n) ^ (1 - θ) = 1 := by
      rw [← Real.mul_rpow (by positivity) hsd.le, mul_comm, hδ, Real.one_rpow]
    linear_combination (600 * (CT * M) ^ θ * ((FrostmanDyadic.side n) ^ s) ^ θ) * this
  calc _ ≤ ((P.biUnion Tf).card : ℝ) * ∑ p ∈ P, ∑ q ∈ P, ((Tf p ∩ Tf q).card : ℝ) :=
        sq_sum_card_le_inter P Tf
    _ ≤ ((P.biUnion Tf).card : ℝ) * (∑ p ∈ P, ((Tf p).card : ℝ) +
          P.card * (K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card))) := by gcongr
    _ = _ := by
        congr 2
        rw [show (P.card : ℝ) * (K * (18 * n * CP * (FrostmanDyadic.side n) ^ t * P.card)) =
          18 * n * CP * (K * (FrostmanDyadic.side n) ^ t) * (P.card : ℝ) ^ 2 by ring, hid]
        ring

/-- From `I² ≤ U (I + B)`: `U ≥ min (I/2) (I²/(2B))`. -/
theorem le_of_sq_le_mul_add {I U B : ℝ} (hI : 0 ≤ I) (hB : 0 < B) (h : I ^ 2 ≤ U * (I + B)) :
    min (I / 2) (I ^ 2 / (2 * B)) ≤ U := by
  have hU : 0 ≤ U := by
    by_contra hneg; push Not at hneg
    have : U * (I + B) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    nlinarith [sq_nonneg I]
  rcases le_total I B with hIB | hIB
  · apply min_le_of_right_le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · apply min_le_of_left_le
    rcases hI.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have : I ^ 2 ≤ U * (2 * I) := le_trans h (by nlinarith)
      rw [div_le_iff₀ (by norm_num)]
      nlinarith

/-- **Corollary 2.14.** If moreover every `T(p)` has at least `m > 0` tubes, then
`|⋃_p T(p)| ≥ min (m|P|/2) (m² / (21600 n C_P (C_T M δ^s)^θ))`. -/
theorem os_card_union_ge {n : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    {s t θ CP CT m M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t = s * θ + (1 - θ)) (hCT : 1 ≤ CT) (hPnc : IsDyadicNonconcentrated n t CP P)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s CT (Tf p)) (hm : 0 < m)
    (hmT : ∀ p ∈ P, m ≤ ((Tf p).card : ℝ)) (hM : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ M) (hn : 1 ≤ n) :
    min (m * P.card / 2)
      (m ^ 2 / (21600 * n * CP * (CT * M * (FrostmanDyadic.side n) ^ s) ^ θ)) ≤
      ((P.biUnion Tf).card : ℝ) := by
  have hPne := hPnc.1
  obtain ⟨p₀, hp₀⟩ := hPne
  have hM0 : 0 ≤ M := by linarith [hmT p₀ hp₀, hM p₀ hp₀]
  have hsd := FrostmanDyadic.side_pos n
  have hPc : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr ⟨p₀, hp₀⟩
  -- `C_P ≥ 1/|P|` from the scale-zero ancestor count
  have hCP : 0 < CP := by
    have h := hPnc.descendant_le n le_rfl p₀
    have hmem : p₀ ∈ dyadicDescendants n n P p₀ := by
      simp only [dyadicDescendants, mem_filter, dyadicAncestor, Nat.sub_self,
        Function.iterate_zero, id_eq]; exact ⟨hp₀, trivial⟩
    have h1 : (1 : ℝ) ≤ (dyadicDescendants n n P p₀).card := by
      exact_mod_cast card_pos.mpr ⟨p₀, hmem⟩
    have hsp : 0 < (FrostmanDyadic.side n) ^ t := Real.rpow_pos_of_pos hsd _
    by_contra hneg; push Not at hneg
    have : CP * (FrostmanDyadic.side n) ^ t * P.card ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hsp.le) (by positivity)
    linarith
  set I := ∑ p ∈ P, ((Tf p).card : ℝ)
  have hI : m * P.card ≤ I := by
    calc m * P.card = ∑ _p ∈ P, m := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ I := sum_le_sum hmT
  have hmain := os_incidence_bound hP hT hs hs1 hθ0 hθ1 ht hCT hPnc hTnc hM0 hM
  have hpow : (CT * M) ^ θ * ((FrostmanDyadic.side n) ^ s) ^ θ =
      (CT * M * (FrostmanDyadic.side n) ^ s) ^ θ := by
    rw [← Real.mul_rpow (by nlinarith) (Real.rpow_nonneg hsd.le _)]
  have hMpos : 0 < M := by linarith [hmT p₀ hp₀, hM p₀ hp₀]
  set B := 10800 * n * CP * (CT * M * (FrostmanDyadic.side n) ^ s) ^ θ * (P.card : ℝ) ^ 2
  have hB : 0 < B := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < (CT * M * (FrostmanDyadic.side n) ^ s) ^ θ :=
      Real.rpow_pos_of_pos (by have := Real.rpow_pos_of_pos hsd s; positivity) _
    positivity
  have hmain' : I ^ 2 ≤ ((P.biUnion Tf).card : ℝ) * (I + B) := by
    have : 10800 * n * CP * (CT * M) ^ θ * ((FrostmanDyadic.side n) ^ s) ^ θ * (P.card : ℝ) ^ 2 = B := by
      simp only [B]; rw [← hpow]; ring
    rw [← this]; exact hmain
  have key := le_of_sq_le_mul_add (le_trans (by positivity) hI) hB hmain'
  refine le_trans ?_ key
  apply min_le_min
  · linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hI2 : (m * P.card) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (by positivity) hI 2
    have hK : 0 ≤ 21600 * (n : ℝ) * CP * (CT * M * (FrostmanDyadic.side n) ^ s) ^ θ :=
      by have := Real.rpow_nonneg (show 0 ≤ CT * M * (FrostmanDyadic.side n) ^ s by
            exact mul_nonneg (mul_nonneg (by linarith) hMpos.le) (Real.rpow_nonneg hsd.le s)) θ
         positivity
    have := mul_le_mul_of_nonneg_right hI2 hK
    simp only [B]
    nlinarith [this]

end

end Kolmogorov.PointToSet
