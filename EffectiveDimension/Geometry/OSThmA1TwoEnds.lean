/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1PairEnergy

/-!
# Orponen–Shmerkin, Theorem A.1: the tube `T₀` ((A.19)–(A.21))

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, §A.4 (text l. 2546–2620).

`os_two_ends`: from `(Δ, t)`-many squares `Q`, each carrying a `(Δ, s)`-family `T(Q)` of `≈ M̄`
`Δ`-tubes, all inside a family `D` of `≲ Δ^{-2s}` tubes, we find one tube `T₀ ∈ D` and a family
`T₀(Q)` of squares `Q` with `T₀ ∈ T(Q)` such that `|T₀(Q)| ⪆ Δ^{s-t}` and every `Q ∈ T₀(Q)` has
small energy `Σ_{Q' ∈ T₀(Q)} d(Q, Q')^{s-t} ⪅ Δ^{s-t} |T₀(Q)|` (distances in units of `Δ`).
The paper first removes the tubes satisfying (A.19) (Chebyshev and Lemma A.5), then averages over
`T₀` (A.21), then applies Chebyshev once more.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Chebyshev for pair energies.** If the total pair energy of `T₀` is at most `λ`, then at least
half of `T₀` has energy at most `2λ/|T₀|`. -/
theorem exists_low_energy_half {T0 : Finset (ℤ × ℤ)} {e lam : ℝ} (hlam : 0 < lam)
    (hT0 : T0.Nonempty)
    (hin : ∑ Q ∈ T0, ∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ e ≤ lam) :
    ∃ T0' ⊆ T0, (T0.card : ℝ) ≤ 2 * T0'.card ∧
      ∀ Q ∈ T0', ∑ Q' ∈ T0'.erase Q, (osDist Q Q' : ℝ) ^ e ≤ 2 * lam / T0.card := by
  classical
  have hnn : ∀ Q Q' : ℤ × ℤ, (0 : ℝ) ≤ (osDist Q Q' : ℝ) ^ e := fun Q Q' =>
    Real.rpow_nonneg (by have : (0 : ℤ) ≤ osDist Q Q' := le_max_of_le_left (abs_nonneg _)
                         exact_mod_cast this) _
  set inner : ℤ × ℤ → ℝ := fun Q => ∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ e with hinner
  set t0 : ℝ := (T0.card : ℝ) with ht0
  have ht0pos : 0 < t0 := by rw [ht0]; exact_mod_cast hT0.card_pos
  set T0' := T0.filter fun Q => inner Q ≤ 2 * lam / t0 with hT0'
  set Bad := T0.filter fun Q => ¬ inner Q ≤ 2 * lam / t0 with hBad
  have hsplit : (T0'.card : ℝ) + Bad.card = t0 := by
    rw [ht0]; exact_mod_cast card_filter_add_card_filter_not _
  have hB : (Bad.card : ℝ) * (2 * lam / t0) ≤ lam := by
    calc (Bad.card : ℝ) * (2 * lam / t0) = ∑ Q ∈ Bad, 2 * lam / t0 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ Q ∈ Bad, inner Q := sum_le_sum fun Q hQ => (not_le.mp (mem_filter.mp hQ).2).le
      _ ≤ ∑ Q ∈ T0, inner Q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun Q _ _ => sum_nonneg fun Q' _ => hnn Q Q'
      _ ≤ lam := hin
  have hB2 : (Bad.card : ℝ) * 2 ≤ t0 := by
    rw [mul_div_assoc', div_le_iff₀ ht0pos] at hB
    nlinarith
  refine ⟨T0', filter_subset _ _, by linarith, fun Q hQ => ?_⟩
  obtain ⟨hQT, hQin⟩ := mem_filter.mp hQ
  calc ∑ Q' ∈ T0'.erase Q, (osDist Q Q' : ℝ) ^ e ≤ inner Q :=
        sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (filter_subset _ _))
          fun Q' _ _ => hnn Q Q'
    _ ≤ 2 * lam / t0 := hQin

private theorem exceptional_card_bound {a b q Λ Mb m c : ℝ}
    (hb0 : 0 < b) (hq0 : 0 < q) (hΛ0 : 0 < Λ)
    (hBcheb : c * (Λ ^ 26 * b * a * q ^ 2) ≤
      23040 * m * Λ ^ 4 * Λ ^ 7 * Mb * b * q ^ 2) :
    a * c * Λ ^ 15 ≤ 23040 * m * Mb := by
  have hpos : 0 < Λ ^ 11 * b * q ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc (a * c * Λ ^ 15) * (Λ ^ 11 * b * q ^ 2) = (c : ℝ) * (Λ ^ 26 * b * a * q ^ 2) := by ring
    _ ≤ _ := hBcheb
    _ = (23040 * m * Mb) * (Λ ^ 11 * b * q ^ 2) := by ring

private theorem exceptional_incidence_bound {a c Λ Mb m : ℝ}
    (hm0 : 0 ≤ m) (hΛbig : 2 ^ 20 ≤ Λ) (hΛ0 : 0 < Λ)
    (hmΛ : 2 ^ 20 * m ≤ Λ) (hMb0 : 0 < Mb)
    (hBsmall : a * c * Λ ^ 15 ≤ 23040 * m * Mb) :
    16 * 21600 * m * Λ ^ 7 * Λ ^ 4 * 56 * a * c < Mb / 56 := by
  have hm2 : 2 ^ 40 * m ^ 2 ≤ Λ ^ 2 := by nlinarith
  have hΛ2 : 2 ^ 40 ≤ Λ ^ 2 := by nlinarith
  have h4 : 2 ^ 40 * Λ ^ 2 ≤ Λ ^ 4 := by nlinarith
  have hK : 56 * 19353600 * 23040 * m ^ 2 < Λ ^ 4 := by nlinarith
  have hΛ4 : 0 < Λ ^ 4 := pow_pos hΛ0 4
  by_contra hc; push Not at hc
  have e : (16 * 21600 * m * Λ ^ 7 * Λ ^ 4 * 56 * a * c) * Λ ^ 4 =
      19353600 * m * (a * c * Λ ^ 15) := by ring
  have h5 : (16 * 21600 * m * Λ ^ 7 * Λ ^ 4 * 56 * a * c) * Λ ^ 4 ≤
      19353600 * m * (23040 * m * Mb) := by
    rw [e]; exact mul_le_mul_of_nonneg_left hBsmall (by positivity)
  have h6 : Mb / 56 * Λ ^ 4 ≤ 19353600 * m * (23040 * m * Mb) :=
    (mul_le_mul_of_nonneg_right hc hΛ4.le).trans h5
  nlinarith

private theorem average_incidence_bound {q Mb a Λ d c : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hDa : a ^ 2 * d ≤ Λ)
    (hU0 : q * Mb / (224 * d) ≤ c) :
    q * Mb * a ^ 2 ≤ 224 * Λ * c := by
  have h1 : q * Mb / (224 * d) ≤ c := hU0
  rw [div_le_iff₀ (by positivity)] at h1
  calc q * Mb * a ^ 2 ≤ (c * (224 * d)) * a ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
    _ = 224 * c * (a ^ 2 * d) := by ring
    _ ≤ 224 * c * Λ := mul_le_mul_of_nonneg_left hDa (by positivity)
    _ = 224 * Λ * c := by ring

private theorem retained_card_bound {Λ a b q Mb t0 c : ℝ}
    (hΛbig : 2 ^ 20 ≤ Λ) (hΛ1 : 1 ≤ Λ) (ha0 : 0 < a) (hb0 : 0 < b)
    (hq1 : 1 ≤ Λ ^ 7 * b * q) (hMb : 1 ≤ Λ ^ 3 * a * Mb)
    (hT0lb : q * Mb * a ^ 2 ≤ 224 * Λ * t0) (hT0'2 : t0 ≤ 2 * c) :
    1 ≤ Λ ^ 36 * (b / a) * c := by
  have hprod : 1 ≤ (Λ ^ 7 * b * q) * (Λ ^ 3 * a * Mb) :=
    one_le_mul_of_one_le_of_one_le hq1 hMb
  have hΛ25 : 448 ≤ Λ ^ 25 := by
    have : Λ ≤ Λ ^ 25 := le_self_pow₀ hΛ1 (by norm_num)
    linarith
  have h1 : Λ ^ 25 * ((Λ ^ 7 * b * q) * (Λ ^ 3 * a * Mb)) ≤ 448 * (Λ ^ 36 * (b / a) * c) := by
    have e : Λ ^ 25 * ((Λ ^ 7 * b * q) * (Λ ^ 3 * a * Mb)) * a =
        Λ ^ 35 * b * (q * Mb * a ^ 2) := by ring
    have e2 : 448 * (Λ ^ 36 * (b / a) * c) * a = Λ ^ 35 * b * (448 * Λ * c) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ ha0
    rw [e, e2]
    have : q * Mb * a ^ 2 ≤ 448 * Λ * c := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : 448 * 1 ≤ Λ ^ 25 * ((Λ ^ 7 * b * q) * (Λ ^ 3 * a * Mb)) :=
    mul_le_mul hΛ25 hprod (by norm_num) (by positivity)
  linarith

private theorem retained_energy_bound {Λ a b q Mb t0 c S lam : ℝ}
    (hΛbig : 2 ^ 20 ≤ Λ) (hΛ0 : 0 < Λ) (ha0 : 0 < a) (hb0 : 0 < b)
    (hq0 : 0 < q) (hMb0 : 0 < Mb) (ht0pos : 0 < t0)
    (hlam : lam = Λ ^ 26 * b * a * q ^ 2)
    (hMb : 1 ≤ Λ ^ 3 * a * Mb)
    (hT0lb : q * Mb * a ^ 2 ≤ 224 * Λ * t0) (hT0'2 : t0 ≤ 2 * c)
    (hinQ : S ≤ 2 * lam / t0) :
    25 * S * (a / b) ≤ Λ ^ 36 * c := by
  -- `S ≤ 2 λ / t0`, so `25 S (a/b) ≤ 50 λ a / (b t0)`
  have hSt : S * t0 ≤ 2 * lam := by
    rw [le_div_iff₀ (by linarith)] at hinQ; exact hinQ
  -- target: `25 S a / b ≤ Λ³⁶ |T₀'|`; it suffices `100 λ a ≤ Λ³⁶ b t0²`
  have hsq : (q * Mb * a ^ 2) ^ 2 ≤ (224 * Λ * t0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hT0lb 2
  have hMa : 1 ≤ (Λ ^ 3 * a * Mb) ^ 2 := one_le_pow₀ hMb
  have hΛ2 : 5017600 ≤ Λ ^ 2 := by nlinarith [mul_le_mul hΛbig hΛbig (by norm_num) hΛ0.le]
  have hmain : 100 * lam * a ≤ Λ ^ 36 * b * t0 ^ 2 := by
    -- `100 λ a = 100 Λ²⁶ b a² q²` and `q² a² ≤ q² a² (Λ³ a Mb)² = Λ⁶ (q Mb a²)² ≤ Λ⁶ (224 Λ t0)²`
    have h1 : q ^ 2 * a ^ 2 ≤ Λ ^ 6 * (q * Mb * a ^ 2) ^ 2 := by
      have : q ^ 2 * a ^ 2 * 1 ≤ q ^ 2 * a ^ 2 * (Λ ^ 3 * a * Mb) ^ 2 :=
        mul_le_mul_of_nonneg_left hMa (by positivity)
      calc q ^ 2 * a ^ 2 = q ^ 2 * a ^ 2 * 1 := by ring
        _ ≤ q ^ 2 * a ^ 2 * (Λ ^ 3 * a * Mb) ^ 2 := this
        _ = Λ ^ 6 * (q * Mb * a ^ 2) ^ 2 := by ring
    have h2 : q ^ 2 * a ^ 2 ≤ Λ ^ 6 * (224 * Λ * t0) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    calc 100 * lam * a = 100 * Λ ^ 26 * b * (q ^ 2 * a ^ 2) := by rw [hlam]; ring
      _ ≤ 100 * Λ ^ 26 * b * (Λ ^ 6 * (224 * Λ * t0) ^ 2) := by gcongr
      _ = (5017600 * Λ ^ 34) * b * t0 ^ 2 := by ring
      _ ≤ (Λ ^ 2 * Λ ^ 34) * b * t0 ^ 2 := by gcongr
      _ = Λ ^ 36 * b * t0 ^ 2 := by ring

  have hgoal : 25 * S * (a / b) * (2 * b * t0) ≤ Λ ^ 36 * c * (2 * b * t0) := by
    have e : 25 * S * (a / b) * (2 * b * t0) = 50 * a * (S * t0) := by field_simp; ring
    rw [e]
    calc 50 * a * (S * t0) ≤ 50 * a * (2 * lam) := by gcongr
      _ = 100 * lam * a := by ring
      _ ≤ Λ ^ 36 * b * t0 ^ 2 := hmain
      _ = Λ ^ 36 * t0 * (b * t0) := by ring
      _ ≤ Λ ^ 36 * (2 * c) * (b * t0) := by gcongr
      _ = Λ ^ 36 * c * (2 * b * t0) := by ring
  exact le_of_mul_le_mul_right hgoal (by positivity)

/-- **The tube `T₀` and the family `T₀(Q)` ((A.19)–(A.21)).** -/
theorem os_two_ends {m : ℕ} (hm : 1 ≤ m) {s t Λ Mb : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (ht2 : t ≤ 2) (hΛ : 2 ^ 20 * ((m : ℝ) + 1) ≤ Λ) {Qs : Finset (ℤ × ℤ)}
    (hQ : ∀ Q ∈ Qs, OSUnitCell m Q) (hQnc : IsDyadicNonconcentrated m t (Λ ^ 7) Qs)
    {Tπ : ℤ × ℤ → Finset (ℤ × ℤ)} (hT : ∀ Q ∈ Qs, ∀ U ∈ Tπ Q, OSSlopeOK m U ∧ osMeets m Q U)
    (hTnc : ∀ Q ∈ Qs, IsDyadicNonconcentrated m s (Λ ^ 4) (Tπ Q))
    (hlo : ∀ Q ∈ Qs, Mb ≤ 56 * ((Tπ Q).card : ℝ)) (hhi : ∀ Q ∈ Qs, ((Tπ Q).card : ℝ) ≤ Mb)
    (hMb : 1 ≤ Λ ^ 3 * FrostmanDyadic.side m ^ s * Mb) {D : Finset (ℤ × ℤ)}
    (hD : ∀ Q ∈ Qs, Tπ Q ⊆ D) (hDc : (D.card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-(2 * s))) :
    ∃ U0 ∈ D, ∃ T0 ⊆ Qs, T0.Nonempty ∧ (∀ Q ∈ T0, U0 ∈ Tπ Q) ∧
      1 ≤ Λ ^ 36 * FrostmanDyadic.side m ^ (t - s) * T0.card ∧
      ∀ Q ∈ T0, 25 * (∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ (s - t)) *
        FrostmanDyadic.side m ^ (s - t) ≤ Λ ^ 36 * T0.card := by
  classical
  set Δ := FrostmanDyadic.side m with hΔ
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  set a := Δ ^ s with ha
  set b := Δ ^ t with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hΔ0 s
  have hb0 : 0 < b := Real.rpow_pos_of_pos hΔ0 t
  have e_ts : Δ ^ (t - s) = b / a := Real.rpow_sub hΔ0 t s
  have e_st : Δ ^ (s - t) = a / b := Real.rpow_sub hΔ0 s t
  have e_2s : Δ ^ (-(2 * s)) = 1 / a ^ 2 := by
    rw [Real.rpow_neg hΔ0.le, show (2 : ℝ) * s = s + s by ring, Real.rpow_add hΔ0]; ring
  rw [e_2s] at hDc
  rw [e_ts, e_st]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hΛbig : 2 ^ 20 ≤ Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hmΛ : 2 ^ 20 * (m : ℝ) ≤ Λ := by linarith
  set t1 := min t 1 with ht1
  have ht11 : t1 ≤ 1 := min_le_right _ _
  have hst1 : s ≤ t1 := le_min hst.le hs1.le
  have ht1t : t1 ≤ t := min_le_left _ _
  have hQnc1 := hQnc.of_le_exp (le_trans hs0.le hst1) ht1t
  set q : ℝ := (Qs.card : ℝ) with hq
  have hq1 : 1 ≤ Λ ^ 7 * b * q := one_le_nonconc_mul hQnc
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast hQnc.1.card_pos
  have hMb0 : 0 < Mb := by
    by_contra h; push Not at h
    have : Λ ^ 3 * a * Mb ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  ---------------------------------------------------------------- the exceptional tubes (A.19)
  set lam : ℝ := Λ ^ 26 * b * a * q ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set B := D.filter fun U => lam < osPairEnergy Qs Tπ (s - t) U with hB
  have htot := sum_osPairEnergy_le (m := m) (CQ := Λ ^ 7) (CF := Λ ^ 4) (W := Mb) (D := D) hs0.le
    hs1.le hst.le ht2 (one_le_pow₀ hΛ1) hQ hQnc hT hTnc hhi hD
  have hBcheb : (B.card : ℝ) * lam ≤ 23040 * m * Λ ^ 4 * Λ ^ 7 * Mb * b * q ^ 2 := by
    have h1 := card_nsmul_le_sum B (fun U => osPairEnergy Qs Tπ (s - t) U) lam
      fun U hU => (mem_filter.mp hU).2.le
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ U ∈ B, osPairEnergy Qs Tπ (s - t) U ≤ ∑ U ∈ D, osPairEnergy Qs Tπ (s - t) U :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => osPairEnergy_nonneg _ _ _ _
    exact h1.trans (h2.trans htot)
  have hBsmall := exceptional_card_bound hb0 hq0 hΛ0 hBcheb
  have hKey := exceptional_incidence_bound hm0 hΛbig hΛ0 hmΛ hMb0 hBsmall
  obtain ⟨Qg, hQgsub, hQg2, hQggood⟩ := exists_good_squares (k := m) (Q := Qs) (F := Tπ) hm hs0.le hs1
    hst1 ht11 (one_le_pow₀ hΛ1 : (1 : ℝ) ≤ Λ ^ 4) (by norm_num : (1 : ℝ) ≤ 56)
    (by positivity : 0 < Mb / 56) hQ hT hQnc1 hTnc (fun Q hQ' => by have := hlo Q hQ'; linarith)
    (fun Q hQ' => by have := hhi Q hQ'; linarith) B hKey
  ---------------------------------------------------------------- the average tube (A.21)
  set Tg : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q => (Tπ Q).filter fun U => U ∉ B with hTg
  have hTgMb : ∀ Q ∈ Qg, Mb ≤ 112 * ((Tg Q).card : ℝ) := by
    intro Q hQ'
    have := hQggood Q hQ'
    have := hlo Q (hQgsub hQ')
    linarith
  have hQgne : Qg.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h] at hQg2; push_cast at hQg2; linarith
  have hdc : ∑ U ∈ D, ((Qg.filter fun Q => U ∈ Tg Q).card : ℝ) = ∑ Q ∈ Qg, ((Tg Q).card : ℝ) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun U Q => U ∈ Tg Q) (s := D) (t := Qg)
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [← Nat.cast_sum, ← Nat.cast_sum, h]
    congr 1
    refine sum_congr rfl fun Q hQ' => ?_
    congr 1
    ext U; simp only [mem_filter]
    exact ⟨fun h' => h'.2, fun h' => ⟨hD Q (hQgsub hQ') (mem_filter.mp h').1, h'⟩⟩
  have hsumlow : q * Mb / 224 ≤ ∑ U ∈ D, ((Qg.filter fun Q => U ∈ Tg Q).card : ℝ) := by
    rw [hdc]
    calc q * Mb / 224 ≤ (Qg.card : ℝ) * (Mb / 112) := by nlinarith
      _ = ∑ Q ∈ Qg, Mb / 112 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun Q hQ' => by have := hTgMb Q hQ'; linarith
  have hDne : D.Nonempty := by
    obtain ⟨Q, hQ'⟩ := hQgne
    have hpos : 0 < (Tg Q).card := by
      have := hTgMb Q hQ'
      have : (0 : ℝ) < (Tg Q).card := by linarith
      exact_mod_cast this
    obtain ⟨U, hU⟩ := card_pos.mp hpos
    exact ⟨U, hD Q (hQgsub hQ') (mem_filter.mp hU).1⟩
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  obtain ⟨U0, hU0D, hU0⟩ := exists_le_of_sum_le hDne
    (f := fun _ => q * Mb / (224 * D.card))
    (g := fun U => ((Qg.filter fun Q => U ∈ Tg Q).card : ℝ)) (by
      rw [sum_const, nsmul_eq_mul]
      have : (D.card : ℝ) * (q * Mb / (224 * D.card)) = q * Mb / 224 := by field_simp
      rw [this]; exact hsumlow)
  set T0 := Qg.filter fun Q => U0 ∈ Tg Q with hT0
  have hDa : a ^ 2 * D.card ≤ Λ := by
    calc a ^ 2 * D.card ≤ a ^ 2 * (Λ * (1 / a ^ 2)) := by gcongr
      _ = Λ := by field_simp
  have hT0lb := average_incidence_bound hDpos (Nat.cast_nonneg T0.card) hDa hU0
  have hT0pos : (0 : ℝ) < T0.card := by
    have : 0 < q * Mb * a ^ 2 := by positivity
    have := hT0lb
    nlinarith
  have hT0ne : T0.Nonempty := by
    rw [← card_pos]; exact_mod_cast hT0pos
  have hT0mem : ∀ Q ∈ T0, Q ∈ Qs ∧ U0 ∈ Tπ Q ∧ U0 ∉ B := by
    intro Q hQ'
    obtain ⟨hQg, hU⟩ := mem_filter.mp hQ'
    exact ⟨hQgsub hQg, (mem_filter.mp hU).1, (mem_filter.mp hU).2⟩
  have hE : osPairEnergy Qs Tπ (s - t) U0 ≤ lam := by
    obtain ⟨Q, hQ'⟩ := hT0ne
    have hnB := (hT0mem Q hQ').2.2
    by_contra hc; push Not at hc
    exact hnB (mem_filter.mpr ⟨hU0D, hc⟩)
  have hin : ∑ Q ∈ T0, ∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ (s - t) ≤ lam :=
    (osPairEnergy_ge_sub (fun Q hQ' => (hT0mem Q hQ').1) fun Q hQ' => (hT0mem Q hQ').2.1).trans hE
  obtain ⟨T0', hT0'sub, hT0'2, hT0'in⟩ := exists_low_energy_half hlam0 hT0ne hin
  set t0 : ℝ := (T0.card : ℝ) with ht0
  have hT0'pos : (0 : ℝ) < T0'.card := by linarith
  refine ⟨U0, hU0D, T0', fun Q hQ' => (hT0mem Q (hT0'sub hQ')).1, ?_, fun Q hQ' =>
    (hT0mem Q (hT0'sub hQ')).2.1, ?_, fun Q hQ' => ?_⟩
  · rw [← card_pos]; exact_mod_cast hT0'pos
  · exact retained_card_bound hΛbig hΛ1 ha0 hb0 hq1 hMb hT0lb hT0'2
  · -- the energy bound
    have hinQ := hT0'in Q hQ'
    exact retained_energy_bound hΛbig hΛ0 ha0 hb0 hq0 hMb0 hT0pos hlam hMb hT0lb hT0'2 hinQ

end

end Kolmogorov.PointToSet
