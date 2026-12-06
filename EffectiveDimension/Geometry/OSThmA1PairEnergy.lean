/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1CoarseConfiguration

/-!
# Orponen–Shmerkin, Theorem A.1: tools for §A.4

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, §A.4 (text l. 2424–2640).

* `os_kaufman_tubes`: the refinement (A.17): keep the tubes `T ∈ T_Δ(Q)` whose slope is good for
  Lemma A.6 on the rescaled square; at least `1/14` of the tubes survive.
* `osPairEnergy`, `sum_osPairEnergy_le`: the double sum (A.18), in units of `Δ`:
  `Σ_T Σ_{Q ≠ Q'} 1_{T ∈ T(Q) ∩ T(Q')} d(Q,Q')^{s-t} ≲ |Q|² Δ^t M̄`.
* `nonconc_columns`: the columns (first coordinates) of a family of squares meeting one tube `T₀`
  whose pairwise energies `Σ_{Q'} d(Q,Q')^{s-t}` are small form a one-dimensional `(Δ, τ)`-set,
  `τ ≤ t - s` (the conclusion "`T₀(Q)` is a `(Δ, t-s)`-set" below (A.21)).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Good tube directions (A.17).** -/
theorem os_kaufman_tubes {k : ℕ} {s CP CF : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hCF : 1 ≤ CF)
    {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell k p) (hPnc : IsDyadicNonconcentrated k s CP P)
    {q : ℤ × ℤ} (hq : OSUnitCell k q) {F : Finset (ℤ × ℤ)}
    (hF : ∀ U ∈ F, OSSlopeOK k U ∧ osMeets k q U) (hFnc : IsDyadicNonconcentrated k s CF F) :
    ∃ Fπ ⊆ F, F.card ≤ 14 * Fπ.card ∧ ∀ U ∈ Fπ, ∀ P' ⊆ P, P'.Nonempty → ∀ L : ℝ,
      (P.card : ℝ) ≤ L * P'.card → ∃ V ⊆ P'.image (osProj k U.1),
        IsDyadicNonconcentrated k s (52800 * CP * (448 * CF) * (k + 2) ^ 2 * L ^ 2 * (k + 5))
          (V.image fun u => (u, (0 : ℤ))) := by
  classical
  obtain ⟨h7, hσnc⟩ := nonconc_slopes hq hF hs0 hs1 hCF hFnc
  have hS : ∀ a ∈ F.image Prod.fst, |a| ≤ 2 ^ k := by
    intro a ha
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2⟩ := (hF U hU).1
    rw [abs_le]; constructor <;> omega
  obtain ⟨G, hGsub, hG2, hG⟩ :=
    os_kaufman_good_slopes hs0 hs1 (by linarith : (1 : ℝ) ≤ 448 * CF) hP hPnc hS hσnc
  refine ⟨F.filter fun U => U.1 ∈ G, filter_subset _ _, ?_, fun U hU => hG U.1 (mem_filter.mp hU).2⟩
  have : G.card ≤ (F.filter fun U => U.1 ∈ G).card := by
    have : G ⊆ (F.filter fun U => U.1 ∈ G).image Prod.fst := by
      intro a ha
      obtain ⟨U, hU, rfl⟩ := mem_image.mp (hGsub ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hU, ha⟩)
    exact (card_le_card this).trans card_image_le
  omega

/-- The pair energy of a tube `U` with respect to families `T(Q)`, `Q ∈ Q` (left side of (A.18)). -/
def osPairEnergy (Qs : Finset (ℤ × ℤ)) (Tπ : ℤ × ℤ → Finset (ℤ × ℤ)) (e : ℝ) (U : ℤ × ℤ) : ℝ :=
  ∑ Q ∈ Qs, ∑ Q' ∈ Qs.erase Q, if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ e else 0

theorem osPairEnergy_nonneg (Qs : Finset (ℤ × ℤ)) (Tπ : ℤ × ℤ → Finset (ℤ × ℤ)) (e : ℝ)
    (U : ℤ × ℤ) : 0 ≤ osPairEnergy Qs Tπ e U := by
  unfold osPairEnergy
  refine sum_nonneg fun Q _ => sum_nonneg fun Q' _ => ?_
  split_ifs
  · have : (0 : ℝ) ≤ osDist Q Q' := by
      have : (0 : ℤ) ≤ osDist Q Q' := le_max_of_le_left (abs_nonneg _)
      exact_mod_cast this
    exact Real.rpow_nonneg this _
  · exact le_refl 0

/-- Restricting the pair energy to a subfamily of squares. -/
theorem osPairEnergy_ge_sub {Qs T0 : Finset (ℤ × ℤ)} (hT0 : T0 ⊆ Qs) {Tπ : ℤ × ℤ → Finset (ℤ × ℤ)}
    {e : ℝ} {U : ℤ × ℤ} (hU : ∀ Q ∈ T0, U ∈ Tπ Q) :
    ∑ Q ∈ T0, ∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ e ≤ osPairEnergy Qs Tπ e U := by
  classical
  have hnn : ∀ Q Q' : ℤ × ℤ, (0 : ℝ) ≤ if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ e else 0 := by
    intro Q Q'
    split_ifs
    · have : (0 : ℤ) ≤ osDist Q Q' := le_max_of_le_left (abs_nonneg _)
      exact Real.rpow_nonneg (by exact_mod_cast this) _
    · exact le_refl 0
  unfold osPairEnergy
  calc ∑ Q ∈ T0, ∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ e
      = ∑ Q ∈ T0, ∑ Q' ∈ T0.erase Q, if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ e else 0 := by
        refine sum_congr rfl fun Q hQ => sum_congr rfl fun Q' hQ' => ?_
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hU Q hQ, hU Q' (mem_of_mem_erase hQ')⟩ h]
    _ ≤ ∑ Q ∈ T0, ∑ Q' ∈ Qs.erase Q,
          if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ e else 0 :=
        sum_le_sum fun Q _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hT0)
          fun Q' _ _ => hnn Q Q'
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT0 fun Q _ _ => sum_nonneg fun Q' _ => hnn Q Q'

/-- **The double sum (A.18).** -/
theorem sum_osPairEnergy_le {m : ℕ} {s t CQ CF W : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hst : s ≤ t)
    (ht2 : t ≤ 2) (hCF : 1 ≤ CF) {Qs : Finset (ℤ × ℤ)} (hQc : ∀ Q ∈ Qs, OSUnitCell m Q)
    (hQnc : IsDyadicNonconcentrated m t CQ Qs) {Tπ : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hT : ∀ Q ∈ Qs, ∀ U ∈ Tπ Q, OSSlopeOK m U ∧ osMeets m Q U)
    (hTnc : ∀ Q ∈ Qs, IsDyadicNonconcentrated m s CF (Tπ Q)) (hW : ∀ Q ∈ Qs, ((Tπ Q).card : ℝ) ≤ W)
    {D : Finset (ℤ × ℤ)} (hD : ∀ Q ∈ Qs, Tπ Q ⊆ D) :
    ∑ U ∈ D, osPairEnergy Qs Tπ (s - t) U ≤
      23040 * m * CF * CQ * W * FrostmanDyadic.side m ^ t * (Qs.card : ℝ) ^ 2 := by
  classical
  have hW0 : 0 ≤ W := by
    obtain ⟨Q, hQ⟩ := hQnc.1
    exact (Nat.cast_nonneg _).trans (hW Q hQ)
  have hCQ : 0 ≤ CQ := hQnc.2.2.1
  have hδ := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le t
  unfold osPairEnergy
  rw [sum_comm]
  have hpair : ∀ Q ∈ Qs, ∀ Q' ∈ Qs.erase Q,
      ∑ U ∈ D, (if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ (s - t) else 0) ≤
        640 * CF * W * (osDist Q Q' : ℝ) ^ (-t) := by
    intro Q hQ Q' hQ'
    obtain ⟨hne, hQ'Q⟩ := mem_erase.mp hQ'
    have hd0 : (0 : ℝ) < osDist Q Q' := by exact_mod_cast osDist_pos (Ne.symm hne)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfil : D.filter (fun U => U ∈ Tπ Q ∧ U ∈ Tπ Q') = (Tπ Q).filter fun U => U ∈ Tπ Q' := by
      ext U; simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hD Q hQ h.1, h.1, h.2⟩⟩
    rw [hfil]
    have h2 := card_tubes_two_le (hQc Q hQ) (hQc Q' hQ'Q) (Ne.symm hne) (hT Q hQ) hs0 hs1 hCF (hTnc Q hQ)
      (filter_subset _ (Tπ Q)) fun U hU => (hT Q' hQ'Q U (mem_filter.mp hU).2).2
    have e1 : (osDist Q Q' : ℝ) ^ (-s) * (osDist Q Q' : ℝ) ^ (s - t) = (osDist Q Q' : ℝ) ^ (-t) := by
      rw [← Real.rpow_add hd0]; ring_nf
    have hp := Real.rpow_nonneg hd0.le (s - t)
    have hps := Real.rpow_nonneg hd0.le (-s)
    calc (((Tπ Q).filter fun U => U ∈ Tπ Q').card : ℝ) * (osDist Q Q' : ℝ) ^ (s - t)
        ≤ 640 * CF * (osDist Q Q' : ℝ) ^ (-s) * (Tπ Q).card * (osDist Q Q' : ℝ) ^ (s - t) :=
          mul_le_mul_of_nonneg_right h2 hp
      _ ≤ 640 * CF * (osDist Q Q' : ℝ) ^ (-s) * W * (osDist Q Q' : ℝ) ^ (s - t) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW Q hQ) ?_) hp
          have : (0 : ℝ) ≤ CF := by linarith
          positivity
      _ = 640 * CF * W * (osDist Q Q' : ℝ) ^ (-t) := by rw [← e1]; ring
  calc ∑ Q ∈ Qs, ∑ U ∈ D, ∑ Q' ∈ Qs.erase Q,
        (if U ∈ Tπ Q ∧ U ∈ Tπ Q' then (osDist Q Q' : ℝ) ^ (s - t) else 0)
      ≤ ∑ Q ∈ Qs, ∑ Q' ∈ Qs.erase Q, 640 * CF * W * (osDist Q Q' : ℝ) ^ (-t) := by
        refine sum_le_sum fun Q hQ => ?_
        rw [sum_comm]
        exact sum_le_sum fun Q' hQ' => hpair Q hQ Q' hQ'
    _ = ∑ Q ∈ Qs, 640 * CF * W * ∑ Q' ∈ Qs.erase Q, (osDist Q Q' : ℝ) ^ (-t) := by
        simp_rw [mul_sum]
    _ ≤ ∑ Q ∈ Qs, 640 * CF * W * (36 * m * CQ * FrostmanDyadic.side m ^ t * Qs.card) := by
        refine sum_le_sum fun Q hQ => ?_
        have := sum_dist_rpow_le_two hQc (by linarith) ht2 hQnc (hQc Q hQ)
        have : 0 ≤ 640 * CF * W := by have : (0 : ℝ) ≤ CF := by linarith
                                      positivity
        gcongr
    _ = 23040 * m * CF * CQ * W * FrostmanDyadic.side m ^ t * (Qs.card : ℝ) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- Two integers with the same quotient by `d > 0` are less than `d` apart. -/
theorem abs_sub_lt_of_ediv_eq {a b d : ℤ} (hd : 0 < d) (h : a / d = b / d) : |a - b| < d := by
  have ha := Int.emod_add_mul_ediv a d
  have hb := Int.emod_add_mul_ediv b d
  have h1 := Int.emod_nonneg a hd.ne'
  have h2 := Int.emod_lt_of_pos a hd
  have h3 := Int.emod_nonneg b hd.ne'
  have h4 := Int.emod_lt_of_pos b hd
  rw [h] at ha
  rw [abs_lt]; constructor <;> nlinarith

/-- **Columns of a two-ends family (below (A.21)).** -/
theorem nonconc_columns {m : ℕ} {s t τ C' : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ t - s) (hts : t - s ≤ 2)
    {U0 : ℤ × ℤ} (hU0 : OSSlopeOK m U0) {T0 : Finset (ℤ × ℤ)} (hT0ne : T0.Nonempty)
    (hT0 : ∀ Q ∈ T0, OSUnitCell m Q ∧ osMeets m Q U0)
    (h1 : 1 ≤ C' * FrostmanDyadic.side m ^ (t - s) * T0.card)
    (h2 : ∀ Q ∈ T0, 25 * (∑ Q' ∈ T0.erase Q, (osDist Q Q' : ℝ) ^ (s - t)) *
      FrostmanDyadic.side m ^ (s - t) ≤ C' * T0.card) :
    T0.card ≤ 7 * (T0.image Prod.fst).card ∧
      IsDyadicNonconcentrated m τ (14 * C') ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))) := by
  classical
  set Δ := FrostmanDyadic.side m with hΔ
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have h7 : T0.card ≤ 7 * (T0.image Prod.fst).card := by
    refine card_le_mul_card_image T0 7 fun y hy => ?_
    obtain ⟨Q0, hQ0, rfl⟩ := mem_image.mp hy
    have hsub : T0.filter (fun Q => Q.1 = Q0.1) ⊆
        (Icc (Q0.2 - 3) (Q0.2 + 3)).image fun b => (Q0.1, b) := by
      intro Q hQ
      obtain ⟨hQT, hQe⟩ := mem_filter.mp hQ
      have := cells_close_on_tube (hT0 Q hQT).1 hU0 (hT0 Q0 hQ0).2 (hT0 Q hQT).2
      rw [hQe, sub_self, abs_zero, zero_add, abs_lt] at this
      refine mem_image.mpr ⟨Q.2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [hQe]
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Icc (Q0.2 - 3) (Q0.2 + 3)).card := card_image_le
      _ = 7 := by simp only [Int.card_Icc]; omega
  refine ⟨h7, (hT0ne.image _).image _, hτ0, ?_, fun j hj R => ?_⟩
  · have hp : 0 ≤ Δ ^ (t - s) * T0.card := mul_nonneg (Real.rpow_nonneg hΔ0.le _) (Nat.cast_nonneg _)
    by_contra hc; push Not at hc
    nlinarith
  have hYc : (T0.card : ℝ) ≤ 7 * ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))).card := by
    rw [card_image_line]; exact_mod_cast h7
  set N := (T0.filter fun Q => Q.1 / 2 ^ (m - j) = R.1).card with hN
  have hdesc : ((dyadicDescendants j m ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))) R).card : ℝ)
      ≤ N := by
    have h := card_desc_line_le (m := j) (k := m) (T0.image Prod.fst) R
    rw [filter_image] at h
    exact_mod_cast h.trans card_image_le
  set sj := FrostmanDyadic.side j with hsj
  have hsj0 : 0 < sj := FrostmanDyadic.side_pos j
  have hsj1 : sj ≤ 1 := by
    rw [hsj]; unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsjΔ : sj = Δ * 2 ^ (m - j) := by
    rw [hsj, hΔ, ← side_eq_mul_two_pow (Nat.sub_le m j)]; congr 1; omega
  have hΔsj : Δ ≤ sj := by
    rw [hsjΔ]; exact le_mul_of_one_le_right hΔ0.le (one_le_pow₀ (by norm_num))
  have hC'0 : 0 ≤ C' := by
    have hp : 0 ≤ Δ ^ (t - s) * T0.card := mul_nonneg (Real.rpow_nonneg hΔ0.le _) (Nat.cast_nonneg _)
    by_contra hc; push Not at hc; nlinarith
  have hsjτ : 0 ≤ sj ^ τ := Real.rpow_nonneg hsj0.le τ
  -- the main count: `N ≤ 2 C' sj^τ |T0|`
  have hNle : (N : ℝ) ≤ 2 * C' * sj ^ τ * T0.card := by
    have hA : 1 ≤ C' * sj ^ τ * T0.card := by
      have : Δ ^ (t - s) ≤ sj ^ τ :=
        (Real.rpow_le_rpow_of_exponent_ge hΔ0 (hΔsj.trans hsj1) hτ).trans
          (Real.rpow_le_rpow hΔ0.le hΔsj hτ0)
      calc (1 : ℝ) ≤ C' * Δ ^ (t - s) * T0.card := h1
        _ ≤ C' * sj ^ τ * T0.card := by gcongr
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; push_cast; nlinarith
    obtain ⟨Q0, hQ0⟩ := card_pos.mp hNpos
    obtain ⟨hQ0T, hQ0e⟩ := mem_filter.mp hQ0
    set X : ℝ := 5 * 2 ^ (m - j) with hX
    have hX0 : 0 < X := by positivity
    have hclose : ∀ Q ∈ (T0.filter fun Q => Q.1 / 2 ^ (m - j) = R.1).erase Q0,
        X ^ (s - t) ≤ (osDist Q0 Q : ℝ) ^ (s - t) := by
      intro Q hQ
      obtain ⟨hne, hQf⟩ := mem_erase.mp hQ
      obtain ⟨hQT, hQe⟩ := mem_filter.mp hQf
      have hd : (0 : ℤ) < 2 ^ (m - j) := by positivity
      have hx : |Q.1 - Q0.1| < 2 ^ (m - j) := abs_sub_lt_of_ediv_eq hd (hQe.trans hQ0e.symm)
      have hy := cells_close_on_tube (hT0 Q hQT).1 hU0 (hT0 Q0 hQ0T).2 (hT0 Q hQT).2
      have hle : osDist Q0 Q ≤ 5 * 2 ^ (m - j) := by
        unfold osDist
        have : (1 : ℤ) ≤ 2 ^ (m - j) := one_le_pow₀ (by norm_num)
        exact max_le (by linarith) (by linarith)
      have hpos : (0 : ℝ) < osDist Q0 Q := by exact_mod_cast osDist_pos (Ne.symm hne)
      have hle' : (osDist Q0 Q : ℝ) ≤ X := by rw [hX]; exact_mod_cast hle
      exact Real.rpow_le_rpow_of_nonpos hpos hle' (by linarith)
    have hsum : ((N : ℝ) - 1) * X ^ (s - t) ≤ ∑ Q' ∈ T0.erase Q0, (osDist Q0 Q' : ℝ) ^ (s - t) := by
      have hc : (((T0.filter fun Q => Q.1 / 2 ^ (m - j) = R.1).erase Q0).card : ℝ) = N - 1 := by
        rw [card_erase_of_mem hQ0, Nat.cast_sub hNpos]; simp
      calc ((N : ℝ) - 1) * X ^ (s - t)
          = ∑ Q ∈ (T0.filter fun Q => Q.1 / 2 ^ (m - j) = R.1).erase Q0, X ^ (s - t) := by
            rw [sum_const, nsmul_eq_mul, hc]
        _ ≤ ∑ Q ∈ (T0.filter fun Q => Q.1 / 2 ^ (m - j) = R.1).erase Q0, (osDist Q0 Q : ℝ) ^ (s - t) :=
            sum_le_sum hclose
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (filter_subset _ _))
            fun Q _ _ => Real.rpow_nonneg (by
              have : (0 : ℤ) ≤ osDist Q0 Q := le_max_of_le_left (abs_nonneg _)
              exact_mod_cast this) _
    have hXX : X ^ (s - t) * X ^ (t - s) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    -- `X^{t-s} ≤ 25 sj^τ Δ^{s-t}`
    have hXbd : X ^ (t - s) ≤ 25 * Δ ^ (s - t) * sj ^ τ := by
      have h2pow : ((2 : ℝ) ^ (m - j)) = sj / Δ := by rw [hsjΔ]; field_simp
      have e : X ^ (t - s) = (5 : ℝ) ^ (t - s) * (sj ^ (t - s) * Δ ^ (s - t)) := by
        rw [hX, Real.mul_rpow (by norm_num) (by positivity), h2pow,
          Real.div_rpow hsj0.le hΔ0.le, div_eq_mul_inv, ← Real.rpow_neg hΔ0.le]
        ring_nf
      have h5 : (5 : ℝ) ^ (t - s) ≤ 25 := by
        calc (5 : ℝ) ^ (t - s) ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hts
          _ = 25 := by norm_num
      have hsjt : sj ^ (t - s) ≤ sj ^ τ := Real.rpow_le_rpow_of_exponent_ge hsj0 hsj1 hτ
      have hΔst : 0 ≤ Δ ^ (s - t) := Real.rpow_nonneg hΔ0.le _
      rw [e]
      calc (5 : ℝ) ^ (t - s) * (sj ^ (t - s) * Δ ^ (s - t)) ≤ 25 * (sj ^ τ * Δ ^ (s - t)) := by
            gcongr
        _ = 25 * Δ ^ (s - t) * sj ^ τ := by ring
    have hS0 := h2 Q0 hQ0T
    set S0 := ∑ Q' ∈ T0.erase Q0, (osDist Q0 Q' : ℝ) ^ (s - t) with hS0def
    have hS0nn : 0 ≤ S0 := sum_nonneg fun Q _ => Real.rpow_nonneg (by
      have : (0 : ℤ) ≤ osDist Q0 Q := le_max_of_le_left (abs_nonneg _)
      exact_mod_cast this) _
    have hXt : 0 ≤ X ^ (t - s) := Real.rpow_nonneg hX0.le _
    have hN1 : (N : ℝ) - 1 ≤ S0 * X ^ (t - s) := by
      have := mul_le_mul_of_nonneg_right hsum hXt
      rwa [mul_assoc, hXX, mul_one] at this
    have hB : S0 * X ^ (t - s) ≤ C' * sj ^ τ * T0.card := by
      calc S0 * X ^ (t - s) ≤ S0 * (25 * Δ ^ (s - t) * sj ^ τ) := by gcongr
        _ = 25 * S0 * Δ ^ (s - t) * sj ^ τ := by ring
        _ ≤ C' * T0.card * sj ^ τ := by gcongr
        _ = C' * sj ^ τ * T0.card := by ring
    linarith
  calc ((dyadicDescendants j m ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))) R).card : ℝ)
      ≤ N := hdesc
    _ ≤ 2 * C' * sj ^ τ * T0.card := hNle
    _ ≤ 2 * C' * sj ^ τ * (7 * ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))).card) := by
        gcongr
    _ = 14 * C' * sj ^ τ * ((T0.image Prod.fst).image fun y => (y, (0 : ℤ))).card := by ring

end

end Kolmogorov.PointToSet
