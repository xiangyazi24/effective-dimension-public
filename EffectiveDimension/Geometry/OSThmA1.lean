/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1Column
import EffectiveDimension.Geometry.OSPropA7

/-!
# Orponen–Shmerkin, Theorem A.1

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, Theorem A.1 (text l. 2280–2850).

Let `0 < s < 1`, `s < t ≤ 2`. There is `ε > 0` such that for small `δ`: if `P` is a
`(δ, t, δ^{-ε})`-set of `δ`-squares with `|P|_{δ^{1/2}} ≤ δ^{-t/2-ε}`, and for each `p ∈ P` the
family `T(p)` of `δ`-tubes through `p` is a `(δ, s, δ^{-ε})`-set, then
`|⋃ T(p)| ≥ δ^{-2s-ε}` or `|⋃ T(p)|_{δ^{1/2}} ≥ δ^{-s-ε}`.

We argue by contradiction, following §A.3–A.6: Stage A (`os_A1_coarseConfiguration`) produces the heavy
`Δ`-squares and their thick tubes; Lemma A.6 (`os_kaufman_tubes`) selects good thick tubes; the
two-ends argument (`os_two_ends`) and `nonconc_columns` give one thick tube `T₀` and a
`(Δ, τ)`-set `Y` of columns; `os_A1_column` builds the column `X_y` and the tube families `T_z`;
and Proposition A.7 (`os_prop_A7`) then yields too many `Δ`-tubes inside `T₀`.

Encoding: `δ = 2^{-2m}`, `Δ = δ^{1/2} = 2^{-m}`; dyadic squares/tubes at level `2m` are `(ℤ × ℤ)`
pairs, see `OSDualTubes`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

private theorem a1_scale_bounds {m : ℕ} {Λ : ℝ}
    (hΛ : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ) :
    28 ≤ Λ ∧ 2 ^ 20 * ((m : ℝ) + 1) ≤ Λ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at hΛ
  constructor <;> linarith only [hm0, hΛ]

private theorem a1_good_tube_family {m : ℕ} {s t Λ Mb : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (hΛ1 : 1 ≤ Λ) (hMb0 : 0 < Mb)
    {Q : ℤ × ℤ} {PQ TΔ F : Finset (ℤ × ℤ)}
    (hQc : OSUnitCell m Q)
    (hPQ : ∀ p ∈ PQ, osAnc m (2 * m) p = Q)
    (hresc : IsDyadicNonconcentrated m t (Λ ^ 4) (PQ.image (osResc m (2 * m) Q)))
    (hTΔnc : IsDyadicNonconcentrated m s (Λ ^ 3) TΔ)
    (hTΔ : ∀ U ∈ TΔ, OSSlopeOK m U ∧ osMeets m Q U)
    (hlo : Mb ≤ 2 * (TΔ.card : ℝ)) (hFT : F ⊆ TΔ)
    (hFcard : (TΔ.card : ℝ) ≤ 2 * F.card) :
    ∃ Fπ ⊆ F, F.card ≤ 14 * Fπ.card ∧ ∀ U ∈ Fπ,
      ∀ P' ⊆ PQ.image (osResc m (2 * m) Q), P'.Nonempty → ∀ L : ℝ,
        ((PQ.image (osResc m (2 * m) Q)).card : ℝ) ≤ L * P'.card →
        ∃ V ⊆ P'.image (osProj m U.1), IsDyadicNonconcentrated m s
          (52800 * Λ ^ 4 * (448 * (2 * Λ ^ 3)) * ((m : ℝ) + 2) ^ 2 * L ^ 2 * ((m : ℝ) + 5))
          (V.image fun u => (u, (0 : ℤ))) := by
  have hFne : F.Nonempty := by
    rw [← card_pos]
    have hc : (0 : ℝ) < F.card := by linarith only [hMb0, hlo, hFcard]
    exact_mod_cast hc
  have hFnc : IsDyadicNonconcentrated m s (2 * Λ ^ 3) F :=
    hTΔnc.of_subset hFT hFne hFcard
  have hrc : ∀ q ∈ PQ.image (osResc m (2 * m) Q), OSUnitCell m q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have h := osResc_unitCell (hPQ p hp)
    rwa [show 2 * m - m = m by omega] at h
  have hCF : (1 : ℝ) ≤ 2 * Λ ^ 3 := by
    have hh := one_le_pow₀ (n := 3) hΛ1
    linarith only [hh]
  have h := os_kaufman_tubes hs0.le hs1.le hCF hrc
    (hresc.of_le_exp hs0.le hst.le) hQc (fun U hU => hTΔ U (hFT hU)) hFnc
  exact_mod_cast h

/-- **Theorem A.1, `Λ`-form.** For `Λ ≥ 2^20 (2m + 5)` with `Λ^38 ≤ Δ^{-η}` and `m ≥ k₀`, the
two smallness assumptions on the tube union cannot both hold. -/
theorem os_thm_A1_Lambda {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ m ≥ k₀, ∀ Λ : ℝ, 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ →
      Λ ^ 38 ≤ FrostmanDyadic.side m ^ (-η) →
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
        (∀ p ∈ P, OSUnitCell (2 * m) p) → IsDyadicNonconcentrated (2 * m) t Λ P →
        ((P.image (osAnc m (2 * m))).card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-t) →
        (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
        (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s Λ (Tf p)) →
        Λ * FrostmanDyadic.side m ^ (-(4 * s)) < ((P.biUnion Tf).card : ℝ) ∨
          Λ * FrostmanDyadic.side m ^ (-(2 * s)) <
            (((P.biUnion Tf).image (osAnc m (2 * m))).card : ℝ) := by
  classical
  set τ := min (t - s) 1 with hτdef
  have hτ0 : 0 < τ := lt_min (sub_pos.mpr hst) one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτts : τ ≤ t - s := min_le_left _ _
  obtain ⟨η, hη, k₀, hA7⟩ := os_prop_A7 hs0 hs1 hτ0 hτ1 10
  refine ⟨η, hη, max k₀ 3, fun m hm Λ hΛ hΛη P Tf hP hPnc hPΔ hT hTnc => ?_⟩
  have hm3 : 3 ≤ m := le_of_max_le_right hm
  have hmk : k₀ ≤ m := le_of_max_le_left hm
  by_contra hcon
  push Not at hcon
  obtain ⟨hU1, hU2⟩ := hcon
  set Δ := FrostmanDyadic.side m with hΔ
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  obtain ⟨hΛ28, hΛm⟩ := a1_scale_bounds hΛ
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ28]
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  ---------------------------------------------------------------- Stage A
  obtain ⟨M, Mb, Qs, PQ, TΔ, F, hM, hMb1, hMb, hQc, hQnc, hQ⟩ :=
    os_A1_coarseConfiguration (by omega : 1 ≤ m) hs0 hs1 hst hΛ hP hPnc hPΔ hT hTnc hU1 hU2
  have hΔs : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ0 s
  have hMb0 : 0 < Mb := by
    by_contra! h
    have hnonpos : Λ ^ 3 * Δ ^ s * Mb ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hΛ0.le _) hΔs.le) h
    exact (not_le_of_gt zero_lt_one) (hMb1.trans hnonpos)
  set 𝒯 := P.biUnion Tf with h𝒯
  set D := 𝒯.image (osAnc m (2 * m)) with hD
  ---------------------------------------------------------------- Lemma A.6 in each `Q`
  have hKauf : ∀ Q ∈ Qs, ∃ Fπ ⊆ F Q, (F Q).card ≤ 14 * Fπ.card ∧ ∀ U ∈ Fπ,
      ∀ P' ⊆ (PQ Q).image (osResc m (2 * m) Q), P'.Nonempty → ∀ L : ℝ,
        (((PQ Q).image (osResc m (2 * m) Q)).card : ℝ) ≤ L * P'.card →
        ∃ V ⊆ P'.image (osProj m U.1), IsDyadicNonconcentrated m s
          (52800 * Λ ^ 4 * (448 * (2 * Λ ^ 3)) * ((m : ℝ) + 2) ^ 2 * L ^ 2 * ((m : ℝ) + 5))
          (V.image fun u => (u, (0 : ℤ))) := by
    intro Q hQs
    obtain ⟨-, -, hPQ, hresc, hTΔnc, hTΔ, hlo, -, -, hFT, hFcard, -⟩ := hQ Q hQs
    exact a1_good_tube_family hs0 hs1 hst hΛ1 hMb0 (hQc Q hQs)
      (fun p hp => (hPQ p hp).1) hresc hTΔnc hTΔ hlo hFT hFcard
  choose! Tπ hTπF hTπcard hTπK using hKauf
  ---------------------------------------------------------------- two ends
  have hTπT : ∀ Q ∈ Qs, Tπ Q ⊆ TΔ Q := fun Q hQs => (hTπF Q hQs).trans (hQ Q hQs).2.2.2.2.2.2.2.2.2.1
  have hTπcard' : ∀ Q ∈ Qs, ((TΔ Q).card : ℝ) ≤ 28 * (Tπ Q).card := by
    intro Q hQs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hFcard, -⟩ := hQ Q hQs
    have : ((F Q).card : ℝ) ≤ 14 * (Tπ Q).card := by exact_mod_cast hTπcard Q hQs
    linarith only [hFcard, this]
  have hTπne : ∀ Q ∈ Qs, (Tπ Q).Nonempty := by
    intro Q hQs
    obtain ⟨-, -, -, -, -, -, hlo, -⟩ := hQ Q hQs
    rw [← card_pos]
    have hc := hTπcard' Q hQs
    have : (0 : ℝ) < (Tπ Q).card := by linarith only [hMb0, hlo, hc]
    exact_mod_cast this
  obtain ⟨U0, hU0D, T0, hT0Qs, hT0ne, hT0U, h1, h2⟩ := os_two_ends (m := m) (by omega) hs0 hs1 hst
    ht2 hΛm hQc hQnc (Tπ := Tπ)
    (fun Q hQs U hU => (hQ Q hQs).2.2.2.2.2.1 U (hTπT Q hQs hU))
    (fun Q hQs => by
      have h := (hQ Q hQs).2.2.2.2.1.of_subset (hTπT Q hQs) (hTπne Q hQs) (hTπcard' Q hQs)
      refine h.mono_const ?_
      calc 28 * Λ ^ 3 ≤ Λ * Λ ^ 3 := mul_le_mul_of_nonneg_right hΛ28 (pow_nonneg hΛ0.le _)
        _ = Λ ^ 4 := (pow_succ' Λ 3).symm)
    (fun Q hQs => by
      have hlo := (hQ Q hQs).2.2.2.2.2.2.1
      have hc := hTπcard' Q hQs
      linarith only [hlo, hc])
    (fun Q hQs => by
      have hhi := (hQ Q hQs).2.2.2.2.2.2.2.1
      have : ((Tπ Q).card : ℝ) ≤ (TΔ Q).card := by exact_mod_cast card_le_card (hTπT Q hQs)
      exact this.trans hhi)
    hMb1 (D := D)
    (fun Q hQs U hU => ((hQ Q hQs).2.2.2.2.2.2.2.2.2.2.2 U (hTπF Q hQs hU)).1) hU2
  obtain ⟨Q0, hQ0⟩ := hT0ne
  have hQ0s := hT0Qs hQ0
  have hU0T : ∀ Q ∈ T0, OSSlopeOK m U0 ∧ osMeets m Q U0 := fun Q hQT =>
    (hQ Q (hT0Qs hQT)).2.2.2.2.2.1 U0 (hTπT Q (hT0Qs hQT) (hT0U Q hQT))
  obtain ⟨-, hYnc⟩ := nonconc_columns hτ0.le hτts (by linarith only [hs0, ht2]) (hU0T Q0 hQ0).1 ⟨Q0, hQ0⟩
    (fun Q hQT => ⟨hQc Q (hT0Qs hQT), (hU0T Q hQT).2⟩) h1 h2
  set Y := T0.image Prod.fst with hY
  ---------------------------------------------------------------- the columns
  have hcol : ∀ y ∈ Y, ∃ (X : Finset ℤ) (Tz : ℤ → Finset (ℤ × ℤ)),
      IsDyadicNonconcentrated m s (Λ ^ 38) (X.image fun x => (x, (0 : ℤ))) ∧
      ∀ x ∈ X, (0 ≤ x ∧ x < 4 * 2 ^ m) ∧ IsDyadicNonconcentrated m s (Λ ^ 15) (Tz x) ∧
        Tz x ⊆ (𝒯.filter fun T => osAnc m (2 * m) T = U0).image (osResc m (2 * m) U0) ∧
        ∀ T ∈ Tz x, |T.1| ≤ 2 ^ m ∧ |T.2| ≤ 6 * 2 ^ m ∧
          |T.1 * y + T.2 * 2 ^ m - x * 2 ^ m| ≤ 10 * 2 ^ m := by
    intro y hy
    obtain ⟨Q, hQT0, rfl⟩ := mem_image.mp hy
    have hQs := hT0Qs hQT0
    obtain ⟨hPQP, hPQne, hPQ, -, -, -, -, -, hH2, -⟩ := hQ Q hQs
    exact os_A1_column hm3 hs0 hs1 hΛ hM hMb0 hMb hPQne
      (fun p hp => ⟨hP p (hPQP hp), (hPQ p hp).1, (hPQ p hp).2.2,
        subset_biUnion_of_mem Tf (hPQP hp)⟩)
      (fun p hp => hT p (hPQP hp)) (fun p hp => hTnc p (hPQP hp))
      (hH2 U0 (hTπT Q hQs (hT0U Q hQT0))) (hTπK Q hQs U0 (hT0U Q hQT0))
  choose! X Tz hXnc hXT using hcol
  ---------------------------------------------------------------- Proposition A.7
  have hCη : ∀ C : ℝ, C ≤ Λ ^ 38 → C ≤ Δ ^ (-η) := fun C hC => hC.trans hΛη
  have hgt := hA7 m hmk Y X (fun z => Tz z.2 z.1)
    (hYnc.mono_const (hCη _ (by
      calc 14 * Λ ^ 36 ≤ Λ * Λ ^ 36 :=
            mul_le_mul_of_nonneg_right (by linarith only [hΛ28]) (pow_nonneg hΛ0.le _)
        _ = Λ ^ 37 := (pow_succ' Λ 36).symm
        _ ≤ Λ ^ 38 := pow_le_pow_right₀ hΛ1 (by norm_num))))
    (fun y hy => by
      obtain ⟨Q, hQT0, rfl⟩ := mem_image.mp hy
      obtain ⟨h1, h2, -, -⟩ := hQc Q (hT0Qs hQT0)
      exact ⟨h1, h2⟩)
    (fun y hy => ⟨(hXnc y hy).mono_const (hCη _ le_rfl), fun x hx => (hXT y hy x hx).1⟩)
    (fun y hy x hx => by
      obtain ⟨-, hnc, -, hinc⟩ := hXT y hy x hx
      refine ⟨hnc.mono_const (hCη _ (pow_le_pow_right₀ hΛ1 (by norm_num))), fun T hT => ?_⟩
      obtain ⟨a, b, c⟩ := hinc T hT
      exact ⟨a, b, by exact_mod_cast c⟩)
  -- the union lies in the `δ`-tubes inside `T₀`
  have hsub : (Y.biUnion fun y => (X y).biUnion fun x => Tz y x) ⊆
      (𝒯.filter fun T => osAnc m (2 * m) T = U0).image (osResc m (2 * m) U0) := by
    intro T hT
    simp only [mem_biUnion] at hT
    obtain ⟨y, hy, x, hx, hT⟩ := hT
    exact (hXT y hy x hx).2.2.1 hT
  have hcard : ((Y.biUnion fun y => (X y).biUnion fun x => Tz y x).card : ℝ) ≤
      Λ ^ 15 * Δ ^ (-(2 * s)) := by
    have h := (card_le_card hsub).trans card_image_le
    have hfib := ((hQ Q0 hQ0s).2.2.2.2.2.2.2.2.2.2.2 U0 (hTπF Q0 hQ0s (hT0U Q0 hQ0))).2
    calc ((Y.biUnion fun y => (X y).biUnion fun x => Tz y x).card : ℝ)
        ≤ (osFib m (2 * m) 𝒯 U0 : ℝ) := by unfold osFib; exact_mod_cast h
      _ ≤ Λ ^ 15 * Δ ^ (-(2 * s)) := hfib
  have hfin : Λ ^ 15 * Δ ^ (-(2 * s)) ≤ Δ ^ (-(2 * s + η)) := by
    rw [neg_add, Real.rpow_add hΔ0, mul_comm (Λ ^ 15)]
    exact mul_le_mul_of_nonneg_left (hCη _ (pow_le_pow_right₀ hΛ1 (by norm_num)))
      (Real.rpow_nonneg hΔ0.le _)
  exact (not_lt_of_ge (hcard.trans hfin)) hgt

/-- `side n ^ (-ε) = (2^ε)^n`. -/
theorem side_rpow_neg_eq_pow (ε : ℝ) (n : ℕ) :
    FrostmanDyadic.side n ^ (-ε) = ((2 : ℝ) ^ ε) ^ n := by
  unfold FrostmanDyadic.side
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  rw [show ((1 : ℝ) / 2) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  ring_nf

/-- Linear growth is eventually dominated by `(2^ε)^n`. -/
theorem exists_linear_le_two_rpow_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ^ 20 * ((n : ℝ) + 5) ≤ ((2 : ℝ) ^ ε) ^ n := by
  have hr : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (6 * 2 ^ 20) by positivity))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max n₀ 5, fun n hn => ?_⟩
  have h1 := hn₀ n (le_of_max_le_left hn)
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hpos : 0 < ((2 : ℝ) ^ ε) ^ n := by positivity
  rw [pow_one, div_lt_iff₀ hpos] at h1
  nlinarith

/-- `side (2m)^(-ε) · side m^(-a) = side (2m)^(-(a/2 + ε))`. -/
theorem side_two_mul_rpow_mul (m : ℕ) (ε a : ℝ) :
    FrostmanDyadic.side (2 * m) ^ (-ε) * FrostmanDyadic.side m ^ (-a) =
      FrostmanDyadic.side (2 * m) ^ (-(a / 2 + ε)) := by
  rw [side_two_mul_rpow, side_two_mul_rpow, ← Real.rpow_add (FrostmanDyadic.side_pos m)]
  ring_nf

/-- **Theorem A.1 (Orponen–Shmerkin).** Let `0 < s < 1` and `s < t ≤ 2`. There is `ε > 0` such that
for all small `δ = 2^{-2m}`: if `P` is a `(δ, t, δ^{-ε})`-set of `δ`-squares with
`|P|_{δ^{1/2}} ≤ δ^{-t/2-ε}`, and each `T(p)` is a `(δ, s, δ^{-ε})`-set of `δ`-tubes through `p`, then
`|⋃_p T(p)| > δ^{-2s-ε}` or `|⋃_p T(p)|_{δ^{1/2}} > δ^{-s-ε}`. -/
theorem os_thm_A1 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell (2 * m) p) →
      IsDyadicNonconcentrated (2 * m) t (FrostmanDyadic.side (2 * m) ^ (-ε)) P →
      ((P.image (osAnc m (2 * m))).card : ℝ) ≤ FrostmanDyadic.side (2 * m) ^ (-(t / 2 + ε)) →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s (FrostmanDyadic.side (2 * m) ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side (2 * m) ^ (-(2 * s + ε)) < ((P.biUnion Tf).card : ℝ) ∨
        FrostmanDyadic.side (2 * m) ^ (-(s + ε)) <
          (((P.biUnion Tf).image (osAnc m (2 * m))).card : ℝ) := by
  obtain ⟨η, hη, k₀, hA⟩ := os_thm_A1_Lambda hs0 hs1 hst ht2
  set ε := η / 76 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_linear_le_two_rpow_pow hε
  refine ⟨ε, hε, max k₀ n₀, fun m hm P Tf hP hPnc hPΔ hT hTnc => ?_⟩
  set Λ := FrostmanDyadic.side (2 * m) ^ (-ε) with hΛdef
  have hΛ : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ := by
    rw [hΛdef, side_rpow_neg_eq_pow]
    exact hn₀ (2 * m) (by have := le_of_max_le_right hm; omega)
  have hΛη : Λ ^ 38 ≤ FrostmanDyadic.side m ^ (-η) := by
    rw [hΛdef, side_two_mul_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (FrostmanDyadic.side_pos m).le, hεdef]
    ring_nf; exact le_rfl
  have e1 := side_two_mul_rpow_mul m ε t
  have e2 := side_two_mul_rpow_mul m ε (4 * s)
  have e3 := side_two_mul_rpow_mul m ε (2 * s)
  rw [show 4 * s / 2 + ε = 2 * s + ε by ring] at e2
  rw [show 2 * s / 2 + ε = s + ε by ring] at e3
  rw [← hΛdef] at e1 e2 e3
  rw [← e1] at hPΔ
  rw [← e2, ← e3]
  exact hA m (le_of_max_le_left hm) Λ hΛ hΛη P Tf hP hPnc hPΔ hT hTnc

end

end Kolmogorov.PointToSet
