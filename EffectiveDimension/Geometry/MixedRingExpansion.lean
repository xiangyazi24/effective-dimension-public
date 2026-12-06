/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaRingExpansion

/-!
# O'Regan–Shmerkin–Wang, Proposition 4.1

The ratio-set estimate gives expansion of unequal dilates uniformly for
all sufficiently large relative scales.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

private theorem restrict_positive_support {κ : ℝ} (hκ : 0 < κ)
    {μ : Measure ℝ} (hμ : IsKappaMeasure κ 2 μ) (hμ01 : μ (Icc 0 1)ᶜ = 0) :
    ∃ (lam : ℝ) (K : Set ℝ) (ν : Measure ℝ), lam = frameLam κ ∧
      IsProbabilityMeasure ν ∧ IsCompact K ∧ K ⊆ Icc lam 1 ∧ K ⊆ μ.support ∧
      ν Kᶜ = 0 ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (4 * r ^ κ) := by
  have := hμ.1
  set lam := frameLam κ
  obtain ⟨hlam, _, hlamκ⟩ := frameLam_props hκ
  change (3 * lam) ^ κ ≤ 1 / 8 at hlamκ
  have hK01 : μ.support ⊆ Icc 0 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (by rw [mem_ae_iff]; exact hμ01)
  have hKc : IsCompact μ.support :=
    isCompact_Icc.of_isClosed_subset Measure.isClosed_support hK01
  have hsmall : μ.real (μ.support ∩ Ico 0 lam) ≤ 1 / 4 := by
    rcases (μ.support ∩ Ico 0 lam).eq_empty_or_nonempty with he | ⟨y, hyK, hy0, hy1⟩
    · rw [he, measureReal_empty]; norm_num
    · have hsub : μ.support ∩ Ico 0 lam ⊆ ball y lam := by
        intro z hz
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.2.1, hz.2.2]
      have hb := ENNReal.toReal_le_of_le_ofReal (by positivity) (hμ.2 y hyK lam hlam)
      have hp : lam ^ κ ≤ (3 * lam) ^ κ :=
        Real.rpow_le_rpow hlam.le (by linarith) hκ.le
      change μ.real (ball y lam) ≤ 2 * lam ^ κ at hb
      have := measureReal_mono (μ := μ) hsub
      linarith
  have hsub : (univ : Set ℝ) ⊆ (Icc lam 1 ∪ (μ.support ∩ Ico 0 lam)) ∪ μ.supportᶜ := by
    intro y _
    by_cases hy : y ∈ μ.support
    · rcases le_or_gt lam y with h | h
      · exact Or.inl (Or.inl ⟨h, (hK01 hy).2⟩)
      · exact Or.inl (Or.inr ⟨hy, (hK01 hy).1, h⟩)
    · exact Or.inr hy
  have hmass : 1 / 2 ≤ μ.real (Icc lam 1) := by
    have h1 := measureReal_mono (μ := μ) hsub
    have h2 := measureReal_union_le (μ := μ) (Icc lam 1 ∪ (μ.support ∩ Ico 0 lam)) μ.supportᶜ
    have h3 := measureReal_union_le (μ := μ) (Icc lam 1) (μ.support ∩ Ico 0 lam)
    have h4 : μ.real μ.supportᶜ = 0 := by simp [measureReal_def]
    have h5 : μ.real univ = 1 := by simp [measureReal_def]
    linarith
  have hid : affMap 1 0 1 = id := by funext y; simp [affMap]
  have hI : μ (affMap 1 0 1 ⁻¹' Icc lam 1) ≠ 0 := by
    rw [hid, preimage_id]
    intro h
    norm_num [measureReal_def, h] at hmass
  obtain ⟨ν, hν, hc, hKI, hνK, hb⟩ :=
    exists_rescaled_measure (p := 0) hKc Measure.measure_compl_support (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
      (one_pos : (0 : ℝ) < 1) hI
  simp only [hid, preimage_id, id_eq, one_mul] at hc hKI hνK hb
  have himage : (fun x : ℝ => x) '' (μ.support ∩ Icc lam 1) = μ.support ∩ Icc lam 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [himage] at hc hKI hνK
  refine ⟨lam, μ.support ∩ Icc lam 1, ν, rfl, hν, hc, hKI, inter_subset_left, hνK, ?_⟩
  intro x hx r hr
  refine (hb x r hr).trans ?_
  have hm : 0 < μ.real (Icc lam 1) := by linarith
  rw [← ofReal_measureReal (μ := μ) (s := Icc lam 1), ← ENNReal.ofReal_inv_of_pos hm]
  calc ENNReal.ofReal (μ.real (Icc lam 1))⁻¹ * μ (ball x r)
      ≤ ENNReal.ofReal (μ.real (Icc lam 1))⁻¹ * ENNReal.ofReal (2 * r ^ κ) := by
          exact mul_le_mul_of_nonneg_left (hμ.2 x hx.1 r hr) zero_le
    _ = ENNReal.ofReal ((μ.real (Icc lam 1))⁻¹ * (2 * r ^ κ)) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (4 * r ^ κ) := by
      apply ENNReal.ofReal_le_ofReal
      have hi : (μ.real (Icc lam 1))⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hm]; linarith
      calc (μ.real (Icc lam 1))⁻¹ * (2 * r ^ κ) ≤ 2 * (2 * r ^ κ) := by gcongr
        _ = 4 * r ^ κ := by ring

private theorem mixed_scaling {A : Set ℝ} {t w γ : ℝ} (ht : 0 < t)
    (h : vol (t⁻¹ • A + w • A) ≤ γ * vol (t⁻¹ • A)) :
    vol (A + (t * w) • A) ≤ γ * vol A := by
  have he : t • (t⁻¹ • A + w • A) = A + (t * w) • A := by
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [← he, vol_smul, abs_of_pos ht]
  rw [vol_smul, abs_of_pos (inv_pos.mpr ht)] at h
  calc t * vol (t⁻¹ • A + w • A) ≤ t * (γ * (t⁻¹ * vol A)) :=
    mul_le_mul_of_nonneg_left h ht.le
  _ = γ * vol A := by field_simp

/-- O'Regan–Shmerkin–Wang, Proposition 4.1, with the stronger upper bound
on the volume of the nonempty set instead of the printed equality, and
Frostman constant 2 instead of 1. -/
theorem mixed_ring_expansion_delta {κ σ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hσ : σ < 1) :
    ∃ c ε δ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κ (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κ 2 μ → μ (Icc 0 1)ᶜ = 0 →
        ∀ t : ℝ, δ ^ c < t → ∃ x ∈ μ.support,
          δ ^ (-c) * vol (t⁻¹ • A) < vol (t⁻¹ • A + x • A) := by
  obtain ⟨k, P, c₀, hc₀, hcore⟩ := ring_expansion_ratioSet_estimate (κ := κ) (C := 4) hκ (by norm_num)
  set n := ⌊κ⁻¹⌋₊ + 1
  set N := n + (P + 3) * k
  set s := (1 - σ) / 2
  have hs : 0 < s := by
    change 0 < (1 - σ) / 2
    linarith
  set e := min 1 (s / (3 * ((N : ℝ) + 1)))
  have he : 0 < e := lt_min one_pos (by positivity)
  have heN : 3 * e * N ≤ s := by
    have h := min_le_right (1 : ℝ) (s / (3 * ((N : ℝ) + 1)))
    change e ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set lam := frameLam κ
  have hlam : 0 < lam := (frameLam_props hκ).1
  set a := 288 / lam
  have ha : 0 ≤ a := by positivity
  set B := (1 + 82944 * a ^ 2) * (288 * a) ^ P * a
  have hB : 0 ≤ B := by positivity
  set H := 1 + (energyConst 1 ((n : ℝ) * κ)).toReal
  have hH : 0 ≤ H := by positivity
  set C := H * (6 * ((k : ℝ) + 1) * (12 * k * B) ^ k)
  have hC : 0 ≤ C := by positivity
  set δ₀ := min 1 ((c₀ / (C + 1)) ^ (1 / s))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨e, e, δ₀, he, min_le_left _ _, he, min_le_left _ _, hδ₀, min_le_left _ _, ?_⟩
  intro δ hδ hδδ₀ A μ hne hA hAvol hμ hμ01 t ht
  have hδ1 : δ < 1 := hδδ₀.trans_le (min_le_left _ _)
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hδ e).trans ht
  set E := δ ^ (-e)
  have hE1 : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hE0 : 0 ≤ E := by linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨lam', K, ν, hlam', hν, hKc, hKI, hKμ, hνK, hb⟩ :=
    restrict_positive_support hκ hμ hμ01
  have helam : lam' = lam := hlam'
  subst lam'
  have := hν
  have hq := hcore ν K lam hlam hKc hKI hνK hb (2 * δ) E t E A
    (by positivity) hE0 ht0 hA.isCompact hA.isThick hne
    (hA.volume_le hδ hκ1 hE0 hne) (fun w hw => mixed_scaling ht0 (hcon w (hKμ hw)))
  have hinv : 1 / t ≤ E := by
    calc 1 / t ≤ 1 / δ ^ e := one_div_le_one_div_of_le (by positivity) ht.le
      _ = E := by rw [one_div, ← Real.rpow_neg hδ.le]
  set W := E ^ 3
  have hW : 1 ≤ W := one_le_pow₀ hE1
  have hEW : E ≤ W := by
    calc E = E ^ 1 := (pow_one E).symm
      _ ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
  have hL : ratioConst E t lam ≤ a * W := by
    unfold ratioConst
    calc 288 * E ^ 2 / (t * lam) = (288 / lam) * E ^ 2 * (1 / t) := by field_simp
      _ ≤ (288 / lam) * E ^ 2 * E := by gcongr
      _ = a * W := by simp only [a, W]; ring
  have hL0 : 0 ≤ ratioConst E t lam := ratioConst_nonneg ht0 hlam
  have hdil : dilConst E t lam P ≤ B * W ^ (P + 3) := by
    rw [dilConst_eq]
    exact (dilPoly_mono P hL0 hL).trans (dilPoly_le P ha hW)
  have hmar : marstrandEnergy n κ E ≤ H * W ^ n :=
    (marstrandEnergy_le hE1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hEW n) hH)
  have hmarpos : 0 < marstrandEnergy n κ E := marstrandEnergy_pos hE0
  change c₀ / marstrandEnergy n κ E ≤ _ at hq
  rw [div_le_iff₀ hmarpos] at hq
  have hfin : c₀ ≤ C * W ^ N * vol A := by
    calc c₀ ≤ 6 * ((k : ℝ) + 1) * (12 * k * dilConst E t lam P) ^ k * vol A *
        marstrandEnergy n κ E := hq
      _ ≤ 6 * ((k : ℝ) + 1) * (12 * k * (B * W ^ (P + 3))) ^ k *
          vol A * (H * W ^ n) := by
        have hdil0 : 0 ≤ dilConst E t lam P := by
          rw [dilConst_eq]; exact dilPoly_nonneg P hL0
        have hv := vol_nonneg A
        gcongr
      _ = C * W ^ N * vol A := by
        simp only [C, N, pow_add, pow_mul, mul_pow]
        ring
  have hWN : W ^ N ≤ δ ^ (-s) := by
    rw [show W ^ N = E ^ (3 * N) by simp [W, pow_mul]]
    change (δ ^ (-e)) ^ (3 * N) ≤ δ ^ (-s)
    rw [← Real.rpow_mul_natCast hδ.le]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
    push_cast
    linarith
  have hv : vol A ≤ δ ^ (1 - σ) := ENNReal.toReal_le_of_le_ofReal (by positivity) hAvol
  have hfin' : c₀ ≤ C * δ ^ s := by
    calc c₀ ≤ C * W ^ N * vol A := hfin
      _ ≤ C * δ ^ (-s) * δ ^ (1 - σ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWN hC) hv (vol_nonneg _) (by positivity)
      _ = C * δ ^ s := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 2
        simp only [s]; ring
  have hx : 0 < c₀ / (C + 1) := by positivity
  have hδs : δ ^ s < c₀ / (C + 1) := by
    calc δ ^ s < δ₀ ^ s := Real.rpow_lt_rpow hδ.le hδδ₀ hs
      _ ≤ ((c₀ / (C + 1)) ^ (1 / s)) ^ s :=
        Real.rpow_le_rpow hδ₀.le (min_le_right _ _) hs.le
      _ = c₀ / (C + 1) := by rw [one_div, Real.rpow_inv_rpow hx.le hs.ne']
  have : C * δ ^ s < c₀ := by
    calc C * δ ^ s ≤ C * (c₀ / (C + 1)) := mul_le_mul_of_nonneg_left hδs.le hC
      _ < (C + 1) * (c₀ / (C + 1)) := by nlinarith
      _ = c₀ := by field_simp
  linarith

/-- O'Regan–Shmerkin–Wang, Proposition 4.1, with the printed hypotheses and
quantifier order. -/
theorem mixed_ring_expansion_printed {κ σ : ℝ} (hκ : 0 < κ) (hκσ : κ ≤ σ) (hσ : σ < 1) :
    ∃ c ε δ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ),
        IsDeltaKappaSet δ κ (δ ^ (-ε)) A → volume A = ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κ 1 μ → μ (Icc 0 1)ᶜ = 0 →
        ∀ t : ℝ, δ ^ c < t → ∃ x ∈ μ.support,
          δ ^ (-c) * vol (t⁻¹ • A) < vol (t⁻¹ • A + x • A) := by
  obtain ⟨c, ε, δ₀, hc, hc1, hε, hε1, hδ₀, hδ₀1, h⟩ :=
    mixed_ring_expansion_delta hκ (by linarith) hσ
  refine ⟨c, ε, δ₀, hc, hc1, hε, hε1, hδ₀, hδ₀1, ?_⟩
  intro δ hδ hδδ₀ A μ hA hvol hμ hμ01
  have hne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he, measure_empty] at hvol
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hδ _)).ne' hvol.symm
  have hμ' : IsKappaMeasure κ 2 μ := by
    refine ⟨hμ.1, ?_⟩
    intro x hx r hr
    exact (hμ.2 x hx r hr).trans (ENNReal.ofReal_le_ofReal (by
      have hp : 0 ≤ r ^ κ := by positivity
      linarith))
  exact h δ hδ hδδ₀ A μ hne hA hvol.le hμ' hμ01

end Kolmogorov.PointToSet
