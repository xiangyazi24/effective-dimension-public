/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RingFrame

/-!
# Quantitative form of O'Regan–Shmerkin–Wang, Theorem 1.2

Repaired proof, free of `δ`. Let `0 < κ ≤ 1`, `β = κ/2`. There are `c₀, C > 0` and
`N ∈ ℕ` such that: if `μ` is a probability measure on a compact `K ⊆ [0,1]` with
`μ(B(x,r)) ≤ E r^κ` on `K`, `A ⊆ ℝ` is compact, thick and nonempty with
`|A ∩ B(x,r)| ≤ E r^κ |A|` on `A`, `E, γ ≥ 1`, and `|A + xA| ≤ γ|A|` for every `x ∈ K`, then

`c₀ ≤ C · (γ^18 (4E)^{7/β})^N · |A|`.

Route: heavy ball (`exists_heavy_ball`), frame (`exists_frame`), rescaled `(β,16)`-measure on
`[λ₀,1]` (`exists_rescaled_measure`), core (`ring_expansion_ratioSet_estimate`), and polynomial bookkeeping.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- The cut-off `λ₀ = (1/8)^{1/β}/3`. -/
noncomputable def frameLam (β : ℝ) : ℝ := (1 / 8) ^ (1 / β) / 3

theorem frameLam_props {β : ℝ} (hβ : 0 < β) :
    0 < frameLam β ∧ frameLam β ≤ 1 / 3 ∧ (3 * frameLam β) ^ β ≤ 1 / 8 := by
  have h0 : 0 < (1 / 8 : ℝ) ^ (1 / β) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (1 / 8 : ℝ) ^ (1 / β) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨by unfold frameLam; positivity, by unfold frameLam; linarith, ?_⟩
  unfold frameLam
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), one_div β,
    Real.rpow_inv_rpow (by norm_num) hβ.ne']

theorem three_rpow_le_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) : (3 : ℝ) ^ β ≤ 2 := by
  calc (3 : ℝ) ^ β ≤ 4 ^ β := Real.rpow_le_rpow (by norm_num) (by norm_num) hβ0
    _ = 2 ^ (2 * β) := by
        rw [Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one 2

/-- The polynomial in `dilConst`. -/
noncomputable def dilPoly (P : ℕ) (L : ℝ) : ℝ := (1 + 82944 * L ^ 2) * (288 * L) ^ P * L

theorem dilPoly_mono (P : ℕ) {L L' : ℝ} (h0 : 0 ≤ L) (h : L ≤ L') : dilPoly P L ≤ dilPoly P L' := by
  have h0' : 0 ≤ L' := h0.trans h
  unfold dilPoly; gcongr

theorem dilPoly_le (P : ℕ) {c Z : ℝ} (hc : 0 ≤ c) (hZ : 1 ≤ Z) :
    dilPoly P (c * Z) ≤ (1 + 82944 * c ^ 2) * (288 * c) ^ P * c * Z ^ (P + 3) := by
  unfold dilPoly
  have hZ0 : 0 ≤ Z := by linarith
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  have h1 : 1 + 82944 * (c * Z) ^ 2 ≤ (1 + 82944 * c ^ 2) * Z ^ 2 := by
    have : 0 ≤ 82944 * c ^ 2 := by positivity
    nlinarith
  calc (1 + 82944 * (c * Z) ^ 2) * (288 * (c * Z)) ^ P * (c * Z)
      ≤ ((1 + 82944 * c ^ 2) * Z ^ 2) * (288 * (c * Z)) ^ P * (c * Z) := by gcongr
    _ = (1 + 82944 * c ^ 2) * (288 * c) ^ P * c * Z ^ (P + 3) := by
        rw [show 288 * (c * Z) = (288 * c) * Z by ring, mul_pow]; ring

theorem dilConst_eq (γ s lam : ℝ) (P : ℕ) : dilConst γ s lam P = dilPoly P (ratioConst γ s lam) := by
  unfold dilConst dilPoly; ring

theorem dilPoly_nonneg (P : ℕ) {L : ℝ} (h0 : 0 ≤ L) : 0 ≤ dilPoly P L := by
  unfold dilPoly; positivity

theorem shiftConst_eq (γ r₀ : ℝ) :
    shiftConst γ r₀ = 24 * (36 * 82944) ^ 3 * γ ^ 9 * (1 / r₀) ^ 3 := by
  unfold shiftConst; rw [div_eq_mul_one_div (82944 * γ ^ 3) r₀]; ring

theorem ratioConst_shift_le {γ r₀ R lam U : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hlam : 0 < lam) (hU : 1 / r₀ ≤ U) :
    ratioConst (shiftConst γ r₀) R lam ≤
      288 * (24 * (36 * 82944) ^ 3) ^ 2 / lam * (γ ^ 18 * U ^ 7) := by
  have ht0 : 0 < 1 / r₀ := by positivity
  have h1 : 1 / R ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀ hR
  unfold ratioConst
  rw [shiftConst_eq]
  set t := 1 / r₀
  set a : ℝ := 24 * (36 * 82944) ^ 3
  calc 288 * (a * γ ^ 9 * t ^ 3) ^ 2 / (R * lam)
      = 288 * a ^ 2 * γ ^ 18 * t ^ 6 / lam * (1 / R) := by ring
    _ ≤ 288 * a ^ 2 * γ ^ 18 * t ^ 6 / lam * t := by gcongr
    _ = 288 * a ^ 2 / lam * (γ ^ 18 * t ^ 7) := by ring
    _ ≤ 288 * a ^ 2 / lam * (γ ^ 18 * U ^ 7) := by gcongr

theorem inv_le_rpow_inv {E β r₀ : ℝ} (hE : 1 ≤ E) (hβ : 0 < β) (hr₀ : 0 < r₀)
    (h : 1 / (4 * E) ≤ r₀ ^ β) : 1 / r₀ ≤ (4 * E) ^ (1 / β) := by
  have h4 : 0 < 4 * E := by linarith
  have hU : 0 < (4 * E) ^ (1 / β) := Real.rpow_pos_of_pos h4 _
  have : ((4 * E) ^ (1 / β))⁻¹ ≤ r₀ := by
    calc ((4 * E) ^ (1 / β))⁻¹ = (1 / (4 * E)) ^ (1 / β) := by
          rw [one_div (4 * E), Real.inv_rpow h4.le]
      _ ≤ (r₀ ^ β) ^ (1 / β) := Real.rpow_le_rpow (by positivity) h (by positivity)
      _ = r₀ := by rw [one_div β, Real.rpow_rpow_inv hr₀.le hβ.ne']
  rw [one_div]; exact inv_le_of_inv_le₀ hU this

theorem le_rpow_inv {E β : ℝ} (hE : 1 ≤ E) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    E ≤ (4 * E) ^ (1 / β) := by
  have h1 : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
  calc E ≤ (4 * E) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    _ ≤ (4 * E) ^ (1 / β) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1

theorem marstrandEnergy_le {n : ℕ} {β E : ℝ} (hE : 1 ≤ E) :
    marstrandEnergy n β E ≤ (1 + (energyConst 1 ((n : ℝ) * β)).toReal) * E ^ n := by
  unfold marstrandEnergy
  have h1 : 1 ≤ E ^ n := one_le_pow₀ hE
  have : 0 ≤ (energyConst 1 ((n : ℝ) * β)).toReal := ENNReal.toReal_nonneg
  nlinarith

theorem volume_inter_ball_rpow_le {A : Set ℝ} {E κ β : ℝ} (hE : 1 ≤ E) (hβ : 0 < β)
    (hβκ : β ≤ κ)
    (h : ∀ x ∈ A, ∀ r : ℝ, 0 < r →
      volume (A ∩ ball x r) ≤ ENNReal.ofReal (E * r ^ κ) * volume A) :
    ∀ x ∈ A, ∀ r : ℝ, 0 < r →
      volume (A ∩ ball x r) ≤ ENNReal.ofReal (E * r ^ β) * volume A := by
  intro x hx r hr
  rcases le_or_gt r 1 with h1 | h1
  · refine (h x hx r hr).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr h1 hβκ) (by linarith)))
      (by positivity))
  · calc volume (A ∩ ball x r) ≤ volume A := measure_mono inter_subset_left
      _ = ENNReal.ofReal 1 * volume A := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (E * r ^ β) * volume A := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        have : 1 ≤ r ^ β := Real.one_le_rpow h1.le hβ.le
        nlinarith

/-- The polynomial size parameter `Z = γ^18 ((4E)^{1/β})^7`. -/
noncomputable def quantZ (β E γ : ℝ) : ℝ := γ ^ 18 * ((4 * E) ^ (1 / β)) ^ 7

theorem quantZ_ge {β E γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hE : 1 ≤ E) (hγ : 1 ≤ γ) :
    (4 * E) ^ (1 / β) ≤ quantZ β E γ ∧ E ≤ quantZ β E γ ∧ 1 ≤ quantZ β E γ := by
  have hEU := le_rpow_inv hE hβ hβ1
  set U := (4 * E) ^ (1 / β)
  have hU1 : 1 ≤ U := by linarith
  have h7 : U ≤ U ^ 7 := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ 7 := pow_le_pow_right₀ hU1 (by norm_num)
  have h18 : 1 ≤ γ ^ 18 := one_le_pow₀ hγ
  have hUZ : U ≤ quantZ β E γ := by
    unfold quantZ
    calc U ≤ U ^ 7 := h7
      _ ≤ γ ^ 18 * U ^ 7 := le_mul_of_one_le_left (by positivity) h18
  exact ⟨hUZ, by linarith, by linarith⟩

/-- **Quantitative Theorem 1.2** (repaired). -/
theorem ring_expansion_quant {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ (c₀ Cst : ℝ) (N : ℕ), 0 < c₀ ∧ 0 ≤ Cst ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (K : Set ℝ) (E γ ℓ : ℝ) (A : Set ℝ), 1 ≤ E → 1 ≤ γ → 0 < ℓ → IsCompact K →
      K ⊆ Icc 0 1 → μ Kᶜ = 0 →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (E * r ^ κ)) →
      IsCompact A → IsThick ℓ A → A.Nonempty →
      (∀ x ∈ A, ∀ r : ℝ, 0 < r →
        volume (A ∩ ball x r) ≤ ENNReal.ofReal (E * r ^ κ) * volume A) →
      (∀ x ∈ K, vol (A + x • A) ≤ γ * vol A) →
      c₀ ≤ Cst * quantZ (κ / 2) E γ ^ N * vol A := by
  set β := κ / 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by rw [hβdef]; linarith
  have hβκ : β ≤ κ := by rw [hβdef]; linarith
  have hκβ : κ = 2 * β := by rw [hβdef]; ring
  obtain ⟨k, P, c₀, hc₀, hcore⟩ := ring_expansion_ratioSet_estimate (κ := β) (C := 16) hβ (by norm_num)
  obtain ⟨hlam, hlam3, hlamβ⟩ := frameLam_props hβ
  set lam := frameLam β
  set n := ⌊β⁻¹⌋₊ + 1
  set ec := (energyConst 1 ((n : ℝ) * β)).toReal
  have hec : 0 ≤ ec := ENNReal.toReal_nonneg
  set c : ℝ := 288 * (24 * (36 * 82944) ^ 3) ^ 2 / lam
  have hc : 0 ≤ c := by positivity
  set c₃ := (1 + 82944 * c ^ 2) * (288 * c) ^ P * c
  have hc₃ : 0 ≤ c₃ := by positivity
  refine ⟨c₀, (1 + ec) * (6 * ((k : ℝ) + 1) * (12 * k * c₃) ^ k), n + (P + 3) * k, hc₀,
    by positivity, ?_⟩
  intro μ _ K E γ ℓ A hE hγ hℓ hK hK01 hμK hbK hA hth hne hbA hγK
  have hb2 : ∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (E * r ^ (2 * β)) := by
    rw [← hκβ]; exact hbK
  obtain ⟨x₀, hx₀, r₀, hr₀, hr₂, hr₀E, hm₀, hmax⟩ := exists_heavy_ball hK01 hμK hE hβ hβ1 hb2
  obtain ⟨σ, p, R, hσ, hr₀R, hR3, hI, hshift⟩ :=
    exists_frame hℓ hA hth hne hK01 hμK hγ hγK hx₀ hr₀ hr₂ hβ hlam hlam3 hlamβ hmax
  have hR : 0 < R := hr₀.trans_le hr₀R
  set I := affMap σ p R ⁻¹' Icc lam 1
  set m₀ := μ.real (ball x₀ r₀)
  have hr₀β : 0 < r₀ ^ β := Real.rpow_pos_of_pos hr₀ _
  have hIpos : 0 < μ.real I := by linarith
  have hI0 : μ I ≠ 0 := by
    intro h; rw [measureReal_def, h] at hIpos; simp at hIpos
  obtain ⟨ν, hν, hK'c, hK'01, hνK', hνb⟩ := exists_rescaled_measure hK hμK hσ hR hI0
  have three : (3 : ℝ) ^ β ≤ 2 := three_rpow_le_two hβ.le hβ1
  have hνbound : ∀ x ∈ affMap σ p R '' (K ∩ I), ∀ ρ : ℝ, 0 < ρ →
      ν (ball x ρ) ≤ ENNReal.ofReal (16 * ρ ^ β) := by
    rintro _ ⟨y, ⟨hyK, hyI⟩, rfl⟩ ρ hρ
    have hρβ : 0 ≤ ρ ^ β := by positivity
    rcases le_or_gt (R * ρ) 2 with h2 | h2
    · refine (hνb y ρ hρ).trans ?_
      have hball := hmax y hyK (R * ρ) (by positivity) h2
      rw [← ofReal_measureReal (μ := μ) (s := I), ← ofReal_measureReal (μ := μ)
        (s := ball y (R * ρ)), ← ENNReal.ofReal_inv_of_pos hIpos,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_le_iff₀ hIpos]
      have h3 : (R * ρ / r₀) ^ β ≤ 2 * ρ ^ β := by
        calc (R * ρ / r₀) ^ β ≤ (3 * ρ) ^ β := by
              apply Real.rpow_le_rpow (by positivity) _ hβ.le
              rw [div_le_iff₀ hr₀]; nlinarith
          _ = 3 ^ β * ρ ^ β := Real.mul_rpow (by norm_num) hρ.le
          _ ≤ 2 * ρ ^ β := mul_le_mul_of_nonneg_right three hρβ
      have hm0 : 0 ≤ m₀ := measureReal_nonneg
      have e1 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * m₀)
      have e2 := mul_le_mul_of_nonneg_right hI hρβ
      nlinarith
    · calc ν (ball _ ρ) ≤ 1 := prob_le_one
        _ ≤ ENNReal.ofReal (16 * ρ ^ β) := by
          rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
          have hρ3 : 1 / 3 ≤ ρ := by
            have : R * ρ ≤ 3 * r₀ * ρ := mul_le_mul_of_nonneg_right hR3 hρ.le
            have : 3 * r₀ * ρ ≤ 6 * ρ := by nlinarith
            linarith
          have h13 : (1 / 3 : ℝ) ^ β ≤ ρ ^ β := Real.rpow_le_rpow (by norm_num) hρ3 hβ.le
          have h13' : (1 / 3 : ℝ) ^ β = ((3 : ℝ) ^ β)⁻¹ := by
            rw [one_div, Real.inv_rpow (by norm_num)]
          have h2' : (1 / 2 : ℝ) ≤ (1 / 3 : ℝ) ^ β := by
            rw [h13', one_div]; exact inv_anti₀ (by positivity) three
          linarith
  have hbA' := volume_inter_ball_rpow_le hE hβ hβκ hbA
  have hγ' : ∀ w ∈ affMap σ p R '' (K ∩ I), vol (A + (R * w) • A) ≤ shiftConst γ r₀ * vol A := by
    rintro _ ⟨y, ⟨hyK, hyI⟩, rfl⟩; exact hshift y hyK hyI
  have hmain := hcore ν (affMap σ p R '' (K ∩ I)) lam hlam hK'c hK'01 hνK' hνbound ℓ E R
    (shiftConst γ r₀) A hℓ (by linarith) hR hA hth hne hbA' hγ'
  -- bookkeeping
  obtain ⟨hUZ, hEZ, hZ1⟩ := quantZ_ge hβ (by linarith) hE hγ
  set Z := quantZ β E γ
  have hU := inv_le_rpow_inv hE hβ hr₀ hr₀E
  have hrc : ratioConst (shiftConst γ r₀) R lam ≤ c * Z :=
    ratioConst_shift_le hr₀ hr₀R hlam hU
  have hL0 : 0 ≤ ratioConst (shiftConst γ r₀) R lam := ratioConst_nonneg hR hlam
  have hdil : dilConst (shiftConst γ r₀) R lam P ≤ c₃ * Z ^ (P + 3) := by
    rw [dilConst_eq]; exact (dilPoly_mono P hL0 hrc).trans (dilPoly_le P hc hZ1)
  have hdil0 : 0 ≤ dilConst (shiftConst γ r₀) R lam P := by
    rw [dilConst_eq]; exact dilPoly_nonneg P hL0
  have hpow : (12 * k * dilConst (shiftConst γ r₀) R lam P) ^ k ≤
      (12 * k * c₃ * Z ^ (P + 3)) ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc (12 * (k : ℝ)) c₃]
    exact mul_le_mul_of_nonneg_left hdil (by positivity)
  have hmar : marstrandEnergy n β E ≤ (1 + ec) * Z ^ n :=
    (marstrandEnergy_le hE).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hEZ n) (by positivity))
  have hmarpos : 0 < marstrandEnergy n β E := marstrandEnergy_pos (by linarith)
  have hvol := vol_nonneg A
  rw [div_le_iff₀ hmarpos] at hmain
  calc c₀ ≤ 6 * ((k : ℝ) + 1) * (12 * k * dilConst (shiftConst γ r₀) R lam P) ^ k * vol A *
        marstrandEnergy n β E := hmain
    _ ≤ 6 * ((k : ℝ) + 1) * (12 * k * c₃ * Z ^ (P + 3)) ^ k * vol A * ((1 + ec) * Z ^ n) := by
        apply mul_le_mul _ hmar hmarpos.le (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hvol
    _ = (1 + ec) * (6 * ((k : ℝ) + 1) * (12 * k * c₃) ^ k) * Z ^ (n + (P + 3) * k) * vol A := by
        rw [pow_add Z n, pow_mul Z (P + 3) k, mul_pow]; ring

end Kolmogorov.PointToSet
