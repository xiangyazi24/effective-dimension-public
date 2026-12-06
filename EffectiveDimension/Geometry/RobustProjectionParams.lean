/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionContra
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: bounds for the parameter choice

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. The losses of the proof are
powers `δ^{-O(η)}`, logarithms of `1/δ` (the number of dyadic bands of Lemma 2.7) and constants. This file
bounds each by a power of `δ` for small `δ`: constants (`eventually_le_rpow_neg`), the band count
(`eventually_bandCount_le`), the non-concentration constant of Lemma 2.7 (`goodBallConst_le`), the Kaufman–Markov
bound for the energy-bad directions (`measure_energyBad_cell_le`), and the single loss factor of the configuration
(`robustProjectionAdditiveLoss_le`).
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- Constants are eventually below `δ^{-g}`. -/
theorem eventually_le_rpow_neg (K : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ → K ≤ δ ^ (-g) := by
  set M := max K 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  refine ⟨M ^ (-1 / g), Real.rpow_pos_of_pos hM0 _, ?_, fun δ hδ hδ₁ => ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hM (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  · have h1 : (M ^ (-1 / g)) ^ (-g) = M := by
      rw [← Real.rpow_mul hM0.le, show -1 / g * -g = 1 by field_simp, Real.rpow_one]
    calc K ≤ M := le_max_left _ _
      _ = (M ^ (-1 / g)) ^ (-g) := h1.symm
      _ ≤ δ ^ (-g) := Real.rpow_le_rpow_of_nonpos hδ hδ₁.le (by linarith)

theorem one_le_rpow_neg {δ g : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 0 ≤ g) : 1 ≤ δ ^ (-g) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)

theorem card_cellRange_le {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ((cellRange δ R).card : ℝ) ≤ 2 * R / δ + 2 := by
  unfold cellRange
  rw [Int.card_Icc]
  have hmono : ⌊-R / δ⌋ ≤ ⌊R / δ⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hz : (((⌊R / δ⌋ + 1 - ⌊-R / δ⌋).toNat : ℕ) : ℤ) = ⌊R / δ⌋ + 1 - ⌊-R / δ⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hr : (((⌊R / δ⌋ + 1 - ⌊-R / δ⌋).toNat : ℕ) : ℝ) = (⌊R / δ⌋ : ℝ) + 1 - ⌊-R / δ⌋ := by
    have := congrArg (Int.cast : ℤ → ℝ) hz
    push_cast at this; exact this
  rw [hr]
  have h1 := Int.floor_le (R / δ)
  have h2 := Int.lt_floor_add_one (-R / δ)
  have h3 : -R / δ = -(R / δ) := by ring
  have h4 : 2 * R / δ = 2 * (R / δ) := by ring
  linarith

theorem bandCount_le_log {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    (bandCount δ R : ℝ) ≤ 2 * Real.log (8 * R / δ + 8) + 1 := by
  unfold bandCount
  set n := 4 * (cellRange δ R).card with hn_def
  push_cast
  have hx : 1 ≤ 8 * R / δ + 8 := by
    have : 0 ≤ 8 * R / δ := by positivity
    linarith
  have hlog0 : 0 ≤ Real.log (8 * R / δ + 8) := Real.log_nonneg hx
  by_cases hn0 : n = 0
  · rw [hn0]; simp; linarith
  have hn : (n : ℝ) ≤ 8 * R / δ + 8 := by
    have := card_cellRange_le hδ hR
    rw [hn_def]; push_cast
    have : 8 * R / δ = 4 * (2 * R / δ) := by ring
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hpow := Nat.pow_log_le_self 2 hn0
  have hk : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hln : Real.log n ≤ Real.log (8 * R / δ + 8) := Real.log_le_log hnpos hn
  have hk0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 hk0
  linarith

/-- **The band count is eventually below `δ^{-g}`** for radii `R ≤ 4/δ`. -/
theorem eventually_bandCount_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∀ R : ℝ, 0 ≤ R → R ≤ 4 / δ →
      (bandCount δ R : ℝ) ≤ δ ^ (-g) := by
  set h := g / 4
  have hh : 0 < h := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁1, hK⟩ := eventually_le_rpow_neg (80 / h + 1) (half_pos hg)
  refine ⟨δ₁, hδ₁, hδ₁1, fun δ hδ hδδ₁ R hR hR4 => ?_⟩
  have hδ1 : δ ≤ 1 := (hδδ₁.trans_le hδ₁1).le
  have hb := bandCount_le_log hδ hR
  set x := 8 * R / δ + 8
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 40 * δ ^ (-2 : ℝ) := by
    have e : δ ^ (-2 : ℝ) = 1 / δ ^ 2 := by rw [Real.rpow_neg hδ.le, Real.rpow_two, one_div]
    rw [e]
    have h1 : 8 * R / δ ≤ 32 / δ ^ 2 := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have : R * δ ≤ 4 := by rw [le_div_iff₀ hδ] at hR4; linarith
      nlinarith
    have h2 : (8 : ℝ) ≤ 8 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc x = 8 * R / δ + 8 := rfl
      _ ≤ 32 / δ ^ 2 + 8 / δ ^ 2 := by linarith
      _ = 40 * (1 / δ ^ 2) := by ring
  have hlog : Real.log x ≤ x ^ h / h := Real.log_le_rpow_div hx0 hh
  have hxh : x ^ h ≤ 40 * δ ^ (-(g / 2)) := by
    calc x ^ h ≤ (40 * δ ^ (-2 : ℝ)) ^ h := Real.rpow_le_rpow hx0 hx hh.le
      _ = 40 ^ h * δ ^ (-(g / 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le]
          congr 2; simp only [h]; ring
      _ ≤ 40 * δ ^ (-(g / 2)) := by
          gcongr
          calc (40 : ℝ) ^ h ≤ 40 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by simp only [h]; linarith)
            _ = 40 := Real.rpow_one _
  have hd1 : 1 ≤ δ ^ (-(g / 2)) := one_le_rpow_neg hδ hδ1 (by positivity)
  have hK' := hK δ hδ hδδ₁
  calc (bandCount δ R : ℝ) ≤ 2 * Real.log x + 1 := hb
    _ ≤ 2 * (40 * δ ^ (-(g / 2)) / h) + 1 := by
        have : x ^ h / h ≤ 40 * δ ^ (-(g / 2)) / h := div_le_div_of_nonneg_right hxh hh.le
        linarith
    _ ≤ (80 / h + 1) * δ ^ (-(g / 2)) := by
        have : 2 * (40 * δ ^ (-(g / 2)) / h) = 80 / h * δ ^ (-(g / 2)) := by ring
        rw [this, add_mul, one_mul]; linarith
    _ ≤ δ ^ (-(g / 2)) * δ ^ (-(g / 2)) := by gcongr
    _ = δ ^ (-g) := by rw [← Real.rpow_add hδ]; ring_nf

/-- The constant of `goodBallConst` as a linear bound. -/
noncomputable def gbConst (s : ℝ) : ℝ := 2 * 2 ^ (s / 2) / (1 - halfPow s) + 1

theorem goodBallConst_le {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) :
    goodBallConst s K ≤ gbConst s * (K + 1) := by
  have hq := halfPow_lt_one hs
  have hq0 : 0 < 1 - halfPow s := by linarith
  have h2 : 0 ≤ 2 * 2 ^ (s / 2) / (1 - halfPow s) := by positivity
  unfold goodBallConst goodLam gbConst
  have : 2 * K / (1 - halfPow s) * 2 ^ (s / 2) = 2 * 2 ^ (s / 2) / (1 - halfPow s) * K := by ring
  rw [this]
  nlinarith

theorem one_le_gbConst (s : ℝ) (hs : 0 < s) : 1 ≤ gbConst s := by
  have hq := halfPow_lt_one hs
  have hq0 : 0 < 1 - halfPow s := by linarith
  unfold gbConst
  have : 0 ≤ 2 * 2 ^ (s / 2) / (1 - halfPow s) := by positivity
  linarith

/-- **The non-concentration constants of the configuration**, both line pieces. -/
theorem lineConst_le {s J E ρ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hJ : 1 ≤ J) (hE : 1 ≤ E) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    8 * J * goodBallConst s (2 / ρ * E) * 5 ^ (s / 2) ≤ 2560 * gbConst s * (J ^ 3 * E / ρ) ∧
      8 * J * goodBallConst s (2 / ρ * (16 * J ^ 2 * E)) * 5 ^ (s / 2) ≤
        2560 * gbConst s * (J ^ 3 * E / ρ) := by
  have hg := one_le_gbConst s hs
  have h5 : (5 : ℝ) ^ (s / 2) ≤ 5 := by
    calc (5 : ℝ) ^ (s / 2) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 5 := Real.rpow_one _
  have h50 : 0 ≤ (5 : ℝ) ^ (s / 2) := by positivity
  have hEρ : 1 ≤ E / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hJ2 : 1 ≤ J ^ 2 := by nlinarith
  have hJ3 : J ≤ J ^ 3 := by nlinarith
  constructor
  · have hgb := goodBallConst_le hs (show 0 ≤ 2 / ρ * E by positivity)
    have hgb0 : 0 ≤ goodBallConst s (2 / ρ * E) := by
      unfold goodBallConst goodLam
      have := halfPow_lt_one hs
      have : 0 < 1 - halfPow s := by linarith
      positivity
    have hK : 2 / ρ * E + 1 ≤ 3 * (E / ρ) := by
      have : 2 / ρ * E = 2 * (E / ρ) := by ring
      linarith
    calc 8 * J * goodBallConst s (2 / ρ * E) * 5 ^ (s / 2)
        ≤ 8 * J * (gbConst s * (3 * (E / ρ))) * 5 := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left hK (by linarith))
      _ = 120 * gbConst s * (J * E / ρ) := by ring
      _ ≤ 2560 * gbConst s * (J ^ 3 * E / ρ) := by
          have : J * E / ρ ≤ J ^ 3 * E / ρ := by
            rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hJ3 (by positivity)
          have : 0 ≤ J * E / ρ := by positivity
          nlinarith
  · have hgb := goodBallConst_le hs (show 0 ≤ 2 / ρ * (16 * J ^ 2 * E) by positivity)
    have hgb0 : 0 ≤ goodBallConst s (2 / ρ * (16 * J ^ 2 * E)) := by
      unfold goodBallConst goodLam
      have := halfPow_lt_one hs
      have : 0 < 1 - halfPow s := by linarith
      positivity
    have hK : 2 / ρ * (16 * J ^ 2 * E) + 1 ≤ 64 * (J ^ 2 * E / ρ) := by
      have : 2 / ρ * (16 * J ^ 2 * E) = 32 * (J ^ 2 * E / ρ) := by ring
      have : 1 ≤ J ^ 2 * E / ρ := by
        rw [le_div_iff₀ hρ]; nlinarith
      linarith
    calc 8 * J * goodBallConst s (2 / ρ * (16 * J ^ 2 * E)) * 5 ^ (s / 2)
        ≤ 8 * J * (gbConst s * (64 * (J ^ 2 * E / ρ))) * 5 := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left hK (by linarith))
      _ = 2560 * gbConst s * (J ^ 3 * E / ρ) := by ring

/-- **Kaufman and Markov for a cell set** with Frostman constants `δ^{-ε}`: the directions whose projected
`s`-energy exceeds `δ^{-5ε}` have `ν`-measure `≤ K δ^{3ε}`. -/
noncomputable def energyBadConst (s κ β : ℝ) : ℝ :=
  4 ^ s * (1 + (energyConst s κ).toReal) * (1 + 4 * (energyConst s β).toReal)

theorem measure_energyBad_cell_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {κ β s ε : ℝ} (hs : 0 < s)
    (hsκ : s < κ) (hsβ : s < β) (hβ2 : β ≤ 2) (hε : 0 ≤ ε) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hE : ∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ P))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hνI : ν (Icc (-1) 1)ᶜ = 0)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ κ)) :
    ν {t | ENNReal.ofReal (δ ^ (-(5 * ε))) ≤ metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s} ≤
      ENNReal.ofReal (energyBadConst s κ β * δ ^ (3 * ε)) := by
  have := isProbabilityMeasure_cellMeasure' hδ hP
  have hd : 1 ≤ δ ^ (-ε) := one_le_rpow_neg hδ hδ1 hε
  have hd0 : 0 < δ ^ (-ε) := Real.rpow_pos_of_pos hδ _
  have hT0 : ENNReal.ofReal (δ ^ (-(5 * ε))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.rpow_pos_of_pos hδ _
  have hK := measure_energyBad_le hs hsκ hd0.le hν hνI (cellMeasure δ P) hT0 ENNReal.ofReal_ne_top
  have hI := metricEnergy_cellMeasure_le hδ hβ2 hd0.le hs.le hsβ hP hE
  set e1 := (energyConst s κ).toReal
  set e2 := (energyConst s β).toReal
  have he1 : energyConst s κ = ENNReal.ofReal e1 := (ENNReal.ofReal_toReal (energyConst_lt_top hsκ).ne).symm
  have he2 : energyConst s β = ENNReal.ofReal e2 := (ENNReal.ofReal_toReal (energyConst_lt_top hsβ).ne).symm
  have he10 : 0 ≤ e1 := ENNReal.toReal_nonneg
  have he20 : 0 ≤ e2 := ENNReal.toReal_nonneg
  have hkc : kaufmanConst ν s κ (δ ^ (-ε)) = ENNReal.ofReal (4 ^ s * (1 + δ ^ (-ε) * e1)) := by
    rw [kaufmanConst, measure_univ, he1, ← ENNReal.ofReal_mul hd0.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hIe : metricEnergy (cellMeasure δ P) s ≤ ENNReal.ofReal (1 + 4 * δ ^ (-ε) * e2) := by
    refine hI.trans (le_of_eq ?_)
    rw [he2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hpos5 : 0 < δ ^ (-(5 * ε)) := Real.rpow_pos_of_pos hδ _
  refine hK.trans ?_
  rw [hkc]
  calc ENNReal.ofReal (4 ^ s * (1 + δ ^ (-ε) * e1)) * metricEnergy (cellMeasure δ P) s /
        ENNReal.ofReal (δ ^ (-(5 * ε)))
      ≤ ENNReal.ofReal (4 ^ s * (1 + δ ^ (-ε) * e1)) * ENNReal.ofReal (1 + 4 * δ ^ (-ε) * e2) /
        ENNReal.ofReal (δ ^ (-(5 * ε))) := by gcongr
    _ = ENNReal.ofReal (4 ^ s * (1 + δ ^ (-ε) * e1) * (1 + 4 * δ ^ (-ε) * e2) / δ ^ (-(5 * ε))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hpos5]
    _ ≤ ENNReal.ofReal (energyBadConst s κ β * δ ^ (3 * ε)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hpos5]
        have h1 : 1 + δ ^ (-ε) * e1 ≤ δ ^ (-ε) * (1 + e1) := by nlinarith
        have h2 : 1 + 4 * δ ^ (-ε) * e2 ≤ δ ^ (-ε) * (1 + 4 * e2) := by nlinarith
        have h4 : (0 : ℝ) ≤ 4 ^ s := by positivity
        have e : δ ^ (3 * ε) * δ ^ (-(5 * ε)) = δ ^ (-ε) * δ ^ (-ε) := by
          rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; ring_nf
        calc 4 ^ s * (1 + δ ^ (-ε) * e1) * (1 + 4 * δ ^ (-ε) * e2)
            ≤ 4 ^ s * (δ ^ (-ε) * (1 + e1)) * (δ ^ (-ε) * (1 + 4 * e2)) := by gcongr
          _ = energyBadConst s κ β * (δ ^ (-ε) * δ ^ (-ε)) := by unfold energyBadConst; ring
          _ = _ := by rw [← e]; ring

theorem energyBadConst_nonneg (s κ β : ℝ) : 0 ≤ energyBadConst s κ β := by
  unfold energyBadConst; positivity

theorem goodBallConst_nonneg {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) : 0 ≤ goodBallConst s K := by
  have := halfPow_lt_one hs
  have : 0 < 1 - halfPow s := by linarith
  unfold goodBallConst goodLam; positivity

theorem rpow_pow_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (n : ℕ) : (δ ^ x) ^ n = δ ^ (x * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]

/-- **The loss factor of the configuration** is `≤ δ^{-3η}`. -/
theorem robustProjectionAdditiveLoss_le {δ η ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hεη : ε ≤ η / 100) (hJ : (bandCount δ (4 * 1 / δ ^ (3 * η / 100)) : ℝ) ≤ δ ^ (-(η / 10)))
    (h10 : (10 : ℝ) ^ 10 ≤ δ ^ (-(η / 5))) :
    robustProjectionAdditiveLoss δ 1 (δ ^ (3 * η / 100)) (δ ^ (-(2 * η + 3 * ε))) ≤ δ ^ (-(3 * η)) := by
  unfold robustProjectionAdditiveLoss
  set J : ℝ := ((bandCount δ (4 * 1 / δ ^ (3 * η / 100)) : ℕ) : ℝ)
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hiρ : 1 / δ ^ (3 * η / 100) = δ ^ (-(3 * η / 100)) := by rw [Real.rpow_neg hδ.le, one_div]
  rw [hiρ]
  calc 10 ^ 10 * J ^ 2 * δ ^ (-(2 * η + 3 * ε)) * (δ ^ (-(3 * η / 100))) ^ 12
      ≤ δ ^ (-(η / 5)) * (δ ^ (-(η / 10))) ^ 2 * δ ^ (-(2 * η + 3 * ε)) *
          (δ ^ (-(3 * η / 100))) ^ 12 := by gcongr
    _ = δ ^ (-(η / 5) + -(η / 10) * 2 + -(2 * η + 3 * ε) + -(3 * η / 100) * 12) := by
        rw [rpow_pow_eq hδ, rpow_pow_eq hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          ← Real.rpow_add hδ]
        congr 1
    _ ≤ δ ^ (-(3 * η)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

theorem le_half_rpow_neg {δ g : ℝ} (hδ : 0 < δ) (hg : 0 ≤ g) : δ ^ (-g) ≤ (δ / 2) ^ (-g) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **Check (i)**: the non-concentration constants times `Ξ⁴` are below `(δ/2)^{-ε_R}`. -/
theorem check_set {δ η ε εR s J ρ Ξ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hε : 0 ≤ ε)
    (hεη : ε ≤ η / 100) (hηR : η ≤ εR / 30) (hs : 0 < s) (hs1 : s ≤ 1) (hJ1 : 1 ≤ J)
    (hJ : J ≤ δ ^ (-(η / 10))) (hρ : ρ = δ ^ (3 * η / 100)) (hΞ0 : 0 ≤ Ξ) (hΞ : Ξ ≤ δ ^ (-(3 * η)))
    (hg : 2560 * gbConst s ≤ δ ^ (-(εR / 2))) :
    8 * J * goodBallConst s (2 / ρ * δ ^ (-(11 * ε))) * 5 ^ (s / 2) * Ξ ^ 4 ≤ (δ / 2) ^ (-εR) ∧
      8 * J * goodBallConst s (2 / ρ * (16 * J ^ 2 * δ ^ (-(11 * ε)))) * 5 ^ (s / 2) * Ξ ^ 4 ≤
        (δ / 2) ^ (-εR) := by
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hδ _
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hE : 1 ≤ δ ^ (-(11 * ε)) := one_le_rpow_neg hδ hδ1 (by positivity)
  obtain ⟨h1, h2⟩ := lineConst_le hs hs1 hJ1 hE hρ0 hρ1
  have hg0 : 0 ≤ gbConst s := (zero_le_one.trans (one_le_gbConst s hs))
  have hJ0 : 0 ≤ J := by linarith
  have hB : 2560 * gbConst s * (J ^ 3 * δ ^ (-(11 * ε)) / ρ) * Ξ ^ 4 ≤ (δ / 2) ^ (-εR) := by
    have e : J ^ 3 * δ ^ (-(11 * ε)) / ρ = J ^ 3 * δ ^ (-(11 * ε)) * δ ^ (-(3 * η / 100)) := by
      rw [hρ, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
    rw [e]
    calc 2560 * gbConst s * (J ^ 3 * δ ^ (-(11 * ε)) * δ ^ (-(3 * η / 100))) * Ξ ^ 4
        ≤ δ ^ (-(εR / 2)) * ((δ ^ (-(η / 10))) ^ 3 * δ ^ (-(11 * ε)) * δ ^ (-(3 * η / 100))) *
            (δ ^ (-(3 * η))) ^ 4 := by gcongr
      _ = δ ^ (-(εR / 2) + (-(η / 10) * 3 + -(11 * ε) + -(3 * η / 100)) + -(3 * η) * 4) := by
          rw [rpow_pow_eq hδ, rpow_pow_eq hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
            ← Real.rpow_add hδ, ← Real.rpow_add hδ]
          congr 1
      _ ≤ δ ^ (-εR) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ (δ / 2) ^ (-εR) := le_half_rpow_neg hδ (by linarith)
  have hX : 0 ≤ Ξ ^ 4 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right h1 hX).trans hB, (mul_le_mul_of_nonneg_right h2 hX).trans hB⟩

theorem sqrt_rpow {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : Real.sqrt (δ ^ a) = δ ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; congr 1; ring

/-- **Check (ii)**: the volume condition of Theorem 1.2 for the pieces `A'`, `B'`. -/
theorem check_vol {δ η a Ξ T N : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (ha2 : a ≤ 2) (hηa : η ≤ a / 40) (hΞ : Ξ ≤ δ ^ (-(3 * η))) (hT0 : 0 ≤ T)
    (hT : T ≤ δ ^ (-η) * δ ^ (a / 2)) (h2 : 2 ≤ δ ^ (-(a / 8))) (hN0 : 0 ≤ N) (hN : N ≤ Ξ * (T / δ)) :
    δ * N ≤ (δ / 2) ^ (1 - (1 - a / 4)) := by
  rw [show (1 : ℝ) - (1 - a / 4) = a / 4 by ring]
  have h1 : δ * N ≤ Ξ * T := by
    calc δ * N ≤ δ * (Ξ * (T / δ)) := by gcongr
      _ = Ξ * T := by field_simp
  have hX : Ξ * T ≤ δ ^ (-(3 * η) + -η + a / 2) := by
    rw [Real.rpow_add hδ, Real.rpow_add hδ, mul_assoc]
    exact mul_le_mul hΞ hT hT0 (Real.rpow_nonneg hδ.le _)
  have h2' : 2 * δ ^ (-(3 * η) + -η + a / 2) ≤ δ ^ (a / 4) := by
    calc 2 * δ ^ (-(3 * η) + -η + a / 2) ≤ δ ^ (-(a / 8)) * δ ^ (-(3 * η) + -η + a / 2) := by gcongr
      _ = δ ^ (-(a / 8) + (-(3 * η) + -η + a / 2)) := (Real.rpow_add hδ _ _).symm
      _ ≤ δ ^ (a / 4) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have h2a : (2 : ℝ) ^ (a / 4) ≤ 2 := by
    calc (2 : ℝ) ^ (a / 4) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have h2p : (0 : ℝ) < 2 ^ (a / 4) := by positivity
  rw [Real.div_rpow hδ.le (by norm_num), le_div_iff₀ h2p]
  calc δ * N * 2 ^ (a / 4) ≤ δ * N * 2 := by gcongr
    _ ≤ 2 * δ ^ (-(3 * η) + -η + a / 2) := by linarith
    _ ≤ δ ^ (a / 4) := h2'

end Kolmogorov.PointToSet
