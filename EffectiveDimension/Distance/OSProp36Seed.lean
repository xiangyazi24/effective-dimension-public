/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp36SeedIteration

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Proposition 3.6 of Orponen–Shmerkin: an inverse power of a parameter
dominates all smaller positive scales. -/
theorem os36_scale_le {D A d p n : ℝ} (hD : 1 ≤ D) (hd : 0 < d)
    (hda : d ≤ D ^ (-A)) (hp : 0 ≤ p) (han : n ≤ A * p) :
    d ^ p ≤ D ^ (-n) := by
  calc
    d ^ p ≤ (D ^ (-A)) ^ p := Real.rpow_le_rpow hd.le hda hp
    _ = D ^ (-(A * p)) := by rw [← Real.rpow_mul (by linarith : 0 ≤ D), neg_mul]
    _ ≤ D ^ (-n) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)

/-- Proposition 3.6 of Orponen–Shmerkin: polynomial control of the
numerical inequalities of the fine-scale seed. -/
theorem os36_seed_numeric_poly {s β D Cμ Cν d : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hβ0 : 0 < β)
    (hD : 100000 ≤ D) (hCμ0 : 0 < Cμ) (hCν0 : 0 < Cν)
    (hCμ : Cμ ≤ D) (hCν : Cν ≤ D)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hb : d ^ β ≤ D ^ (-1 : ℝ))
    (hq' : d ^ (s - 5 * β) ≤ D ^ (-2 : ℝ))
    (hm' : d ^ (s * s / 2 - 4 * β * s - 6 * β) ≤ D ^ (-3 : ℝ)) :
      d ≤ 1 ∧
      2 * (3 * d + 88 * (Cν * (3 * d) ^ s) / (d ^ (2 * β)) ^ 2) ≤ d ^ (2 * β / 2) / 3 ∧
      2 * d ^ (2 * β) + d ^ (2 * β / 2) / 3 ≤ d ^ (2 * β / 2) ∧
      (2 / d ^ (2 * β)) ^ 2 * ((8 / d ^ (2 * β) + 3) *
        (Cμ * (3 * (3 * d + 88 * (Cν * (3 * d) ^ s) / (d ^ (2 * β)) ^ 2)) ^ s)) ≤
        d ^ (s * s / 2) := by
  have hD0 : 0 < D := by linarith
  let q := s - 5 * β
  let m := s * s / 2 - 4 * β * s - 6 * β
  have hW : 3 + 264 * Cν ≤ 267 * D := by linarith
  have hW0 : 0 ≤ 3 * (3 + 264 * Cν) := by linarith [hCν0]
  have hWr : (3 * (3 + 264 * Cν)) ^ s ≤ 801 * D := by
    calc
      _ ≤ (801 * D) ^ s := Real.rpow_le_rpow hW0 (by linarith) hs.le
      _ ≤ (801 * D) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
      _ = _ := Real.rpow_one _
  have h1 : 3 * d ^ β ≤ 1 := by
    rw [Real.rpow_neg_one] at hb
    have hh : 3 * D⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hD0]; linarith
    linarith
  have h2 : (6 * (3 + 264 * Cν)) * d ^ q ≤ 1 := by
    calc
      _ ≤ (D ^ 2) * D ^ (-2 : ℝ) := mul_le_mul (by nlinarith only [hW, mul_nonneg hD0.le (show 0 ≤ D - 1602 from by linarith)]) hq' (by positivity) (by positivity)
      _ = 1 := by rw [Real.rpow_neg hD0.le, Real.rpow_two, mul_inv_cancel₀ (by positivity)]
  have h3 : (44 * Cμ * (3 * (3 + 264 * Cν)) ^ s) * d ^ m ≤ 1 := by
    have hprod : 44 * Cμ * (3 * (3 + 264 * Cν)) ^ s ≤ 35244 * D ^ 2 := by
      calc
        _ ≤ (44 * D) * (801 * D) := mul_le_mul (by linarith) hWr (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ D ^ 3 * D ^ (-3 : ℝ) := mul_le_mul (hprod.trans (by
          have hh := mul_le_mul_of_nonneg_right (show (35244 : ℝ) ≤ D from by linarith) (sq_nonneg D)
          nlinarith only [hh])) hm' (by positivity) (by positivity)
      _ = 1 := by
        rw [Real.rpow_neg hD0.le]
        have hh : D ^ (3 : ℝ) = D ^ (3 : ℕ) := by norm_num
        rw [hh, mul_inv_cancel₀ (by positivity)]
  exact os36_seed_numeric (α := s) (κ := s) (η := 2 * β)
    hs hs1 (by positivity) hCμ0 hCν0 hd hd1
    (by rw [show 2 * β / 2 = β from by ring]; exact h1)
    (by rw [show s - 5 * (2 * β) / 2 = q from by dsimp [q]; ring]; exact h2)
    (by rw [show s * s / 2 - 2 * (2 * β) * s - 3 * (2 * β) = m from by dsimp [m]; ring]; exact h3)

/-- Proposition 3.6 of Orponen–Shmerkin: the fine-scale seed has a
polynomial constant in the Frostman and reciprocal coarse-scale parameters. -/
theorem os36_seed_poly {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β = ((1 : ℝ) / 2) ^ N)
    (hβs : β ≤ (s : ℝ) * s / 40) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {Cμ Cν D ε R : ℝ}, FrostmanBallBound μ s Cμ → FrostmanBallBound ν s Cν →
        μ (closedBall (0 : PlanePoint) 1)ᶜ = 0 → ν (closedBall (0 : PlanePoint) 1)ᶜ = 0 →
        100000 ≤ D → Cμ ≤ D → Cν ≤ D → 1 / D ≤ ε → ε ≤ 1 → 1 / D ≤ R →
        (∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e R) ≤ ENNReal.ofReal (1 / (4 * N) * ε)) →
        OSWThin μ ν β (D ^ (A * β)) (1 - ε) := by
  have hβ0 : 0 < β := by rw [hβ]; positivity
  let p : ℝ := (s : ℝ) * s / 2
  let q : ℝ := (s : ℝ) - 5 * β
  let m : ℝ := p - 4 * β * (s : ℝ) - 6 * β
  have hp : 0 < p := by dsimp [p]; positivity
  have hss : (s : ℝ) * s ≤ s := by nlinarith
  have hβ1 : β * (s : ℝ) ≤ β := by nlinarith
  have hq : 0 < q := by dsimp [q]; nlinarith
  have hm : 0 < m := by dsimp [m, p]; nlinarith
  let A : ℝ := 4 / β + 4 / p + 4 / q + 4 / m
  have hA : 0 < A := by dsimp [A]; positivity
  have hbdiv : 0 < 4 / β := div_pos (by norm_num) hβ0
  have hpdiv : 0 < 4 / p := div_pos (by norm_num) hp
  have hqdiv : 0 < 4 / q := div_pos (by norm_num) hq
  have hmdiv : 0 < 4 / m := div_pos (by norm_num) hm
  have hAβ : 4 ≤ A * β := by
    have hh : 4 / β ≤ A := by dsimp [A]; linarith only [hpdiv, hqdiv, hmdiv]
    exact (div_le_iff₀ hβ0).1 hh
  have hAp : 4 ≤ A * p := by
    have hh : 4 / p ≤ A := by dsimp [A]; linarith only [hbdiv, hqdiv, hmdiv]
    exact (div_le_iff₀ hp).1 hh
  have hAq : 4 ≤ A * q := by
    have hh : 4 / q ≤ A := by dsimp [A]; linarith only [hbdiv, hpdiv, hmdiv]
    exact (div_le_iff₀ hq).1 hh
  have hAm : 4 ≤ A * m := by
    have hh : 4 / m ≤ A := by dsimp [A]; linarith only [hbdiv, hpdiv, hqdiv]
    exact (div_le_iff₀ hm).1 hh
  refine ⟨A, hA, ?_⟩
  intro μ ν _ _ Cμ Cν D ε R hμ hν hμB hνB hD hCμ hCν hε hε1 hR htube
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let d₀ := D ^ (-A)
  have hd₀ : 0 < d₀ := Real.rpow_pos_of_pos hD0 _
  have hA1 : 1 ≤ A := by
    have hβle : β ≤ 1 := by rw [hβ]; exact pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hβle)]
  have hdhalf : d₀ ≤ 1 / 2 := by
    calc d₀ ≤ D ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      _ = 1 / D := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hdβ : d₀ ^ β ≤ D⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact os36_scale_le hD1 hd₀ le_rfl hβ0.le (by linarith)
  have hd2β : d₀ ^ (2 * β) ≤ ε / 8 := by
    calc d₀ ^ (2 * β) ≤ D ^ (-2 : ℝ) := os36_scale_le hD1 hd₀ le_rfl (by positivity) (by nlinarith)
      _ ≤ (1 / D) / 8 := by
        rw [Real.rpow_neg hD0.le, Real.rpow_two, ← inv_pow]
        have hh : 1 / D ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        simp only [one_div] at hh ⊢
        calc D⁻¹ ^ 2 = D⁻¹ * D⁻¹ := sq _
          _ ≤ D⁻¹ * 8⁻¹ := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = D⁻¹ / 8 := by rw [div_eq_mul_inv]
      _ ≤ ε / 8 := by linarith
  have hdp : d₀ ^ p ≤ ε / 4 := by
    calc d₀ ^ p ≤ D ^ (-2 : ℝ) := os36_scale_le hD1 hd₀ le_rfl hp.le (by linarith)
      _ ≤ (1 / D) / 4 := by
        rw [Real.rpow_neg hD0.le, Real.rpow_two, ← inv_pow]
        have hh : 1 / D ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        simp only [one_div] at hh ⊢
        calc D⁻¹ ^ 2 = D⁻¹ * D⁻¹ := sq _
          _ ≤ D⁻¹ * 4⁻¹ := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = D⁻¹ / 4 := by rw [div_eq_mul_inv]
      _ ≤ ε / 4 := by linarith
  have h := os36_seed_at (s := s) (μ := μ) (ν := ν) hνB hN hβ hε0 hε1 hd₀ hdhalf
    (hdβ.trans (by simpa [one_div] using hR)) hd2β hdp htube
    (fun d hd hdd => by
      have hd1 : d ≤ 1 := hdd.trans (by linarith)
      have hb : d ^ β ≤ D ^ (-1 : ℝ) := os36_scale_le hD1 hd hdd hβ0.le (by linarith)
      have hq' : d ^ q ≤ D ^ (-2 : ℝ) := os36_scale_le hD1 hd hdd hq.le (by linarith)
      have hm' : d ^ m ≤ D ^ (-3 : ℝ) := os36_scale_le hD1 hd hdd hm.le (by linarith)
      have hnum := os36_seed_numeric_poly hs hs1 hβ0 hD hμ.constant_pos hν.constant_pos
        hCμ hCν hd hd1 hb hq' hm'
      exact shm_prop_B2_at hμ hν hμB hνB hd hnum.1 (by positivity) hnum.2.1 hnum.2.2.1 hnum.2.2.2)
  have hconst : (d₀ ^ β)⁻¹ = D ^ (A * β) := by
    dsimp [d₀]
    rw [← Real.rpow_mul hD0.le, ← Real.rpow_neg hD0.le]; congr 1; ring
  rwa [hconst] at h

end Kolmogorov.PointToSet
