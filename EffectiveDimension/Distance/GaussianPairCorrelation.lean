/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Gaussian energy from pair-correlation bounds -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

private theorem gaussian_le_dyadic_indicator_sum (R t : ℝ) (hR : 0 < R) :
    ENNReal.ofReal (Real.exp (-(2:ℝ) * R^2 * t^2)) ≤
      ∑' n : ℕ, ({s : ℝ | s ≤ (2 : ℝ)^n / R}).indicator
        (fun _ => ((1/6 : ℝ≥0∞)^n)) t := by
  have hn : ∃ n : ℕ, t ≤ (2 : ℝ)^n / R := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t*R) (show (1:ℝ)<2 by norm_num)
    exact ⟨n, (le_div_iff₀ hR).2 hn.le⟩
  let n := Nat.find hn
  have hp : t ≤ (2 : ℝ)^n / R := Nat.find_spec hn
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [indicator_of_mem (show t ∈ {s : ℝ | s ≤ (2:ℝ)^n / R} from hp)]
  have hpow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ j ih =>
        rw [pow_succ, Nat.cast_succ]
        have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith
  cases he : n with
  | zero =>
      simp only [pow_zero, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)]
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg R)) (sq_nonneg t)
  | succ k =>
      have hlt : (2 : ℝ)^k < t*R := by
        apply (div_lt_iff₀ hR).1
        exact lt_of_not_ge (Nat.find_min hn (by omega : k < Nat.find hn))
      have hb : (k : ℝ) + 1 ≤ (t*R)^2 := by
        have htr : (1:ℝ) ≤ t*R := by linarith [hpow k, Nat.cast_nonneg (α := ℝ) k]
        nlinarith [hpow k, sq_nonneg (t*R-1)]
      have hs : -(2:ℝ) * R^2 * t^2 ≤ - (2 * (↑k + 1)) := by
        linarith [show R^2*t^2 = (t*R)^2 by ring]
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hbase : Real.exp (-2) ≤ (1/6 : ℝ) := by
        rw [Real.exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6) h6
      have hw : ENNReal.ofReal (1/6 : ℝ) = (1/6 : ℝ≥0∞) := by
        rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, one_mul, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<6)]
        norm_num
      rw [← hw, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/6)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp ((k.succ : ℝ) * (-2)) := Real.exp_le_exp.mpr (by rw [Nat.cast_succ]; linarith)
        _ = (Real.exp (-2))^k.succ := by rw [Real.exp_nat_mul]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _

private theorem gaussianPairEnergy_two_le_of_correlation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (D : ℝ≥0∞) (γ δ R : ℝ) (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (hR : 0 < R) (hδ : δ ≤ R⁻¹)
    (hcor : ∀ ρ : ℝ, δ ≤ ρ →
      (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ ρ} ≤ D * (ENNReal.ofReal ρ)^γ) :
    (∫⁻ p : X × X, ENNReal.ofReal (Real.exp (-(2:ℝ) * R^2 * (dist p.1 p.2)^2))
        ∂(μ.prod μ)) ≤
      3 * D * (ENNReal.ofReal R⁻¹)^γ := by
  let P := μ.prod μ
  let A (n : ℕ) := {p : X × X | dist p.1 p.2 ≤ (2 : ℝ)^n / R}
  let w (n : ℕ) := (1/6 : ℝ≥0∞)^n
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  have hpoint (p : X × X) :
      ENNReal.ofReal (Real.exp (-(2:ℝ) * R^2 * (dist p.1 p.2)^2)) ≤
        ∑' n : ℕ, (A n).indicator (fun _ => w n) p := by
    apply (gaussian_le_dyadic_indicator_sum R _ hR).trans
    apply le_of_eq
    congr 1
  calc
    _ ≤ ∫⁻ p, ∑' n : ℕ, (A n).indicator (fun _ => w n) p ∂P := lintegral_mono hpoint
    _ = ∑' n : ℕ, w n * P (A n) := by
      rw [lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)]
      simp only [lintegral_indicator_const, hA]
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (2/3 : ℝ))^n * (D * (ENNReal.ofReal R⁻¹)^γ) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have h₂ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have hδn : δ ≤ (2:ℝ)^n / R := by
        rw [div_eq_mul_inv]
        exact hδ.trans (le_mul_of_one_le_left (inv_nonneg.2 hR.le) h₂)
      have hpow : (ENNReal.ofReal ((2 : ℝ)^n))^γ ≤ (4 : ℝ≥0∞)^n := by
        have h := ENNReal.rpow_le_rpow_of_exponent_le
          (show 1 ≤ ENNReal.ofReal ((2 : ℝ)^n) by simpa using ENNReal.ofReal_le_ofReal h₂) hγ₂
        convert h using 1
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
          ← pow_mul, mul_comm n 2, pow_mul, ENNReal.ofReal_pow (by positivity)]
        norm_num
      calc
        _ ≤ w n * (D * (ENNReal.ofReal ((2:ℝ)^n / R))^γ) :=
          by gcongr; exact hcor _ hδn
        _ ≤ w n * (D * ((4:ℝ≥0∞)^n * (ENNReal.ofReal R⁻¹)^γ)) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hγ]
          gcongr
        _ = _ := by
          dsimp [w]
          rw [show (1/6:ℝ≥0∞)^n * (D * ((4:ℝ≥0∞)^n * (ENNReal.ofReal R⁻¹)^γ)) =
              ((1/6:ℝ≥0∞)^n * (4:ℝ≥0∞)^n) * (D * (ENNReal.ofReal R⁻¹)^γ) by ac_rfl,
            ← mul_pow]
          have h6 : (1/6 : ℝ≥0∞) = ENNReal.ofReal (1/6 : ℝ) := by
            rw [show (1/6 : ℝ≥0∞) = (6 : ℝ≥0∞)⁻¹ by simp,
              show (1/6 : ℝ) = (6 : ℝ)⁻¹ by simp,
              ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 6)]
            norm_num
          rw [h6, ← show ENNReal.ofReal (4:ℝ) = 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← mul_assoc]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

/-- Pair-correlation control at radii above the resolution scale bounds the
Gaussian energy at an inverse scale in the same range. The factor (3L^gamma)
applies whenever (L ge 1) and (cL^2 ge 2), uniformly for (0 le gamma le 2). -/
theorem gaussianPairEnergy_le_of_correlation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (D : ℝ≥0∞) (γ δ R c L : ℝ) (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (hR : 0 < R) (hδ : δ ≤ R⁻¹) (hL : 1 ≤ L) (hcL : 2 ≤ c * L^2)
    (hcor : ∀ ρ : ℝ, δ ≤ ρ →
      (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ ρ} ≤ D * (ENNReal.ofReal ρ)^γ) :
    (∫⁻ p : X × X, ENNReal.ofReal (Real.exp (-c * R^2 * (dist p.1 p.2)^2))
        ∂(μ.prod μ)) ≤
      3 * (ENNReal.ofReal L)^γ * D * (ENNReal.ofReal R⁻¹)^γ := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hfreq : 0 < R / L := div_pos hR hLp
  have hinv : (R / L)⁻¹ = L * R⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hδ' : δ ≤ (R / L)⁻¹ := by
    rw [hinv]
    exact hδ.trans (le_mul_of_one_le_left (inv_nonneg.2 hR.le) hL)
  have hcoeff : 2 * (R/L)^2 ≤ c * R^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hLp)).2
    calc
      _ ≤ (c * L^2) * R^2 := mul_le_mul_of_nonneg_right hcL (sq_nonneg R)
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ p : X × X, ENNReal.ofReal (Real.exp (-(2:ℝ) * (R / L)^2 * (dist p.1 p.2)^2))
        ∂(μ.prod μ) := by
          apply lintegral_mono
          intro p
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
            simpa only [neg_mul] using neg_le_neg
              (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (dist p.1 p.2)))))
    _ ≤ 3 * D * (ENNReal.ofReal (R/L)⁻¹)^γ :=
      gaussianPairEnergy_two_le_of_correlation μ D γ δ (R/L) hγ hγ₂ hfreq hδ' hcor
    _ = _ := by
      rw [hinv, ENNReal.ofReal_mul hLp.le, ENNReal.mul_rpow_of_nonneg _ _ hγ]
      ac_rfl

/-- The quarter-coefficient Gaussian used with the characteristic-function
normalization has correlation constant at most (27D), independent of the exponent. -/
theorem gaussianQuarterPairEnergy_le_of_correlation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (D : ℝ≥0∞) (γ δ R : ℝ) (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (hR : 0 < R) (hδ : δ ≤ R⁻¹)
    (hcor : ∀ ρ : ℝ, δ ≤ ρ →
      (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ ρ} ≤ D * (ENNReal.ofReal ρ)^γ) :
    (∫⁻ p : X × X, ENNReal.ofReal (Real.exp (-(R^2 * (dist p.1 p.2)^2) / 4))
        ∂(μ.prod μ)) ≤
      27 * D * (ENNReal.ofReal R⁻¹)^γ := by
  have h := gaussianPairEnergy_le_of_correlation μ D γ δ R (1/4) 3 hγ hγ₂ hR hδ
    (by norm_num) (by norm_num) hcor
  simp only [show ∀ z : ℝ, -(1 / 4) * R^2 * z^2 = -(R^2 * z^2) / 4 by intro; ring] at h
  refine h.trans ?_
  have hp : (ENNReal.ofReal (3:ℝ))^γ ≤ 9 := by
    have hx : (1:ℝ≥0∞) ≤ ENNReal.ofReal (3:ℝ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    convert ENNReal.rpow_le_rpow_of_exponent_le hx hγ₂ using 1
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  calc
    _ ≤ 3 * 9 * D * (ENNReal.ofReal R⁻¹)^γ := by gcongr
    _ = _ := by norm_num

end Kolmogorov.PointToSet
