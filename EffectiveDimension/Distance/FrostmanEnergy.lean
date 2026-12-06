/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Riesz energy and dyadic square estimates for Frostman measures

A finite measure with a t-dimensional Frostman ball estimate has
finite s-energy for every 0 < s < t. The proof is a dyadic-annulus
decomposition, with the diagonal removed using atomlessness.

The dyadic square estimate uses a ball of twice the side length
about a corner, so its constant is C * 2^t, independent of the
scale and square.

These are the measure estimates used in the Frostman form of
Stull, Lemma 30, and Orponen, Theorem 1.11.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- The side length of a dyadic square at level r.
Stull, Lemma 30, Frostman discretization. -/
def dyadicSide (r : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ r

private theorem dyadicSide_pos (r : ℕ) : 0 < dyadicSide r := by
  unfold dyadicSide
  positivity

/-- The closed dyadic square with lower-left integer index a and
side length 2^(-r). Stull, Lemma 30, Frostman discretization. -/
def closedDyadicSquare (r : ℕ) (a : Fin 2 → ℤ) : Set PlanePoint :=
  {x | ∀ i, (a i : ℝ) * dyadicSide r ≤ x i ∧
    x i ≤ ((a i + 1 : ℤ) : ℝ) * dyadicSide r}

/-- The Riesz s-energy of a measure on the plane. The kernel is
infinite on the diagonal when s > 0, since 0^(-s) = +∞ in ENNReal.
For an atomless measure the diagonal has zero measure in each
inner integral. Orponen, Theorem 1.11. -/
def rieszEnergy (μ : Measure PlanePoint) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-s) ∂μ ∂μ

/-- The Riesz kernel has value +∞ on the diagonal for positive
exponents, with the ENNReal convention 0^(-s) = +∞.
Orponen, Theorem 1.11. -/
@[simp] theorem rieszEnergy_kernel_self (s : ℝ) (hs : 0 < s)
    (x : PlanePoint) :
    (ENNReal.ofReal (dist x x)) ^ (-s) = ⊤ := by
  simp [hs]

private theorem exists_dyadic_annulus
    (d : ℝ) (hd : 0 < d) (hdone : d < 1) :
    ∃ n : ℕ,
      dyadicSide (n + 1) < d ∧ d ≤ dyadicSide n := by
  have hseq : Tendsto (fun n : ℕ => dyadicSide n)
      atTop (𝓝 0) := by
    simpa [dyadicSide] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hev : ∀ᶠ n : ℕ in atTop, dyadicSide n < d :=
    hseq.eventually (Iio_mem_nhds hd)
  obtain ⟨N, hN⟩ := hev.exists
  let p : ℕ → Prop := fun n => dyadicSide n < d
  have hex : ∃ n, p n := ⟨N, hN⟩
  let n : ℕ := Nat.find hex
  have hn : dyadicSide n < d := by
    dsimp [n]
    exact Nat.find_spec hex
  have hnpos : 0 < n := by
    by_contra hnot
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnot
    have hone : (1 : ℝ) < d := by
      calc
        (1 : ℝ) = dyadicSide 0 := by norm_num [dyadicSide]
        _ = dyadicSide n := by rw [hnzero]
        _ < d := hn
    linarith only [hone, hdone]
  have hnot : ¬ p (n - 1) := by
    dsimp [n]
    exact Nat.find_min hex (by omega)
  have hupper : d ≤ dyadicSide (n - 1) :=
    le_of_not_gt (by simpa [p] using hnot)
  refine ⟨n - 1, ?_, hupper⟩
  simpa [Nat.sub_add_cancel hnpos] using hn

private theorem dyadicSide_rpow (n : ℕ) (t : ℝ) :
    dyadicSide n ^ t =
      ((2 : ℝ)⁻¹) ^ ((n : ℝ) * t) := by
  change (((2 : ℝ)⁻¹) ^ n) ^ t = _
  rw [← Real.rpow_natCast_mul (by positivity) n t]

private theorem dyadic_kernel_bound
    (n : ℕ) {d s : ℝ} (hs : 0 < s)
    (hlo : dyadicSide (n + 1) < d) :
    d ^ (-s) ≤
      (2 : ℝ) ^ (((n : ℝ) + 1) * s) := by
  have hSidePos : 0 < dyadicSide (n + 1) :=
    dyadicSide_pos (n + 1)
  have hdPos : 0 < d := lt_trans hSidePos hlo
  have hInv :
      d⁻¹ < (dyadicSide (n + 1))⁻¹ :=
    (inv_lt_inv₀ hdPos hSidePos).2 hlo
  have hInvEq :
      (dyadicSide (n + 1))⁻¹ = (2 : ℝ) ^ (n + 1) := by
    simp [dyadicSide, inv_pow]
  have hpow :
      d ^ (-s) = d⁻¹ ^ s :=
    Real.rpow_neg_eq_inv_rpow d s
  have hmono :
      d⁻¹ ^ s ≤ (dyadicSide (n + 1))⁻¹ ^ s :=
    Real.rpow_le_rpow (by positivity) hInv.le hs.le
  have hEq :
      (2 : ℝ) ^ (((n : ℝ) + 1) * s) =
        ((2 : ℝ) ^ (n + 1)) ^ s := by
    simpa [Nat.cast_add] using
      (Real.rpow_natCast_mul
        (by norm_num : 0 ≤ (2 : ℝ)) (n + 1) s)
  calc
    d ^ (-s) = d⁻¹ ^ s := hpow
    _ ≤ (dyadicSide (n + 1))⁻¹ ^ s := hmono
    _ = (2 : ℝ) ^ (((n : ℝ) + 1) * s) := by
      rw [hInvEq, hEq.symm]

private def dyadicEnergyRatio (s t : ℝ) : ℝ :=
  (2 : ℝ) ^ s / (2 : ℝ) ^ t

private theorem dyadic_coefficient_identity
    (C s t : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (((n : ℝ) + 1) * s) *
        (C * (2 : ℝ) ^ t *
          ((2 : ℝ)⁻¹) ^ ((n : ℝ) * t)) =
      (C * (2 : ℝ) ^ (s + t)) *
        dyadicEnergyRatio s t ^ n := by
  have h1 :
      (2 : ℝ) ^ (((n : ℝ) + 1) * s) =
        ((2 : ℝ) ^ s) ^ n * (2 : ℝ) ^ s := by
    rw [show ((n : ℝ) + 1) * s =
        s * (n : ℝ) + s by ring,
      Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) s n]
  have h2 :
      ((2 : ℝ)⁻¹) ^ ((n : ℝ) * t) =
        ((2 : ℝ) ^ t)⁻¹ ^ n := by
    rw [show (n : ℝ) * t = t * (n : ℝ) by ring,
      Real.rpow_mul_natCast
        (by norm_num : 0 ≤ (2 : ℝ)⁻¹) t n,
      Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ = ((2 : ℝ) ^ s) ^ n * (2 : ℝ) ^ s *
        (C * (2 : ℝ) ^ t * ((2 : ℝ) ^ t)⁻¹ ^ n) := by
          rw [h1, h2]
    _ = (C * (2 : ℝ) ^ s * (2 : ℝ) ^ t) *
        (((2 : ℝ) ^ s) ^ n * ((2 : ℝ) ^ t)⁻¹ ^ n) := by ring
    _ = (C * (2 : ℝ) ^ s * (2 : ℝ) ^ t) *
        ((2 ^ s * ((2 : ℝ) ^ t)⁻¹) ^ n) := by
          rw [← mul_pow]
    _ = (C * ((2 : ℝ) ^ s * (2 : ℝ) ^ t)) *
        ((2 ^ s * ((2 : ℝ) ^ t)⁻¹) ^ n) := by ring
    _ = (C * (2 : ℝ) ^ (s + t)) *
        dyadicEnergyRatio s t ^ n := by
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) s t]
          simp only [dyadicEnergyRatio, div_eq_mul_inv]

private theorem dyadic_energy_series_eq
    (C s t : ℝ) (hC : 0 < C)
    (hst : s < t) :
    (∑' n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
        ENNReal.ofReal
          (C * (2 : ℝ) ^ t * (dyadicSide n) ^ t)) =
      ENNReal.ofReal (C * (2 : ℝ) ^ (s + t)) *
        (1 - ENNReal.ofReal (dyadicEnergyRatio s t))⁻¹ := by
  have hnum :
      (2 : ℝ) ^ s < (2 : ℝ) ^ t :=
    Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : 1 < (2 : ℝ)) hst
  have hden : 0 < (2 : ℝ) ^ t :=
    Real.rpow_pos_of_pos (by norm_num) t
  have hqpos : 0 < dyadicEnergyRatio s t :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) s) hden
  have hqlt : dyadicEnergyRatio s t < 1 :=
    (div_lt_one hden).2 hnum
  have hqENN :
      ENNReal.ofReal (dyadicEnergyRatio s t) < 1 := by
    simpa using
      (ENNReal.ofReal_lt_ofReal_iff
        (by norm_num : (0 : ℝ) < 1)).2 hqlt
  have hterm (n : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
          ENNReal.ofReal
            (C * (2 : ℝ) ^ t * (dyadicSide n) ^ t) =
        ENNReal.ofReal (C * (2 : ℝ) ^ (s + t)) *
          (ENNReal.ofReal (dyadicEnergyRatio s t)) ^ n := by
    calc
      _ = ENNReal.ofReal
          ((2 : ℝ) ^ (((n : ℝ) + 1) * s) *
            (C * (2 : ℝ) ^ t * (dyadicSide n) ^ t)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal
          (C * (2 : ℝ) ^ (s + t) *
            dyadicEnergyRatio s t ^ n) := by
              congr 1
              rw [dyadicSide_rpow]
              exact dyadic_coefficient_identity C s t n
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (s + t)) *
          ENNReal.ofReal (dyadicEnergyRatio s t ^ n) := by
              rw [ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
              rw [ENNReal.ofReal_pow hqpos.le]
  calc
    _ = ∑' n : ℕ,
        ENNReal.ofReal (C * (2 : ℝ) ^ (s + t)) *
          (ENNReal.ofReal (dyadicEnergyRatio s t)) ^ n :=
      tsum_congr hterm
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ (s + t)) *
        ∑' n : ℕ, (ENNReal.ofReal (dyadicEnergyRatio s t)) ^ n :=
      ENNReal.tsum_mul_left
    _ = _ := by rw [ENNReal.tsum_geometric]

private def dyadicEnergyTerm
    (s : ℝ) (x : PlanePoint) (n : ℕ) :
    PlanePoint → ℝ≥0∞ :=
  fun y =>
    ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
      (Metric.ball x (2 * dyadicSide n)).indicator
        (fun _ => (1 : ℝ≥0∞)) y

private def dyadicEnergyMajorant
    (s : ℝ) (x : PlanePoint) (y : PlanePoint) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, dyadicEnergyTerm s x n y

private theorem dyadicEnergyTerm_measurable
    (s : ℝ) (x : PlanePoint) (n : ℕ) :
    Measurable (dyadicEnergyTerm s x n) := by
  unfold dyadicEnergyTerm
  exact measurable_const.mul
    (measurable_const.indicator measurableSet_ball)

private theorem dyadicEnergyMajorant_lintegral
    (μ : Measure PlanePoint) (s : ℝ) (x : PlanePoint) :
    ∫⁻ y, dyadicEnergyMajorant s x y ∂μ =
      μ Set.univ +
        ∑' n : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
            μ (Metric.ball x (2 * dyadicSide n)) := by
  have hone :
      AEMeasurable (fun _ : PlanePoint => (1 : ℝ≥0∞)) μ :=
    measurable_const.aemeasurable
  unfold dyadicEnergyMajorant
  rw [lintegral_add_left' hone]
  rw [lintegral_tsum
    (fun n => (dyadicEnergyTerm_measurable s x n).aemeasurable)]
  simp only [lintegral_const, one_mul]
  congr 1
  apply tsum_congr
  intro n
  change
    ∫⁻ y,
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
        (Metric.ball x (2 * dyadicSide n)).indicator
          (fun _ => (1 : ℝ≥0∞)) y ∂μ =
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
        μ (Metric.ball x (2 * dyadicSide n))
  rw [lintegral_const_mul _
    (measurable_const.indicator measurableSet_ball)]
  rw [lintegral_indicator_const measurableSet_ball (1 : ℝ≥0∞)]
  simp

private theorem frostman_dyadic_ball_bound
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C)
    (x : PlanePoint) (n : ℕ) :
    μ (Metric.ball x (2 * dyadicSide n)) ≤
      ENNReal.ofReal
        (C * (2 : ℝ) ^ (t : ℝ) * (dyadicSide n) ^ (t : ℝ)) := by
  have hr : 0 < 2 * dyadicSide n :=
    mul_pos (by norm_num : (0 : ℝ) < 2) (dyadicSide_pos n)
  calc
    μ (Metric.ball x (2 * dyadicSide n)) ≤
        ENNReal.ofReal (C * (2 * dyadicSide n) ^ (t : ℝ)) :=
      h.bound x _ hr
    _ = ENNReal.ofReal
        (C * (2 : ℝ) ^ (t : ℝ) * (dyadicSide n) ^ (t : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (le_of_lt (dyadicSide_pos n))]
      congr 1
      ring

private theorem rieszKernel_le_dyadicEnergyMajorant
    {s : ℝ} (hs : 0 < s)
    (x y : PlanePoint) (hy : y ≠ x) :
    (ENNReal.ofReal (dist x y)) ^ (-s) ≤
      dyadicEnergyMajorant s x y := by
  have hd : 0 < dist x y := dist_pos.mpr hy.symm
  by_cases hlarge : 1 ≤ dist x y
  · rw [ENNReal.ofReal_rpow_of_pos hd]
    have hpow :
        dist x y ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        hlarge (neg_nonpos.mpr hs.le)
    calc
      ENNReal.ofReal (dist x y ^ (-s)) ≤ 1 := by
        simpa using (ENNReal.ofReal_le_ofReal hpow)
      _ ≤ dyadicEnergyMajorant s x y := by
        dsimp [dyadicEnergyMajorant]
        calc
          (1 : ℝ≥0∞) = 1 + 0 := by simp
          _ ≤ 1 + ∑' n : ℕ, dyadicEnergyTerm s x n y :=
            add_le_add le_rfl bot_le
  · have hsmall : dist x y < 1 := lt_of_not_ge hlarge
    obtain ⟨n, hlo, hhi⟩ :=
      exists_dyadic_annulus (dist x y) hd hsmall
    have hside : 0 < dyadicSide n := dyadicSide_pos n
    have hsideBound : dyadicSide n < 2 * dyadicSide n := by
      linarith only [hside]
    have hball : y ∈ Metric.ball x (2 * dyadicSide n) := by
      apply Metric.mem_ball.mpr
      rw [dist_comm]
      exact lt_of_le_of_lt hhi hsideBound
    have hpow :
        dist x y ^ (-s) ≤
          (2 : ℝ) ^ (((n : ℝ) + 1) * s) :=
      dyadic_kernel_bound n hs hlo
    rw [ENNReal.ofReal_rpow_of_pos hd]
    calc
      ENNReal.ofReal (dist x y ^ (-s)) ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) :=
        ENNReal.ofReal_le_ofReal hpow
      _ = dyadicEnergyTerm s x n y := by
        simp [dyadicEnergyTerm, hball]
      _ ≤ ∑' m : ℕ, dyadicEnergyTerm s x m y :=
        ENNReal.le_tsum (f := fun m : ℕ => dyadicEnergyTerm s x m y) n
      _ ≤ dyadicEnergyMajorant s x y := by
        dsimp [dyadicEnergyMajorant]
        calc
          _ = 0 + ∑' m : ℕ, dyadicEnergyTerm s x m y := by simp
          _ ≤ 1 + ∑' m : ℕ, dyadicEnergyTerm s x m y :=
            add_le_add bot_le le_rfl

/-- A finite t-Frostman measure has finite s-energy whenever
0 < s < t. The diagonal kernel is infinite but is negligible by
FrostmanBallBound.measure_singleton_eq_zero. The proof is the
dyadic-annulus estimate used with Orponen, Theorem 1.11. -/
theorem FrostmanBallBound.rieszEnergy_lt_top
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C)
    [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) (hst : s < (t : ℝ)) :
    rieszEnergy μ s < ⊤ := by
  have hqnum :
      (2 : ℝ) ^ s < (2 : ℝ) ^ (t : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : 1 < (2 : ℝ)) hst
  have hqden : 0 < (2 : ℝ) ^ (t : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) (t : ℝ)
  have hqpos : 0 < dyadicEnergyRatio s (t : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) s) hqden
  have hqlt : dyadicEnergyRatio s (t : ℝ) < 1 :=
    (div_lt_one hqden).2 hqnum
  have hqENN :
      ENNReal.ofReal (dyadicEnergyRatio s (t : ℝ)) < 1 := by
    simpa using
      (ENNReal.ofReal_lt_ofReal_iff
        (by norm_num : (0 : ℝ) < 1)).2 hqlt
  have hdenpos :
      0 < 1 - ENNReal.ofReal (dyadicEnergyRatio s (t : ℝ)) :=
    tsub_pos_iff_lt.mpr hqENN
  have hInvTop :
      (1 - ENNReal.ofReal (dyadicEnergyRatio s (t : ℝ)))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.2 hdenpos
  have hAmpTop :
      ENNReal.ofReal (C * (2 : ℝ) ^ (s + (t : ℝ))) < ⊤ := by
    simp
  let M : ℝ≥0∞ :=
    μ Set.univ +
      ENNReal.ofReal (C * (2 : ℝ) ^ (s + (t : ℝ))) *
        (1 - ENNReal.ofReal (dyadicEnergyRatio s (t : ℝ)))⁻¹
  have hMtop : M < ⊤ := by
    dsimp [M]
    exact ENNReal.add_lt_top.mpr
      ⟨IsFiniteMeasure.measure_univ_lt_top,
        ENNReal.mul_lt_top hAmpTop hInvTop⟩
  have hseries (x : PlanePoint) :
      (∑' n : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
          μ (Metric.ball x (2 * dyadicSide n))) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (s + (t : ℝ))) *
          (1 - ENNReal.ofReal (dyadicEnergyRatio s (t : ℝ)))⁻¹ := by
    calc
      _ ≤ ∑' n : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
            ENNReal.ofReal
              (C * (2 : ℝ) ^ (t : ℝ) *
                (dyadicSide n) ^ (t : ℝ)) :=
        ENNReal.tsum_le_tsum (fun n =>
          mul_le_mul' le_rfl (frostman_dyadic_ball_bound h x n))
      _ = _ :=
        dyadic_energy_series_eq C s (t : ℝ)
          h.constant_pos hst
  have hinner (x : PlanePoint) :
      ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-s) ∂μ ≤ M := by
    have hne : ∀ᵐ y ∂μ, y ≠ x := by
      have hset : ({x}ᶜ : Set PlanePoint) ∈ ae μ := by
        rw [mem_ae_iff]
        simpa using h.measure_singleton_eq_zero x
      filter_upwards [hset] with y hy
      simpa using hy
    calc
      _ ≤ ∫⁻ y, dyadicEnergyMajorant s x y ∂μ :=
        lintegral_mono_ae
          (hne.mono fun y hy =>
            rieszKernel_le_dyadicEnergyMajorant hs x y hy)
      _ = μ Set.univ +
          ∑' n : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 1) * s)) *
              μ (Metric.ball x (2 * dyadicSide n)) :=
        dyadicEnergyMajorant_lintegral μ s x
      _ ≤ M := by
        dsimp [M]
        exact add_le_add le_rfl (hseries x)
  have houter :
      rieszEnergy μ s ≤ M * μ Set.univ := by
    unfold rieszEnergy
    calc
      _ ≤ ∫⁻ x, M ∂μ := lintegral_mono hinner
      _ = M * μ Set.univ := by rw [lintegral_const]
  exact houter.trans_lt
    (ENNReal.mul_lt_top hMtop IsFiniteMeasure.measure_univ_lt_top)

private def dyadicSquareCorner
    (r : ℕ) (a : Fin 2 → ℤ) : PlanePoint :=
  euclideanAppend
    (euclideanOne ((a 0 : ℝ) * dyadicSide r))
    (euclideanOne ((a 1 : ℝ) * dyadicSide r))

private theorem dyadicSquareCorner_zero
    (r : ℕ) (a : Fin 2 → ℤ) :
    dyadicSquareCorner r a 0 =
      (a 0 : ℝ) * dyadicSide r := by
  change
    euclideanAppend
      (euclideanOne ((a 0 : ℝ) * dyadicSide r))
      (euclideanOne ((a 1 : ℝ) * dyadicSide r))
      (0 : Fin 2) = _
  have hzero :
      (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := by
    ext
    rfl
  rw [hzero, euclideanAppend_castAdd]
  simp [euclideanOne]

private theorem dyadicSquareCorner_one
    (r : ℕ) (a : Fin 2 → ℤ) :
    dyadicSquareCorner r a 1 =
      (a 1 : ℝ) * dyadicSide r := by
  change
    euclideanAppend
      (euclideanOne ((a 0 : ℝ) * dyadicSide r))
      (euclideanOne ((a 1 : ℝ) * dyadicSide r))
      (1 : Fin 2) = _
  have hone :
      (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by
    ext
    rfl
  rw [hone, euclideanAppend_natAdd]
  simp [euclideanOne]

private theorem dyadicSquare_coord_bound_zero
    (r : ℕ) (a : Fin 2 → ℤ) {x : PlanePoint}
    (hx : x ∈ closedDyadicSquare r a) :
    |x 0 - dyadicSquareCorner r a 0| ≤ dyadicSide r := by
  change (∀ i, (a i : ℝ) * dyadicSide r ≤ x i ∧
    x i ≤ ((a i + 1 : ℤ) : ℝ) * dyadicSide r) at hx
  obtain ⟨hlo, hhi⟩ := hx 0
  have hcast :
      ((a 0 + 1 : ℤ) : ℝ) = (a 0 : ℝ) + 1 := by simp
  rw [hcast] at hhi
  have hnonneg :
      0 ≤ x 0 - (a 0 : ℝ) * dyadicSide r :=
    sub_nonneg.mpr hlo
  have hupper :
      x 0 - (a 0 : ℝ) * dyadicSide r ≤ dyadicSide r := by
    calc
      x 0 - (a 0 : ℝ) * dyadicSide r ≤
          ((a 0 : ℝ) + 1) * dyadicSide r -
            (a 0 : ℝ) * dyadicSide r :=
        sub_le_sub_right hhi _
      _ = dyadicSide r := by ring
  rw [dyadicSquareCorner_zero]
  rw [abs_of_nonneg hnonneg]
  exact hupper

private theorem dyadicSquare_coord_bound_one
    (r : ℕ) (a : Fin 2 → ℤ) {x : PlanePoint}
    (hx : x ∈ closedDyadicSquare r a) :
    |x 1 - dyadicSquareCorner r a 1| ≤ dyadicSide r := by
  change (∀ i, (a i : ℝ) * dyadicSide r ≤ x i ∧
    x i ≤ ((a i + 1 : ℤ) : ℝ) * dyadicSide r) at hx
  obtain ⟨hlo, hhi⟩ := hx 1
  have hcast :
      ((a 1 + 1 : ℤ) : ℝ) = (a 1 : ℝ) + 1 := by simp
  rw [hcast] at hhi
  have hnonneg :
      0 ≤ x 1 - (a 1 : ℝ) * dyadicSide r :=
    sub_nonneg.mpr hlo
  have hupper :
      x 1 - (a 1 : ℝ) * dyadicSide r ≤ dyadicSide r := by
    calc
      x 1 - (a 1 : ℝ) * dyadicSide r ≤
          ((a 1 : ℝ) + 1) * dyadicSide r -
            (a 1 : ℝ) * dyadicSide r :=
        sub_le_sub_right hhi _
      _ = dyadicSide r := by ring
  rw [dyadicSquareCorner_one]
  rw [abs_of_nonneg hnonneg]
  exact hupper

private theorem dyadicSquare_subset_ball
    (r : ℕ) (a : Fin 2 → ℤ) :
    closedDyadicSquare r a ⊆
      Metric.ball (dyadicSquareCorner r a) (2 * dyadicSide r) := by
  intro x hx
  have hside : 0 < dyadicSide r := dyadicSide_pos r
  have hcoord0 :
      |(dyadicSquareCorner r a - x) 0| ≤ dyadicSide r := by
    change
      |dyadicSquareCorner r a 0 - x 0| ≤ dyadicSide r
    rw [abs_sub_comm]
    exact dyadicSquare_coord_bound_zero r a hx
  have hcoord1 :
      |(dyadicSquareCorner r a - x) 1| ≤ dyadicSide r := by
    change
      |dyadicSquareCorner r a 1 - x 1| ≤ dyadicSide r
    rw [abs_sub_comm]
    exact dyadicSquare_coord_bound_one r a hx
  have h0sq :
      |(dyadicSquareCorner r a - x) 0| ^ 2 ≤
        (dyadicSide r) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hside.le).mpr hcoord0
  have h1sq :
      |(dyadicSquareCorner r a - x) 1| ^ 2 ≤
        (dyadicSide r) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hside.le).mpr hcoord1
  have hsum :
      |(dyadicSquareCorner r a - x) 0| ^ 2 +
        |(dyadicSquareCorner r a - x) 1| ^ 2 ≤
          2 * (dyadicSide r) ^ 2 := by
    calc
      _ ≤ (dyadicSide r) ^ 2 + (dyadicSide r) ^ 2 :=
        add_le_add h0sq h1sq
      _ = 2 * (dyadicSide r) ^ 2 := by ring
  have hnorm :
      ‖dyadicSquareCorner r a - x‖ ≤
        Real.sqrt 2 * dyadicSide r := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      (∑ i : Fin 2,
          ‖(dyadicSquareCorner r a - x) i‖ ^ 2) =
        |(dyadicSquareCorner r a - x) 0| ^ 2 +
          |(dyadicSquareCorner r a - x) 1| ^ 2 := by
            simp [Fin.sum_univ_two, Real.norm_eq_abs]
      _ ≤ 2 * (dyadicSide r) ^ 2 := hsum
      _ = (Real.sqrt 2 * dyadicSide r) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2 : Real.sqrt (2 : ℝ) < 2 := by
    have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt (2 : ℝ) :=
      Real.sqrt_nonneg _
    nlinarith
  have hdist :
      dist (dyadicSquareCorner r a) x ≤
        Real.sqrt 2 * dyadicSide r := by
    rw [dist_eq_norm]
    exact hnorm
  apply Metric.mem_ball.mpr
  rw [dist_comm]
  exact hdist.trans_lt
    (mul_lt_mul_of_pos_right hsqrt2 hside)

/-- A t-Frostman measure assigns at most
C' * (2^(-r))^t to every closed dyadic square of side 2^(-r),
where the scale-independent constant is explicitly
C' = C * 2^t. This is the dyadic mass estimate used in
Stull, Lemma 30. -/
theorem FrostmanBallBound.dyadic_square_bound
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C)
    (r : ℕ) (a : Fin 2 → ℤ) :
    μ (closedDyadicSquare r a) ≤
      ENNReal.ofReal
        (C * (2 : ℝ) ^ (t : ℝ) * (dyadicSide r) ^ (t : ℝ)) := by
  have hrad : 0 < 2 * dyadicSide r :=
    mul_pos (by norm_num : (0 : ℝ) < 2) (dyadicSide_pos r)
  calc
    μ (closedDyadicSquare r a) ≤
        μ (Metric.ball (dyadicSquareCorner r a) (2 * dyadicSide r)) :=
      measure_mono (dyadicSquare_subset_ball r a)
    _ ≤ ENNReal.ofReal
        (C * (2 * dyadicSide r) ^ (t : ℝ)) :=
      h.bound (dyadicSquareCorner r a) _ hrad
    _ = ENNReal.ofReal
        (C * (2 : ℝ) ^ (t : ℝ) * (dyadicSide r) ^ (t : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (le_of_lt (dyadicSide_pos r))]
      congr 1
      ring

end

end Kolmogorov.PointToSet
