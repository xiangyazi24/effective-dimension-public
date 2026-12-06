/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Portmanteau and Fatou for the last absolute-continuity step.
No weak subsequence of Radon–Nikodym densities is needed. -/
namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Weak open-set liminf bounds plus asymptotically bounded power controls
imply absolute continuity of the limit. -/
theorem absolutelyContinuous_of_open_liminf_power_bound
    (σ : Measure Y) [Measure.OuterRegular σ] (mLim : Measure Y) (mSeq : ℕ → Measure Y)
    (C : ℕ → ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (hlim : liminf C atTop < ⊤)
    (hopen : ∀ U : Set Y, IsOpen U → mLim U ≤ liminf (fun n => mSeq n U) atTop)
    (hbound : ∀ n (U : Set Y), IsOpen U → mSeq n U ≤ C n * (σ U) ^ α) :
    mLim ≪ σ := by
  obtain ⟨M, hM, hMtop⟩ := exists_between hlim
  have hfreq : ∃ᶠ n in atTop, C n ≤ M :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hM).mono fun _ h => h.le
  have hUbound (U : Set Y) (hU : IsOpen U) : mLim U ≤ M * (σ U) ^ α :=
    (hopen U hU).trans (liminf_le_of_frequently_le' (hfreq.mono fun n hn =>
      (hbound n U hU).trans (mul_le_mul' hn le_rfl)))
  refine Measure.AbsolutelyContinuous.mk fun S _ hs => ?_
  by_contra hn
  have hcont : Tendsto (fun a : ℝ≥0∞ => M * a ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun a : ℝ≥0∞ => a ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hα] using
        ((ENNReal.continuous_rpow_const (y := α)).tendsto (0 : ℝ≥0∞)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0∞)))
    have H := ENNReal.Tendsto.const_mul (a := M) hpow (Or.inr hMtop.ne)
    simpa [ENNReal.zero_rpow_of_pos hα] using H
  have hev : ∀ᶠ a : ℝ≥0∞ in 𝓝[>] 0, M * a ^ α < mLim S :=
    hcont.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hn))
  obtain ⟨a, ha, ha₀⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨U, hSU, hUo, hU⟩ := S.exists_isOpen_lt_of_lt a (by rw [hs]; exact ha₀)
  exact (not_lt_of_ge ((measure_mono hSU).trans ((hUbound U hUo).trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hU.le hα.le))))) ha

/-- Fatou turns one uniform integrated control into the finite liminf
required in the open-set absolute-continuity passage, for almost every pin. -/
theorem ae_absolutelyContinuous_of_integrated_open_controls
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (σ : Measure Y) [Measure.OuterRegular σ]
    (mLim : X → Measure Y) (mSeq : ℕ → X → Measure Y)
    (C : ℕ → X → ℝ≥0∞) (hC : ∀ n, Measurable (C n))
    {B : ℝ≥0∞} (hB : B < ⊤) (hCB : ∀ n, (∫⁻ x, C n x ∂ν) ≤ B)
    {α : ℝ} (hα : 0 < α)
    (hopen : ∀ᵐ x ∂ν, ∀ U : Set Y, IsOpen U → mLim x U ≤ liminf (fun n => mSeq n x U) atTop)
    (hbound : ∀ᵐ x ∂ν, ∀ n (U : Set Y), IsOpen U → mSeq n x U ≤ C n x * (σ U) ^ α) :
    ∀ᵐ x ∂ν, mLim x ≪ σ := by
  have hfatou : (∫⁻ x, liminf (fun n => C n x) atTop ∂ν) < ⊤ :=
    ((lintegral_liminf_le hC).trans (liminf_le_of_frequently_le' (.of_forall hCB))).trans_lt hB
  have hm : Measurable (fun x => liminf (fun n => C n x) atTop) := by
    exact Measurable.liminf hC
  have hfin := ae_lt_top' hm.aemeasurable hfatou.ne
  filter_upwards [hfin, hopen, hbound] with x hx xo xb
  exact absolutelyContinuous_of_open_liminf_power_bound σ (mLim x) (fun n => mSeq n x) (fun n => C n x)
    hα hx xo xb

end Kolmogorov.PointToSet


