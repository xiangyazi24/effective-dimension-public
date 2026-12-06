/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic inverse-power bound used in Frostman and Kaufman estimates. -/

namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

private noncomputable def dyadicRadius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by
  unfold dyadicRadius
  positivity

private theorem dyadic_weight_growth (α β : ℝ) (n : ℕ) :
    (dyadicRadius (n + 1)) ^ (-β) * (dyadicRadius n) ^ α =
      (1 / 2 : ℝ) ^ (-β) * ((1 / 2 : ℝ) ^ (α - β)) ^ n := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  unfold dyadicRadius
  rw [← Real.rpow_natCast_mul hp.le (n + 1) (-β),
    ← Real.rpow_natCast_mul hp.le n α, ← Real.rpow_add hp,
    ← Real.rpow_mul_natCast hp.le (α - β) n, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

/-- A measurable positive score whose small-value tail has exponent α has
integrable inverse β-power for β < α. The formulation with ENNReal powers
assigns infinity at zero; the a.e. positivity assumption controls that set. -/
theorem lintegral_inverse_power_bound_of_dyadic_tail
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hpos : ∀ᵐ x ∂μ, 0 < f x)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hsmall : ∀ n : ℕ, μ {x | f x < (1 / 2 : ℝ) ^ n} ≤
      D * ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α)) :
    let R := ENNReal.ofReal ((1 / 2 : ℝ) ^ (α - β))
    let A := μ univ + (D * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-β))) * (1 - R)⁻¹
    (∫⁻ x, (ENNReal.ofReal (f x)) ^ (-β) ∂μ) ≤ A ∧ A < ⊤ := by
  classical
  let U (n : ℕ) := {x | f x < dyadicRadius n}
  let W (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((dyadicRadius (n + 1)) ^ (-β))
  let H (n : ℕ) : X → ℝ≥0∞ := (U n).indicator fun _ => W n
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_lt hf measurable_const
  have hH (n : ℕ) : Measurable (H n) := measurable_const.indicator (hU n)
  have hlim : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpw : ∀ᵐ x ∂μ, (ENNReal.ofReal (f x)) ^ (-β) ≤ 1 + ∑' n, H n x := by
    filter_upwards [hpos] with x hx
    rw [ENNReal.ofReal_rpow_of_pos hx]
    by_cases h : 1 ≤ f x
    · have hc := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        h (neg_nonpos.mpr hβ.le)
      exact (ENNReal.ofReal_le_ofReal hc).trans (by simp)
    · have hex : ∃ n, dyadicRadius n ≤ f x := (hlim.eventually_le_const hx).exists
      have hmin0 : Nat.find hex ≠ 0 := by
        intro hh
        have h' := Nat.find_spec hex
        rw [hh] at h'
        exact h (by simpa [dyadicRadius] using h')
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hmin0
      have hNext : dyadicRadius (n + 1) ≤ f x := by
        have hh := Nat.find_spec hex
        rw [hn] at hh
        exact hh
      have hPrev : x ∈ U n := by
        exact lt_of_not_ge (Nat.find_min hex (by rw [hn]; omega))
      have hle := Real.rpow_le_rpow_of_nonpos (dyadicRadius_pos (n + 1)) hNext
        (neg_nonpos.mpr hβ.le)
      calc
        _ ≤ W n := ENNReal.ofReal_le_ofReal hle
        _ = H n x := by
          change W n = (U n).indicator (fun _ : X => W n) x
          exact (indicator_of_mem hPrev (fun _ : X => W n)).symm
        _ ≤ ∑' i, H i x := ENNReal.le_tsum (f := fun i => H i x) n
        _ ≤ 1 + ∑' i, H i x := le_add_of_nonneg_left bot_le
  let R : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (α - β))
  let C : ℝ≥0∞ := D * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-β))
  have hR : R < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hβα))
  have hC : C < ⊤ := ENNReal.mul_lt_top hD.lt_top ENNReal.ofReal_lt_top
  have hI (n : ℕ) : (∫⁻ x, H n x ∂μ) ≤ C * R ^ n := by
    dsimp only [H]
    rw [lintegral_indicator_const (hU n)]
    calc
      _ ≤ W n * (D * ENNReal.ofReal ((dyadicRadius n) ^ α)) :=
        mul_le_mul_of_nonneg_left (hsmall n) bot_le
      _ = C * R ^ n := by
        have h₁ : 0 ≤ (dyadicRadius (n + 1)) ^ (-β) :=
          Real.rpow_nonneg (dyadicRadius_pos _).le _
        have h₂ : 0 ≤ (1 / 2 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
        dsimp only [W, C, R]
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
        calc
          _ = D * (ENNReal.ofReal ((dyadicRadius (n + 1)) ^ (-β)) *
              ENNReal.ofReal ((dyadicRadius n) ^ α)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.ofReal_mul h₁, dyadic_weight_growth,
              ENNReal.ofReal_mul h₂]
            rw [mul_assoc]
  have htail : (∑' n, ∫⁻ x, H n x ∂μ) ≤ C * (1 - R)⁻¹ := by
    exact (ENNReal.tsum_le_tsum hI).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric])
  have hAtop : μ univ + C * (1 - R)⁻¹ < ⊤ := by
    have hgeom : (1 - R)⁻¹ < ⊤ := by
      rw [← ENNReal.tsum_geometric]
      exact tsum_geometric_lt_top.mpr hR
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, ENNReal.mul_lt_top hC hgeom⟩
  refine ⟨(lintegral_mono_ae hpw).trans ?_, hAtop⟩
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_tsum (fun n => (hH n).aemeasurable), one_mul]
  exact add_le_add_right htail _

end Kolmogorov.PointToSet
