/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneCounterexample
import EffectiveDimension.Hyperspace.RadiusPackingMeasure
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-!
# Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i), repaired with specified-radius packings

Theorem 4.2(i) is false as printed (`lutzLutzMayordomo_theorem42i_printed_false`): on the
factorial product the actual-diameter packing dimension of the power gauge is zero while every
oracle has a point of strong point dimension at least one. Its radius-specified form holds for the
power gauge family `θ_s(r) = r^s` in every metric space with a presentation:

  there is an oracle `A` with `sup_{x ∈ E} Dim^{θ,A}(x) ≤ dim_P^{θ,SR}(E)`,

where `dim_P^{θ,SR}` is the specified-radius packing dimension of `radiusPackingDimension`
(packings by decorated pairs `(z, R)`, cutoff `R ≤ δ`, cost `(2R)^s`).

The proof combines the classical packing point-to-set principle for the specified-radius
convention (`packingAchievingOracle`) with the comparison of the information masses
`2^{K_δ(x)} δ^s` with the normalised complexity `K_δ(x) / log₂(1/δ)`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X]

/-- A normalised complexity below `s'` makes the power information mass at exponent `s` at most
`δ^(s - s')`. Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i), Section 3. -/
theorem power_mass_le_of_normalized_lt {δ s s' : ℝ} {K : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs' : 0 ≤ s')
    (hK : (K : ℝ≥0∞) / ENNReal.ofReal (-Real.logb 2 δ) < ENNReal.ofReal s') :
    (2 : ℝ≥0∞) ^ K * (ENNReal.ofReal δ) ^ s ≤ ENNReal.ofReal (δ ^ (s - s')) := by
  have hL : 0 < -Real.logb 2 δ := neg_pos.mpr (Real.logb_neg (by norm_num) hδ0 hδ1)
  have h1 : (K : ℝ) < s' * (-Real.logb 2 δ) := by
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hL).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_natCast] at hK
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hK).1
  have h2 : (2 : ℝ) ^ (K : ℝ) ≤ δ ^ (-s') :=
    calc (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ (s' * (-Real.logb 2 δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      _ = ((2 : ℝ) ^ (-Real.logb 2 δ)) ^ s' := by
          rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = (δ⁻¹) ^ s' := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hδ0]
      _ = δ ^ (-s') := by rw [Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le]
  have e1 : (2 : ℝ≥0∞) ^ K = ENNReal.ofReal ((2 : ℝ) ^ K) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  have e2 : (ENNReal.ofReal δ) ^ s = ENNReal.ofReal (δ ^ s) :=
    ENNReal.ofReal_rpow_of_pos hδ0
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (2 : ℝ) ^ K = (2 : ℝ) ^ (K : ℝ) := (Real.rpow_natCast 2 K).symm
  rw [h3, show s - s' = -s' + s by ring, Real.rpow_add hδ0]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hδ0.le s)

/-- The upper gauged point dimension at the power gauge is at most the upper static point
dimension. Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i), Section 3. -/
theorem gaugedStrongPointDimension_powerGauge_le_static (P : Presentation X) (A : Set ℕ)
    (x : X) :
    gaugedStrongPointDimension P powerGauge A x ≤ (staticPointDimensions P A x).2 := by
  refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
  by_cases htop : u = ⊤
  · simp [htop]
  obtain ⟨s', hs'0, hs'1, hs'2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hu
  have hut : s' < u.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hs'0 htop).mp hs'2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (s' + u.toReal) / 2 := ⟨_, rfl⟩
  have hss' : s' < s := by rw [hs]; linarith
  have hs0 : 0 < s := by rw [hs]; linarith
  have hsu : s < u.toReal := by rw [hs]; linarith
  let si : PositiveGaugeIndex := ⟨s, hs0⟩
  have hev := eventually_lt_of_limsup_lt hs'1
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ ^ (s - s'))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ ^ (s - s')) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := (Real.continuousAt_rpow_const (0 : ℝ) (s - s') (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h1
  have hmass : Tendsto (gaugedPointMass P powerGauge A x si) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with δ h1 h2 h3
    exact power_mass_le_of_normalized_lt h2 h3 hs'0 h1
  have hzero : limsup (gaugedPointMass P powerGauge A x si) (𝓝[>] (0 : ℝ)) = 0 :=
    hmass.limsup_eq
  calc gaugedStrongPointDimension P powerGauge A x ≤ ENNReal.ofReal si.1 :=
        iInf_le_of_le si (iInf_le _ hzero)
    _ ≤ u := by
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hsu.le

/-- The specified-radius packing dimension of the power gauge is at least the classical
specified-radius packing dimension (the classical index set also allows the exponent zero).
Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i), specified-radius convention. -/
theorem metricPackingDimension_le_radiusPackingDimension (Z : Set X) :
    metricPackingDimension Z ≤ radiusPackingDimension powerGauge Z :=
  le_iInf fun s => le_iInf fun hs =>
    iInf_le_of_le s.1 (iInf_le_of_le s.2.le (iInf_le_of_le hs le_rfl))

/-- **Lutz–Lutz–Mayordomo (2023), Theorem 4.2(i), repaired.** For the power gauge family and
every set `E` of a metric space with a presentation there is an oracle `A` whose strong point
dimension supremum over `E` is at most the specified-radius packing dimension of `E`. The printed
actual-diameter statement is false (`lutzLutzMayordomo_theorem42i_printed_false`). -/
theorem lutzLutzMayordomo_theorem42i_powerGauge_radiusPacking (P : Presentation X) (E : Set X) :
    ∃ A : Set ℕ, (⨆ x ∈ E, gaugedStrongPointDimension P powerGauge A x) ≤
      radiusPackingDimension powerGauge E := by
  obtain ⟨A, hA⟩ := packingAchievingOracle P E
  exact ⟨A, (iSup₂_mono fun x _ => gaugedStrongPointDimension_powerGauge_le_static P A x).trans
    (hA.trans (metricPackingDimension_le_radiusPackingDimension E))⟩

/-- On the factorial product the specified-radius packing dimension of the power gauge is at
least one, while the actual-diameter packing dimension is zero: the repaired Theorem 4.2(i)
is consistent with the counterexample to the printed statement. -/
theorem factorialProduct_one_le_radiusPackingDimension :
    1 ≤ radiusPackingDimension powerGauge (Set.univ : Set FactorialProduct) := by
  obtain ⟨P⟩ := factorialProduct_nonempty_presentation
  obtain ⟨A, hA⟩ := lutzLutzMayordomo_theorem42i_powerGauge_radiusPacking P
    (Set.univ : Set FactorialProduct)
  obtain ⟨x, hx⟩ := exists_factorial_point_strongDimension_ge_one P A
  exact hx.trans ((le_iSup₂_of_le x (Set.mem_univ x) le_rfl).trans hA)

end Kolmogorov.PointToSet
