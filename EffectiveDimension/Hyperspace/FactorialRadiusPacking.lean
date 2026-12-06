/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem52RadiusPacking
import EffectiveDimension.Hyperspace.JumpGaugeHypotheses
import EffectiveDimension.Hyperspace.FactorialMinkowskiExact
import EffectiveDimension.Hyperspace.FactorialJumpPackingZero

/-!
# The factorial counterexample and the specified-radius repair

Lutz, Lutz and Mayordomo (2023), Theorem 5.2. On the compact factorial ultrametric product
`X` with the power-jump gauge family `ψ_s(r) = 2^(-r^(-s))`, the actual-diameter jump packing
dimension of `𝒦(X)` is zero while its jump upper Minkowski dimension is one
(`factorialHyperspace_jumpGauge_hypotheses_and_failure`). With specified-radius packings the
two dimensions agree: `dim_P^{ψ,SR} 𝒦(X) = 1`, as predicted by the repaired theorem
`lutzLutzMayordomo_theorem52_radiusPacking`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal

noncomputable section

/-- The power-jump family is the jump of the power gauge family at positive radii.
Lutz–Lutz–Mayordomo (2023), equation (2.1). -/
theorem isJumpOf_powerGauge_jumpGaugeFamily : IsJumpOf powerGauge jumpGaugeFamily := by
  intro s r hr
  have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [jumpGaugeFamily_weight_eq s _ ENNReal.ofReal_lt_top,
    jumpPowerWeight_of_pos_finite s.1 _ hne htop, ENNReal.toReal_ofReal hr.le]
  have hpow : ((powerGauge.gaugeAt s).weight (ENNReal.ofReal r)).toReal = r ^ s.1 := by
    change ((ENNReal.ofReal r) ^ s.1).toReal = r ^ s.1
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le]
  rw [hpow, Real.rpow_neg hr.le]
  congr 2
  ring

/-- The power-jump family satisfies the cross-parameter scale condition with constant one.
Lutz–Lutz–Mayordomo (2023), equation (1.7). -/
theorem jumpGaugeFamily_gaugeCrossScale : GaugeCrossScale jumpGaugeFamily := by
  intro s t hst
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [jumpPowerWeight_two_mul_eventually_le s t hst] with r h
  rw [jumpGaugeFamily_weight_eq t _ ENNReal.ofReal_lt_top,
    jumpGaugeFamily_weight_eq s _ ENNReal.ofReal_lt_top]
  simpa using h

/-- The upper Minkowski dimension of the power-jump family is the concrete jump upper
Minkowski dimension. Lutz–Lutz–Mayordomo (2023), Theorem 5.2. -/
theorem gaugedUpperMinkowskiDimension_jumpGaugeFamily {Y : Type*} [MetricSpace Y] (S : Set Y) :
    gaugedUpperMinkowskiDimension jumpGaugeFamily S = jumpUpperMinkowskiDimension S := by
  have key : ∀ s : PositiveGaugeIndex,
      limsup (fun r : ℝ => openBallCoveringNumber S r *
          (jumpGaugeFamily.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) =
        limsup (fun r : ℝ => openBallCoveringNumber S r *
          jumpPowerWeight s.1 (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) := by
    intro s
    exact limsup_congr (Eventually.of_forall fun r => by
      rw [jumpGaugeFamily_weight_eq s _ ENNReal.ofReal_lt_top])
  apply le_antisymm
  · unfold jumpUpperMinkowskiDimension
    refine le_iInf fun s => le_iInf fun hs => le_iInf fun hz => ?_
    have h := gaugedUpperMinkowskiDimension_le_of_limsup_eq_zero jumpGaugeFamily S ⟨s, hs⟩
      ((key ⟨s, hs⟩).trans hz)
    exact h
  · unfold gaugedUpperMinkowskiDimension gaugedCoverCriticalIndex
    refine le_iInf fun s => le_iInf fun hz => ?_
    have hz' : limsup (fun r : ℝ => openBallCoveringNumber S r *
        jumpPowerWeight s.1 (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) = 0 := (key s).symm.trans hz
    exact iInf_le_of_le s.1 (iInf_le_of_le s.2 (iInf_le_of_le hz' le_rfl))

/-- **The factorial counterexample, repaired.** On the compact factorial ultrametric product,
the actual-diameter jump packing dimension of the hyperspace is zero, the jump upper Minkowski
dimension is one, and the specified-radius jump packing dimension equals one: the specified-radius
convention removes the discrepancy of Lutz–Lutz–Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_radiusPackingDimension_eq_one :
    jumpActualDiameterPackingDimension (Set.univ : Set FactorialHyperspace) = 0 ∧
      jumpUpperMinkowskiDimension (Set.univ : Set FactorialHyperspace) = 1 ∧
      radiusPackingDimension jumpGaugeFamily (Set.univ : Set FactorialHyperspace) = 1 := by
  refine ⟨factorialHyperspace_jumpPackingDimension_eq_zero,
    factorialHyperspace_jumpUpperMinkowskiDimension_eq_one, ?_⟩
  have hne : (Set.univ : Set FactorialProduct).Nonempty := ⟨factorialZero, Set.mem_univ _⟩
  have h := (lutzLutzMayordomo_theorem52_radiusPacking isJumpOf_powerGauge_jumpGaugeFamily
    jumpGaugeFamily_hasPrecisionFamily jumpGaugeFamily_gaugeCrossScale isCompact_univ hne).1
  have hset : hyperspaceOver (Set.univ : Set FactorialProduct) = Set.univ := by
    ext K
    simp [hyperspaceOver]
  rw [hset] at h
  rw [h, gaugedUpperMinkowskiDimension_jumpGaugeFamily]
  exact factorialHyperspace_jumpUpperMinkowskiDimension_eq_one

end

end Kolmogorov.PointToSet
