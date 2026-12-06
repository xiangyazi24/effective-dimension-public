/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.RadiusPackingUpperMinkowski
import EffectiveDimension.Hyperspace.RadiusPackingBaire
import EffectiveDimension.Hyperspace.AnchoredHyperspaceFullness
import EffectiveDimension.Hyperspace.HyperspaceGaugedMinkowski

/-!
# Lutz–Lutz–Mayordomo, Theorem 5.2 with specified-radius packings

Theorem 5.2 of Lutz, Lutz and Mayordomo (2023) is false when packing balls are cut off and
weighted by their actual diameters (`factorialHyperspace_jumpGauge_hypotheses_and_failure`).
With packings by decorated centre/radius pairs (cutoff `R ≤ δ`, cost `g(2R)`; see
`radiusPackingDimension`) the equality holds, and both sides equal the upper Minkowski
exponent of the base set:

  `dim_P^{ψ,SR} 𝒦(E) = dim̄_M^ψ 𝒦(E) = dim̄_M^φ E`

for nonempty compact `E` and the jump `ψ` of a gauge family `φ`, provided `ψ` has a precision
family and satisfies `ψ_t(2r) = O(ψ_s(r))` for `s < t`. The growth condition
`ψ_s(r) = O(1/log log(1/r))` of the printed statement is not used.

The proof follows the classical route: precision shells for the upper bound
(`radiusPackingDimension_le_gaugedUpperMinkowskiDimension`), finite maximal nets and Baire
category for the lower bound (`le_radiusPackingDimension_of_locally_full`), and a
delete-and-replace construction in the anchored hyperspace at a locally full point
(`ofReal_le_gaugedUpperMinkowskiDimension_anchored`).
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- **Lutz–Lutz–Mayordomo (2023), Theorem 5.2, specified-radius form.** Let `Ψ` be the jump of
a gauge family `φ`, with a precision family and the cross-parameter scale condition
`Ψ_t(2r) = O(Ψ_s(r))`. For every nonempty compact `E` in a metric space, the specified-radius
packing dimension of the hyperspace `𝒦(E)` equals its upper `Ψ`-Minkowski dimension, which
equals the upper `φ`-Minkowski dimension of `E`. -/
theorem lutzLutzMayordomo_theorem52_radiusPacking {φ Ψ : GaugeFamily} (hJ : IsJumpOf φ Ψ)
    (hprec : HasPrecisionFamily Ψ) (hcross : GaugeCrossScale Ψ)
    {E : Set X} (hE : IsCompact E) (hne : E.Nonempty) :
    radiusPackingDimension Ψ (hyperspaceOver E) =
        gaugedUpperMinkowskiDimension Ψ (hyperspaceOver E) ∧
      gaugedUpperMinkowskiDimension Ψ (hyperspaceOver E) = gaugedUpperMinkowskiDimension φ E := by
  have hcφ : GaugeCrossScale φ := gaugeCrossScale_of_jump hJ hcross
  have hmink : gaugedUpperMinkowskiDimension Ψ (hyperspaceOver E) =
      gaugedUpperMinkowskiDimension φ E := by
    rw [gaugedUpperMinkowskiDimension_eq_gaugedJumpUpperMinkowskiDimension hJ]
    exact (gaugedHyperspaceMinkowskiDimensions φ hcφ E).1
  have hup := radiusPackingDimension_le_gaugedUpperMinkowskiDimension Ψ hprec hcross
    (hyperspaceOver E)
  have hφ8 : ∀ u t : PositiveGaugeIndex, u.1 < t.1 → ∀ c : ℝ≥0, 0 < c →
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (φ.gaugeAt t).weight (ENNReal.ofReal (8 * r)) ≤
        (c : ℝ≥0∞) * (φ.gaugeAt u).weight (ENNReal.ofReal r) := by
    intro u t hut c hc
    have h := eventually_weight_le_mul_of_gaugeCrossScale φ hcφ 3 u t hut c hc
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using h
  have hlow : gaugedUpperMinkowskiDimension φ E ≤ radiusPackingDimension Ψ (hyperspaceOver E) := by
    obtain ⟨x, hxE, hxloc⟩ := lutzLutzMayordomo_exists_local_full_upperMinkowski φ E hE hne
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨b, -, hcb, hbd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    refine hcb.trans_le ?_
    have hY := isCompact_anchoredHyperspace hE x
    have hYne : (anchoredHyperspace E x).Nonempty :=
      ⟨⟨⟨{x}, isCompact_singleton⟩, Set.singleton_nonempty x⟩,
        mem_anchoredHyperspace.mpr ⟨Set.singleton_subset_iff.mpr hxE, Set.mem_singleton x⟩⟩
    refine (le_radiusPackingDimension_of_locally_full Ψ hcross hY hYne ?_).trans
      (radiusPackingDimension_mono Ψ (anchoredHyperspace_subset E x))
    intro U hU hUne
    exact ofReal_le_gaugedUpperMinkowskiDimension_anchored hJ hφ8 hE hxE
      (fun a ha => (hxloc a ha).ge) hbd hU hUne
  refine ⟨le_antisymm hup ?_, hmink⟩
  rw [hmink]
  exact hlow

/-- **Lutz–Lutz–Mayordomo (2023), Theorem 5.2, specified-radius form, for the jump gauge.**
The hypotheses are those of the printed theorem on the jump `ψ = jumpGauge φ`: a precision
family and `ψ_t(2r) = O(ψ_s(r))`. The log-log growth hypothesis of the printed statement is
accepted and not used. -/
theorem lutzLutzMayordomo_theorem52_radiusPacking_jumpGauge (φ : GaugeFamily)
    (hprec : HasPrecisionFamily (jumpGauge φ)) (hcross : GaugeCrossScale (jumpGauge φ))
    (_hloglog : ∀ s : PositiveGaugeIndex, ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (((jumpGauge φ).gaugeAt s).weight (ENNReal.ofReal ρ)).toReal ≤
        C / Real.log (Real.log ρ⁻¹))
    {E : Set X} (hE : IsCompact E) (hne : E.Nonempty) :
    radiusPackingDimension (jumpGauge φ) (hyperspaceOver E) =
        gaugedUpperMinkowskiDimension (jumpGauge φ) (hyperspaceOver E) ∧
      gaugedUpperMinkowskiDimension (jumpGauge φ) (hyperspaceOver E) =
        gaugedUpperMinkowskiDimension φ E :=
  lutzLutzMayordomo_theorem52_radiusPacking (isJumpOf_jumpGauge φ) hprec hcross hE hne

end Kolmogorov.PointToSet
