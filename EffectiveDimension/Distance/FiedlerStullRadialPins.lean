/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullRadialCounterexample
import EffectiveDimension.Distance.FiedlerStullTheorem37

/-!
# The pin quantifiers in Fiedler–Stull, Theorem 37

On p. 28 of arXiv:2309.11701v1, only the absolute-continuity clause excludes
`G`. We distinguish the two clauses, using the radial projection on its natural
domain (the plane minus the pin).
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

/-- Fiedler–Stull, Theorem 37: the printed conjunction fails for a compact
Borel target carrying a single probability of finite energy at *all* the
required exponents. Even allowing a fresh choice of measure on this target
in the conclusion cannot make the two printed pin quantifiers hold. -/
theorem fs2309_theorem37_no_exceptional_set :
    ∃ Y : Set PlanePoint, IsCompact Y ∧ MeasurableSet Y ∧ 1 < (dimH Y).toReal ∧
      (∃ ν : Measure PlanePoint, IsProbabilityMeasure ν ∧ ν Yᶜ = 0 ∧
        ∀ d : ℝ, 1 < d → d < (dimH Y).toReal → rieszEnergy ν d < ⊤) ∧
      ∀ μ : Measure PlanePoint, μ Yᶜ = 0 →
        ¬ ∃ G : Set PlanePoint, MeasurableSet G ∧
          dimH G ≤ ENNReal.ofReal (2 - (dimH Y).toReal) ∧
          (∀ x ∉ μ.support,
            0 < Measure.hausdorffMeasure 1 (pinnedRadialDirection x '' (Y \ {x}))) ∧
          ∀ x ∉ G, (μ.restrict {x}ᶜ).map (pinnedRadialDirection x) ≪ planarArcLength := by
  obtain ⟨hcompact, hBorel, hdim, ν, hprob, _, _, hν, henergy, _, hnull⟩ :=
    fs2309_theorem37_counterexample
  refine ⟨fs2309RadialCantorSector, hcompact, hBorel, ?_, ⟨ν, hprob, hν, henergy⟩, ?_⟩
  · rw [hdim, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3/2)]
    norm_num
  · intro μ hμ
    rintro ⟨_, _, _, hpos, _⟩
    have hsupp : μ.support ⊆ fs2309RadialCantorSector :=
      Measure.support_subset_of_isClosed hcompact.isClosed (mem_ae_iff.mpr hμ)
    have hexterior : (0 : PlanePoint) ∉ μ.support := by
      intro hz
      have h : (1 : ℝ) ≤ 0 := (hsupp hz).1
      norm_num at h
    exact (hpos 0 hexterior).ne' (measure_mono_null (image_mono fun _ hy => hy.1) hnull)

/-- The absolute-continuity clause of Fiedler–Stull, Theorem 37 holds as
printed, even at pins in the support outside `G`. Here the measure being
projected is explicitly restricted to the domain of the radial projection. -/
theorem fs2309_theorem37_absoluteContinuity
    (Y : Set PlanePoint) (hs : 1 < (dimH Y).toReal)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hY : μ Yᶜ = 0)
    (henergy : ∀ d : ℝ, 1 < d → d < (dimH Y).toReal → rieszEnergy μ d < ⊤) :
    ∃ G : Set PlanePoint, MeasurableSet G ∧ dimH G ≤ ENNReal.ofReal (2 - (dimH Y).toReal) ∧
      ∀ x ∉ G, (μ.restrict {x}ᶜ).map (pinnedRadialDirection x) ≪ planarArcLength := by
  obtain ⟨G, hBorel, hdim, hgood⟩ := fiedlerStullTheorem37 Y hs μ hμ hY henergy
  obtain ⟨d, hd, hds⟩ := exists_between hs
  refine ⟨G, hBorel, hdim, ?_⟩
  intro x hx
  have hfull : ∀ᵐ y ∂μ, y ∈ ({x} : Set PlanePoint)ᶜ := by
    apply mem_ae_iff.mpr
    change μ (({x} : Set PlanePoint)ᶜ)ᶜ = 0
    rw [compl_compl]
    exact singleton_null_of_rieszEnergy_finite (zero_lt_one.trans hd) (henergy d hd hds) x
  rw [Measure.restrict_eq_self_of_ae_mem hfull]
  exact (hgood x hx).1

end Kolmogorov.PointToSet
