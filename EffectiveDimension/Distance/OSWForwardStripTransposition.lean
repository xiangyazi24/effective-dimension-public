/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWReverseBootstrap
import EffectiveDimension.Distance.RadialTubeTransposition

/-! Transpose the measurable reverse strip bootstrap into forward thin tubes. -/
namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- A Borel reverse relation is stored with its pin in the first coordinate;
the angular-energy transposition expects that pin in its second coordinate.
The swap preserves the product mass exactly. -/
theorem osw_swap_reverse_strip_bound
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (T : Set (PlanePoint × PlanePoint)) (hT : MeasurableSet T)
    (hstrip : OSWRelationStripBound μ α T) :
    let S := Prod.swap ⁻¹' T
    MeasurableSet S ∧ (μ.prod ν) S = (ν.prod μ) T ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧
        ∀ y e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
          (μ.restrict ((fun x => (x,y)) ⁻¹' S)) (pinLineTube y e r) ≤
            K * (ENNReal.ofReal r)^α := by
  obtain ⟨C,hC,htube⟩ := hstrip
  refine ⟨measurable_swap hT, ?_, ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  · rw [← Measure.prod_swap (μ := μ) (ν := ν), Measure.map_apply measurable_swap hT]
  · intro y e he r hr
    let F : Set PlanePoint := {x | (y,x) ∈ T}
    have hF : MeasurableSet F := (measurable_const.prodMk measurable_id) hT
    change (μ.restrict F) (pinLineTube y e r) ≤ _
    rw [Measure.restrict_apply' hF, inter_comm, ENNReal.ofReal_rpow_of_pos hr,
      ← ENNReal.ofReal_mul hC.le]
    exact htube y e he r hr

/-- Conditional forward endpoint in the high-pin/low-target range.
The only strip-improvement input is the measurable one-step reverse
construction; no forward thin-tube property is assumed. -/
theorem exists_osw_forward_relation_of_reverse_step
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ≥0} {Cμ Cν R β L g : ℝ}
    (hμ : FrostmanBallBound μ p Cμ) (hν : FrostmanBallBound ν q Cν)
    (hp : 1 < p) (hpq : (p : ℝ) + (q : ℝ) ≤ 2)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hβ : 0 < β) (hβq : β < (q : ℝ)) (hL : 0 < L) (hg : 0 < g)
    (X Y : Set PlanePoint) (hY : MeasurableSet Y)
    (hsX : μ Xᶜ = 0) (hsY : ν Yᶜ = 0)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, g ≤ dist y x ∧ dist y x ≤ L)
    (E : Set (PlanePoint × PlanePoint)) (hE : MeasurableSet E) (hEXY : E ⊆ X ×ˢ Y)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) E)
    (hstep : let G := Prod.swap ⁻¹' E
      ∀ s t : ℝ, (p : ℝ) - 1 ≤ s → t ≤ (q : ℝ) + ((p : ℝ) - 1) / 2 →
        0 < t - s → t - s ≤ ((p : ℝ) - 1) / 32 →
        ∀ S ⊆ G, MeasurableSet S → OSWRelationStripBound μ s S →
          ∀ loss : ℝ, 0 < loss →
            ∃ T ⊆ S, MeasurableSet T ∧ OSWRelationStripBound μ t T ∧
              (ν.prod μ).real S - loss ≤ (ν.prod μ).real T) :
    ∃ (F : Set (PlanePoint × PlanePoint)) (K : ℝ≥0∞),
      MeasurableSet F ∧ F ⊆ E ∧ m < (μ.prod ν) F ∧ K < ⊤ ∧
      ∀ x ∈ X, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' F)) (pinLineTube x e r) ≤ K * (ENNReal.ofReal r)^β := by
  let G := Prod.swap ⁻¹' E
  have hG : MeasurableSet G := measurable_swap hE
  have hMass : (ν.prod μ) G = (μ.prod ν) E := by
    rw [← Measure.prod_swap (μ := ν) (ν := μ), Measure.map_apply measurable_swap hE]
  have hm' : m ≠ ⊤ := (hm.trans_le le_top).ne
  have hq : 0 < (q : ℝ) := hβ.trans hβq
  have hth : m.toReal < (ν.prod μ).real G := by
    change m.toReal < ((ν.prod μ) G).toReal
    rw [hMass]
    exact (ENNReal.toReal_lt_toReal hm' (measure_ne_top _ _)).mpr hm
  obtain ⟨hqα, T, hTG, hT, hstrip, hTm⟩ :=
    exists_osw_reverse_relation ν μ hμ hp hq hpq hR hsupp G hG hth hstep
  let S := Prod.swap ⁻¹' T
  obtain ⟨hS, hST, K, hK, hrev⟩ := osw_swap_reverse_strip_bound μ ν T hT hstrip
  have hSE : S ⊆ E := by
    intro z hz
    have h := hTG hz
    simpa only [G, Set.mem_preimage, Prod.swap_swap] using h
  have hSm : m < (μ.prod ν) S := by
    rw [hST]
    exact (ENNReal.toReal_lt_toReal hm' (measure_ne_top _ _)).mp hTm
  obtain ⟨F,K',hF,hFS,hFm,hK',hTube⟩ :=
    exists_forwardThinTubes_of_reverseThinTubes hν hβ (hβq.trans hqα) hβq
      hL hg X Y hY hsX hsY hgap S hS (hSE.trans hEXY) hSm hK
      (fun y _ e he r hr => hrev y e he r hr)
  exact ⟨F,K',hF,hFS.trans hSE,hFm,hK',hTube⟩

end Kolmogorov.PointToSet
