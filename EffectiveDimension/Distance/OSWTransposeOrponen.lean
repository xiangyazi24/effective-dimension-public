/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialTubeTransposition
import EffectiveDimension.Distance.ReverseRadialAC

/-! # The high-pin thin-tube conclusion in the absolute continuity range -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The reversed Orponen exceptional-set theorem and thin-tube transposition
give every forward exponent below one and below the target Frostman exponent
when the two Frostman exponents sum to more than two and the pin exponent
exceeds one. The measures are supported on bounded separated sets with
compact pin support. The product relation can retain any prescribed strict
lower threshold of the full product mass. -/
theorem exists_forwardThinTubes_of_orponen_highPin
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) (hXY : Disjoint Y μ.support)
    (hcompact : IsCompact μ.support) {p q : ℝ≥0} {C D : ℝ}
    (hμ : FrostmanBallBound μ p C) (hν : FrostmanBallBound ν q D)
    (hp₁ : 1 < (p : ℝ)) (hp₂ : (p : ℝ) ≤ 2)
    (hpq : 2 - (p : ℝ) < (q : ℝ))
    {β L g : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hβq : β < (q : ℝ))
    (hL : 0 < L) (hg : 0 < g)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, g ≤ dist y x ∧ dist y x ≤ L)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) univ) :
    ∃ (G : Set (PlanePoint × PlanePoint)) (K : ℝ≥0∞),
      MeasurableSet G ∧ G ⊆ X ×ˢ Y ∧ m < (μ.prod ν) G ∧ K < ⊤ ∧
      ∀ x ∈ X, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K * (ENNReal.ofReal r)^β := by
  have hsep : ∀ y ∈ Y, ∀ x ∈ X, g ≤ dist x y := by
    intro y hy x hx
    rw [dist_comm]
    exact (hgap x hx y hy).1
  have hmrev : m < (ν.prod μ) univ := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap MeasurableSet.univ,
      preimage_univ]
    exact hm
  obtain ⟨K,hK,R,hR,hRsub,hRm,hrev⟩ :=
    reverseRadial_lineTube_of_orponen μ ν hX hY hμX hνY hXY hg hsep hcompact
      hμ hν hp₁ hp₂ hpq hmrev
  let S := Prod.swap ⁻¹' R
  have hS : MeasurableSet S := measurable_swap hR
  have hSsub : S ⊆ X ×ˢ Y := fun z hz => ⟨(hRsub hz).2,(hRsub hz).1⟩
  have hSm : m < (μ.prod ν) S := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hR] at hRm
    exact hRm
  obtain ⟨G,K',hG,hGs,hGm,hK',hf⟩ :=
    exists_forwardThinTubes_of_reverseThinTubes hν hβ hβ₁ hβq hL hg X Y hY hμX hνY
      hgap S hS hSsub hSm hK (by
        intro y hy e he r hr
        rw [ENNReal.rpow_one]
        exact hrev y hy e he r hr)
  exact ⟨G,K',hG,hGs.trans hSsub,hGm,hK',hf⟩

end Kolmogorov.PointToSet
