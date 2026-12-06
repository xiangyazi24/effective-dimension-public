/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OSWThinLines

/-!
# Thin tubes with a positive exponent

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Corollary 2.21 with *some* positive exponent in place of every
`σ < s`. This is what Csörnyei–Stull use: their good-pair lemma only needs the radial projection of a fibre to
have positive dimension.

The proof follows the case analysis of OSW's proof of Corollary 2.21, with Shmerkin's Theorem B.1 (OSW
Proposition 2.4) in place of Corollary 2.18:

* if `ν` charges a line `ℓ` and `μ` charges `ℓᶜ`, a direct geometric bound gives `s`-thin tubes;
* otherwise every line charged by `ν` carries all of `μ`; then `ν` charges at most one line `ℓ₀`, and the
  normalized restriction of `ν` to `ℓ₀ᶜ` (or `ν` itself) charges no line, so it puts uniformly small mass on
  thin tubes and Theorem B.1 applies. Theorem B.1 needs no separation of the supports and allows `μ` to live
  on a line, so OSW's Lemma 2.22 is not needed here.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- **Thin tubes with a positive exponent.** Under the hypotheses of `OSWThinTubesEstimate`, some exponent
`σ > 0` works. -/
def OSWThinTubesPositive : Prop :=
  ∀ (s : ℝ≥0) (μ ν : Measure PlanePoint) (Cμ Cν : ℝ),
    s ≤ 1 → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    HasCompactSupportSet μ → HasCompactSupportSet ν →
    FrostmanBallBound μ s Cμ → FrostmanBallBound ν s Cν →
    (∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1) →
    ∃ σ : ℝ, 0 < σ ∧ ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧
      0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ)

/-- The full estimate gives the positive one (with `σ = s/2`). -/
theorem OSWThinTubesEstimate.positive (h : OSWThinTubesEstimate) : OSWThinTubesPositive := by
  intro s μ ν Cμ Cν hs1 hμp hνp hμK hνK hμ hν hline
  have hs0 : (0 : ℝ) < s := hμ.exponent_pos
  obtain ⟨E, hE, hpos, C, hC, hb⟩ :=
    h s μ ν Cμ Cν hs1 hμp hνp hμK hνK hμ hν hline ((s : ℝ) / 2) (by positivity) (by linarith)
  exact ⟨(s : ℝ) / 2, by positivity, E, hE, hpos, C, hC, hb⟩

/-- **Orponen–Shmerkin–Wang, Corollary 2.21 with a positive exponent.** -/
theorem osw_thin_tubes_positive : OSWThinTubesPositive := by
  intro s μ ν Cμ Cν hs1 _ _ ⟨Kμ, hKμ, hμK⟩ ⟨Kν, hKν, hνK⟩ hμ hν hline
  have hs0 : (0 : ℝ) < s := hμ.exponent_pos
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  -- a common ball
  obtain ⟨R₀, hR₀⟩ := (hKμ.union hKν).isBounded.subset_closedBall (0 : PlanePoint)
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hball : Kμ ∪ Kν ⊆ closedBall (0 : PlanePoint) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hμR : μ (closedBall (0 : PlanePoint) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_left.trans hball)) hμK
  have hνR : ν (closedBall (0 : PlanePoint) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_right.trans hball)) hνK
  -- a target line with pins off it
  by_cases hA : ∃ L, IsPlaneAffineLine L ∧ 0 < ν L ∧ 0 < μ Lᶜ
  · obtain ⟨L, hL, hνL, hμL⟩ := hA
    obtain ⟨E, hE, hpos, C', hC', hb⟩ := thin_of_line_mass hν hR hμR hνR hL hνL hμL
    exact ⟨s, hs0, E, hE, hpos, C', hC', hb⟩
  push Not at hA
  have hatom : ∀ x, μ {x} = 0 := hμ.measure_singleton_eq_zero
  -- the set to remove from the targets
  obtain ⟨Z, hZm, hZpos, hZline⟩ : ∃ Z : Set PlanePoint, MeasurableSet Z ∧ 0 < ν Zᶜ ∧
      ∀ L, IsPlaneAffineLine L → ν (L ∩ Zᶜ) = 0 := by
    by_cases hB : ∃ L, IsPlaneAffineLine L ∧ 0 < ν L
    · obtain ⟨L₀, hL₀, hνL₀⟩ := hB
      have hμL₀c : μ L₀ᶜ = 0 := le_antisymm (hA L₀ hL₀ hνL₀) zero_le
      have hμL₀ : μ L₀ = 1 := (prob_compl_eq_zero_iff hL₀.measurableSet).1 hμL₀c
      have hνL₀1 : ν L₀ < 1 := by have := hline L₀ hL₀; rwa [hμL₀, one_mul] at this
      refine ⟨L₀, hL₀.measurableSet, ?_, fun L hL => ?_⟩
      · rw [prob_compl_eq_one_sub hL₀.measurableSet]; exact tsub_pos_of_lt hνL₀1
      · by_contra hne
        have hpos : 0 < ν (L ∩ L₀ᶜ) := pos_iff_ne_zero.2 hne
        have hνL : 0 < ν L := hpos.trans_le (measure_mono inter_subset_left)
        have hμLc : μ Lᶜ = 0 := le_antisymm (hA L hL hνL) zero_le
        have hμinter : 0 < μ (L₀ ∩ L) := by
          rw [measure_inter_conull hμLc, hμL₀]; exact one_pos
        have hsub := hL₀.subset_of_measure_inter_pos hatom hL hμinter
        have hempty : L ∩ L₀ᶜ = ∅ := by
          ext z; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
            not_not]; exact fun hz => hsub hz
        rw [hempty, measure_empty] at hpos; exact lt_irrefl _ hpos
    · push Not at hB
      refine ⟨∅, MeasurableSet.empty, by simp, fun L hL => ?_⟩
      rw [compl_empty, inter_univ]; exact le_antisymm (hB L hL) zero_le
  -- the normalized restriction
  set c := ν Zᶜ with hcdef
  have hc0 : c ≠ 0 := hZpos.ne'
  have hctop : c ≠ ⊤ := measure_ne_top _ _
  have hc1 : c ≤ 1 := prob_le_one
  set ν' : Measure PlanePoint := c⁻¹ • ν.restrict Zᶜ with hν'def
  have hν'apply : ∀ A, ν' A = c⁻¹ * ν (A ∩ Zᶜ) := fun A => by
    rw [hν'def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hZm.compl]
  have hν'back : ∀ A, ν (A ∩ Zᶜ) = c * ν' A := fun A => by
    rw [hν'apply, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  have : IsProbabilityMeasure ν' :=
    ⟨by rw [hν'apply, univ_inter]; exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hν'F : FrostmanBallBound ν' s (Cν / c.toReal) := by
    refine ⟨hν.exponent_pos, div_pos hν.constant_pos hcpos, fun z r hr => ?_⟩
    rw [hν'apply]
    calc c⁻¹ * ν (ball z r ∩ Zᶜ) ≤ c⁻¹ * ENNReal.ofReal (Cν * r ^ (s : ℝ)) := by
          gcongr; exact (measure_mono inter_subset_left).trans (hν.bound z r hr)
      _ = ENNReal.ofReal (Cν / c.toReal * r ^ (s : ℝ)) := by
          rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hcpos, ENNReal.ofReal_toReal hctop,
            div_eq_mul_inv, mul_comm]
  have hν'K : ν' Kνᶜ = 0 := by rw [hν'apply]; exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left hνK)
  have hν'line : ∀ L, IsPlaneAffineLine L → ν' L = 0 := fun L hL => by
    rw [hν'apply, hZline L hL, mul_zero]
  have hν'R : ν' (closedBall (0 : PlanePoint) R)ᶜ = 0 := by
    rw [hν'apply]; exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left hνR)
  -- Theorem B.1
  obtain ⟨c₀, β, hc₀, hβ, -, hB1⟩ := shm_thm_B1_ball (α := s) (κ := s) hs0 hs0 hs1' hs1'
  obtain ⟨δt, hδt, htube⟩ := exists_tube_mass_le hKν hν'K hν'line
    (ε := ENNReal.ofReal (c₀ * (1 / 2))) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨G, hG, hGm, K, hK, hGb⟩ := hB1 μ ν' hμ hν'F 0 R hR hμR hν'R (1 / 2) (by norm_num)
    (by norm_num) δt hδt htube
  have hEm : MeasurableSet (G ∩ univ ×ˢ Zᶜ) := hG.inter (MeasurableSet.univ.prod hZm.compl)
  refine ⟨β, hβ, G ∩ univ ×ˢ Zᶜ, hEm, ?_, K, hK, ?_⟩
  · have hfib : ∀ x, Prod.mk x ⁻¹' (G ∩ univ ×ˢ Zᶜ) = Prod.mk x ⁻¹' G ∩ Zᶜ := fun x => by
      rw [preimage_inter, mk_preimage_prod_right (mem_univ x)]
    have h1 : μ.prod ν' G = c⁻¹ * μ.prod ν (G ∩ univ ×ˢ Zᶜ) := by
      rw [Measure.prod_apply hG, Measure.prod_apply hEm, ← lintegral_const_mul _
        (measurable_measure_prodMk_left hEm)]
      refine lintegral_congr fun x => ?_
      rw [hν'apply, hfib]
    by_contra hz
    rw [not_lt, nonpos_iff_eq_zero] at hz
    rw [h1, hz, mul_zero] at hGm
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
    exact absurd hGm (not_le.2 this)
  · intro x e he r hr
    rw [preimage_inter, mk_preimage_prod_right (mem_univ x),
      show Prod.mk x ⁻¹' G ∩ Zᶜ ∩ pinLineTube x e r = (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ∩ Zᶜ by
        ext y; simp only [mem_inter_iff]; tauto,
      hν'back]
    calc c * ν' (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ 1 * ENNReal.ofReal (K * r ^ β) :=
          mul_le_mul' hc1 (hGb x e he r hr)
      _ = ENNReal.ofReal (K * r ^ β) := one_mul _

end Kolmogorov.PointToSet
