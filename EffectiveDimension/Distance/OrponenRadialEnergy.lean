/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenRadialTheorem
import EffectiveDimension.Distance.FrostmanEnergy

/-!
# Orponen's radial projection theorem, finite-energy form

Stull, *Pinned distance sets using effective dimension* (arXiv 2207.12501v2),
Theorem 32, citing T. Orponen, *On the dimension and smoothness of radial
projections*, Anal. PDE 12 (2019): for a finite Borel measure μ on the plane
with compact support and finite t-energy, 1 < t ≤ 2, there is a Borel set B
with dimH B ≤ 2 - t such that every radial projection of μ from a point
outside B ∪ spt μ is absolutely continuous with respect to arc length.

The proof reduces to the compactly supported Frostman form
`orponen_radial_exceptional_frostman`. With the potential
U(x) = ∫ |x - y|^(-t) dμ(y), the restriction of μ to {U ≤ M} is a Frostman
measure with constant (M + 1) 2^t, the union of the sets {U ≤ M} has full
μ-measure because U is μ-integrable, and the exceptional sets are joined
by countable stability of Hausdorff dimension.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The Riesz t-potential of a planar measure. -/
def rieszPotential (μ : Measure PlanePoint) (t : ℝ) (x : PlanePoint) : ℝ≥0∞ :=
  ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ

private theorem rieszKernel_measurable (t : ℝ) :
    Measurable (fun p : PlanePoint × PlanePoint =>
      (ENNReal.ofReal (dist p.1 p.2)) ^ (-t)) :=
  (ENNReal.measurable_ofReal.comp continuous_dist.measurable).pow_const _

theorem rieszPotential_measurable (μ : Measure PlanePoint) [SFinite μ] (t : ℝ) :
    Measurable (rieszPotential μ t) :=
  (rieszKernel_measurable t).lintegral_prod_right'

/-- The ball estimate behind the reduction: the mass of a ball of radius
ρ about y is at most U(y) ρ^t. -/
private theorem measure_ball_le_potential_mul (μ : Measure PlanePoint) {t : ℝ}
    (ht : 0 < t) (y : PlanePoint) (ρ : ℝ) :
    μ (Metric.ball y ρ) * (ENNReal.ofReal ρ) ^ (-t) ≤ rieszPotential μ t y := by
  unfold rieszPotential
  calc μ (Metric.ball y ρ) * (ENNReal.ofReal ρ) ^ (-t)
      = ∫⁻ _ in Metric.ball y ρ, (ENNReal.ofReal ρ) ^ (-t) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in Metric.ball y ρ, (ENNReal.ofReal (dist y z)) ^ (-t) ∂μ := by
        apply setLIntegral_mono' measurableSet_ball
        intro z hz
        have hd : dist y z < ρ := by
          rw [Metric.mem_ball, dist_comm] at hz
          exact hz
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hd.le) ht.le)
    _ ≤ ∫⁻ z, (ENNReal.ofReal (dist y z)) ^ (-t) ∂μ := setLIntegral_le_lintegral _ _

/-- The restriction of μ to a sublevel set of its potential is a Frostman
measure. -/
private theorem frostman_restrict_potential_le (μ : Measure PlanePoint) {t : ℝ≥0}
    (ht : 0 < (t : ℝ)) (M : ℕ) :
    FrostmanBallBound (μ.restrict {x | rieszPotential μ t x ≤ M}) t
      (((M : ℝ) + 1) * (2 : ℝ) ^ (t : ℝ)) := by
  refine ⟨by exact_mod_cast ht, by positivity, ?_⟩
  intro x r hr
  set S := {x | rieszPotential μ t x ≤ M}
  by_cases hne : (Metric.ball x r ∩ S).Nonempty
  · obtain ⟨y, hyb, hyS⟩ := hne
    have hsub : Metric.ball x r ⊆ Metric.ball y (2 * r) := by
      intro z hz
      rw [Metric.mem_ball] at hz hyb ⊢
      have := dist_triangle z x y
      rw [dist_comm x y] at this
      linarith
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hpot := measure_ball_le_potential_mul μ ht y (2 * r)
    have hyM : rieszPotential μ t y ≤ M := hyS
    set a := ENNReal.ofReal (2 * r)
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr h2r).ne'
    have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hball : μ (Metric.ball y (2 * r)) ≤ rieszPotential μ t y * a ^ (t : ℝ) := by
      rw [ENNReal.rpow_neg, ← div_eq_mul_inv,
        ENNReal.div_le_iff_le_mul (Or.inl (by
          exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hatop).ne')) (Or.inl (by
          exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hatop))] at hpot
      exact hpot
    have hat : a ^ (t : ℝ) = ENNReal.ofReal ((2 * r) ^ (t : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg h2r.le (by positivity)
    rw [Measure.restrict_apply measurableSet_ball]
    calc μ (Metric.ball x r ∩ S) ≤ μ (Metric.ball y (2 * r)) :=
          measure_mono (inter_subset_left.trans hsub)
      _ ≤ rieszPotential μ t y * a ^ (t : ℝ) := hball
      _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ (t : ℝ)) := by
          rw [hat]; gcongr
      _ = ENNReal.ofReal ((M : ℝ) * (2 * r) ^ (t : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((M : ℝ) + 1) * (2 : ℝ) ^ (t : ℝ) * r ^ (t : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc]
          have h1 : 0 ≤ (2 : ℝ) ^ (t : ℝ) * r ^ (t : ℝ) := by positivity
          nlinarith
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [Measure.restrict_apply measurableSet_ball, hne, measure_empty]
    exact bot_le

/-- **Orponen's radial projection theorem**, finite-energy form
(Stull, Theorem 32). For a finite Borel measure μ on the plane with compact
support and finite Riesz t-energy, 1 < t ≤ 2, there is a Borel set B with
dimH B ≤ 2 - t such that for every x outside B ∪ spt μ the radial projection
of μ from x is absolutely continuous with respect to arc length on the
unit circle. -/
theorem orponen_radial_exceptional_energy
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support) {t : ℝ≥0}
    (henergy : rieszEnergy μ t < ⊤) (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - (t : ℝ)) ∧
      ∀ x ∉ B ∪ μ.support, radialPushforward μ x ≪ planarArcLength := by
  have ht : 0 < (t : ℝ) := by linarith
  let S : ℕ → Set PlanePoint := fun M => {x | rieszPotential μ t x ≤ M}
  have hSmeas (M : ℕ) : MeasurableSet (S M) :=
    measurableSet_le (rieszPotential_measurable μ t) measurable_const
  have hsupp (M : ℕ) : (μ.restrict (S M)).support ⊆ μ.support :=
    Measure.support_mono Measure.restrict_le_self
  have hcpt (M : ℕ) : IsCompact (μ.restrict (S M)).support :=
    hcompact.of_isClosed_subset Measure.isClosed_support (hsupp M)
  have hexc (M : ℕ) := orponen_radial_exceptional_frostman (μ.restrict (S M)) (hcpt M)
    (frostman_restrict_potential_le μ ht M) ht₁ ht₂
  choose B hBmeas hBdim hBabs using hexc
  refine ⟨⋃ M, B M, MeasurableSet.iUnion hBmeas, ?_, ?_⟩
  · rw [dimH_iUnion]
    exact iSup_le hBdim
  · intro x hx
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
    obtain ⟨hxB, hxS⟩ := hx
    -- the potential is finite μ-almost everywhere
    have hfin : ∀ᵐ y ∂μ, rieszPotential μ t y < ⊤ := by
      apply ae_lt_top (rieszPotential_measurable μ t)
      simpa [rieszEnergy, rieszPotential] using henergy.ne
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [radialPushforward_apply hA]
    let P := pinnedRadialDirection x ⁻¹' A
    have hcover : P ⊆ (⋃ M, S M ∩ P) ∪ {y | ¬ rieszPotential μ t y < ⊤} := by
      intro y hy
      by_cases hy' : rieszPotential μ t y < ⊤
      · left
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hy'.ne
        exact mem_iUnion.mpr ⟨M, le_of_lt hM, hy⟩
      · right; exact hy'
    have hpiece (M : ℕ) : μ (S M ∩ P) = 0 := by
      have h := hBabs M x (by
        simp only [mem_union, not_or]
        exact ⟨hxB M, fun h => hxS (hsupp M h)⟩) hA0
      rw [radialPushforward_apply hA, Measure.restrict_apply'
        (hSmeas M)] at h
      simpa [inter_comm] using h
    have hnull : μ {y | ¬ rieszPotential μ t y < ⊤} = 0 := by
      rw [← ae_iff]; exact hfin
    apply le_antisymm _ bot_le
    calc μ P ≤ μ ((⋃ M, S M ∩ P) ∪ {y | ¬ rieszPotential μ t y < ⊤}) := measure_mono hcover
      _ ≤ μ (⋃ M, S M ∩ P) + μ {y | ¬ rieszPotential μ t y < ⊤} := measure_union_le _ _
      _ = 0 := by rw [measure_iUnion_null hpiece, hnull, add_zero]

end

end Kolmogorov.PointToSet
