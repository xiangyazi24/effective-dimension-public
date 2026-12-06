/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanPointDimension
import EffectiveDimension.OuterMeasure.CutlerPackingLower
import EffectiveDimension.OuterMeasure.CutlerExponentThresholds
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import EffectiveDimension.Projections.ADRegularEuclidean

/-!
# Fiedler–Stull (2408.00889), §6.2: Ahlfors–David regular sets and Lemma 42

A compact set `E ⊆ ℝ²` is `(α, C)`-AD regular if
`C⁻¹ r^α ≤ H^α(E ∩ B(x, r)) ≤ C r^α` for `x ∈ E` and `0 < r < diam E` (the paper's (33), where
`x ∈ A` and `diam(A)` are typos for `E`).

For such `E` with `diam E > 0`, `H^α|_E` is a finite nonzero `α`-Frostman measure, and the lower
bound makes every upper local dimension at most `α`, so `dim_P E ≤ α`.

**Lemma 42** in the paper's logarithmic form (35) is the projection paper's Lemma 22
(`exists_adRegularOracle_n`), reached through `IsAhlforsDavidRegular.isADRegular`. Theorem 44 only
uses its consequence `dim^B x = Dim^B x = α` for `H^α`-almost every `x ∈ E` and every `B` above a
fixed oracle (`fiedlerStull2408Lemma42_dimensions`), proved here directly from the Frostman bound
and `dim_P E ≤ α`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- **AD regularity** (Fiedler–Stull, 2408.00889, (33)): `E` is compact and
`C⁻¹ r^α ≤ H^α(E ∩ B(x, r)) ≤ C r^α` for all `x ∈ E` and `0 < r < diam E`. -/
def IsAhlforsDavidRegular (E : Set PlanePoint) (α : ℝ≥0) (C : ℝ) : Prop :=
  IsCompact E ∧ 1 ≤ C ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < diam E →
    ENNReal.ofReal (C⁻¹ * r ^ (α : ℝ)) ≤ μH[(α : ℝ)] (E ∩ ball x r) ∧
    μH[(α : ℝ)] (E ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ (α : ℝ))

/-- Normalization of a finite nonzero Frostman measure. -/
theorem FrostmanBallBound.normalized {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) (hpos : 0 < μ univ) (hfin : μ univ ≠ ⊤) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      FrostmanBallBound ((μ univ)⁻¹ • μ) t (C / (μ univ).toReal) := by
  have hmR : 0 < (μ univ).toReal := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨isProbabilityMeasure_iff.mpr ?_, ⟨h.exponent_pos, div_pos h.constant_pos hmR,
    fun x r hr => ?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]
  · rw [Measure.smul_apply, smul_eq_mul]
    calc (μ univ)⁻¹ * μ (ball x r)
        ≤ (μ univ)⁻¹ * ENNReal.ofReal (C * r ^ (t : ℝ)) := by gcongr; exact h.bound x r hr
      _ = ENNReal.ofReal (C / (μ univ).toReal * r ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_inv_of_pos hmR,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hmR.le), ENNReal.toReal_ofReal hmR.le]
          congr 1; ring

namespace IsAhlforsDavidRegular

variable {E : Set PlanePoint} {α : ℝ≥0} {C : ℝ}

/-- An AD-regular set of positive diameter has positive finite `H^α` measure. -/
theorem hausdorff_pos_finite (hE : IsAhlforsDavidRegular E α C) (hd : 0 < diam E) :
    0 < μH[(α : ℝ)] E ∧ μH[(α : ℝ)] E < ⊤ := by
  obtain ⟨hc, hC, hb⟩ := hE
  have hCpos : 0 < C := one_pos.trans_le hC
  have hne : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, diam_empty] at hd
    exact lt_irrefl _ hd
  obtain ⟨x, hx⟩ := hne
  have hr : 0 < diam E / 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := (hb x hx _ hr (by linarith)).1
    have h0 : 0 < ENNReal.ofReal (C⁻¹ * (diam E / 2) ^ (α : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (h0.trans_le h1).trans_le (measure_mono inter_subset_left)
  · obtain ⟨t, htE, htf, hcov⟩ := finite_cover_balls_of_compact hc hr
    have hsub : E ⊆ ⋃ y ∈ t, E ∩ ball y (diam E / 2) := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion₂.mpr ⟨y, hy, hz, hzy⟩
    refine (measure_mono hsub).trans_lt (measure_biUnion_lt_top htf fun y hy => ?_)
    exact ((hb y (htE hy) _ hr (by linarith)).2).trans_lt ENNReal.ofReal_lt_top

/-- `H^α|_E` is `α`-Frostman. -/
theorem frostman (hE : IsAhlforsDavidRegular E α C) (hd : 0 < diam E) (hα : 0 < α) :
    ∃ C' : ℝ, FrostmanBallBound (μH[(α : ℝ)].restrict E) α C' := by
  obtain ⟨hpos, hfin⟩ := hE.hausdorff_pos_finite hd
  obtain ⟨hc, hC, hb⟩ := hE
  have hCpos : 0 < C := one_pos.trans_le hC
  set M : ℝ := (μH[(α : ℝ)] E).toReal with hMdef
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  set C' : ℝ := C * 2 ^ (α : ℝ) + M * (2 / diam E) ^ (α : ℝ) + 1 with hC'def
  have h2α : 0 ≤ C * 2 ^ (α : ℝ) := by positivity
  have h2d : 0 ≤ M * (2 / diam E) ^ (α : ℝ) := by positivity
  refine ⟨C', ⟨hα, by positivity, fun z r hr => ?_⟩⟩
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  have hrα : 0 ≤ r ^ (α : ℝ) := by positivity
  rcases (E ∩ ball z r).eq_empty_or_nonempty with h0 | ⟨x, hxE, hxz⟩
  · rw [h0, measure_empty]; exact zero_le
  have hsub : E ∩ ball z r ⊆ E ∩ ball x (2 * r) := by
    refine inter_subset_inter_right _ fun w hw => ?_
    rw [mem_ball] at hw hxz ⊢
    linarith [dist_triangle w z x, dist_comm x z]
  rcases lt_or_ge (2 * r) (diam E) with h2r | h2r
  · refine (measure_mono hsub).trans (((hb x hxE _ (by linarith) h2r).2).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by norm_num) hr.le]
    nlinarith [mul_nonneg h2d hrα, mul_nonneg zero_le_one hrα]
  · refine (measure_mono (inter_subset_left)).trans ?_
    rw [← ENNReal.ofReal_toReal hfin.ne, ← hMdef]
    refine ENNReal.ofReal_le_ofReal ?_
    have hge : 1 ≤ (2 / diam E) ^ (α : ℝ) * r ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hr.le]
      refine Real.one_le_rpow ?_ α.2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
    nlinarith [mul_nonneg h2α hrα, mul_le_mul_of_nonneg_left hge hM]

/-- The lower AD bound for `H^α|_E`. -/
theorem lower (hE : IsAhlforsDavidRegular E α C) {x : PlanePoint} (hx : x ∈ E) {r : ℝ}
    (hr : 0 < r) (hrd : r < diam E) :
    ENNReal.ofReal (C⁻¹ * r ^ (α : ℝ)) ≤ μH[(α : ℝ)].restrict E (ball x r) := by
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  exact (hE.2.2 x hx r hr hrd).1

/-- An AD-regular set has packing dimension at most its exponent. -/
theorem packing_le (hE : IsAhlforsDavidRegular E α C) (hd : 0 < diam E) (hα : 0 < α) :
    metricPackingDimension E ≤ α := by
  obtain ⟨hpos, hfin⟩ := hE.hausdorff_pos_finite hd
  obtain ⟨C', hfr⟩ := hE.frostman hd hα
  set ν : Measure PlanePoint := μH[(α : ℝ)].restrict E with hνdef
  have hνu : ν univ = μH[(α : ℝ)] E := Measure.restrict_apply_univ _
  obtain ⟨hprob, -⟩ := hfr.normalized (by rwa [hνu]) (by rw [hνu]; exact hfin.ne)
  have hCpos : 0 < C := one_pos.trans_le hE.2.1
  set m := ν univ with hm
  set μ : Measure PlanePoint := m⁻¹ • ν with hμdef
  have hmR : 0 < m.toReal := ENNReal.toReal_pos (by rw [hνu]; exact hpos.ne')
    (by rw [hνu]; exact hfin.ne)
  set c : ℝ := C⁻¹ / m.toReal with hcdef
  have hc : 0 < c := by positivity
  refine (metricPackingDimension_le_iSup_cutlerUpperLocalDimension μ E).trans (iSup_le fun x => ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [← ENNReal.coe_add]
  apply cutlerUpperLocalDimension_le_of_eventually_rpow_le_mass
  have hcont : Tendsto (fun r : ℝ => r ^ (ε : ℝ)) (𝓝 0) (𝓝 0) := by
    have := Real.continuousAt_rpow_const 0 (ε : ℝ) (Or.inr hε'.le)
    rwa [ContinuousAt, Real.zero_rpow hε'.ne'] at this
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ (ε : ℝ) < c :=
    (hcont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  have hdiam : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < diam E :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, hdiam, self_mem_nhdsWithin] with r hrc hrd hr
  have hr : (0 : ℝ) < r := hr
  rw [ENNReal.ofReal_rpow_of_pos hr, hμdef, Measure.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (r ^ (((α + ε : ℝ≥0)) : ℝ))
      ≤ ENNReal.ofReal (c * r ^ (α : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [NNReal.coe_add, Real.rpow_add hr, mul_comm]
        exact mul_le_mul_of_nonneg_right hrc.le (by positivity)
    _ = m⁻¹ * ENNReal.ofReal (C⁻¹ * r ^ (α : ℝ)) := by
        rw [← ENNReal.ofReal_toReal (show m ≠ ⊤ by rw [hνu]; exact hfin.ne),
          ← ENNReal.ofReal_inv_of_pos hmR, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmR.le), hcdef]
        congr 1; ring
    _ ≤ m⁻¹ * ν (ball x r) := by gcongr; exact hE.lower x.2 hr hrd

end IsAhlforsDavidRegular

/-- A compact AD-regular set in the sense of (33) is AD-regular in the sense of the projection
paper (`IsADRegular`, Fiedler–Stull, Universal Sets for Projections, (18)). -/
theorem IsAhlforsDavidRegular.isADRegular {E : Set PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hE : IsAhlforsDavidRegular E α C) : IsADRegular E α C := by
  refine ⟨hE.1.isClosed, α.2, hE.2.1, fun x hx ρ hρ hρd => hE.2.2 x hx ρ hρ ?_⟩
  have hne : Metric.ediam E ≠ ⊤ := hE.1.isBounded.ediam_ne_top
  rwa [ENNReal.ofReal_lt_iff_lt_toReal hρ.le hne] at hρd

/-- **Fiedler–Stull (2408.00889), Lemma 42**: an AD-regular `E` has an AD-regular oracle `A`
(the logarithmic corridor (35) at `H^α`-almost every point), and so has every join `(A, B)`.
This is the projection paper's Lemma 22 (`exists_adRegularOracle_n`). -/
theorem fiedlerStull2408Lemma42 {E : Set PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hE : IsAhlforsDavidRegular E α C) :
    ∃ A : Set ℕ, IsADRegularOracle E α A ∧ ∀ B : Set ℕ, IsADRegularOracle E α (oracleJoin A B) :=
  exists_adRegularOracle_n 2 E α C hE.isADRegular

/-- **Fiedler–Stull (2408.00889), Lemma 42**, dimension form: for an `α`-AD regular `E` of
positive diameter there is an oracle `A` such that, relative to every `B` computing `A`,
`H^α`-almost every point of `E` has `dim^B x = Dim^B x = α`. -/
theorem fiedlerStull2408Lemma42_dimensions {E : Set PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hE : IsAhlforsDavidRegular E α C) (hd : 0 < diam E) (hα : 0 < α) :
    ∃ A : Set ℕ, ∀ B : Set ℕ, charOracle A ≤ᵀ charOracle B →
      ∀ᵐ x ∂(μH[(α : ℝ)].restrict E), x ∈ E ∧
        (staticPointDimensions (euclideanPresentation 2) B x).1 = α ∧
        (staticPointDimensions (euclideanPresentation 2) B x).2 = α := by
  obtain ⟨A, hA⟩ := packingAchievingOracle (euclideanPresentation 2) E
  refine ⟨A, fun B hAB => ?_⟩
  obtain ⟨C', hfr⟩ := hE.frostman hd hα
  have hpack := packingAchievingOracle_stable (euclideanPresentation 2) E A B hA hAB
  have hP := hE.packing_le hd hα
  filter_upwards [ae_restrict_mem hE.1.isClosed.measurableSet,
    frostman_point_dimension_ae_of_ball_bound hfr B] with x hx hlo
  have hup : (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ α :=
    ((le_iSup₂ (f := fun x (_ : x ∈ E) =>
      (staticPointDimensions (euclideanPresentation 2) B x).2) x hx).trans hpack).trans hP
  have hle : (staticPointDimensions (euclideanPresentation 2) B x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) B x).2 := Filter.liminf_le_limsup
  exact ⟨hx, le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩

end

end Kolmogorov.PointToSet
