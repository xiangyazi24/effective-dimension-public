/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LocalLowerMinkowskiCounterexample

/-!
# Local lower Minkowski dimension under comparable covering numbers

Lutz–Lutz–Mayordomo, Lemma D.6, lower clause (arXiv:2004.07798v3).  The
printed clause, a point `x` of a compact set `E` with
`dim_M^φ(E ∩ B(x, r)) = dim_M^φ(E)` for every `r > 0` for the *lower*
Minkowski dimension, is false (`lutzLutzMayordomo_lemmaD6_lower_printed_false`):
lower Minkowski dimension is not finitely stable, so no finite subcover
argument applies.

The clause does hold when the covering numbers of `E` are controlled by those
of its local pieces: every piece `E ∩ B(x, ρ)` has covering numbers within a
fixed multiple (depending on `ρ`, not on the scale) of those of `E`
(`LocallyComparableCoverNumbers`).  The hypothesis holds for finite sets and fails for the
compact set of the counterexample.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Every local piece `E ∩ B(x, ρ)` of `E` has open-ball covering numbers within a
constant factor of those of `E`, for all small scales; the factor may depend on
`x` and `ρ`. -/
def LocallyComparableCoverNumbers (E : Set X) : Prop :=
  ∀ x ∈ E, ∀ ρ : ℝ, 0 < ρ → ∃ K : ℝ≥0, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    openBallCoveringNumber E r ≤
      (K : ℝ≥0∞) * openBallCoveringNumber (E ∩ Metric.ball x ρ) r

/-- A set whose covering numbers are bounded by a constant multiple of those of `F`
at all small scales has lower gauged Minkowski dimension at most that of `F`. -/
theorem lutzLutzMayordomo_gaugedLowerMinkowski_le_of_comparable (φ : GaugeFamily)
    {E F : Set X} {K : ℝ≥0}
    (hcomp : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      openBallCoveringNumber E r ≤ (K : ℝ≥0∞) * openBallCoveringNumber F r) :
    gaugedLowerMinkowskiDimension φ E ≤ gaugedLowerMinkowskiDimension φ F := by
  unfold gaugedLowerMinkowskiDimension gaugedCoverCriticalIndex
  refine le_iInf fun s => le_iInf fun hs => iInf_le_of_le s (iInf_le_of_le ?_ le_rfl)
  change liminf (fun r => openBallCoveringNumber F r *
    (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) = 0 at hs
  change liminf (fun r => openBallCoveringNumber E r *
    (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) = 0
  by_contra hne
  have hpos : 0 < liminf (fun r => openBallCoveringNumber E r *
      (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) := pos_iff_ne_zero.mpr hne
  obtain ⟨c, hc0, hc⟩ := exists_between hpos
  have hev := eventually_lt_of_lt_liminf hc (by isBoundedDefault)
  have hK1 : ((K : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hK2 : ((K : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have hdiv : 0 < c / ((K : ℝ≥0∞) + 1) := ENNReal.div_pos (ne_of_gt hc0) hK2
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault)
    (show liminf (fun r => openBallCoveringNumber F r *
      (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) < c / ((K : ℝ≥0∞) + 1) by
      rw [hs]; exact hdiv)
  obtain ⟨r, hr1, hr2, hr3⟩ := (hfreq.and_eventually (hcomp.and hev)).exists
  have h1 : openBallCoveringNumber E r * (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤
      ((K : ℝ≥0∞) + 1) * (openBallCoveringNumber F r *
        (φ.gaugeAt s).weight (ENNReal.ofReal r)) := by
    calc openBallCoveringNumber E r * (φ.gaugeAt s).weight (ENNReal.ofReal r)
        ≤ ((K : ℝ≥0∞) * openBallCoveringNumber F r) *
            (φ.gaugeAt s).weight (ENNReal.ofReal r) := mul_le_mul' hr2 le_rfl
      _ = (K : ℝ≥0∞) * (openBallCoveringNumber F r *
            (φ.gaugeAt s).weight (ENNReal.ofReal r)) := mul_assoc _ _ _
      _ ≤ ((K : ℝ≥0∞) + 1) * (openBallCoveringNumber F r *
            (φ.gaugeAt s).weight (ENNReal.ofReal r)) :=
          mul_le_mul' (le_self_add) le_rfl
  have h2 : ((K : ℝ≥0∞) + 1) * (openBallCoveringNumber F r *
      (φ.gaugeAt s).weight (ENNReal.ofReal r)) < c := by
    rw [mul_comm ((K : ℝ≥0∞) + 1)]
    exact ENNReal.mul_lt_of_lt_div hr1
  exact lt_asymm (hr3.trans_le h1) h2

/-- Lemma D.6, lower clause, for sets with locally comparable covering numbers: a
nonempty set `E` has a point `x` with the lower gauged Minkowski dimension of
`E ∩ B(x, r)` equal to that of `E` for every `r > 0`.  Compactness is not needed. -/
theorem lutzLutzMayordomo_exists_local_full_lowerMinkowski_of_comparable (φ : GaugeFamily)
    (E : Set X) (hne : E.Nonempty) (hcomp : LocallyComparableCoverNumbers E) :
    ∃ x ∈ E, ∀ r : ℝ, 0 < r →
      gaugedLowerMinkowskiDimension φ (E ∩ Metric.ball x r) =
        gaugedLowerMinkowskiDimension φ E := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, fun r hr => le_antisymm ?_ ?_⟩
  · refine lutzLutzMayordomo_gaugedLowerMinkowski_le_of_comparable φ (K := 1) ?_
    exact Eventually.of_forall fun s => by
      simpa using openBallCoveringNumber_mono (Set.inter_subset_left (s := E)
        (t := Metric.ball x r)) s
  · obtain ⟨K, hK⟩ := hcomp x hx r hr
    exact lutzLutzMayordomo_gaugedLowerMinkowski_le_of_comparable φ hK

/-- The comparability hypothesis is a genuine restriction on compact sets: it fails for
some nonempty compact set, by the counterexample to the printed lower clause. -/
theorem lutzLutzMayordomo_comparable_not_automatic :
    ¬ ∀ (X : Type) [MetricSpace X] (E : Set X), IsCompact E → E.Nonempty →
      LocallyComparableCoverNumbers E := fun h =>
  lutzLutzMayordomo_lemmaD6_lower_printed_false fun X _ E hc hne =>
    lutzLutzMayordomo_exists_local_full_lowerMinkowski_of_comparable powerGauge E hne
      (h X E hc hne)

/-- Nonempty open-ball covering numbers are at least one. -/
theorem one_le_openBallCoveringNumber_of_nonempty {S : Set X} (hS : S.Nonempty) (r : ℝ) :
    1 ≤ openBallCoveringNumber S r := by
  obtain ⟨y, hy⟩ := hS
  unfold openBallCoveringNumber
  refine le_iInf₂ fun C hC => ?_
  obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.mp (hC hy)
  have h : (1 : ℕ∞) ≤ C.encard := Set.one_le_encard_iff_nonempty.mpr ⟨c, hc⟩
  have h' := ENat.toENNReal_le.mpr h
  simpa using h'

/-- Finite sets have locally comparable covering numbers. -/
theorem locallyComparableCoverNumbers_of_finite {E : Set X} (hE : E.Finite) :
    LocallyComparableCoverNumbers E := by
  intro x hx ρ hρ
  refine ⟨E.ncard, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
  have hr' : 0 < r := hr
  have hcov : openBallCoveringNumber E r ≤ (E.ncard : ℝ≥0∞) := by
    calc openBallCoveringNumber E r ≤ (E.encard : ℝ≥0∞) := by
          unfold openBallCoveringNumber
          exact iInf₂_le E fun y hy => Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hr'⟩
      _ = (E.ncard : ℝ≥0∞) := by rw [← hE.cast_ncard_eq]; simp
  have hone := one_le_openBallCoveringNumber_of_nonempty
    (S := E ∩ Metric.ball x ρ) ⟨x, hx, Metric.mem_ball_self hρ⟩ r
  calc openBallCoveringNumber E r ≤ (E.ncard : ℝ≥0∞) := hcov
    _ = ((E.ncard : ℝ≥0) : ℝ≥0∞) * 1 := by simp
    _ ≤ ((E.ncard : ℝ≥0) : ℝ≥0∞) * openBallCoveringNumber (E ∩ Metric.ball x ρ) r :=
        mul_le_mul' le_rfl hone

/-- If the lower and upper gauged Minkowski dimensions of a nonempty compact set
agree, some point has local upper dimension equal to the common value.  The lower
local dimension is not controlled by this: the printed lower clause needs comparability. -/
theorem lutzLutzMayordomo_exists_local_upper_eq_lower (φ : GaugeFamily) (E : Set X)
    (hcompact : IsCompact E) (hne : E.Nonempty)
    (heq : gaugedLowerMinkowskiDimension φ E = gaugedUpperMinkowskiDimension φ E) :
    ∃ x ∈ E, ∀ r : ℝ, 0 < r →
      gaugedUpperMinkowskiDimension φ (E ∩ Metric.ball x r) =
        gaugedLowerMinkowskiDimension φ E := by
  obtain ⟨x, hx, h⟩ := lutzLutzMayordomo_exists_local_full_upperMinkowski φ E hcompact hne
  exact ⟨x, hx, fun r hr => (h r hr).trans heq.symm⟩

end Kolmogorov.PointToSet
