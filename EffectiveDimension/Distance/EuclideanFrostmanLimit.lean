/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.MetricFrostmanBallBound
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Ultrafilter

/-! Weak compactness step for Frostman measures (Mattila, Theorem 8.8). -/

namespace Kolmogorov.PointToSet

variable {d : ℕ}

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

/-- Uniform ball estimates on sufficiently fine probability approximants pass
to a weak limit. The estimates are imposed on open balls before taking the limit. -/
theorem euclideanFrostmanMeasure_of_approximants {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {t : ℝ≥0} (ht : 0 < t) {C : ℝ} (hC : 0 < C)
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0)
    (hball : ∀ x : (EuclideanSpace ℝ (Fin d)), ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      (μ n : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (t : ℝ))) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      μ univ = 1 ∧ μ Kᶜ = 0 ∧ ∃ C : ℝ, MetricFrostmanBallBound μ t C := by
  have hc := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ : ℕ => K) (u := fun _ : ℕ => (0 : ℝ≥0)) tendsto_const_nhds
    (fun _ => hK) (Or.inr monotone_const)
  have hmem : ∀ n : ℕ, μ n ∈ {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
      ∀ _ : ℕ, ν Kᶜ ≤ (0 : ℝ≥0)} := by
    intro n k
    simp [ProbabilityMeasure.coeFn_def, hμ n]
  obtain ⟨ν, hν, hνlim⟩ := hc.exists_mapClusterPt_of_frequently
    (l := atTop) (Frequently.of_forall hmem)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hνlim
  refine ⟨(ν : Measure (EuclideanSpace ℝ (Fin d))), measure_univ, ?_, C, ⟨ht, hC, ?_⟩⟩
  · rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast le_antisymm (hν 0) bot_le
  · intro x r hr
    have hbound := (hball x r hr).filter_mono hU
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim Metric.isOpen_ball).trans
      (Filter.liminf_le_of_frequently_le' hbound.frequently)

end Kolmogorov.PointToSet
