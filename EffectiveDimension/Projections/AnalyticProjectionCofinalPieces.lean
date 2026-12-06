/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjection
import EffectiveDimension.Projections.LutzStullLine
import EffectiveDimension.Projections.ZeroDimensionalSphere

/-! # Low-dimensional endpoints and countable-piece assembly for Marstrand
Lutz–Stull, arXiv:1711.02124v2, Theorem 1.1 and Lemma 4.2.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

/-- The scalar projection equality in ambient dimensions zero and one,
with no regularity assumption on the source. Lutz–Stull,
arXiv:1711.02124v2, Theorem 1.1, degenerate ambient dimensions. -/
theorem lutzStull_projection_dimH_ae_of_ambient_le_one
    (d : ℕ) (hd : d ≤ 1) (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1),
      dimH (lutzStullProjection e '' E) = min (dimH E) 1 := by
  rcases d with _ | d
  · exact euclidean_ae_zero_unitSphere _
  have h : d = 0 := by omega
  subst d
  filter_upwards [self_mem_ae_restrict
    (isClosed_sphere.measurableSet :
      MeasurableSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))] with e he
  have hnorm : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
  exact (lutzStull_line_scalar_dimensions e hnorm E).1

/-- Countably many subpieces with optimal oracles suffice for the analytic
Marstrand conclusion as soon as their Hausdorff dimensions are cofinal in
that of the source. Each piece may use a different oracle and exceptional set.
Lutz–Stull, arXiv:1711.02124v2, Theorem 1.1 and Lemma 4.2, countable lift. -/
theorem lutzStull_projection_dimH_ae_of_cofinal_optimal_pieces (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n))))
    (F : ℕ → Set (EuclideanSpace ℝ (Fin (2+n))))
    (hsub : ∀ i : ℕ, F i ⊆ E)
    (hco : dimH E ≤ ⨆ i : ℕ, dimH (F i))
    (B : ℕ → Set ℕ)
    (hB : ∀ i : ℕ, OptimalHausdorffOracle (euclideanPresentation (2+n)) (F i) (B i)) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH (lutzStullProjection e '' E) = min (dimH E) 1 := by
  let ν := (Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1)
  have hpiece : ∀ᵐ e ∂ν, ∀ i : ℕ,
      dimH (lutzStullProjection e '' F i) = min (dimH (F i)) 1 :=
    ae_all_iff.mpr fun i => stullProjection_dimH_ae_of_optimalHausdorffOracle n (F i) (B i) (hB i)
  have hν : ∀ᵐ e ∂ν, e ∈ Metric.sphere 0 1 :=
    self_mem_ae_restrict isClosed_sphere.measurableSet
  filter_upwards [hpiece, hν] with e he hes
  have hnorm : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hes
  apply le_antisymm (lutzStullProjection_dimH_le e hnorm E)
  apply le_of_not_gt
  intro hlt
  have hltE : dimH (lutzStullProjection e '' E) < ⨆ i : ℕ, dimH (F i) :=
    (hlt.trans_le (min_le_left _ _)).trans_le hco
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hltE
  have hltF : dimH (lutzStullProjection e '' E) < min (dimH (F i)) 1 :=
    lt_min hi (hlt.trans_le (min_le_right _ _))
  have hm : dimH (lutzStullProjection e '' F i) ≤ dimH (lutzStullProjection e '' E) :=
    dimH_mono (Set.image_mono (hsub i))
  apply not_lt_of_ge hm
  simpa only [he i] using hltF

end Kolmogorov.PointToSet
