/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DilutionDimensions
import EffectiveDimension.Projections.FiniteFibreYellowTeal

/-!
# The fixed precision in Fiedler–Stull, arXiv:2411.16001v2, Proposition 20

Hypothesis (3) prints a fixed `s` on the left, while the proof uses `r`.
With a fixed precision the joined-oracle cost is just a finite intercept.
This is not the hypothesis of the masked-block counterexample.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

/-- In the literal retention hypothesis of Proposition 20 any fixed precision cost `M`
forces even the source *upper* dimension to be at most the retention tolerance. -/
theorem upperDimension_le_of_constant_retention {A : Set ℕ} {x : PlanePoint} {ε M : ℝ}
    (hε : 0 ≤ ε) (h : ∀ᶠ r : ℕ in atTop, finiteFibrePointCost A x r - ε * r ≤ M) :
    (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal ε := by
  apply ennreal_le_ofReal_of_forall_add hε
  intro δ hδ
  apply upperDimension_le_of_precisionDyadic_eventually_le
  obtain ⟨N, hN⟩ := exists_nat_ge (M / δ)
  filter_upwards [h, eventually_ge_atTop N] with r hr hrN
  have hMr := (div_le_iff₀ hδ).mp (hN.trans (show (N : ℝ) ≤ r by exact_mod_cast hrN))
  change finiteFibrePointCost A x r ≤ _
  linarith only [hr, hMr]

/-- Fiedler–Stull Proposition 20 with the *printed* precision subscript: interpret `K_s`
by the ball of radius `2^{-s}` and universally close the free positive precision `r`.
No direction-profile assumption or upper strip bound is needed. In particular `r = 1`
also gives the normalized dimension formula, under this fixed-subscript hypothesis only. -/
theorem fiedlerStullPropositionTwenty_constant_precision (A B : Set ℕ) (x e : PlanePoint)
    (s α ε : ℝ) (hε : 0 < ε)
    (hlow : ENNReal.ofReal (α - ε) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hret : ∀ᶠ r : ℕ in atTop, finiteFibrePointCost A x r - ε * r ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (oracleJoin B (pointOracle e)))
        x ((2 : ℝ) ^ (-s)) : ℝ)) :
    ∀ r : ℕ, 1 ≤ r → ENNReal.ofReal (min α 1 - 25 * ε * r) ≤
      (staticPointDimensions realPresentation (oracleJoin A (oracleJoin B (pointOracle e)))
        (projectionScalar e x)).1 := by
  have hdim : (staticPointDimensions (euclideanPresentation 2) A x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A x).2 := liminf_le_limsup
  have h := (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    (hlow.trans (hdim.trans (upperDimension_le_of_constant_retention hε.le hret)))
  intro r hr
  have hscale := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    (show 0 ≤ 25 * ε by positivity)
  rw [ENNReal.ofReal_eq_zero.mpr (by linarith only [min_le_left α 1, h, hε, hscale])]
  exact bot_le

end Kolmogorov.PointToSet
