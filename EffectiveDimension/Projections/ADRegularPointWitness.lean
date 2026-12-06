/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ADRegularEuclidean
import EffectiveDimension.Projections.ProjectionScaleConsequences

/-!
# Pointwise witnesses from AD-regular oracles

Fiedler--Stull, Universal Sets for Projections, Section 5.2,
equations (19)--(20) and the choice of a source point in Theorem 24.
The AD complexity corridor implies both effective dimensions equal
the exponent. Intersecting the two conull corridors before and after
an oracle join yields logarithmic precision retention at the same point.
The point may be chosen after the auxiliary oracle.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Computability BigOperators

/-- An AD-regular point has both effective dimensions equal to
its exponent. Fiedler--Stull, equation (19), Theorem 24. -/
theorem adRegularPoint_dimensions_euclidean {n : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) (α D : ℝ)
    (h : IsADRegularPoint A x α D) :
    (staticPointDimensions (euclideanPresentation n) A x).1 = ENNReal.ofReal α ∧
      (staticPointDimensions (euclideanPresentation n) A x).2 = ENNReal.ofReal α := by
  let P := euclideanPresentation n
  let K (r : ℕ) : ℝ := (precisionComplexityNat P A x (dyadicRadius r) : ℝ)
  have hrate : Tendsto (fun r : ℕ => K r / (r : ℝ)) atTop (𝓝 α) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [projectionScale_log_error_eventually D D (half_pos hε),
      eventually_ge_atTop (1 : ℕ)] with r herr hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
    have hcorr := h.2 r
    have hl : α - ε / 2 ≤ K r / (r : ℝ) := by
      apply (le_div_iff₀ hrpos).2
      change (α - ε / 2) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ)
      nlinarith only [hcorr.1, herr]
    have hu : K r / (r : ℝ) ≤ α + ε / 2 := by
      apply (div_le_iff₀ hrpos).2
      change (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) ≤
        (α + ε / 2) * (r : ℝ)
      nlinarith only [hcorr.2, herr]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hl, hε], by linarith only [hu, hε]⟩
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity P A x (dyadicRadius r)) =ᶠ[atTop]
        (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr
  have hloweq := dimension_along_scales P A x dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  have hupeq := dimension_along_scales_upper P A x dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  have hlim := ENNReal.tendsto_ofReal hrate
  change (staticPointDimensions P A x).1 = ENNReal.ofReal α ∧
    (staticPointDimensions P A x).2 = ENNReal.ofReal α
  constructor
  · rw [hloweq, Filter.liminf_congr hdyadic]
    exact hlim.liminf_eq
  · rw [hupeq, Filter.limsup_congr hdyadic]
    exact hlim.limsup_eq

/-- The AD point corridor supplies the logarithmic lower slope
on every subinterval of scales. Fiedler--Stull, Proposition 23,
the yellow-interval premise. -/
theorem adRegularPoint_interval_growth_euclidean {n : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) (α D : ℝ)
    (h : IsADRegularPoint A x α D) (a t b : ℕ)
    (hat : a ≤ t) (htb : t ≤ b) :
    α * ((t : ℝ) - (a : ℝ)) -
        (2 * D * Real.logb 2 ((b : ℝ) + 2) + 2 * D) ≤
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius t) : ℝ) -
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius a) : ℝ) := by
  have hlog (u : ℕ) (hu : u ≤ b) :
      Real.logb 2 ((u : ℝ) + 2) ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have hu' : (u : ℝ) ≤ (b : ℝ) := by exact_mod_cast hu
    linarith only [hu']
  have ha := mul_le_mul_of_nonneg_left (hlog a (hat.trans htb)) h.1
  have ht := mul_le_mul_of_nonneg_left (hlog t htb) h.1
  nlinarith only [(h.2 t).1, (h.2 a).2, ha, ht]

/-- Two AD-regular oracle corridors for the same set imply
logarithmic retention almost everywhere for the oracle join.
Both corridors and their retention inequality hold at the same
point and all natural precisions. Fiedler--Stull, Theorem 24. -/
theorem adRegularOracle_ae_join_retention_euclidean {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) (A B : Set ℕ)
    (hA : IsADRegularOracle E α A)
    (hJ : IsADRegularOracle E α (oracleJoin A B)) :
    ∀ᵐ x ∂adRegularMeasure E α, ∃ D₁ D₂ : ℝ,
      IsADRegularPoint A x α D₁ ∧
      IsADRegularPoint (oracleJoin A B) x α D₂ ∧
      ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation n) A x
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) (oracleJoin A B) x
          (dyadicRadius r) : ℝ) +
          (D₁ + D₂) * Real.logb 2 ((r : ℝ) + 2) + (D₁ + D₂) := by
  unfold IsADRegularOracle at hA hJ
  filter_upwards [hA, hJ] with x hx hy
  obtain ⟨D₁, h₁⟩ := hx
  obtain ⟨D₂, h₂⟩ := hy
  refine ⟨D₁, D₂, h₁, h₂, ?_⟩
  intro r
  nlinarith only [(h₁.2 r).2, (h₂.2 r).1]

/-- Positive diameter and the lower AD mass bound make the
restricted Hausdorff measure nonzero, at its actual exponent.
Fiedler--Stull, Theorem 24, source-point selection. -/
theorem adRegularMeasure_ne_zero_of_positive_ediam {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hAD : IsADRegular E α C) (hd : 0 < Metric.ediam E) :
    adRegularMeasure E α ≠ 0 := by
  obtain ⟨ρ, hρ, hcut⟩ := adRegular_diameter_cutoff E hd
  obtain ⟨x, hx, _, _, _⟩ := Metric.ediam_pos_iff'.mp hd
  have ht : 0 < ρ / 2 := by positivity
  have hsmall : ρ / 2 < ρ := by linarith only [hρ]
  have hmass : ENNReal.ofReal (C⁻¹ * (ρ / 2) ^ α) ≤
      adRegularMeasure E α (Metric.ball x (ρ / 2)) := by
    unfold adRegularMeasure
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    exact (hAD.2.2.2 x hx (ρ / 2) ht (hcut _ hsmall)).1
  have hC : 0 < C := by linarith only [hAD.2.2.1]
  have hpos : 0 < ENNReal.ofReal (C⁻¹ * (ρ / 2) ^ α) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht _))
  intro hz
  rw [hz, Measure.coe_zero, Pi.zero_apply] at hmass
  exact (not_le_of_gt hpos) hmass

/-- For each auxiliary oracle there is one point of a positive-mass
AD-regular set with both AD corridors, exact effective dimensions
in the joined oracle, and logarithmic retention. The base oracle
is chosen before the auxiliary oracle, and the conull point is
chosen afterwards. Fiedler--Stull, Theorem 24, source-point
selection (in particular for the join with pointOracle e). -/
theorem exists_adRegularOracle_join_witness_euclidean (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hAD : IsADRegular E α C) (hμ : adRegularMeasure E α ≠ 0) :
    ∃ A : Set ℕ, IsADRegularOracle E α A ∧ ∀ B : Set ℕ,
      ∃ x ∈ E, ∃ D₁ D₂ : ℝ,
        IsADRegularPoint A x α D₁ ∧
        IsADRegularPoint (oracleJoin A B) x α D₂ ∧
        (staticPointDimensions (euclideanPresentation n) (oracleJoin A B) x).1 =
          ENNReal.ofReal α ∧
        (staticPointDimensions (euclideanPresentation n) (oracleJoin A B) x).2 =
          ENNReal.ofReal α ∧
        ∀ r : ℕ,
          (precisionComplexityNat (euclideanPresentation n) A x
            (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n) (oracleJoin A B) x
            (dyadicRadius r) : ℝ) +
            (D₁ + D₂) * Real.logb 2 ((r : ℝ) + 2) + (D₁ + D₂) := by
  obtain ⟨A, hA, hJ⟩ := exists_adRegularOracle_n n E α C hAD
  refine ⟨A, hA, ?_⟩
  intro B
  have hmem : ∀ᵐ x ∂adRegularMeasure E α, x ∈ E :=
    ae_restrict_mem hAD.1.measurableSet
  have hev := hmem.and (adRegularOracle_ae_join_retention_euclidean E α A B hA (hJ B))
  let _ : NeBot (ae (adRegularMeasure E α)) := ae_neBot.mpr hμ
  obtain ⟨x, hx, D₁, D₂, h₁, h₂, hret⟩ := hev.exists
  obtain ⟨hl, hu⟩ := adRegularPoint_dimensions_euclidean
    (oracleJoin A B) x α D₂ h₂
  exact ⟨x, hx, D₁, D₂, h₁, h₂, hl, hu, hret⟩

end Kolmogorov.PointToSet
