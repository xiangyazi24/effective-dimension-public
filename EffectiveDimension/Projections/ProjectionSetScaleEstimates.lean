/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionDirectionOracleConditions
import EffectiveDimension.Projections.ScalarProjection
import EffectiveDimension.Projections.ProjectionScaleConsequences
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-! # Internal arbitrary-set assembly of projection scale estimates -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped Computability ENNReal Topology RealInnerProductSpace

private theorem projectionSource_rate_of_oracle {X : Type*} [MetricSpace X]
    (P : Presentation X) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O) (z : X)
    {η : ℝ} (hη : ENNReal.ofReal η < (staticPointDimensions P O z).1) :
    ENNReal.ofReal η < (staticPointDimensions P B z).1 := by
  obtain ⟨b,_,hb₀,hBOdim⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨a,_,ha,hab⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb₀
  have ha' : a < b := by
    by_contra! h
    exact (not_le_of_gt hab) (ENNReal.ofReal_le_ofReal h)
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt P O z hBOdim
  obtain ⟨c,hc⟩ := oracle_monotonicity B O hBO
  refine ha.trans_le (projectionScale_lower_dimension P B z ha' (C := 0) (D := (c : ℝ)) ?_)
  filter_upwards [eventually_ge_atTop N] with r hr
  have hk := precisionComplexityNat_le_of_oracleNatComplexity_le P B O c
    (fun j => hc (natBits j)) z (dyadicRadius r) (dyadicRadius_pos r)
  have hc' : (precisionComplexityNat P O z (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P B z (dyadicRadius r) : ℝ) + (c : ℝ) := by
    exact_mod_cast hk
  linarith only [hN r hr,hc']

/-- The scale estimate consumed by the arbitrary-set assembly.
The quantitative pointwise argument supplies this separate input. -/
def ProjectionSetScaleEstimate (n : ℕ) : Prop :=
  ∀ (B O : Set ℕ) (_hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin (2+n)))
    (_he : ‖e‖ = 1) (_hne : ∀ i, e i ≠ 0)
    (_heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (_hO : ∀ π : Equiv.Perm (Fin (2+n)), charOracle (pointOracle
      (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)) ≤ᵀ charOracle O)
    (η loss D : ℝ) (_hη : 0 ≤ η) (_hloss : 0 ≤ loss)
    (_hgap : 0 < 1 - loss - η) (_hD : 0 ≤ D)
    (_hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation (2+n)) B z).1)
    (_hSlope : ∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ),
      let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      (1 - loss) * (u : ℝ) - D ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
          (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ)),
    ∃ (H : ℝ) (N : ℕ), 0 ≤ H ∧
      ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε → N ≤ r →
        (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation (2+n)) O z (dyadicRadius r) : ℝ) →
        η * (r : ℝ) - (1 + ((2+n : ℕ) : ℝ) / (1 - loss - η)) * (ε * (r : ℝ)) -
          (H * Real.logb 2 ((r : ℝ) + 2) + H) ≤
          (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ)

/-- Conditional set assembly, simultaneously giving the eventual
Hausdorff route and the cofinal packing route. This lemma consumes
the quantitative pointwise estimate as a premise. -/
theorem projectionSet_ae_of_scale_estimate (n : ℕ) (hPoint : ProjectionSetScaleEstimate n)
    (E : Set (EuclideanSpace ℝ (Fin (2+n)))) (lower : Bool)
    (hEq : lower = true → dimH E = metricPackingDimension E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      min (dimH E) 1 ≤ (if lower then dimH ((fun z => inner ℝ e z) '' E)
        else metricPackingDimension ((fun z => inner ℝ e z) '' E)) := by
  let P := euclideanPresentation (2+n)
  let s := (dimH E).toReal
  have hs : ENNReal.ofReal s = dimH E := ENNReal.ofReal_toReal (Real.dimH_ne_top E)
  obtain ⟨B,hB,_⟩ := projectionSourceOracle P E
  have hbase : ∀ z ∈ E, (if lower then (staticPointDimensions P B z).2
      else (staticPointDimensions P B z).1) ≤ ENNReal.ofReal s := by
    intro z hz
    rw [hs]
    cases lower with
    | false => exact (hB z hz).1
    | true =>
      rw [hEq rfl]
      exact (hB z hz).2
  filter_upwards [projectionDirection_good_ae n B] with e he
  let p := fun z : EuclideanSpace ℝ (Fin (2+n)) => inner ℝ e z
  have htarget : ENNReal.ofReal (min s 1) = min (dimH E) 1 := by
    rw [ENNReal.ofReal_min, hs, ENNReal.ofReal_one]
  have htest (A : Set ℕ) : min (dimH E) 1 ≤
      ⨆ z ∈ E, (if lower then (staticPointDimensions realPresentation A (p z)).1
        else (staticPointDimensions realPresentation A (p z)).2) := by
    obtain ⟨O,hBO,hAO,heO,hall⟩ := projectionDirection_upperCone B A e
    rw [← htarget]
    refine projectionScale_imageSup_ge P realPresentation E p B O A hAO lower s hs.le hbase ?_
    intro η hη hη1
    let loss := (1-η)/2
    have hloss : 0 < loss := by dsimp [loss]; linarith
    have hloss1 : loss < 1 := by dsimp [loss]; linarith
    have hgap : 0 < 1-loss-η := by dsimp [loss]; linarith
    obtain ⟨D,hD,hSlope⟩ := he.2.2 loss hloss hloss1
    let M := 1 + ((2+n : ℕ) : ℝ) / (1-loss-η)
    refine ⟨M, by dsimp [M]; positivity, ?_⟩
    intro z hz hdim
    have hdimB := projectionSource_rate_of_oracle P B O hBO z hdim
    obtain ⟨H,N,_,hH⟩ := hPoint B O hBO e z he.1 he.2.1 heO hall η loss D
      hη hloss.le hgap hD hdimB hSlope
    refine ⟨H,N,?_⟩
    intro ε r hε hr hNI
    have hh := hH ε r hε.le hr hNI
    change (η-M*ε) * (r : ℝ) - (H * Real.logb 2 ((r : ℝ)+2) + H) ≤ _
    rw [sub_mul, mul_assoc]
    exact hh
  cases lower with
  | false => exact projection_dimP_ge_of_oracles realPresentation E p _ htest
  | true => exact projection_dimH_ge_of_oracles realPresentation E p _ htest

/-- Hausdorff conclusion from the pointwise estimate and equality of
the two source dimensions, for arbitrary sets and ambient dimension
at least two. -/
theorem projectionSet_ae_hausdorff_of_scale_estimate (n : ℕ)
    (hPoint : ProjectionSetScaleEstimate n) (E : Set (EuclideanSpace ℝ (Fin (2+n))))
    (hEq : dimH E = metricPackingDimension E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  have hs : ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
      Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
        e ∈ Metric.sphere 0 1 :=
    self_mem_ae_restrict isClosed_sphere.measurableSet
  have hl := projectionSet_ae_of_scale_estimate n hPoint E true (fun _ => hEq)
  filter_upwards [hl,hs] with e h he
  have hunit : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
  exact le_antisymm (lutzStullProjection_dimH_le e hunit E) h

/-- Packing conclusion from the pointwise estimate for arbitrary
source sets, with no equality of source dimensions assumed. -/
theorem projectionSet_ae_packing_of_scale_estimate (n : ℕ)
    (hPoint : ProjectionSetScaleEstimate n) (E : Set (EuclideanSpace ℝ (Fin (2+n)))) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      min (dimH E) 1 ≤ metricPackingDimension ((fun z => inner ℝ e z) '' E) :=
  projectionSet_ae_of_scale_estimate n hPoint E false (fun h => Bool.noConfusion h)

end Kolmogorov.PointToSet
