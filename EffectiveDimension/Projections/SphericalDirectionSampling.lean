/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereProgramObservation
import EffectiveDimension.Projections.DirectionProgramCoding

/-! # Effective spherical sampling and almost-everywhere independence

Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.
The countable family consists of rational stereographic images of
Lebesgue probability on translated unit cubes. Effective sampled
masses follow from the finite observations of the point oracle and
the bounded evaluator. -/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set
open scoped ENNReal Computability

/-- Each rational chart law has lower semicomputable output masses
for every numerical evaluator index. -/
theorem sphereChartLaw_programMass_isLSC (d : ℕ) (hd : 0 < d)
    (a : Fin d → ℤ) (j : ℕ) :
    IsLSCIn (∅ : Set ℕ)
      (fun w _ => directionProgramMass (d+1) (sphereChartLaw d a) j w) := by
  exact directionProgramMass_isLSC_of_eventual_observations
    (d+1) j (sphereChartLaw d a) (sphereChartSampler d a)
    (sphereChartSampler_measurePreserving d a)
    (sphereProgramObservation d a j)
    (sphereProgramObservation_computable d a j)
    (fun b p k v hp hv =>
      sphereProgramObservation_sound d a j b p k v hp hv)
    (sphereProgramObservation_ae_exact d hd a j)

/-- A countable family of computable sampling laws whose common
null sets are spherical Hausdorff-null. -/
theorem exists_directionSamplingLaws (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)),
      (∀ i, μ i univ ≤ 1) ∧
      (∀ i j, IsLSCIn (∅ : Set ℕ)
        (fun w _ => directionProgramMass n (μ i) j w)) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, μ i S = 0) → directionSurfaceMeasure n S = 0) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hd : 0 < d := by omega
  refine ⟨sphereChartLawAt d, ?_, ?_, ?_⟩
  · intro i
    exact (sphereChartLawAt_univ d i).le
  · intro i j
    exact sphereChartLaw_programMass_isLSC d hd
      ((Encodable.decode (α := Fin d → ℤ) i).getD 0) j
  · exact sphereChartLawAt_jointNull d hd

/-- Lutz--Stull, Theorem 4.4: for a specified point, almost every
spherical direction satisfies both logarithmic independence
inequalities. -/
theorem sphericalDirectionIndependence_ae
    (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ e ∂directionSurfaceMeasure n,
      IsSphericalDirectionIndependent n z e := by
  obtain ⟨μ,hμ,hls,hnull⟩ := exists_directionSamplingLaws n hn
  exact sphericalDirectionIndependence_ae_of_samplingLaws n hn z μ hμ hls hnull

end Kolmogorov.PointToSet
