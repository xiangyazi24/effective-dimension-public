/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereDeletion
import EffectiveDimension.Projections.DirectionGridOracle
import EffectiveDimension.Projections.ProjectionOracleOrder
import KolmogorovMathlib.Oracle.Joins

/-! # Direction and oracle setup for arbitrary-set projection estimates -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped Topology ENNReal Computability

private theorem sphereOmittedPair_plane_eq_self (v : EuclideanSpace ℝ (Fin (2+0))) :
    sphereOmittedPair (n := 0) v = v := by
  ext i
  rfl

private theorem projectionDirection_plane_ae (B : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure (1 : ℝ) :
        Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1),
      ‖e‖ = 1 ∧ (∀ i, e i ≠ 0) ∧
      ∀ loss : ℝ, 0 < loss → loss < 1 → ∃ D : ℝ, 0 ≤ D ∧
        ∀ (π : Equiv.Perm (Fin 2)) (u : ℕ),
          let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
          (1-loss) * (u : ℝ) - D ≤
            (oraclePrefixComplexityNat B
              (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair (n := 0) v) u))
              (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) v) u)) : ℝ) := by
  have hs : ∀ᵐ e ∂(Measure.hausdorffMeasure (1 : ℝ) :
      Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1),
        e ∈ Metric.sphere 0 1 :=
    self_mem_ae_restrict isClosed_sphere.measurableSet
  have hne := euclidean_ae_sphere_coordinates_ne_zero 2
  have hdim := euclidean_ae_sphere_permuted_lowerPointDimension 2 B
  simp only [show (2-1 : ℕ) = 1 by decide, Nat.cast_one] at hne hdim
  filter_upwards [hs, hne, hdim] with e he hne hdim
  refine ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using he, hne, ?_⟩
  intro loss hloss hloss1
  let v (π : Equiv.Perm (Fin 2)) :=
    LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let G := rationalEuclideanVectorCode 0 (fun j : Fin 0 => Fin.elim0 j)
  obtain ⟨c,hc⟩ := oracle_condition_map_le B (fun _ : BitString => G) (Computable.const G)
  have hEvent (π : Equiv.Perm (Fin 2)) :
      ∀ᶠ u : ℕ in atTop, (1-loss) * (u : ℝ) ≤
        (oracleComplexity B (rationalEuclideanVectorCode 2 (realDyadicGrid (v π) u)) : ℝ) :=
    directionDeletion_planar_coarseGrid_eventually_ge B (v π) (hdim π) hloss hloss1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hEvent)
  refine ⟨(N : ℝ) + (c : ℝ), by positivity, ?_⟩
  intro π u
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid (v π) u)
  have hG : rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) (v π)) u) = G := by
    congr 1
    funext j
    exact Fin.elim0 j
  change _ ≤ (oraclePrefixComplexityNat B
    (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair (n := 0) (v π)) u))
    (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) (v π)) u)) : ℝ)
  rw [sphereOmittedPair_plane_eq_self, hG]
  change _ ≤ (oraclePrefixComplexityNat B X G : ℝ)
  have hc' : (oracleComplexity B X : ℝ) ≤ (oraclePrefixComplexityNat B X G : ℝ) + (c : ℝ) := by
    exact_mod_cast hc X []
  by_cases hu : N ≤ u
  · linarith only [hN u hu π, hc', Nat.cast_nonneg (α := ℝ) N]
  · have hlt : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hu)
    have h0 : (0 : ℝ) ≤ oraclePrefixComplexityNat B X G := Nat.cast_nonneg _
    nlinarith only [hlt, h0, mul_nonneg hloss.le (Nat.cast_nonneg (α := ℝ) u),
      Nat.cast_nonneg (α := ℝ) c]

/-- In every dimension at least two, almost every spherical direction
has the finite ordered-grid slope for every permitted loss. This
includes an empty retained block in ambient dimension two. -/
theorem projectionDirection_good_ae (n : ℕ) (B : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      ‖e‖ = 1 ∧ (∀ i, e i ≠ 0) ∧
      ∀ loss : ℝ, 0 < loss → loss < 1 → ∃ D : ℝ, 0 ≤ D ∧
        ∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ),
          let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
          (1-loss) * (u : ℝ) - D ≤
            (oraclePrefixComplexityNat B
              (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
              (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ) := by
  cases n with
  | zero => simpa only [Nat.zero_add, Nat.cast_one, Nat.add_zero] using projectionDirection_plane_ae B
  | succ n =>
    have hs : ∀ᵐ e ∂(Measure.hausdorffMeasure (((n+1)+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+(n+1))))).restrict (Metric.sphere 0 1),
          e ∈ Metric.sphere 0 1 :=
      self_mem_ae_restrict isClosed_sphere.measurableSet
    filter_upwards [hs, euclidean_ae_sphere_coarseGrid_deletion_all_scales (Nat.succ_pos n) B] with e he hg
    exact ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using he, hg⟩

/-- A single auxiliary oracle extends both requested oracles and
computes the direction and every reordered direction. The quantifier
does not make the direction random in this stronger oracle. -/
theorem projectionDirection_upperCone {n : ℕ} (B A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin (2+n))) :
    ∃ O : Set ℕ,
      charOracle B ≤ᵀ charOracle O ∧ charOracle A ≤ᵀ charOracle O ∧
      charOracle (pointOracle e) ≤ᵀ charOracle O ∧
      ∀ π : Equiv.Perm (Fin (2+n)), charOracle (pointOracle
        (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)) ≤ᵀ charOracle O := by
  classical
  let enc : Encodable (Equiv.Perm (Fin (2+n))) := Fintype.toEncodable _
  obtain ⟨V,hV⟩ := @pointOracle_family_upperCone (Equiv.Perm (Fin (2+n))) enc (2+n)
    (fun π : Equiv.Perm (Fin (2+n)) =>
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)
  let J := oracleJoin B A
  let W := oracleJoin J (pointOracle e)
  let O := oracleJoin W V
  have hW : charOracle W ≤ᵀ charOracle O := oracle_joins W V
  have hJ : charOracle J ≤ᵀ charOracle O := (oracle_joins J (pointOracle e)).trans hW
  refine ⟨O, (oracle_joins B A).trans hJ, (oracle_joins_right B A).trans hJ,
    (oracle_joins_right J (pointOracle e)).trans hW, ?_⟩
  exact fun π => (hV π).trans (oracle_joins_right W V)

end Kolmogorov.PointToSet
