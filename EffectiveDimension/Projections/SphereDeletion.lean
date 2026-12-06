/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereReindex
import EffectiveDimension.Projections.SphereEquator
import EffectiveDimension.Projections.DirectionDeletion

/-! # Finite coordinate deletion for almost every direction -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

/-- First two coordinates of a reordered direction. Lutz–Stull,
Section 4.1 and Appendix A.1. -/
noncomputable def sphereOmittedPair {n : ℕ} (x : EuclideanSpace ℝ (Fin (2+n))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => x (Fin.castAdd n i))

/-- Retained coordinates of a reordered direction. Lutz–Stull,
Section 4.1 and Appendix A.1. -/
noncomputable def sphereRetainedBlock {n : ℕ} (x : EuclideanSpace ℝ (Fin (2+n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x (Fin.natAdd 2 i))

/-- Concatenating omitted and retained coordinates recovers the reordered
direction. Lutz–Stull, Section 4.1. -/
theorem spherePair_append_retained {n : ℕ} (x : EuclideanSpace ℝ (Fin (2+n))) :
    euclideanAppend (sphereOmittedPair x) (sphereRetainedBlock x) = x := by
  ext i
  induction i using Fin.addCases with
  | left j => simp [sphereOmittedPair]
  | right j => simp [sphereRetainedBlock]

/-- For a fixed oracle and almost every direction of ambient dimension
at least three, all coordinates are nonzero and the same-scale finite
conditional grid complexity of the omitted pair has eventual slope
1 minus gamma for every coordinate permutation and every positive gamma
below one. Lutz–Stull, Section 4.1, finite direction hypothesis. -/
theorem euclidean_ae_sphere_coarseGrid_deletion {n : ℕ} (hn : 0 < n) (A : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      (∀ i : Fin (2+n), e i ≠ 0) ∧
      ∀ π : Equiv.Perm (Fin (2+n)), ∀ γ : ℝ, 0 < γ → γ < 1 →
        let z := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        ∀ᶠ r : ℕ in atTop, (1-γ) * (r : ℝ) ≤
          (oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair z) r))
            (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock z) r)) : ℝ) := by
  have hN : (2+n)-1 = n+1 := by omega
  have hz := euclidean_ae_sphere_coordinates_ne_zero (2+n)
  have hd := euclidean_ae_sphere_permuted_lowerPointDimension (2+n) A
  rw [hN] at hz hd
  have hs : ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      e ∈ Metric.sphere 0 1 :=
    self_mem_ae_restrict isClosed_sphere.measurableSet
  filter_upwards [hz,hd,hs] with e he hedim hes
  refine ⟨he, ?_⟩
  intro π γ hγ hγ1
  let f := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π
  let z := f e
  have hz' : ‖z‖ = 1 := by
    change ‖f e‖ = 1
    rw [f.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using hes
  have hy : ∀ j : Fin n, sphereRetainedBlock z j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    apply abs_le.mp
    change |z (Fin.natAdd 2 j)| ≤ 1
    rw [← Real.norm_eq_abs, ← hz']
    exact PiLp.norm_apply_le z (Fin.natAdd 2 j)
  have hdim : ((n+1 : ℕ) : ℝ≥0∞) ≤
      (staticPointDimensions (euclideanPresentation (2+n)) A
        (euclideanAppend (sphereOmittedPair z) (sphereRetainedBlock z))).1 := by
    rw [spherePair_append_retained]
    exact hedim π
  exact directionDeletion_coarseGrid_eventually_ge hn A (sphereOmittedPair z)
    (sphereRetainedBlock z) hy hdim hγ hγ1

/-- Every ordered distinct coordinate pair can be put in the omitted
block by reindexing in the convention of PiLp. Lutz–Stull, Appendix A.1. -/
theorem spherePermutation_places_pair (n : ℕ) (i j : Fin (2+n)) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin (2+n)),
      π.symm (Fin.castAdd n (0 : Fin 2)) = i ∧
      π.symm (Fin.castAdd n (1 : Fin 2)) = j := by
  let a : Fin (2+n) := Fin.castAdd n (0 : Fin 2)
  let b : Fin (2+n) := Fin.castAdd n (1 : Fin 2)
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [a, b] at hv
  let p := Equiv.swap a i
  have hpa : p a = i := Equiv.swap_apply_left a i
  have hk : p b ≠ i := by
    intro h
    exact hab (p.injective (hpa.trans h.symm))
  let q := Equiv.swap (p b) j
  refine ⟨(p.trans q).symm, ?_, ?_⟩
  · change q (p a) = i
    rw [hpa]
    exact Equiv.swap_apply_of_ne_of_ne hk.symm hij
  · change q (p b) = j
    exact Equiv.swap_apply_left (p b) j

private theorem eventual_slope_uniform_constant {ι : Type*} [Finite ι]
    (u : ι → ℕ → ℝ) (hu : ∀ i r, 0 ≤ u i r)
    {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ i, ∀ᶠ r : ℕ in atTop, (1-γ) * (r : ℝ) ≤ u i r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (r : ℕ), (1-γ) * (r : ℝ) - C ≤ u i r := by
  have hall : ∀ᶠ r : ℕ in atTop, ∀ i, (1-γ) * (r : ℝ) ≤ u i r :=
    eventually_all.mpr h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  intro i r
  by_cases hr : N ≤ r
  · linarith only [hN r hr i, Nat.cast_nonneg (α := ℝ) N]
  · have hlt : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hr))
    have hp := mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) r)
    nlinarith only [hlt, hp, hu i r]

/-- The finite coordinate-deletion slope holds at all scales with a single
subtractive constant for every coordinate pair, after fixing the base
oracle, direction, and slope loss. Lutz–Stull, Section 4.1. -/
theorem euclidean_ae_sphere_coarseGrid_deletion_all_scales {n : ℕ}
    (hn : 0 < n) (A : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      (∀ i : Fin (2+n), e i ≠ 0) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (π : Equiv.Perm (Fin (2+n))) (r : ℕ),
          let z := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
          (1-γ) * (r : ℝ) - C ≤
            (oraclePrefixComplexityNat A
              (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair z) r))
              (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock z) r)) : ℝ) := by
  filter_upwards [euclidean_ae_sphere_coarseGrid_deletion hn A] with e he
  refine ⟨he.1, ?_⟩
  intro γ hγ hγ1
  let u (π : Equiv.Perm (Fin (2+n))) (r : ℕ) : ℝ :=
    let z := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
    oraclePrefixComplexityNat A
      (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair z) r))
      (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock z) r))
  exact eventual_slope_uniform_constant u (fun _ _ => Nat.cast_nonneg _)
    hγ (fun π => he.2 π γ hγ hγ1)

/-- The ambient-dimension-two form of the same good-direction event.
There is no retained coordinate condition. Lutz–Stull, Section 4.1. -/
theorem euclidean_ae_circle_coarseGrid_deletion_all_scales (A : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure (1 : ℝ) :
        Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1),
      (∀ i : Fin 2, e i ≠ 0) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ r : ℕ, (1-γ) * (r : ℝ) - C ≤
          (oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid e r)) : ℝ) := by
  have hN : (2-1 : ℕ) = 1 := rfl
  have hz := euclidean_ae_sphere_coordinates_ne_zero 2
  have hd := euclidean_ae_sphere_lowerPointDimension 2 A
  simp only [hN, Nat.cast_one, NNReal.coe_one] at hz hd
  filter_upwards [hz,hd] with e he hdim
  refine ⟨he, ?_⟩
  intro γ hγ hγ1
  let u (_ : Unit) (r : ℕ) : ℝ :=
    oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid e r))
  obtain ⟨C, hC, h⟩ := eventual_slope_uniform_constant u (fun _ _ => Nat.cast_nonneg _)
    hγ (fun _ => directionDeletion_planar_coarseGrid_eventually_ge A e hdim hγ hγ1)
  exact ⟨C, hC, h ()⟩

end Kolmogorov.PointToSet
