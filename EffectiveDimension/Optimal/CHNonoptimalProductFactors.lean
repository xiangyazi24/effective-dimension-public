/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.RegularFactorDimensions
import EffectiveDimension.Optimal.CHNonoptimalProducts
import EffectiveDimension.Products.ProductDimensions
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Products.BlockSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euclidean product steps for nonoptimal Hausdorff oracles

A singleton factor preserves the dimension of the other factor.
The regular unit-interval attractor raises dimension by one.
In both cases the regular first factor transfers nonoptimality
from the second factor.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, Theorem 9; D. M. Stull, Lemma 21 and Theorem 22.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem euclideanProduct_dimension_swap_le
    (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (G : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n F G) ≤
      dimH (euclideanProductSet n m G F) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle
    (euclideanPresentation (n + m))
    (euclideanProductSet n m G F)
  refine (hausdorffLeSupPointDimension
    (euclideanPresentation (m + n))
    (euclideanProductSet m n F G) A).trans ?_
  refine iSup_le fun z => iSup_le fun hz => ?_
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  rw [euclideanAppend_dimension_swap m n A x y]
  exact (le_iSup_of_le (euclideanAppend y x)
    (le_iSup_of_le
      (f := fun _ : euclideanAppend y x ∈
        euclideanProductSet n m G F =>
        (staticPointDimensions (euclideanPresentation (n + m))
          A (euclideanAppend y x)).1)
      ⟨y, hy, x, hx, rfl⟩ le_rfl)).trans hA

private theorem euclideanProduct_dimension_swap
    (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (G : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n F G) =
      dimH (euclideanProductSet n m G F) :=
  le_antisymm
    (euclideanProduct_dimension_swap_le m n F G)
    (euclideanProduct_dimension_swap_le n m G F)

/-- Adjoining an origin preserves Hausdorff dimension and
nonoptimality of a nonempty second factor. Stull, Theorem 22. -/
theorem singletonProduct_step
    (n : ℕ) (hn : 0 < n)
    (G : Set (EuclideanSpace ℝ (Fin n)))
    (hGnonempty : G.Nonempty)
    (t : ℝ)
    (hGdimension : dimH G = ENNReal.ofReal t)
    (hGnonoptimal : ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) G A) :
    (euclideanProductSet 1 n
      ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) G).Nonempty ∧
    dimH (euclideanProductSet 1 n
      ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) G) =
        ENNReal.ofReal t ∧
    ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation (1 + n))
        (euclideanProductSet 1 n
          ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) G) A := by
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  have hFnonempty : F.Nonempty := ⟨0, Set.mem_singleton _⟩
  have hFdim : dimH F = 0 := by
    simp [F]
  have hFpacking : metricPackingDimension F = 0 := by
    simpa [F] using metricPackingDimension_singleton_euclidean 1
  have hproductNonempty :
      (euclideanProductSet 1 n F G).Nonempty := by
    obtain ⟨y, hy⟩ := hGnonempty
    exact ⟨euclideanAppend 0 y,
      ⟨0, Set.mem_singleton _, y, hy, rfl⟩⟩
  have hlower :
      ENNReal.ofReal t ≤ dimH (euclideanProductSet 1 n F G) := by
    have h := euclideanProduct_dimension_lower
      1 n (by decide) hn F G hFnonempty hGnonempty
    rw [hFdim, hGdimension] at h
    simpa using h
  have hupperSwap :
      dimH (euclideanProductSet n 1 G F) ≤
        dimH G + metricPackingDimension F :=
    euclideanProduct_dimension_hausdorff_upper
      n 1 hn (by decide) G F
  have hupper :
      dimH (euclideanProductSet 1 n F G) ≤ ENNReal.ofReal t := by
    calc
      dimH (euclideanProductSet 1 n F G) =
          dimH (euclideanProductSet n 1 G F) :=
        euclideanProduct_dimension_swap 1 n F G
      _ ≤ dimH G + metricPackingDimension F := hupperSwap
      _ = ENNReal.ofReal t := by
        rw [hGdimension, hFpacking]
        simp
  have hdim :
      dimH (euclideanProductSet 1 n F G) = ENNReal.ofReal t :=
    le_antisymm hupper hlower
  have hnonoptimal :=
    euclideanProduct_not_optimal_of_not_optimal_right
      1 n (by decide) hn F G hFnonempty
      (by simpa [F] using singleton_euclidean_regular 1)
      hGnonoptimal
  exact ⟨by simpa [F] using hproductNonempty,
    by simpa [F] using hdim, hnonoptimal⟩

/-- Adjoining the regular unit-interval attractor raises Hausdorff
dimension by one and preserves nonoptimality of the second factor.
Stull, Lemma 21 and Theorem 22. -/
theorem unitIntervalProduct_step
    (n : ℕ) (hn : 0 < n)
    (G : Set (EuclideanSpace ℝ (Fin n)))
    (hGnonempty : G.Nonempty)
    (t : ℝ) (ht : 0 ≤ t)
    (hGdimension : dimH G = ENNReal.ofReal t)
    (hGnonoptimal : ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) G A) :
    (euclideanProductSet 1 n unitRegularSet G).Nonempty ∧
    dimH (euclideanProductSet 1 n unitRegularSet G) =
        ENNReal.ofReal (1 + t) ∧
    ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation (1 + n))
        (euclideanProductSet 1 n unitRegularSet G) A := by
  have hFnonempty : unitRegularSet.Nonempty :=
    unitRegularSet_nonempty
  have hFdim : dimH unitRegularSet = ENNReal.ofReal 1 :=
    unitRegularSet_dimH
  have hFpacking :
      metricPackingDimension unitRegularSet = ENNReal.ofReal 1 :=
    unitRegularSet_metricPackingDimension
  have hproductNonempty :
      (euclideanProductSet 1 n unitRegularSet G).Nonempty := by
    obtain ⟨x, hx⟩ := hFnonempty
    obtain ⟨y, hy⟩ := hGnonempty
    exact ⟨euclideanAppend x y, ⟨x, hx, y, hy, rfl⟩⟩
  have hsum :
      ENNReal.ofReal 1 + ENNReal.ofReal t =
        ENNReal.ofReal (1 + t) := by
    rw [ENNReal.ofReal_add (by norm_num) ht]
  have hlower :
      ENNReal.ofReal (1 + t) ≤
        dimH (euclideanProductSet 1 n unitRegularSet G) := by
    have h := euclideanProduct_dimension_lower
      1 n (by decide) hn unitRegularSet G hFnonempty hGnonempty
    calc
      ENNReal.ofReal (1 + t) =
          dimH unitRegularSet + dimH G := by
        rw [hFdim, hGdimension]
        exact hsum.symm
      _ ≤ dimH (euclideanProductSet 1 n unitRegularSet G) := h
  have hupperSwap :
      dimH (euclideanProductSet n 1 G unitRegularSet) ≤
        dimH G + metricPackingDimension unitRegularSet :=
    euclideanProduct_dimension_hausdorff_upper
      n 1 hn (by decide) G unitRegularSet
  have hupper :
      dimH (euclideanProductSet 1 n unitRegularSet G) ≤
        ENNReal.ofReal (1 + t) := by
    calc
      dimH (euclideanProductSet 1 n unitRegularSet G) =
          dimH (euclideanProductSet n 1 G unitRegularSet) :=
        euclideanProduct_dimension_swap 1 n unitRegularSet G
      _ ≤ dimH G + metricPackingDimension unitRegularSet := hupperSwap
      _ = ENNReal.ofReal (1 + t) := by
        rw [hGdimension, hFpacking]
        rw [add_comm, hsum]
  have hdim :
      dimH (euclideanProductSet 1 n unitRegularSet G) =
        ENNReal.ofReal (1 + t) :=
    le_antisymm hupper hlower
  have hnonoptimal :=
    euclideanProduct_not_optimal_of_not_optimal_right
      1 n (by decide) hn unitRegularSet G hFnonempty
      unitRegularSet_regular hGnonoptimal
  exact ⟨hproductNonempty, hdim, hnonoptimal⟩

end Kolmogorov.PointToSet
