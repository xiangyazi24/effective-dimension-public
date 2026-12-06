/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.TheoremE.FactorialPackingGeometry
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology

/-!
# The factorial metric and its compact hyperspace

The first-difference ultrametric from the factorial product in the
discussion of actual-diameter packing and the hyperspace construction
in Lutz, Lutz, and Mayordomo, Theorem 5.2.

The metric is selected only once. All subsequent base-space and
hyperspace distances use that same metric and its induced topology.
-/

namespace Kolmogorov.PointToSet

open TopologicalSpace Metric

noncomputable section

/-- The compact first-difference metric with factorial scales used for
the factorial product in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def IsFactorialMetric (m : MetricSpace FactorialProduct) : Prop :=
  letI : MetricSpace FactorialProduct := m
  CompactSpace FactorialProduct ∧
    (∀ x y z : FactorialProduct,
      dist x z ≤ max (dist x y) (dist y z)) ∧
    (∀ x y : FactorialProduct, ∀ n : ℕ,
      (∀ j < n, x j = y j) →
      x n ≠ y n → dist x y = factorialScale n)

/-- The factorial product admits a compact first-difference ultrametric,
as required in the factorial geometry for Lutz–Lutz–Mayordomo,
Theorem 5.2. -/
theorem exists_factorialMetric :
    ∃ m : MetricSpace FactorialProduct, IsFactorialMetric m := by
  obtain ⟨m, P, hc, hu, hd⟩ := exists_compact_factorialProduct
  exact ⟨m, ⟨hc, hu, hd⟩⟩

/-- One selected factorial metric for the compact hyperspace in
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
noncomputable instance factorialProductMetricSpace :
    MetricSpace FactorialProduct :=
  Classical.choose exists_factorialMetric

/-- The chosen factorial metric satisfies the compactness, strong
triangle inequality, and first-difference formula used in
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialMetric_spec :
    IsFactorialMetric (inferInstance : MetricSpace FactorialProduct) :=
  Classical.choose_spec exists_factorialMetric

/-- Compactness of the factorial ultrametric product considered for
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
instance factorialProductCompactSpace : CompactSpace FactorialProduct :=
  factorialMetric_spec.1

/-- The strong triangle inequality of the factorial first-difference
metric, as used in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialProduct_ultrametric
    (x y z : FactorialProduct) :
    dist x z ≤ max (dist x y) (dist y z) :=
  factorialMetric_spec.2.1 x y z

/-- The exact distance of two sequences first differing at coordinate
n, with the zero-based scales of Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialProduct_first_difference
    (x y : FactorialProduct) (n : ℕ)
    (hagree : ∀ j < n, x j = y j) (hdiff : x n ≠ y n) :
    dist x y = factorialScale n :=
  factorialMetric_spec.2.2 x y n hagree hdiff

/-- There are at least two branches in every factorial coordinate,
including the initial coordinate of the product in the construction
for Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialBranching_two_le (n : ℕ) :
    2 ≤ factorialBranching n := by
  by_cases hn : n = 0
  · subst n
    norm_num [factorialBranching]
  · simp only [factorialBranching, hn, ↓reduceIte]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n.factorial :=
        Nat.pow_le_pow_right (by norm_num) (Nat.factorial_pos n)

/-- The factorial branching factors are positive, including level zero,
as in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialBranching_pos (n : ℕ) :
    0 < factorialBranching n :=
  lt_of_lt_of_le (by norm_num) (factorialBranching_two_le n)

/-- A point of the factorial product used in the hyperspace model
of Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialZero : FactorialProduct :=
  fun n => ⟨0, factorialBranching_pos n⟩

/-- The first branching factor is two in the zero-based factorial
product of Lutz–Lutz–Mayordomo, Theorem 5.2. -/
@[simp] theorem factorialBranching_zero :
    factorialBranching 0 = 2 := by
  norm_num [factorialBranching]

/-- The first distance scale is one in the zero-based factorial
product of Lutz–Lutz–Mayordomo, Theorem 5.2. -/
@[simp] theorem factorialScale_zero :
    factorialScale 0 = 1 := by
  norm_num [factorialScale]

/-- The hyperspace of nonempty compact subsets of the factorial product,
with the Hausdorff metric of Lutz–Lutz–Mayordomo, Theorem 5.2. -/
abbrev FactorialHyperspace : Type :=
  TopologicalSpace.NonemptyCompacts FactorialProduct

/-- The nonempty-compact hyperspace is compact because the factorial
product is compact, as required in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_compact :
    CompactSpace FactorialHyperspace := inferInstance

/-- The metric on the nonempty-compact hyperspace is exactly the
Hausdorff distance of its carriers, Lutz–Lutz–Mayordomo,
Theorem 5.2. -/
theorem factorialHyperspace_dist
    (K L : FactorialHyperspace) :
    dist K L =
      Metric.hausdorffDist (K : Set FactorialProduct)
        (L : Set FactorialProduct) :=
  TopologicalSpace.NonemptyCompacts.dist_eq

/-- The extended metric on nonempty compact subsets is their
Hausdorff edistance, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_edist
    (K L : FactorialHyperspace) :
    edist K L =
      Metric.hausdorffEDist (K : Set FactorialProduct)
        (L : Set FactorialProduct) := by
  rfl

end

end Kolmogorov.PointToSet
