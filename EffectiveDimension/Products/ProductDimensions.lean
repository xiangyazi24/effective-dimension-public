/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ConditionalDimension
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lower Hausdorff dimension of Euclidean products

Only inequality (7) of Neil Lutz's product theorem is treated.
The oracle used for the first-coordinate point is selected after
the second-coordinate point has been chosen; the compiled chain
rule then produces the joint point in the original (first, second)
coordinate order.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Section 5, Theorem 9, inequality (7).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem euclideanProduct_iSup_subtype
    {α β : Type*} [CompleteLattice β]
    (S : Set α) (f : α → β) :
    (⨆ x : {x // x ∈ S}, f x.1) = ⨆ x ∈ S, f x := by
  apply le_antisymm
  · apply iSup_le
    intro x
    exact le_iSup_of_le x.1 (le_iSup_of_le x.2 le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    exact le_iSup_of_le (⟨x, hx⟩ : {x // x ∈ S}) le_rfl

/-- Every fixed oracle admits product points whose joint lower
dimension has supremum at least the sum of the Hausdorff
dimensions of two nonempty factors. The point oracle for the second coordinate is introduced only
after that coordinate has been chosen, before selecting the first.
Lutz (2017), Theorem 9, inequality (7), point-to-set step. -/
theorem euclideanProduct_high_point_sup
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty)
    (A : Set ℕ) :
    dimH E + dimH F ≤
      ⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).1 := by
  let XE := {x : EuclideanSpace ℝ (Fin m) // x ∈ E}
  let YF := {y : EuclideanSpace ℝ (Fin n) // y ∈ F}
  obtain ⟨x₀, hx₀⟩ := hE
  obtain ⟨y₀, hy₀⟩ := hF
  let : Nonempty XE := ⟨⟨x₀, hx₀⟩⟩
  let : Nonempty YF := ⟨⟨y₀, hy₀⟩⟩
  have hFsup :
      dimH F ≤
        ⨆ y : YF,
          (staticPointDimensions (euclideanPresentation n)
            A y.1).1 := by
    calc
      dimH F ≤
        ⨆ y ∈ F,
          (staticPointDimensions (euclideanPresentation n)
            A y).1 :=
        hausdorffLeSupPointDimension (euclideanPresentation n) F A
      _ = _ := by
        symm
        exact euclideanProduct_iSup_subtype F
          (fun y => (staticPointDimensions
            (euclideanPresentation n) A y).1)
  have hEsup (y : YF) :
      dimH E ≤
        ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation m)
            (oracleJoin A (euclideanPointOracle n y.1)) x.1).1 := by
    calc
      dimH E ≤
        ⨆ x ∈ E,
          (staticPointDimensions (euclideanPresentation m)
            (oracleJoin A (euclideanPointOracle n y.1)) x).1 :=
        hausdorffLeSupPointDimension
          (euclideanPresentation m) E
          (oracleJoin A (euclideanPointOracle n y.1))
      _ = _ := by
        symm
        exact euclideanProduct_iSup_subtype E
          (fun x => (staticPointDimensions
            (euclideanPresentation m)
            (oracleJoin A (euclideanPointOracle n y.1)) x).1)
  have hEach (y : YF) :
      (staticPointDimensions (euclideanPresentation n) A y.1).1 +
        dimH E ≤
      ⨆ x : XE,
        (staticPointDimensions (euclideanPresentation (m + n)) A
          (euclideanAppend x.1 y.1)).1 := by
    calc
      (staticPointDimensions (euclideanPresentation n) A y.1).1 +
          dimH E ≤
        (staticPointDimensions (euclideanPresentation n) A y.1).1 +
          (⨆ x : XE, (staticPointDimensions
            (euclideanPresentation m)
            (oracleJoin A (euclideanPointOracle n y.1)) x.1).1) :=
        add_le_add le_rfl (hEsup y)
      _ = ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation n) A y.1).1 +
            (staticPointDimensions (euclideanPresentation m)
              (oracleJoin A (euclideanPointOracle n y.1)) x.1).1 := by
        rw [ENNReal.add_iSup]
      _ ≤ ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n)) A
            (euclideanAppend x.1 y.1)).1 := by
        apply iSup_le
        intro x
        exact le_iSup_of_le x
          (euclideanProduct_pointwise_oracle_chain_right
            m n hm hn A x.1 y.1)
  have hJoint :
      dimH F + dimH E ≤
        ⨆ y : YF, ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n))
            A (euclideanAppend x.1 y.1)).1 := by
    calc
      dimH F + dimH E ≤
          (⨆ y : YF,
            (staticPointDimensions (euclideanPresentation n)
              A y.1).1) + dimH E :=
        add_le_add hFsup le_rfl
      _ = ⨆ y : YF,
          (staticPointDimensions (euclideanPresentation n)
            A y.1).1 + dimH E := by
        rw [ENNReal.iSup_add]
      _ ≤ ⨆ y : YF, ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n))
            A (euclideanAppend x.1 y.1)).1 := by
        apply iSup_le
        intro y
        exact le_iSup_of_le y (hEach y)
  calc
    dimH E + dimH F = dimH F + dimH E := add_comm _ _
    _ ≤ ⨆ y : YF, ⨆ x : XE,
        (staticPointDimensions (euclideanPresentation (m + n))
          A (euclideanAppend x.1 y.1)).1 := hJoint
    _ ≤ ⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).1 := by
      apply iSup_le
      intro y
      apply iSup_le
      intro x
      exact le_iSup_of_le (euclideanAppend x.1 y.1)
        (le_iSup_of_le
          (euclideanAppend_mem_productSet x.2 y.2) le_rfl)

/-- Every fixed oracle and every strict subdimension of the
sum of factor dimensions contain an actual product witness.
The oracle for the second coordinate is chosen after that
point, then the first factor witness is selected. Lutz (2017), Theorem 9, inequality (7), witness form. -/
theorem euclideanProduct_high_point_of_lt
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty)
    (A : Set ℕ) (t : ℝ≥0∞)
    (ht : t < dimH E + dimH F) :
    ∃ x ∈ E, ∃ y ∈ F,
      t ≤ (staticPointDimensions
        (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 := by
  have hsup := euclideanProduct_high_point_sup
    m n hm hn E F hE hF A
  have hstrict :
      t < ⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).1 := ht.trans_le hsup
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hstrict
  obtain ⟨hzProd, hzDim⟩ := lt_iSup_iff.mp hz
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (euclideanProductSet_mem_iff m n E F z).mp hzProd
  subst z
  exact ⟨x, hx, y, hy, hzDim.le⟩


/-- For every base oracle and positive real accuracy there is
a product point whose joint lower effective dimension is at
least the Hausdorff sum minus that accuracy. This includes
zero-dimensional factors and preserves the nonempty condition.
Lutz (2017), Theorem 9, inequality (7), quantitative witness. -/
theorem euclideanProduct_high_point
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty)
    (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ E, ∃ y ∈ F,
      ENNReal.ofReal
        ((dimH E).toReal + (dimH F).toReal - ε) ≤
        (staticPointDimensions
          (euclideanPresentation (m + n)) A
          (euclideanAppend x y)).1 := by
  have hfiniteE : dimH E ≠ ⊤ := Real.dimH_ne_top E
  have hfiniteF : dimH F ≠ ⊤ := Real.dimH_ne_top F
  have hfinite :
      dimH E + dimH F ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨hfiniteE, hfiniteF⟩
  have hreal :
      (dimH E + dimH F).toReal =
        (dimH E).toReal + (dimH F).toReal :=
    ENNReal.toReal_add hfiniteE hfiniteF
  by_cases hzero : dimH E + dimH F = 0
  · obtain ⟨x, hx⟩ := hE
    obtain ⟨y, hy⟩ := hF
    have hsumReal :
        (dimH E).toReal + (dimH F).toReal = 0 := by
      simpa only [hzero, ENNReal.toReal_zero] using hreal.symm
    refine ⟨x, hx, y, hy, ?_⟩
    rw [hsumReal]
    simp only [zero_sub]
    have hh : ENNReal.ofReal (-ε) = 0 :=
      ENNReal.ofReal_of_nonpos (by linarith only [hε])
    rw [hh]
    exact bot_le
  · have hpos : 0 < dimH E + dimH F :=
      lt_of_le_of_ne bot_le (Ne.symm hzero)
    have htarget :
        ENNReal.ofReal
          ((dimH E).toReal + (dimH F).toReal - ε) <
            dimH E + dimH F := by
      by_cases he :
          0 ≤ (dimH E).toReal + (dimH F).toReal - ε
      · apply (ENNReal.ofReal_lt_iff_lt_toReal he hfinite).2
        rw [hreal]
        linarith only [hε]
      · have hh :
            ENNReal.ofReal
              ((dimH E).toReal + (dimH F).toReal - ε) = 0 :=
          ENNReal.ofReal_of_nonpos (le_of_not_ge he)
        rw [hh]
        exact hpos
    exact euclideanProduct_high_point_of_lt
      m n hm hn E F hE hF A _ htarget

/-- The lower Hausdorff dimension of a nonempty Euclidean
product is at least the sum of the Hausdorff dimensions of
its factors. This is Lutz (2017), Theorem 9, inequality (7);
no packing-dimension convention is needed. -/
theorem euclideanProduct_dimension_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty) :
    dimH E + dimH F ≤ dimH (euclideanProductSet m n E F) := by
  rw [classicalPointToSet
    (euclideanPresentation (m + n))
    (euclideanProductSet m n E F)]
  apply le_iInf
  intro A
  exact euclideanProduct_high_point_sup
    m n hm hn E F hE hF A

end Kolmogorov.PointToSet
