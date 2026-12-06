/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.MoranFalconer
import EffectiveDimension.SelfSimilar.VariableRatioCylinders
import EffectiveDimension.Products.ProductDimensions
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Optimal.CHNonoptimalProducts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The regular Cantor factor for Stull's critical product

The two similarities of ratio one quarter and translations zero and
three quarters have the open interval as an OSC witness. Their attractor
has Hausdorff and metric packing dimension one half. Its product with a
one-dimensional set of Hausdorff dimension one half and no optimal
Hausdorff oracle has dimension one and still has no optimal oracle.

D. M. Stull, Optimal Oracles for Point-to-Set Principles, Lemma 18
and Theorem 22; Lutz–Mayordomo, Corollary 6.7.
-/

namespace Kolmogorov.PointToSet

open Metric
open scoped Topology ENNReal

noncomputable section

private def halfCantorOnePoint (t : ℝ) : VariableRatioSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => t)

private theorem halfCantorOneDist (x y : VariableRatioSpace 1) :
    dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq]
  simp

private def halfCantorShift (i : Fin 2) : ℝ :=
  (3 / 4 : ℝ) * (i.val : ℝ)

private def halfCantorStep (i : Fin 2) (x : VariableRatioSpace 1) :
    VariableRatioSpace 1 :=
  halfCantorOnePoint (x 0 / 4 + halfCantorShift i)

private theorem halfCantorStep_dist (i : Fin 2)
    (x y : VariableRatioSpace 1) :
    dist (halfCantorStep i x) (halfCantorStep i y) =
      (1 / 4 : ℝ) * dist x y := by
  calc
    dist (halfCantorStep i x) (halfCantorStep i y) =
        dist ((halfCantorStep i x) 0) ((halfCantorStep i y) 0) :=
      halfCantorOneDist _ _
    _ = (1 / 4 : ℝ) * dist (x 0) (y 0) := by
      rw [Real.dist_eq, Real.dist_eq]
      simp only [halfCantorStep, halfCantorOnePoint]
      have hsub :
          (x 0 / 4 + halfCantorShift i) -
              (y 0 / 4 + halfCantorShift i) =
            (x 0 - y 0) / 4 := by
        ring
      rw [hsub, abs_div]
      norm_num
      ring
    _ = (1 / 4 : ℝ) * dist x y := by
      rw [halfCantorOneDist]

private theorem halfCantorStep_surjective (i : Fin 2) :
    Function.Surjective (halfCantorStep i) := by
  intro y
  refine ⟨halfCantorOnePoint (4 * (y 0 - halfCantorShift i)), ?_⟩
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [halfCantorStep, halfCantorOnePoint]

/-- The two contraction ratios of the quarter-scale Cantor system.
Lutz–Mayordomo (2008), equation (1.1). -/
def halfCantorRatios : VariableRatioSystem 2 where
  card_ge_two := le_rfl
  ratio := fun _ => (1 / 4 : ℝ)
  ratio_pos := by intro i; norm_num
  ratio_lt_one := by intro i; norm_num

/-- The two onto similarities have ratio one quarter and translations
zero and three quarters.
Lutz–Mayordomo (2008), Sections 3–4. -/
def halfCantorIFS : VariableRatioIFS 1 2 where
  ratios := halfCantorRatios
  step := halfCantorStep
  step_dist := by
    intro i x y
    exact halfCantorStep_dist i x y
  step_surjective := by
    intro i
    exact halfCantorStep_surjective i

/-- The open interval in the sole Euclidean coordinate.
Lutz–Mayordomo (2008), Section 3, open set condition. -/
def halfCantorOpenInterval : Set (VariableRatioSpace 1) :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-- The quarter-scale Cantor similarities satisfy the open set condition
with the open unit interval.
Lutz–Mayordomo (2008), Section 3. -/
theorem halfCantorIFS_openSetCondition :
    VariableRatioOSC halfCantorIFS halfCantorOpenInterval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨halfCantorOnePoint (1 / 2), ?_⟩
    norm_num [halfCantorOpenInterval, halfCantorOnePoint]
  · change IsOpen
      ((fun x : VariableRatioSpace 1 => x 0) ⁻¹' Set.Ioo (0 : ℝ) 1)
    have hcoord : Continuous
        (fun x : VariableRatioSpace 1 => x (0 : Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).preimage hcoord
  · have hsub :
        halfCantorOpenInterval ⊆
          Metric.closedBall (0 : VariableRatioSpace 1) 1 := by
      intro x hx
      change 0 < x 0 ∧ x 0 < 1 at hx
      rw [Metric.mem_closedBall, halfCantorOneDist]
      simpa [Real.dist_eq, abs_of_nonneg hx.1.le] using hx.2.le
    exact Metric.isBounded_closedBall.subset hsub
  · intro i z hz
    rcases hz with ⟨x, hx, rfl⟩
    change 0 < x 0 / 4 + halfCantorShift i ∧
      x 0 / 4 + halfCantorShift i < 1
    change 0 < x 0 ∧ x 0 < 1 at hx
    fin_cases i <;> simp [halfCantorShift] <;>
      constructor <;> nlinarith [hx.1, hx.2]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    change 0 < x 0 ∧ x 0 < 1 at hx
    change 0 < y 0 ∧ y 0 < 1 at hy
    have h := congrArg (fun v : VariableRatioSpace 1 => v 0) hxy
    simp [halfCantorIFS, halfCantorStep, halfCantorOnePoint] at h
    have hcoord :
        x 0 / 4 + halfCantorShift i =
          y 0 / 4 + halfCantorShift j := h.symm
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · norm_num [halfCantorShift] at hcoord
      linarith [hx.2, hy.1]
    · norm_num [halfCantorShift] at hcoord
      linarith [hx.1, hy.2]
    · exact hij rfl

/-- The quarter-scale Cantor system has similarity dimension one half.
The Moran equation is 2 * (1/4)^(1/2) = 1.
Lutz–Mayordomo (2008), equation (1.1). -/
theorem halfCantorSimilarityDimension :
    IsSimilarityDimension halfCantorRatios (1 / 2 : ℝ) := by
  constructor
  · norm_num
  · unfold similarityPowerSum
    rw [Fin.sum_univ_succ]
    have hroot : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    norm_num [halfCantorRatios, hroot]

/-- The one-dimensional quarter-scale Cantor attractor, as the range of
its symbolic coding map.
Lutz–Mayordomo (2008), Theorem 4.6. -/
def halfCantorSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (variableCodingMap halfCantorIFS)

/-- The quarter-scale Cantor attractor is nonempty.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem halfCantorSet_nonempty : halfCantorSet.Nonempty := by
  refine ⟨variableCodingMap halfCantorIFS (fun _ => (0 : Fin 2)), ?_⟩
  exact ⟨fun _ => (0 : Fin 2), rfl⟩

/-- Hausdorff dimension of the quarter-scale Cantor attractor is one half.
Lutz–Mayordomo (2008), Corollary 6.7, Moran–Falconer theorem. -/
theorem halfCantorSet_dimH :
    dimH halfCantorSet = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := variableRatioAttractor_moranFalconer
    (n := 1) (k := 2) (by decide)
    halfCantorIFS halfCantorIFS_openSetCondition
    (1 / 2 : ℝ) halfCantorSimilarityDimension
  simpa only [halfCantorSet] using h.1

/-- Metric packing dimension of the quarter-scale Cantor attractor is
one half.
Lutz–Mayordomo (2008), Corollary 6.7, Moran–Falconer theorem. -/
theorem halfCantorSet_metricPackingDimension :
    metricPackingDimension halfCantorSet =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := variableRatioAttractor_moranFalconer
    (n := 1) (k := 2) (by decide)
    halfCantorIFS halfCantorIFS_openSetCondition
    (1 / 2 : ℝ) halfCantorSimilarityDimension
  simpa only [halfCantorSet] using h.2

/-- The quarter-scale Cantor attractor is regular for the
Hausdorff/packing product theorem.
Stull, Lemma 21. -/
theorem halfCantorSet_regular :
    dimH halfCantorSet = metricPackingDimension halfCantorSet := by
  rw [halfCantorSet_dimH, halfCantorSet_metricPackingDimension]

private theorem halfCantorProduct_dimension_swap_le
    (F G : Set (EuclideanSpace ℝ (Fin 1))) :
    dimH (euclideanProductSet 1 1 F G) ≤
      dimH (euclideanProductSet 1 1 G F) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle
    (euclideanPresentation (1 + 1))
    (euclideanProductSet 1 1 G F)
  refine (hausdorffLeSupPointDimension
    (euclideanPresentation (1 + 1))
    (euclideanProductSet 1 1 F G) A).trans ?_
  refine iSup_le fun z => iSup_le fun hz => ?_
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  rw [euclideanAppend_dimension_swap 1 1 A x y]
  exact (le_iSup_of_le (euclideanAppend y x)
    (le_iSup_of_le
      (f := fun _ : euclideanAppend y x ∈
        euclideanProductSet 1 1 G F =>
        (staticPointDimensions (euclideanPresentation (1 + 1))
          A (euclideanAppend y x)).1)
      ⟨y, hy, x, hx, rfl⟩ le_rfl)).trans hA

private theorem halfCantorProduct_dimension_swap
    (F G : Set (EuclideanSpace ℝ (Fin 1))) :
    dimH (euclideanProductSet 1 1 F G) =
      dimH (euclideanProductSet 1 1 G F) :=
  le_antisymm
    (halfCantorProduct_dimension_swap_le F G)
    (halfCantorProduct_dimension_swap_le G F)

/-- The product of the regular half-dimensional Cantor factor and a
half-dimensional Stull factor has Hausdorff dimension one and has no
optimal Hausdorff oracle.
Stull, Lemmas 18 and 21, Theorem 22, critical case. -/
theorem halfCantorStullProduct
    (Gstull : Set (EuclideanSpace ℝ (Fin 1)))
    (hGnonempty : Gstull.Nonempty)
    (hGdimension : dimH Gstull = ENNReal.ofReal (1 / 2 : ℝ))
    (hGnonoptimal : ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation 1) Gstull A) :
    (euclideanProductSet 1 1 halfCantorSet Gstull).Nonempty ∧
    dimH (euclideanProductSet 1 1 halfCantorSet Gstull) =
      ENNReal.ofReal 1 ∧
    ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation (1 + 1))
        (euclideanProductSet 1 1 halfCantorSet Gstull) A := by
  have hproductNonempty :
      (euclideanProductSet 1 1 halfCantorSet Gstull).Nonempty := by
    obtain ⟨x, hx⟩ := halfCantorSet_nonempty
    obtain ⟨y, hy⟩ := hGnonempty
    exact ⟨euclideanAppend x y,
      ⟨x, hx, y, hy, rfl⟩⟩
  have hlower :
      ENNReal.ofReal (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) ≤
      dimH (euclideanProductSet 1 1 halfCantorSet Gstull) := by
    simpa only [halfCantorSet_dimH, hGdimension] using
      euclideanProduct_dimension_lower 1 1
        (by decide) (by decide) halfCantorSet Gstull
        halfCantorSet_nonempty hGnonempty
  have hupperSwap :
      dimH (euclideanProductSet 1 1 Gstull halfCantorSet) ≤
        dimH Gstull + metricPackingDimension halfCantorSet :=
    euclideanProduct_dimension_hausdorff_upper
      1 1 (by decide) (by decide) Gstull halfCantorSet
  have hupper :
      dimH (euclideanProductSet 1 1 halfCantorSet Gstull) ≤
        ENNReal.ofReal (1 / 2 : ℝ) +
          ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [halfCantorProduct_dimension_swap]
    simpa only [hGdimension, halfCantorSet_metricPackingDimension] using
      hupperSwap
  have hsum :
      ENNReal.ofReal (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 : ℝ) := by
    calc
      ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) =
          ENNReal.ofReal ((1 / 2 : ℝ) + 1 / 2) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]
      _ = ENNReal.ofReal (1 : ℝ) :=
        congrArg ENNReal.ofReal (by norm_num)
  have hdim :
      dimH (euclideanProductSet 1 1 halfCantorSet Gstull) =
        ENNReal.ofReal 1 := by
    rw [← hsum]
    exact le_antisymm hupper hlower
  have hnonoptimal :=
    euclideanProduct_not_optimal_of_not_optimal_right
      1 1 (by decide) (by decide)
      halfCantorSet Gstull halfCantorSet_nonempty
      halfCantorSet_regular hGnonoptimal
  exact ⟨hproductNonempty, hdim, hnonoptimal⟩

end

end Kolmogorov.PointToSet
