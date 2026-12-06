/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformSummation
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import EffectiveDimension.Optimal.HalfDimensionalCantorSet
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Euclidean.BiLipschitzInvariance
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Distance.StullProjectionCutoffCounterexample

/-!
# The missing scale-ratio hypothesis of Theorem 16

Fiedler–Stull (arXiv:2309.11701v1), Theorem 16, at D = 2.
A horizontal Cantor coordinate of dimension at most one half and
a vertical coordinate of full dimension relative to the horizontal
coordinate give a point of lower dimension greater than five fourths
and upper dimension at most three halves.

The projection condition is a fixed three-coordinate point determined
before the vertical coordinate is chosen. We choose the vertical
coordinate to have full lower dimension relative to each of two
fixed point oracles. This permits use of the existing point-oracle
comparison without assuming that the canonical least-index Cauchy
name of one point is computable from the other name.
-/

namespace Kolmogorov.PointToSet

open Set Filter MeasureTheory
open scoped ENNReal NNReal Computability Topology RealInnerProductSpace

noncomputable section

/-- Select a Cantor coordinate of lower dimension strictly above
three eighths in an oracle attaining the packing bound of one half. -/
private theorem cantor_coordinate :
    ∃ (A : Set ℕ) (u : EuclideanSpace ℝ (Fin 1)),
      ENNReal.ofReal (3/8 : ℝ) <
        (staticPointDimensions (euclideanPresentation 1) A u).1 ∧
      (staticPointDimensions (euclideanPresentation 1) A u).2 ≤
        ENNReal.ofReal (1/2 : ℝ) := by
  obtain ⟨A, -, hA⟩ := classicalPointToSet_attained
    (euclideanPresentation 1) halfCantorSet (∅ : Set ℕ)
  have hpacking := (hA A (TuringReducible.refl _)).2
  have hhaus := hausdorffLeSupPointDimension
    (euclideanPresentation 1) halfCantorSet A
  rw [halfCantorSet_dimH] at hhaus
  have hlt : ENNReal.ofReal (3/8 : ℝ) <
      ⨆ u ∈ halfCantorSet, (staticPointDimensions
        (euclideanPresentation 1) A u).1 :=
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1/2 : ℝ))).2
      (by norm_num : (3/8 : ℝ) < 1/2)).trans_le hhaus
  obtain ⟨u, hu⟩ := lt_iSup_iff.mp hlt
  obtain ⟨huSet, huDim⟩ := lt_iSup_iff.mp hu
  have hupper : (staticPointDimensions (euclideanPresentation 1) A u).2 ≤
      metricPackingDimension halfCantorSet := by
    rw [hpacking]
    exact le_iSup_of_le u (le_iSup_of_le huSet le_rfl)
  rw [halfCantorSet_metricPackingDimension] at hupper
  exact ⟨A, u, huDim, hupper⟩

/-- The positive horizontal unit vector. -/
private def horizontalDirection : PlanePoint := lineParameters 1 0

private theorem horizontalDirection_norm : ‖horizontalDirection‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num [horizontalDirection, Real.norm_eq_abs]

private theorem horizontal_projection_append
    (u v : EuclideanSpace ℝ (Fin 1)) :
    projectionScalar horizontalDirection (euclideanAppend u v) = u 0 := by
  have hx : (euclideanAppend u v) (0 : Fin 2) = u 0 :=
    euclideanAppend_castAdd u v (0 : Fin 1)
  simp [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two,
    horizontalDirection, hx]

private theorem horizontal_condition_append
    (u v : EuclideanSpace ℝ (Fin 1)) :
    stullProjectionConditionPoint (euclideanAppend u v) horizontalDirection =
      euclideanAppend (euclideanOne (u 0)) horizontalDirection := by
  simp only [stullProjectionConditionPoint, horizontal_projection_append]

/-- The second coordinate map has rationally computable exact
values on rational input points. -/
private theorem vertical_coordinate_computable :
    RationallyComputableMap 2 1
      (fun x : PlanePoint => euclideanOne (x (1 : Fin 2))) := by
  let g : (Fin 2 → ℚ) × ℕ → (Fin 1 → ℚ) :=
    fun p _ => p.1 1
  refine ⟨g, ?_, ?_⟩
  · apply computable_rational_coordinates
    intro j
    have heval : Computable
        (fun p : (Fin 2 → ℚ) × ℕ => p.1 (1 : Fin 2)) :=
      (Computable.fin_app.comp
        (Computable.fst : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1))
        (Computable.const (1 : Fin 2))).of_eq (fun _ => rfl)
    exact heval.of_eq (fun _ => rfl)
  · intro p k
    have heq : rationalEuclideanPoint (g (p, k)) =
        euclideanOne (rationalEuclideanPoint p (1 : Fin 2)) := by
      apply PiLp.ext
      intro j
      simp [g, euclideanOne, rationalEuclideanPoint_apply]
    rw [heq, dist_self]
    exact dyadicRadius_pos k

private theorem vertical_coordinate_lipschitz :
    LipschitzWith 1 (fun x : PlanePoint => euclideanOne (x (1 : Fin 2))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [euclideanOne_dist, NNReal.coe_one, one_mul] using
    euclidean_coordinate_dist_le x y (1 : Fin 2)

private theorem vertical_coordinate_append
    (u v : EuclideanSpace ℝ (Fin 1)) :
    euclideanOne ((euclideanAppend u v) (1 : Fin 2)) = v := by
  have hv : (euclideanAppend u v) (1 : Fin 2) = v 0 :=
    euclideanAppend_natAdd u v (0 : Fin 1)
  apply PiLp.ext
  intro j
  fin_cases j
  change (euclideanAppend u v) (1 : Fin 2) = v 0
  exact hv

/-- Two previously fixed oracles can simultaneously be used for
a full-dimensional vertical coordinate. The point oracle for the
joint projection condition is fixed independently of this choice. -/
private theorem full_vertical_coordinate (A : Set ℕ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    ∃ v : EuclideanSpace ℝ (Fin 1),
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle u)) v).1 = 1 ∧
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle
          (euclideanAppend (euclideanOne (u 0)) horizontalDirection))) v).1 = 1 := by
  let w := euclideanAppend (euclideanOne (u 0)) horizontalDirection
  have hBoth :
      ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle u)) v).1 = 1 ∧
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle w)) v).1 = 1 := by
    filter_upwards [euclidean_ae_full_relative_dimension_pointOracle 1 1 A u,
      euclidean_ae_full_relative_dimension_pointOracle 1 3 A w] with v hu hw
    exact ⟨by simpa using hu, by simpa using hw⟩
  have : NeBot (ae (volume : Measure (EuclideanSpace ℝ (Fin 1)))) := by
    infer_instance
  exact hBoth.exists

/-- The product chain rule and the block swap give the lower
dimension estimate, and strong subadditivity gives the upper estimate. -/
private theorem cantor_product_dimensions (A : Set ℕ)
    (u v : EuclideanSpace ℝ (Fin 1))
    (hu : ENNReal.ofReal (3/8 : ℝ) <
      (staticPointDimensions (euclideanPresentation 1) A u).1)
    (hU : (staticPointDimensions (euclideanPresentation 1) A u).2 ≤
      ENNReal.ofReal (1/2 : ℝ))
    (hv : (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (pointOracle u)) v).1 = 1) :
    ENNReal.ofReal (5/4 : ℝ) ≤
        (staticPointDimensions (euclideanPresentation 2) A (euclideanAppend u v)).1 ∧
      (staticPointDimensions (euclideanPresentation 2) A (euclideanAppend u v)).2 ≤
        ENNReal.ofReal (3/2 : ℝ) := by
  have hChain := euclideanProduct_pointwise_oracle_chain_right
    1 1 (by decide) (by decide) A v u
  change (staticPointDimensions (euclideanPresentation 1) A u).1 +
    (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (pointOracle u)) v).1 ≤
    (staticPointDimensions (euclideanPresentation 2) A (euclideanAppend v u)).1
    at hChain
  rw [hv, euclideanAppend_dimension_swap 1 1 A v u] at hChain
  have hsum : ENNReal.ofReal (5/4 : ℝ) ≤ ENNReal.ofReal (3/8 : ℝ) + 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨hsum.trans ((add_le_add hu.le (le_refl (1 : ℝ≥0∞))).trans hChain), ?_⟩
  have hV : (staticPointDimensions (euclideanPresentation 1) A v).2 ≤ 1 := by
    simpa using euclidean_upper_relative_dimension_le_ambient 1 A v
  have hStrong := euclideanProduct_pointwise_strong_upper
    1 1 (by decide) (by decide) A u v
  calc
    (staticPointDimensions (euclideanPresentation 2) A (euclideanAppend u v)).2 ≤
        (staticPointDimensions (euclideanPresentation 1) A u).2 +
          (staticPointDimensions (euclideanPresentation 1) A v).2 := hStrong
    _ ≤ ENNReal.ofReal (1/2 : ℝ) + 1 := add_le_add hU hV
    _ = ENNReal.ofReal (3/2 : ℝ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1
      norm_num

/-- The conditional information of the full plane point given its
horizontal projection and direction has eventual rate at least
62/64. This uses the actual max-min complexity with the joint
three-coordinate condition. -/
private theorem horizontal_conditional_lower (A : Set ℕ)
    (u v : EuclideanSpace ℝ (Fin 1))
    (hv : (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (pointOracle
        (euclideanAppend (euclideanOne (u 0)) horizontalDirection))) v).1 = 1) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      (62/64 : ℝ) * (r : ℝ) ≤
        stullProjectionConditionalInformation A (euclideanAppend u v) horizontalDirection r := by
  let x : PlanePoint := euclideanAppend u v
  let w : EuclideanSpace ℝ (Fin 3) :=
    euclideanAppend (euclideanOne (u 0)) horizontalDirection
  let J : Set ℕ := oracleJoin A (pointOracle w)
  have hdim : (staticPointDimensions (euclideanPresentation 1) J v).1 = 1 := hv
  have hlt : ENNReal.ofReal (63/64 : ℝ) <
      (staticPointDimensions (euclideanPresentation 1) J v).1 := by
    rw [hdim, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  obtain ⟨N₀, hN₀⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 1) J v hlt
  obtain ⟨C, -, hMap⟩ :=
    vertical_coordinate_computable.precision_le_of_lipschitz
      vertical_coordinate_lipschitz J
  obtain ⟨D, c, hD, hc, hComparison⟩ :=
    euclideanPointOracle_le_conditionalPrecision 3 2 (by decide) (by decide) A w
  let M : ℝ := C + D + c
  obtain ⟨N₁, hN₁⟩ := eventually_logarithmic_precision_bound
    M (1/64) (by norm_num)
  refine ⟨max N₀ N₁, fun r hr => ?_⟩
  have hlower := hN₀ r ((le_max_left _ _).trans hr)
  have hcoord : euclideanOne (x (1 : Fin 2)) = v :=
    vertical_coordinate_append u v
  have hmap := hMap x r
  rw [hcoord] at hmap
  have hw : stullProjectionConditionPoint x horizontalDirection = w :=
    horizontal_condition_append u v
  have hcond : (precisionComplexityNat (euclideanPresentation 2) J x
      (dyadicRadius r) : ℝ) ≤
      stullProjectionConditionalInformation A x horizontalDirection r +
        D * Real.logb 2 ((r : ℝ) + 2) + c := by
    rw [stullProjectionConditionalInformation, hw]
    exact hComparison x r r le_rfl
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hcoeff : C + D ≤ M := by
    dsimp [M]
    linarith only [hc]
  have hprod := mul_le_mul_of_nonneg_right hcoeff hL
  have hconst : C + c ≤ M := by
    dsimp [M]
    linarith only [hD]
  have hbudget := hN₁ r ((le_max_right _ _).trans hr)
  have htotal : C * Real.logb 2 ((r : ℝ) + 2) + C +
      (D * Real.logb 2 ((r : ℝ) + 2) + c) ≤ (1/64 : ℝ) * r := by
    rw [add_mul] at hprod
    linarith only [hprod, hconst, hbudget]
  change (62/64 : ℝ) * (r : ℝ) ≤
    stullProjectionConditionalInformation A x horizontalDirection r
  linarith only [hlower, hmap, hcond, htotal]

/-- Fiedler–Stull (arXiv:2309.11701v1), Theorem 16, is false
without a lower bound on the ratio t/r at D = 2.
The witnesses have lower dimension at least 5/4, upper dimension
at most 3/2, and a horizontal unit direction satisfying the
printed direction condition at t = 1. With epsilon = 1/16,
the printed upper estimate fails at arbitrarily large precisions. -/
theorem fs2309_theorem16_counterexample :
    ∃ (A : Set ℕ) (x e : PlanePoint), ‖e‖ = 1 ∧
      ENNReal.ofReal (5/4 : ℝ) ≤
        (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
        ENNReal.ofReal (3/2 : ℝ) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ 1 →
        (s : ℝ) - Real.logb 2 s ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) ∧
      (∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
        (5/4 : ℝ) * (2-2) * (r : ℝ) ≤ 2 * 1 ∧
        max ((2-1 : ℝ)/2 * ((5/4 : ℝ)*r-1) +
            pinnedDistancePrecisionProfile A x r - (5/4 : ℝ)*r)
          (pinnedDistancePrecisionProfile A x r - r) + (1/16 : ℝ)*r <
        stullProjectionConditionalInformation A x e r) := by
  obtain ⟨A, u, hu, hU⟩ := cantor_coordinate
  obtain ⟨v, hv, hvCondition⟩ := full_vertical_coordinate A u
  let x : PlanePoint := euclideanAppend u v
  let e : PlanePoint := horizontalDirection
  obtain ⟨hlo, hhi⟩ := cantor_product_dimensions A u v hu hU hv
  refine ⟨A, x, e, horizontalDirection_norm, hlo, hhi, ?_, ?_⟩
  · intro s hs₁ hs₂
    have hs : s = 1 := by omega
    subst s
    have hnat := stull_precisionComplexityNat_pos 2 (oracleJoin A (pointOracle x)) e 1
    have hreal : (1 : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius 1) : ℝ) := by
      exact_mod_cast hnat
    simpa using hreal
  · have hupper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
        ENNReal.ofReal (97/64 : ℝ) :=
      hhi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num :
        0 < (97/64 : ℝ))).2 (by norm_num))
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (precisionDyadic_eventually_le_of_upperDimension_lt
        (euclideanPresentation 2) A x hupper)
    obtain ⟨R₂, hR₂⟩ := horizontal_conditional_lower A u v hvCondition
    intro N
    let r := max N (max 1 (max R₁ R₂))
    have hN : N ≤ r := le_max_left _ _
    have hr₁ : 1 ≤ r := by dsimp [r]; omega
    have hrR₁ : R₁ ≤ r := by dsimp [r]; omega
    have hrR₂ : R₂ ≤ r := by dsimp [r]; omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hF : pinnedDistancePrecisionProfile A x r ≤ (97/64 : ℝ) * r :=
      hR₁ r hrR₁
    have hI : (62/64 : ℝ) * (r : ℝ) ≤
        stullProjectionConditionalInformation A x e r :=
      hR₂ r hrR₂
    refine ⟨r, hN, by norm_num, ?_⟩
    have hmax : max ((2-1 : ℝ)/2 * ((5/4 : ℝ)*r-1) +
            pinnedDistancePrecisionProfile A x r - (5/4 : ℝ)*r)
          (pinnedDistancePrecisionProfile A x r - r) ≤ (57/64 : ℝ)*r := by
      apply max_le
      · linarith only [hF]
      · linarith only [hF, hrpos]
    linarith only [hmax, hI, hrpos]

end

end Kolmogorov.PointToSet
