/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceDirection
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Kakeya.SegmentGeometry
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Projections.LineInformationInequalities
import EffectiveDimension.Projections.LocalVariableOffset
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# A bounded chart for the normal line through a point

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, arXiv:2509.05211v2, Lemma 10.
The line with normal `e` and offset `p_e x` is represented by a slope and
intercept in the chart where the vertical normal coordinate dominates.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability RealInnerProductSpace

noncomputable section

/-- Reorder the point coordinates so that `i` is the vertical coordinate. -/
def normalChartPoint (i : Fin 2) (x : PlanePoint) : PlanePoint :=
  kakeyaPlanePoint (x (oth i)) (x i)

/-- Slope and intercept of the line through `x` with normal `e`, in chart `i`. -/
def normalChartLine (i : Fin 2) (x e : PlanePoint) : PlanePoint :=
  kakeyaPlanePoint (-(e (oth i)) / e i) (projectionScalar e x / e i)

/-- Finite projection condition in the coordinate order `(p_e x, e₀, e₁)`. -/
def normalChartProjection (x e : PlanePoint) : EuclideanSpace ℝ (Fin 3) :=
  euclideanAppend (euclideanOne (projectionScalar e x)) e

private theorem normalChart_projection_eq (i : Fin 2) (x e : PlanePoint) :
    projectionScalar e x = e (oth i) * x (oth i) + e i * x i := by
  fin_cases i <;> simp [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two, oth] <;> ring

private theorem normalChart_unit_sq (i : Fin 2) (e : PlanePoint) (he : ‖e‖ = 1) :
    e i ^ 2 + e (oth i) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_eq e
  rw [he, Fin.sum_univ_two] at h
  have hsq := congrArg (fun a : ℝ => a ^ 2) h
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hsq
  rw [Real.sq_sqrt (by positivity)] at hsq
  fin_cases i <;> simp [oth] <;> linarith only [hsq]

/-- A unit normal has a dominant coordinate with absolute value at least one half. -/
theorem normalChart_exists_dominant (e : PlanePoint) (he : ‖e‖ = 1) :
    ∃ i : Fin 2, |e (oth i)| ≤ |e i| ∧ (1 / 2 : ℝ) ≤ |e i| := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, |e (oth i)| ≤ |e i| := by
    rcases le_total |e 0| |e 1| with h | h
    · exact ⟨1, by simpa [oth] using h⟩
    · exact ⟨0, by simpa [oth] using h⟩
  refine ⟨i, hi, ?_⟩
  by_contra! h
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h.le 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₁
  simp only [sq_abs] at h₂
  linarith only [h₁, h₂, normalChart_unit_sq i e he]

/-- One box, chosen for the pin, contains both chart coordinates and the
intercept for every unit normal and either admissible chart. -/
theorem normalChart_incidence (x : PlanePoint) :
    ∃ j : ℕ, ∀ (e : PlanePoint) (i : Fin 2), ‖e‖ = 1 →
      |e (oth i)| ≤ |e i| → (1 / 2 : ℝ) ≤ |e i| →
      let p := normalChartPoint i x
      let ℓ := normalChartLine i x e
      |p 0| < 2 ^ j ∧ |p 1| < 2 ^ j ∧ |ℓ 0| ≤ 1 ∧ |ℓ 1| < 2 ^ j ∧
      p 1 = ℓ 0 * p 0 + ℓ 1 := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * ‖x‖ + 1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_⟩
  intro e i he hi hden p ℓ
  have hdi : 0 < |e i| := lt_of_lt_of_le (by norm_num) hden
  have hnorm (k : Fin 2) : |x k| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
  have hproj : |projectionScalar e x| ≤ ‖x‖ := by
    simpa only [projectionScalar, he, one_mul] using abs_real_inner_le_norm e x
  have hbound : ‖x‖ < (2 : ℝ) ^ j := by linarith only [norm_nonneg x, hj]
  change |(normalChartPoint i x) 0| < _ ∧ |(normalChartPoint i x) 1| < _ ∧
    |(normalChartLine i x e) 0| ≤ 1 ∧ |(normalChartLine i x e) 1| < _ ∧ _
  dsimp only [p, ℓ, normalChartPoint, normalChartLine]
  simp only [kakeyaPlanePoint_zero, kakeyaPlanePoint_one]
  refine ⟨(hnorm _).trans_lt hbound, (hnorm _).trans_lt hbound, ?_, ?_, ?_⟩
  · rw [abs_div, abs_neg, div_le_iff₀ hdi, one_mul]
    exact hi
  · rw [abs_div]
    calc |projectionScalar e x| / |e i| ≤ ‖x‖ / (1 / 2 : ℝ) :=
          div_le_div₀ (norm_nonneg x) hproj (by norm_num) hden
      _ < (2 : ℝ) ^ j := by linarith only [hj]
  · rw [normalChart_projection_eq i x e]
    field_simp [abs_pos.mp hdi]
    ring

private def normalChartRatPoint (i : Fin 2) (q : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then q (oth i) else q i

private def normalChartPointCode (i : Fin 2) (w : BitString) : BitString :=
  rationalEuclideanVectorCode 2 (normalChartRatPoint i (rationalEuclideanVectorDecode 2 w))

private theorem normalChartPointCode_computable (i : Fin 2) :
    Computable (normalChartPointCode i) := by
  have hq := rationalEuclideanVectorDecode_computable 2
  have hcoord (j : Fin 2) : Computable (fun w => rationalEuclideanVectorDecode 2 w j) :=
    (Computable.fin_app.comp hq (Computable.const j)).of_eq (fun _ => rfl)
  have hi (j : Fin 2) : Computable (fun w => normalChartRatPoint i
      (rationalEuclideanVectorDecode 2 w) j) := by
    by_cases hj : j = 0
    · simpa only [normalChartRatPoint, ite_eq_left hj] using hcoord (oth i)
    · simpa only [normalChartRatPoint, ite_eq_right hj] using hcoord i
  exact (rationalEuclideanVectorCode_computable 2).comp (computable_rational_coordinates _ hi)

private theorem normalChart_grid (i : Fin 2) (x : PlanePoint) (n : ℕ) :
    normalChartPointCode i (planeGridCode x n) = planeGridCode (normalChartPoint i x) n := by
  unfold normalChartPointCode planeGridCode
  rw [rationalEuclideanVectorDecode_code]
  congr 1
  funext j
  fin_cases j <;> simp [normalChartRatPoint, normalChartPoint, realDyadicGrid]

/-- Applying the chart's coordinate permutation twice recovers the original point. -/
theorem normalChart_point_involutive (i : Fin 2) (x : PlanePoint) :
    normalChartPoint i (normalChartPoint i x) = x := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [normalChartPoint, oth]

private theorem normalChart_index_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- The point's dyadic word and the word in either chart have complexities
within one constant, uniform in the precision and chart. -/
theorem normalChart_pointComplexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : PlanePoint) (i : Fin 2) (n : ℕ),
      (oracleComplexity A (planeGridCode x n) : ℝ) ≤
        (oracleComplexity A (planeGridCode (normalChartPoint i x) n) : ℝ) + C := by
  obtain ⟨a, ha⟩ := oracle_output_map_le A (normalChartPointCode 0)
    (normalChartPointCode_computable 0)
  obtain ⟨b, hb⟩ := oracle_output_map_le A (normalChartPointCode 1)
    (normalChartPointCode_computable 1)
  refine ⟨(a : ℝ) + b, by positivity, ?_⟩
  intro x i n
  have h (i : Fin 2) : normalChartPointCode i (planeGridCode (normalChartPoint i x) n) =
      planeGridCode x n := by rw [normalChart_grid, normalChart_point_involutive]
  have ha' := ha (planeGridCode (normalChartPoint 0 x) n) []
  have hb' := hb (planeGridCode (normalChartPoint 1 x) n) []
  rw [h 0] at ha'
  rw [h 1] at hb'
  have h₀ : (oracleComplexity A (planeGridCode x n) : ℝ) ≤
      (oracleComplexity A (planeGridCode (normalChartPoint 0 x) n) : ℝ) + a := by
    exact_mod_cast ha'
  have h₁ : (oracleComplexity A (planeGridCode x n) : ℝ) ≤
      (oracleComplexity A (planeGridCode (normalChartPoint 1 x) n) : ℝ) + b := by
    exact_mod_cast hb'
  rcases normalChart_index_cases i with rfl | rfl
  · linarith only [h₀, Nat.cast_nonneg (α := ℝ) b]
  · linarith only [h₁, Nat.cast_nonneg (α := ℝ) a]

private theorem normalChart_pointConditionCost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : PlanePoint) (i : Fin 2) (w : BitString) (n : ℕ),
      (oraclePrefixComplexityNat A w (planeGridCode x n) : ℝ) ≤
        (oraclePrefixComplexityNat A w (planeGridCode (normalChartPoint i x) n) : ℝ) + C := by
  obtain ⟨a, ha⟩ := oracle_condition_map_le A (normalChartPointCode 0)
    (normalChartPointCode_computable 0)
  obtain ⟨b, hb⟩ := oracle_condition_map_le A (normalChartPointCode 1)
    (normalChartPointCode_computable 1)
  refine ⟨(a : ℝ) + b, by positivity, ?_⟩
  intro x i w n
  have ha' := ha w (planeGridCode x n)
  have hb' := hb w (planeGridCode x n)
  rw [normalChart_grid] at ha' hb'
  have h₀ : (oraclePrefixComplexityNat A w (planeGridCode x n) : ℝ) ≤
      (oraclePrefixComplexityNat A w (planeGridCode (normalChartPoint 0 x) n) : ℝ) + a := by
    exact_mod_cast ha'
  have h₁ : (oraclePrefixComplexityNat A w (planeGridCode x n) : ℝ) ≤
      (oraclePrefixComplexityNat A w (planeGridCode (normalChartPoint 1 x) n) : ℝ) + b := by
    exact_mod_cast hb'
  rcases normalChart_index_cases i with rfl | rfl
  · linarith only [h₀, Nat.cast_nonneg (α := ℝ) b]
  · linarith only [h₁, Nat.cast_nonneg (α := ℝ) a]

private theorem normalChart_pointOutputCost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : PlanePoint) (i : Fin 2) (w : BitString) (n : ℕ),
      (oraclePrefixComplexityNat A (planeGridCode x n) w : ℝ) ≤
        (oraclePrefixComplexityNat A (planeGridCode (normalChartPoint i x) n) w : ℝ) + C := by
  obtain ⟨a, ha⟩ := oracle_output_map_le A (normalChartPointCode 0)
    (normalChartPointCode_computable 0)
  obtain ⟨b, hb⟩ := oracle_output_map_le A (normalChartPointCode 1)
    (normalChartPointCode_computable 1)
  refine ⟨(a : ℝ) + b, by positivity, ?_⟩
  intro x i w n
  have ha' := ha (planeGridCode (normalChartPoint 0 x) n) w
  have hb' := hb (planeGridCode (normalChartPoint 1 x) n) w
  rw [normalChart_grid, normalChart_point_involutive] at ha' hb'
  have h₀ : (oraclePrefixComplexityNat A (planeGridCode x n) w : ℝ) ≤
      (oraclePrefixComplexityNat A (planeGridCode (normalChartPoint 0 x) n) w : ℝ) + a := by
    exact_mod_cast ha'
  have h₁ : (oraclePrefixComplexityNat A (planeGridCode x n) w : ℝ) ≤
      (oraclePrefixComplexityNat A (planeGridCode (normalChartPoint 1 x) n) w : ℝ) + b := by
    exact_mod_cast hb'
  rcases normalChart_index_cases i with rfl | rfl
  · linarith only [h₀, Nat.cast_nonneg (α := ℝ) b]
  · linarith only [h₁, Nat.cast_nonneg (α := ℝ) a]

private theorem normalChart_grid_coord_error {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) (j : Fin d) :
    |(realDyadicGrid x m j : ℝ) - x j| ≤ dyadicRadius m := by
  obtain ⟨h₀, h₁⟩ := realDyadicFloor_error (x j) m
  change |(realDyadicFloor (x j) m : ℝ) - x j| ≤ _
  rw [abs_sub_comm, abs_of_nonneg h₀]
  exact h₁.le

private def normalChartDirectionSign (positive : Bool) : ℚ := if positive then 1 else -1

private def normalChartDirectionRead (c : Fin 2 × Bool) (w : BitString × ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (rationalPlanarNormal (wvec (normalChartDirectionSign c.2) c.1
    (-(rationalEuclideanVectorDecode 2 w.1 0))) w.2)

private theorem normalChartDirectionRead_computable (c : Fin 2 × Bool) :
    Computable (normalChartDirectionRead c) := by
  let T := BitString × ℕ
  have hf : Computable (fun w : T => w.1) := Computable.fst
  have hs : Computable (fun w : T => w.2) := Computable.snd
  have hvec := (rationalEuclideanVectorDecode_computable 2).comp hf
  have hcoord : Computable (fun w : T => rationalEuclideanVectorDecode 2 w.1 0) :=
    (Computable.fin_app.comp hvec (Computable.const (0 : Fin 2))).of_eq (fun _ => rfl)
  have hneg : Computable (fun w : T => -(rationalEuclideanVectorDecode 2 w.1 0)) :=
    ComputableReals.computable_ratNeg.comp hcoord
  have hw := wvec_computable (normalChartDirectionSign c.2) c.1 hneg
  have hn := rationalPlanarNormal_computable.comp (hw.pair hs)
  exact ((rationalEuclideanVectorCode_computable 2).comp hn).of_eq (fun _ => rfl)

private theorem normalChart_direction_from_grid (O : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x e : PlanePoint) (i : Fin 2) (m : ℕ),
      ‖e‖ = 1 → (1 / 2 : ℝ) ≤ |e i| → 2 ≤ m →
        (precisionComplexityNat (euclideanPresentation 2) O e (dyadicRadius (m - 2)) : ℝ) ≤
          (oracleComplexity O (planeGridCode (normalChartLine i x e) m) : ℝ) +
            C * Real.logb 2 ((m : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_finite_cost O normalChartDirectionRead
    normalChartDirectionRead_computable
  refine ⟨2 + |c|, by positivity, ?_⟩
  intro x e i m he hden hm
  have hei : e i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hden)
  obtain ⟨b, hs, hsgn⟩ : ∃ b : Bool, |(normalChartDirectionSign b : ℝ)| = 1 ∧
      (normalChartDirectionSign b : ℝ) * |e i| = e i := by
    by_cases hpos : 0 < e i
    · refine ⟨true, by norm_num [normalChartDirectionSign], ?_⟩
      simp [normalChartDirectionSign, abs_of_pos hpos]
    · have hneg : e i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hei
      refine ⟨false, by norm_num [normalChartDirectionSign], ?_⟩
      simp [normalChartDirectionSign, abs_of_neg hneg]
  let s : ℚ := normalChartDirectionSign b
  let ℓ := normalChartLine i x e
  let μ : ℝ := e (oth i) / e i
  let q : ℚ := -(realDyadicGrid ℓ m 0)
  let V := chartVec (s : ℝ) i μ
  let W := chartVec (s : ℝ) i (q : ℝ)
  let p := rationalPlanarNormal (wvec s i q) m
  have heV : e = ‖V‖⁻¹ • V := by
    have hV := eq_smul_chartVec e i (s : ℝ) hsgn hei
    have hn := normalize_smul_pos |e i| (abs_pos.mpr hei) V
    rw [← hV, he, inv_one, one_smul] at hn
    exact hn
  have hq : |(q : ℝ) - μ| ≤ dyadicRadius m := by
    have h := normalChart_grid_coord_error ℓ m 0
    have hℓ : ℓ 0 = -(e (oth i) / e i) := by
      dsimp only [ℓ, normalChartLine]
      rw [kakeyaPlanePoint_zero, neg_div]
    rw [hℓ] at h
    dsimp only [q, μ]
    push_cast
    rw [show -(realDyadicGrid ℓ m 0 : ℝ) - e (oth i) / e i =
      -((realDyadicGrid ℓ m 0 : ℝ) - -(e (oth i) / e i)) by ring, abs_neg]
    exact h
  have hw : planarRotation (rationalEuclideanPoint (wvec s i q)) = W :=
    planarRotation_wvec s i q
  have hwn : ‖rationalEuclideanPoint (wvec s i q)‖ = ‖W‖ := by
    rw [← planarRotation_norm (rationalEuclideanPoint (wvec s i q)), hw]
  have hW : 1 ≤ ‖W‖ := one_le_norm_chartVec _ hs i _
  have hwne : rationalEuclideanPoint (wvec s i q) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hwn
    linarith only [hwn, hW]
  have hp₁ := rationalPlanarNormal_error (wvec s i q) hwne m
  rw [hw, hwn] at hp₁
  have hp₂ := normalize_sub_le W V hW
  rw [show ‖W - V‖ = |(q : ℝ) - μ| from chartVec_sub _ hs i _ _] at hp₂
  have hrad : dyadicRadius (m - 2) = 4 * dyadicRadius m := by
    have h := Nat.sub_add_cancel hm
    conv_rhs => rw [← h]
    simp only [dyadicRadius, pow_add]
    ring
  have hdist : dist (rationalEuclideanPoint p) e < dyadicRadius (m - 2) := by
    rw [heV, dist_eq_norm, hrad]
    refine (norm_sub_le_norm_sub_add_norm_sub (rationalEuclideanPoint p)
      (‖W‖⁻¹ • W) (‖V‖⁻¹ • V)).trans_lt ?_
    have hp₃ : ‖rationalEuclideanPoint p - ‖W‖⁻¹ • W‖ ≤ dyadicRadius m := by
      refine hp₁.trans ?_
      rw [dyadicRadius_eq, one_div, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hW
    linarith only [hp₂, hp₃, hq, dyadicRadius_pos m]
  have hK := euclideanPrecisionComplexity_le_rationalVectorCode O 2 e (m - 2) p hdist
  have hread : normalChartDirectionRead (i, b) (planeGridCode ℓ m, m) =
      rationalEuclideanVectorCode 2 p := by
    simp only [normalChartDirectionRead, planeGridCode, rationalEuclideanVectorDecode_code, p, s, q]
  have hcomp := hc (i, b) (planeGridCode ℓ m) m
  rw [hread] at hcomp
  have hlog : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hC := mul_nonneg (abs_nonneg c) (show 0 ≤ Real.logb 2 ((m : ℝ) + 2) from
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hK' : (precisionComplexityNat (euclideanPresentation 2) O e (dyadicRadius (m - 2)) : ℝ) ≤
      (oracleComplexity O (rationalEuclideanVectorCode 2 p) : ℝ) := by exact_mod_cast hK
  rw [add_mul]
  linarith only [hK', hcomp, hlog, hC, le_abs_self c, abs_nonneg c]

/-- A truncated relative direction profile transfers to the mixed
line/point grid profile used in finite incidence counting. The exact oracle
is always that of `x`, including in the swapped coordinate chart. -/
theorem normalChart_lineProfile (A : Set ℕ) (x : PlanePoint) {σ D : ℝ}
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PlanePoint) (i : Fin 2) (n t : ℕ),
      ‖e‖ = 1 → (1 / 2 : ℝ) ≤ |e i| →
      (∀ j : ℕ, j ≤ t → σ * (j : ℝ) - D * Real.logb 2 ((j : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius j) : ℝ)) →
      ∀ m : ℕ, m ≤ n → σ * (min m t : ℕ) - C * Real.logb 2 ((n : ℝ) + 2) ≤
        (oraclePrefixComplexityNat A (planeGridCode (normalChartLine i x e) m)
          (planeGridCode (normalChartPoint i x) n) : ℝ) := by
  let O := oracleJoin A (pointOracle x)
  obtain ⟨c, hc, hdir⟩ := normalChart_direction_from_grid O
  obtain ⟨b, hb⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv O 2
  obtain ⟨a, a₀, ha, ha₀, horacle⟩ := conditionalPrecisionComplexityNat_pointOracle_two_scales
    2 2 (by decide) (by decide) A x
  obtain ⟨d, hd, hgrid⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) A
  obtain ⟨f, hf, hcond⟩ := normalChart_pointConditionCost A
  let C : ℝ := D + 2 * c + 4 + |b| + a + a₀ + 2 * d + f + 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro e i n t he hden hprof m hmn
  let L := Real.logb 2 ((n : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg n
  have hL₁ : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hC₂ : 2 ≤ C := by dsimp only [C]; linarith only [hD, hc, abs_nonneg b, ha, ha₀, hd, hf]
  let ℓ := normalChartLine i x e
  let K := (oraclePrefixComplexityNat A (planeGridCode ℓ m)
      (planeGridCode (normalChartPoint i x) n) : ℝ)
  change σ * (min m t : ℕ) - C * L ≤ K
  by_cases hm : 2 ≤ m
  · let j := min (m - 2) t
    have hjm : j ≤ m - 2 := min_le_left _ _
    have hjt : j ≤ t := min_le_right _ _
    have hjn : j ≤ n := by omega
    have hdiff : ((min m t : ℕ) : ℝ) ≤ (j : ℝ) + 2 := by
      exact_mod_cast (show min m t ≤ j + 2 by dsimp only [j]; omega)
    have hp := hprof j hjt
    have hmono :
        (precisionComplexityNat (euclideanPresentation 2) O e (dyadicRadius j) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) O e (dyadicRadius (m - 2)) : ℝ) := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 O e j (m - 2) hjm
    have hLm : Real.logb 2 ((m : ℝ) + 2) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    have hLj : Real.logb 2 ((j : ℝ) + 2) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hjn 2)
    have hdir' := hdir x e i m he hden hm
    have hbox := (hb ℓ m).2
    change (oracleComplexity O (planeGridCode ℓ m) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) O ℓ (dyadicRadius m) : ℝ) +
        4 * Real.logb 2 ((m : ℝ) + 2) + b at hbox
    have ho := horacle ℓ m n hmn
    have hg := (hgrid ℓ x m n).1
    simp only [max_eq_right hmn] at hg
    have hswap := hcond x i (planeGridCode ℓ m) n
    change _ ≤ K + f at hswap
    have hgap := mul_le_mul_of_nonneg_left hdiff hσ
    rw [mul_add] at hgap
    have hLj' := mul_le_mul_of_nonneg_left hLj hD
    have hLm' := mul_le_mul_of_nonneg_left hLm hc
    have hconst : c + b + a₀ + d + f + 2 ≤ c + |b| + a₀ + d + f + 2 := by
      linarith only [le_abs_self b]
    have hconst' : c + |b| + a₀ + d + f + 2 ≤ (c + |b| + a₀ + d + f + 2) * L :=
      le_mul_of_one_le_right (by positivity) hL₁
    change _ ≤ (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ) +
      d * L + d at hg
    change _ ≤ (oracleComplexity O (planeGridCode ℓ m) : ℝ) +
      c * Real.logb 2 ((m : ℝ) + 2) + c at hdir'
    dsimp only [L, C] at *
    repeat rw [add_mul] at hconst'
    repeat rw [add_mul]
    linarith only [hp, hmono, hdir', hbox, ho, hg, hswap, hgap, hσ₁, hLj', hLm', hLm,
      hconst, hconst']
  · have hm' : ((min m t : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show min m t ≤ 2 by omega)
    have hmul := mul_le_mul_of_nonneg_right hσ₁ (Nat.cast_nonneg (α := ℝ) (min m t))
    have hCL := le_mul_of_one_le_right hC hL₁
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    linarith only [hm', hmul, hCL, hC₂, hK]

private def normalChartRatLine (i : Fin 2) (v : Fin 3 → ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then -(v (Fin.natAdd 1 (oth i))) / v (Fin.natAdd 1 i)
    else v 0 / v (Fin.natAdd 1 i)

private theorem normalChartRatLine_computable (i : Fin 2) : Computable (normalChartRatLine i) := by
  have hcoordinate (j : Fin 3) : Computable (fun v : Fin 3 → ℚ => v j) :=
    Computable.fin_app.comp Computable.id (Computable.const j)
  have hinv := computable_ratInv.comp (hcoordinate (Fin.natAdd 1 i))
  have hnum := ComputableReals.computable_ratNeg.comp (hcoordinate (Fin.natAdd 1 (oth i)))
  have hcoord (j : Fin 2) : Computable (fun v => normalChartRatLine i v j) := by
    by_cases hj : j = 0
    · simpa only [normalChartRatLine, ite_eq_left hj, div_eq_mul_inv] using
        computable₂_ratMul.comp hnum hinv
    · simpa only [normalChartRatLine, ite_eq_right hj, div_eq_mul_inv] using
        computable₂_ratMul.comp (hcoordinate 0) hinv
  exact computable_rational_coordinates _ hcoord

private theorem normalChartRatLine_near (x e : PlanePoint) (i : Fin 2) (n : ℕ)
    (he : ‖e‖ = 1) (hden : (1 / 2 : ℝ) ≤ |e i|) (hn : 2 ≤ n) :
    dist (rationalEuclideanPoint (normalChartRatLine i (realDyadicGrid (normalChartProjection x e) n)))
        (normalChartLine i x e) ≤ (16 * (‖x‖ + 2)) * dyadicRadius n := by
  let δ := dyadicRadius n
  let v := realDyadicGrid (normalChartProjection x e) n
  let ℓ := normalChartLine i x e
  let q := rationalEuclideanPoint (normalChartRatLine i v)
  let p := projectionScalar e x
  have hδ : 0 ≤ δ := (dyadicRadius_pos n).le
  have hδ₂ : 2 * δ ≤ 1 / 2 := by
    have h := dyadicRadius_antitone hn
    rw [show dyadicRadius 2 = 1 / 4 by norm_num [dyadicRadius]] at h
    dsimp only [δ]
    linarith only [h]
  have hProj : |p| ≤ ‖x‖ := by
    simpa only [p, projectionScalar, he, one_mul] using abs_real_inner_le_norm e x
  have hDir (j : Fin 2) : |e j| ≤ 1 := by
    simpa only [Real.norm_eq_abs, he] using PiLp.norm_apply_le e j
  have hError (j : Fin 2) : |(v (Fin.natAdd 1 j) : ℝ) - e j| ≤ δ := by
    simpa only [v, δ, normalChartProjection, euclideanAppend_natAdd] using
      normalChart_grid_coord_error (normalChartProjection x e) n (Fin.natAdd 1 j)
  have hErrorP : |(v (Fin.castAdd 2 (0 : Fin 1)) : ℝ) - p| ≤ δ := by
    simpa only [v, δ, p, normalChartProjection, euclideanAppend_castAdd, euclideanOne] using
      normalChart_grid_coord_error (normalChartProjection x e) n (Fin.castAdd 2 (0 : Fin 1))
  have hslope := slope_perturb (Di := e i) (Do := -e (oth i)) (R := 1)
      (by norm_num : (0 : ℝ) < 1 / 2) hδ₂ hden
      (by rw [abs_neg]; exact hDir _) (hError i)
      (by rw [show -(v (Fin.natAdd 1 (oth i)) : ℝ) - -e (oth i) =
          -((v (Fin.natAdd 1 (oth i)) : ℝ) - e (oth i)) by ring, abs_neg]; exact hError _)
  have hint := slope_perturb (Di := e i) (Do := p) (R := ‖x‖)
    (by norm_num : (0 : ℝ) < 1 / 2) hδ₂ hden hProj (hError i) hErrorP
  have hq₀ : |q 0 - ℓ 0| ≤ 8 * (‖x‖ + 2) * δ := by
    dsimp only [q, ℓ, normalChartLine]
    rw [rationalEuclideanPoint_apply, kakeyaPlanePoint_zero]
    change |((-(v (Fin.natAdd 1 (oth i))) / v (Fin.natAdd 1 i) : ℚ) : ℝ) -
      -(e (oth i)) / e i| ≤ _
    rw [Rat.cast_div, Rat.cast_neg]
    refine hslope.trans ?_
    calc
      2 * δ * (1 / 2 + 1) / (1 / 2) ^ 2 = 12 * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [norm_nonneg x]) hδ
  have hq₁ : |q 1 - ℓ 1| ≤ 8 * (‖x‖ + 2) * δ := by
    dsimp only [q, ℓ, normalChartLine]
    rw [rationalEuclideanPoint_apply, kakeyaPlanePoint_one]
    change |(((v (Fin.castAdd 2 (0 : Fin 1)) / v (Fin.natAdd 1 i)) : ℚ) : ℝ) -
      p / e i| ≤ _
    rw [Rat.cast_div]
    refine hint.trans ?_
    calc
      2 * δ * (1 / 2 + ‖x‖) / (1 / 2) ^ 2 = (8 * (‖x‖ + 1 / 2)) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hδ
  change dist q ℓ ≤ 16 * (‖x‖ + 2) * δ
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) hq₀ 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hq₁ 2
  simp only [sq_abs] at h₀ h₁
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_le_left (by positivity)]
  simp only [sq_abs]
  nlinarith only [h₀, h₁, sq_nonneg (8 * (‖x‖ + 2) * δ)]

private def normalChartLineRead (K : ℕ) (a : Fin 2 × Fin ((2 * K + 1) ^ 2))
    (w : BitString × ℕ) : BitString :=
  let code := rationalEuclideanVectorCode 2
    (normalChartRatLine a.1 (rationalEuclideanVectorDecode 3 w.1))
  rationalCoarseGridCode 2 (localVariableOffsetCode K code w.2 w.2 a.2) w.2

private theorem normalChartLineRead_computable (K : ℕ) (a : Fin 2 × Fin ((2 * K + 1) ^ 2)) :
    Computable (normalChartLineRead K a) := by
  let T := BitString × ℕ
  have hword : Computable (fun w : T => w.1) := Computable.fst
  have hprec : Computable (fun w : T => w.2) := Computable.snd
  have hdecode := (rationalEuclideanVectorDecode_computable 3).comp hword
  have hrat := (normalChartRatLine_computable a.1).comp hdecode
  have hcode : Computable (fun w : T => rationalEuclideanVectorCode 2
      (normalChartRatLine a.1 (rationalEuclideanVectorDecode 3 w.1))) :=
    ((rationalEuclideanVectorCode_computable 2).comp hrat).of_eq (fun _ => rfl)
  have hargs : Computable (fun w : T =>
      (((rationalEuclideanVectorCode 2 (normalChartRatLine a.1
        (rationalEuclideanVectorDecode 3 w.1)), w.2), w.2), (a.2 : ℕ))) :=
    ((hcode.pair hprec).pair hprec).pair (Computable.const (a.2 : ℕ))
  have hoffset := (localVariableOffsetCode_computable K).comp hargs
  exact ((rationalCoarseGridCode_computable 2).comp (hoffset.pair hprec)).of_eq (fun _ => rfl)

private theorem normalChartLineRead_exists (x e : PlanePoint) (i : Fin 2) (n K : ℕ)
    (he : ‖e‖ = 1) (hden : (1 / 2 : ℝ) ≤ |e i|) (hn : 2 ≤ n)
    (hK : (16 * (‖x‖ + 2)) * (2 : ℝ) ^ dyadicGridShift 2 + 2 ≤ (K : ℝ)) :
    ∃ a : Fin 2 × Fin ((2 * K + 1) ^ 2),
      normalChartLineRead K a
        (rationalEuclideanVectorCode 3 (realDyadicGrid (normalChartProjection x e) n), n) =
        planeGridCode (normalChartLine i x e) n := by
  let q := normalChartRatLine i (realDyadicGrid (normalChartProjection x e) n)
  let ℓ := normalChartLine i x e
  let W := rationalEuclideanVectorCode 2 q
  have hnear : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 W)) ℓ ≤
      (16 * (‖x‖ + 2)) * dyadicRadius n := by
    dsimp only [W, q, ℓ]
    rw [rationalEuclideanVectorDecode_code]
    exact normalChartRatLine_near x e i n he hden hn
  obtain ⟨a, ha, hdecode⟩ := localVariableOffsetCode_exists ℓ W (16 * (‖x‖ + 2))
    K n n le_rfl hK hnear
  have ha' : a < (2 * K + 1) ^ 2 := by simpa [localOffsetRadius] using ha
  refine ⟨(i, ⟨a, ha'⟩), ?_⟩
  dsimp only [normalChartLineRead]
  rw [rationalEuclideanVectorDecode_code]
  change rationalCoarseGridCode 2 (localVariableOffsetCode K W n n a) n = planeGridCode ℓ n
  rw [hdecode, rationalCoarseGridCode_vector,
    rationalDyadicGrid_realDyadicGrid ℓ (show n ≤ n + dyadicGridShift 2 by omega)]
  rfl

/-- The finite projection condition recovers the normal-line grid before
running the program for the chart point. Both the chart and the finite
offset fit in one fixed family of rational decoders. -/
theorem normalChart_projectionCost (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PlanePoint) (i : Fin 2) (n : ℕ),
      ‖e‖ = 1 → (1 / 2 : ℝ) ≤ |e i| → 2 ≤ n →
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
          (normalChartProjection x e) n n : ℝ) ≤
          (oraclePrefixComplexityNat A (planeGridCode (normalChartPoint i x) n)
            (planeGridCode (normalChartLine i x e) n) : ℝ) +
          C * Real.logb 2 ((n : ℝ) + 2) + C := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((16 * (‖x‖ + 2)) * (2 : ℝ) ^ dyadicGridShift 2 + 2)
  have : Nonempty (Fin 2 × Fin ((2 * K + 1) ^ 2)) :=
    ⟨(0, ⟨0, by positivity⟩)⟩
  obtain ⟨c, hc⟩ := oracle_condition_precision_finite_cost A
    (normalChartLineRead K) (normalChartLineRead_computable K)
  obtain ⟨b, hb, hball⟩ := conditionalGrid_mixed_equiv 2 3 (by decide) (by decide) A
  obtain ⟨a, ha, hswap⟩ := normalChart_pointOutputCost A
  let C : ℝ := 2 + |c| + b + a
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro e i n he hden hn
  let ℓ := normalChartLine i x e
  let u := normalChartProjection x e
  let X := planeGridCode x n
  let Q := rationalEuclideanVectorCode 3 (realDyadicGrid u n)
  let L := Real.logb 2 ((n : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg n
  obtain ⟨s, hs⟩ := normalChartLineRead_exists x e i n K he hden hn hK
  have hread := hc s X Q n
  rw [show normalChartLineRead K s (Q, n) = planeGridCode ℓ n from hs] at hread
  have hball' := (hball x u n n).1
  simp only [max_self] at hball'
  change _ ≤ (oraclePrefixComplexityNat A X Q : ℝ) + b * L + b at hball'
  have hswap' := hswap x i (planeGridCode ℓ n) n
  have hLog : Real.logb 2 ((n : ℝ) + 1) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hextra := mul_nonneg (show 0 ≤ |c| + a by positivity) hL
  change _ ≤ _ + C * L + C
  dsimp only [C]
  rw [add_mul] at hextra
  repeat rw [add_mul]
  linarith only [hread, hball', hswap', hLog, hextra, le_abs_self c]

end

end Kolmogorov.PointToSet.Cholak
