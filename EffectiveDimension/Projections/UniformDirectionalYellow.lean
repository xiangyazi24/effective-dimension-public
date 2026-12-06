/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalRow
import EffectiveDimension.Projections.UniformDirectionalFibre
import EffectiveDimension.Projections.UniformCapParameterCost
import EffectiveDimension.Projections.UniformCanonicalComparison
import EffectiveDimension.Line.Basic
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Uniform yellow and teal projection-local estimates The estimates of Stull, Lemmas 14--15, are applied at every precision interval, including the initial interval at precision zero. The rational cap tolerance is selected before the interval and the direction. Small right endpoints are treated by a finite family of fixed output codes; the initial yellow interval uses an auxiliary cap with its left endpoint at precision one. References: Stull, Theorem 13, Section 3.3; Lemmas 14--17; Lutz--Lutz (2018), Theorem 3 and Appendix A. -/
namespace Kolmogorov.PointToSet
open scoped ENNReal Topology Computability RealInnerProductSpace
noncomputable section
/-- The binary precision logarithm is nonnegative. Lutz--Lutz (2018), Appendix A. -/
theorem stullLocal_log_nonneg (b : ℕ) :
    0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  linarith only [hb]
/-- Increasing a precision endpoint increases its logarithmic coding allowance. Lutz--Lutz (2018), Appendix A. -/
theorem stullLocal_log_mono (b r : ℕ) (hbr : b ≤ r) :
    Real.logb 2 ((b : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have h := (Nat.cast_le.mpr hbr : (b : ℝ) ≤ (r : ℝ))
  linarith only [h]
/-- Enlarging a nonnegative logarithmic coefficient enlarges the corresponding coding allowance. Lutz--Lutz (2018), Appendix A. -/
theorem stullLocal_error_mono (E d : ℝ) (hEd : E ≤ d) (b : ℕ) :
    E * Real.logb 2 ((b : ℝ) + 2) + E ≤
      d * Real.logb 2 ((b : ℝ) + 2) + d := by
  have h := mul_le_mul_of_nonneg_right hEd (stullLocal_log_nonneg b)
  linarith only [h, hEd]
/-- Select a positive rational tolerance sufficiently smaller than a positive real tolerance, uniformly before all precision parameters. Stull, Theorem 13, Section 3.3. -/
theorem stullLocal_rational_tolerance
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ θ / 16 ∧
      (q : ℝ) ≤ 1 / 24 := by
  have hmin : (0 : ℝ) < min (θ / 16) (1 / 24) :=
    lt_min (by positivity) (by norm_num)
  obtain ⟨q, hq0, hqmin⟩ := exists_rat_btwn hmin
  refine ⟨q, by exact_mod_cast hq0, ?_, ?_⟩
  · exact le_of_lt (hqmin.trans_le (min_le_left _ _))
  · exact le_of_lt (hqmin.trans_le (min_le_right _ _))
/-- Twelve rational tolerance units at a smaller endpoint fit inside the seven-real-tolerance budget at the larger endpoint. Stull, Lemma 17, error absorption. -/
theorem stullLocal_tolerance_budget
    (θ : ℝ) (q : ℚ) (hθ : 0 < θ)
    (hq : (q : ℝ) ≤ θ / 16)
    (b r : ℕ) (hbr : b ≤ r) :
    12 * (q : ℝ) * (b : ℝ) ≤ 7 * θ * (r : ℝ) := by
  have hcoeff : 12 * (q : ℝ) ≤ 7 * θ := by
    linarith only [hq, hθ]
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hbrReal : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbr
  have hfirst := mul_le_mul_of_nonneg_right hcoeff hb
  have hsecond :=
    mul_le_mul_of_nonneg_left hbrReal
      (by positivity : (0 : ℝ) ≤ 7 * θ)
  linarith only [hfirst, hsecond]
/-- The canonical projection condition can be forgotten at constant cost, after which the two-scale conditional grid estimate gives the self-information of the point. Stull, Lemma 17; Lutz--Lutz (2018), Theorem 3. -/
private theorem stullLocal_canonical_le_self (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x v : PlanePoint) (b a : ℕ), a ≤ b →
        stullProjectionCanonicalLocalInformation A x v b a ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A x x b a : ℝ) +
            D * Real.logb 2 ((b : ℝ) + 2) + D := by
  have hMap :
      Computable (fun s : BitString =>
        pairCode (decodeSecond s) ([] : BitString)) := by
    have h := pairCode_computable.comp
      (decodeSecond_computable.pair
        (Computable.const ([] : BitString)))
    exact h.of_eq (fun _ => rfl)
  obtain ⟨cMap, hDrop⟩ :=
    oracle_condition_map_le A
      (fun s : BitString => pairCode (decodeSecond s) ([] : BitString)) hMap
  obtain ⟨cGrid, hGrid⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) A
  obtain ⟨cAdvised, hAdvised⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  let D : ℝ := 6 + (cMap : ℝ) + (cAdvised : ℝ) + |cGrid|
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro x v b a hab
  have hDropNat :=
    hDrop (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a))
  simp only [decodeSecond_pairCode] at hDropNat
  have hDropReal :
      stullProjectionCanonicalLocalInformation A x v b a ≤
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x b)
          (pairCode (stullProjectionOutputCode x a)
            ([] : BitString)) : ℝ) + (cMap : ℝ) := by
    change (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a)) : ℝ) ≤ _
    exact_mod_cast hDropNat
  have hGridAt := (hGrid ([] : BitString) x x b a).2
  simp only [max_eq_left hab] at hGridAt
  change
    (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x b)
      (pairCode (stullProjectionOutputCode x a)
        ([] : BitString)) : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x x b a [] : ℝ) +
        cGrid * Real.logb 2 ((b : ℝ) + 2) + cGrid at hGridAt
  have hAdvisedAt :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x x b a [] : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x x b a : ℝ) +
        (cAdvised : ℝ) := by
    exact_mod_cast hAdvised [] x x b a
  have hCoeff : cGrid ≤ D := by
    dsimp only [D]
    have hcM : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg _
    have hcA : (0 : ℝ) ≤ (cAdvised : ℝ) := Nat.cast_nonneg _
    linarith only [le_abs_self cGrid, hcM, hcA]
  have hConst : cGrid + (cMap : ℝ) + (cAdvised : ℝ) ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self cGrid]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff (stullLocal_log_nonneg b)
  linarith only [hDropReal, hGridAt, hAdvisedAt, hScaled, hConst]
/-- Forgetting the finite condition bounds the canonical local information by the full-precision point profile, with logarithmic grid-coding overhead. Stull, Lemma 15; Lutz--Lutz (2018), Theorem 3. -/
theorem stullLocal_canonical_le_profile (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x v : PlanePoint) (b a : ℕ),
        stullProjectionCanonicalLocalInformation A x v b a ≤
          pinnedDistancePrecisionProfile A x b +
            D * Real.logb 2 ((b : ℝ) + 2) + D := by
  obtain ⟨cGrid, hGrid⟩ :=
    oracle_coarseGridCode_le_euclideanPrecisionComplexity A 2
  obtain ⟨cForget, hForget⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let D : ℝ := 4 + |cGrid| + (cForget : ℝ)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro x v b a
  have hForgetNat :=
    hForget (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a))
  have hForgetReal :
      stullProjectionCanonicalLocalInformation A x v b a ≤
        (oracleComplexity A (stullProjectionOutputCode x b) : ℝ) +
          (cForget : ℝ) := by
    change (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a)) : ℝ) ≤ _
    exact_mod_cast hForgetNat
  have hGridAt :
      (oracleComplexity A (stullProjectionOutputCode x b) : ℝ) ≤
        pinnedDistancePrecisionProfile A x b +
          4 * Real.logb 2 ((b : ℝ) + 2) + cGrid := by
    simpa only [stullProjectionOutputCode,
      pinnedDistancePrecisionProfile] using hGrid x b
  have hCoeff : 4 ≤ D := by
    dsimp only [D]
    have hc : (0 : ℝ) ≤ (cForget : ℝ) := Nat.cast_nonneg _
    linarith only [abs_nonneg cGrid, hc]
  have hConst : cGrid + (cForget : ℝ) ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self cGrid]
  have hScale :=
    mul_le_mul_of_nonneg_right hCoeff (stullLocal_log_nonneg b)
  linarith only [hForgetReal, hGridAt, hScale, hConst]
/-- At any fixed finite collection of right endpoints, a single direction-independent constant bounds their canonical output codes. Stull, Lemma 17, initial precision intervals. -/
theorem stullLocal_small_outputs (A : Set ℕ)
    (x : PlanePoint) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ b : ℕ, b ≤ N →
        ∀ (v : PlanePoint) (a : ℕ),
          stullProjectionCanonicalLocalInformation A x v b a ≤ B := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let T : ℕ :=
    ∑ j ∈ Finset.range (N + 1),
      oracleComplexity A (stullProjectionOutputCode x j)
  refine ⟨(T + c : ℕ), by positivity, ?_⟩
  intro b hb v a
  have hSingle :
      oracleComplexity A (stullProjectionOutputCode x b) ≤ T := by
    exact Finset.single_le_sum
      (fun j _ => Nat.zero_le
        (oracleComplexity A (stullProjectionOutputCode x j)))
      (Finset.mem_range.mpr (by omega : b < N + 1))
  have hIgnore :
      oraclePrefixComplexityNat A (stullProjectionOutputCode x b)
        (pairCode (stullProjectionConditionCode x v b)
          (stullProjectionOutputCode x a)) ≤
      oracleComplexity A (stullProjectionOutputCode x b) + c := by
    simpa only [oracleComplexity] using
      hc (stullProjectionOutputCode x b)
        (pairCode (stullProjectionConditionCode x v b)
          (stullProjectionOutputCode x a))
  change (oraclePrefixComplexityNat A (stullProjectionOutputCode x b)
    (pairCode (stullProjectionConditionCode x v b)
      (stullProjectionOutputCode x a)) : ℝ) ≤ ((T + c : ℕ) : ℝ)
  exact_mod_cast (hIgnore.trans (Nat.add_le_add_right hSingle c))
/-- The scale-one spatial grid can be recovered from its scale-zero grid using one of finitely many refinement remainders; the projection condition is left unchanged. Lutz--Lutz (2018), Theorem 3. -/
private def stullLocal_refine_zero_condition
    (s : BitString) (_precision index : ℕ) : BitString :=
  pairCode (decodeFirst s)
    (rationalCoarseGridCode 2
      (rationalConditionalRefinementCode 2 (decodeSecond s) 0 index) 1)
/-- The fixed-scale condition refinement is computable from its paired code and bounded remainder. Lutz--Lutz (2018), Theorem 3. -/
private theorem stullLocal_refine_zero_condition_computable :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      stullLocal_refine_zero_condition z.1.1 z.1.2 z.2) := by
  have hOuter : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hWord := (Computable.fst :
    Computable (@Prod.fst BitString ℕ)).comp hOuter
  have hIndex : Computable (@Prod.snd (BitString × ℕ) ℕ) :=
    Computable.snd
  have hArgs :=
    ((decodeSecond_computable.comp hWord).pair
      (Computable.const (0 : ℕ))).pair hIndex
  have hRefine :=
    (rationalConditionalRefinementCode_computable 2).comp hArgs
  have hCoarse :=
    (rationalCoarseGridCode_computable 2).comp
      (hRefine.pair (Computable.const (1 : ℕ)))
  have h := pairCode_computable.comp
    ((decodeFirst_computable.comp hWord).pair hCoarse)
  exact h.of_eq (fun _ => rfl)
/-- Moving only the coarse spatial condition from scale zero to scale one costs a fixed number of bits, independent of the direction and the output precision. Stull, Lemmas 14--15; Lutz--Lutz (2018), Theorem 3. -/
theorem stullLocal_zero_to_one (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x v : PlanePoint) (b : ℕ),
        stullProjectionCanonicalLocalInformation A x v b 0 ≤
          stullProjectionCanonicalLocalInformation A x v b 1 + D := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_advice_cost A
      stullLocal_refine_zero_condition
      stullLocal_refine_zero_condition_computable
      (refinementAdviceBound 2)
  refine ⟨4 + |c|, by positivity, ?_⟩
  intro x v b
  obtain ⟨index, hIndex, hRefine⟩ :=
    rationalConditionalRefinementCode_exists x 0
  have hCode :
      stullLocal_refine_zero_condition
        (pairCode (stullProjectionConditionCode x v b)
          (stullProjectionOutputCode x 0)) 0 index =
      pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x 1) := by
    simp only [stullLocal_refine_zero_condition,
      decodeFirst_pairCode, decodeSecond_pairCode]
    dsimp only [stullProjectionOutputCode]
    rw [hRefine, rationalCoarseGridCode_vector]
    rw [rationalDyadicGrid_realDyadicGrid x
      (by decide : 1 ≤ 0 + dyadicGridShift 2)]
  have hCost := hc (stullProjectionOutputCode x b)
    (pairCode (stullProjectionConditionCode x v b)
      (stullProjectionOutputCode x 0)) 0 index hIndex
  rw [hCode] at hCost
  have hLog : Real.logb 2 ((0 : ℝ) + 2) = 1 := by
    simp
  simp only [Nat.cast_zero, hLog, mul_one] at hCost
  change
    (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x 0)) : ℝ) ≤
    (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x 1)) : ℝ) + (4 + |c|)
  linarith only [hCost, le_abs_self c]
/-- Replacing the rational tolerance in the first component of a parameter code costs a constant independent of the cap rate. Stull, Theorem 13, equation (3.5); Lutz--Lutz (2018), Appendix A. -/
private theorem stullLocal_parameter_first_cost
    (A : Set ℕ) (q p : ℚ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℚ,
      fibreParameterComplexity A q η ≤
        fibreParameterComplexity A p η + D := by
  have hComputable :
      Computable (fun s : BitString =>
        pairCode
          (rationalEuclideanVectorCode 1
            (fun _ : Fin 1 => q))
          (decodeSecond s)) := by
    have h := pairCode_computable.comp
      ((Computable.const
        (rationalEuclideanVectorCode 1 (fun _ : Fin 1 => q))).pair
        decodeSecond_computable)
    exact h.of_eq (fun _ => rfl)
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le A
      (fun s : BitString =>
        pairCode (rationalEuclideanVectorCode 1
          (fun _ : Fin 1 => q)) (decodeSecond s)) hComputable
  refine ⟨(c : ℝ), by positivity, ?_⟩
  intro η
  have hNat := hc
    (pairCode (rationalEuclideanVectorCode 1
      (fun _ : Fin 1 => p))
      (rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => η))) []
  simp only [decodeSecond_pairCode] at hNat
  change
    (oracleComplexity A
      (pairCode (rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => q))
        (rationalEuclideanVectorCode 1
          (fun _ : Fin 1 => η))) : ℝ) ≤
    (oracleComplexity A
      (pairCode (rationalEuclideanVectorCode 1
        (fun _ : Fin 1 => p))
        (rationalEuclideanVectorCode 1
          (fun _ : Fin 1 => η))) : ℝ) + (c : ℝ)
  exact_mod_cast hNat
/-- The yellow cap rate is an exact rational since the precision profile is integer-valued. Stull, Lemma 14, cap target. -/
private def stullLocal_yellow_rate
    (A : Set ℕ) (x : PlanePoint) (q : ℚ) (a b : ℕ) : ℚ :=
  (((precisionComplexityNat (euclideanPresentation 2)
    A x (dyadicRadius a) : ℕ) : ℚ) + (b - a : ℕ)) / (b : ℚ) - 3 * q
/-- The teal cap rate is an exact rational for every positive right endpoint. Stull, Lemma 15, cap target. -/
def stullLocal_teal_rate
    (A : Set ℕ) (x : PlanePoint) (q : ℚ) (b : ℕ) : ℚ :=
  (((precisionComplexityNat (euclideanPresentation 2)
    A x (dyadicRadius b) : ℕ) : ℚ)) / (b : ℚ) - 3 * q
/-- The yellow rational rate attains its prescribed profile target. Stull, Lemma 14 and Theorem 13, equation (3.6). -/
private theorem stullLocal_yellow_rate_target
    (A : Set ℕ) (x : PlanePoint) (q : ℚ)
    (a b : ℕ) (hb : 0 < b) :
    (stullLocal_yellow_rate A x q a b : ℝ) * (b : ℝ) =
      pinnedDistancePrecisionProfile A x a +
        ((b - a : ℕ) : ℝ) - 3 * (q : ℝ) * (b : ℝ) := by
  have hbq : (b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hq :
      stullLocal_yellow_rate A x q a b * (b : ℚ) =
        ((precisionComplexityNat (euclideanPresentation 2)
          A x (dyadicRadius a) : ℕ) : ℚ) +
          ((b - a : ℕ) : ℚ) - 3 * q * (b : ℚ) := by
    dsimp only [stullLocal_yellow_rate]
    field_simp [hbq]
  have hr :
      (stullLocal_yellow_rate A x q a b : ℝ) * (b : ℝ) =
        (precisionComplexityNat (euclideanPresentation 2)
          A x (dyadicRadius a) : ℝ) +
          ((b - a : ℕ) : ℝ) - 3 * (q : ℝ) * (b : ℝ) := by
    exact_mod_cast hq
  simpa only [pinnedDistancePrecisionProfile] using hr
/-- The teal rational rate attains its prescribed right endpoint profile target. Stull, Lemma 15 and Theorem 13, equation (3.6). -/
theorem stullLocal_teal_rate_target
    (A : Set ℕ) (x : PlanePoint) (q : ℚ)
    (b : ℕ) (hb : 0 < b) :
    (stullLocal_teal_rate A x q b : ℝ) * (b : ℝ) =
      pinnedDistancePrecisionProfile A x b -
        3 * (q : ℝ) * (b : ℝ) := by
  have hbq : (b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hq :
      stullLocal_teal_rate A x q b * (b : ℚ) =
        ((precisionComplexityNat (euclideanPresentation 2)
          A x (dyadicRadius b) : ℕ) : ℚ) - 3 * q * (b : ℚ) := by
    dsimp only [stullLocal_teal_rate]
    field_simp [hbq]
  have hr :
      (stullLocal_teal_rate A x q b : ℝ) * (b : ℝ) =
        (precisionComplexityNat (euclideanPresentation 2)
          A x (dyadicRadius b) : ℝ) -
          3 * (q : ℝ) * (b : ℝ) := by
    exact_mod_cast hq
  simpa only [pinnedDistancePrecisionProfile] using hr
/-- Nonnegative cap-product at positive precision implies nonnegative rational cap rate. Stull, Section 3.4. -/
theorem stullLocal_rate_nonneg
    (η : ℚ) (b : ℕ) (hb : 0 < b)
    (h : 0 ≤ (η : ℝ) * (b : ℝ)) : 0 ≤ η := by
  by_contra hn
  have hη : (η : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hn)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hprod := mul_neg_of_neg_of_pos hη hbR
  linarith only [hprod, h]
/-- Yellow interval information has one coefficient before the direction and all precisions, including a zero left endpoint. Stull, Lemma 14 and Theorem 13, Section 3.3. -/
theorem stullProjection_yellow_interval_uniform
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ (t a b : ℕ) (v : PlanePoint),
        a ≤ b → b - a ≤ t →
        ‖v‖ = 1 → StullDirectionRandom A x C t v →
        PinnedDistanceYellowInterval
          (pinnedDistancePrecisionProfile A x) a b →
        stullProjectionCanonicalLocalInformation A x v b a ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A x x b a : ℝ) -
          ((b : ℝ) - (a : ℝ)) +
          7 * θ * (b : ℝ) +
          d * Real.logb 2 ((b : ℝ) + 2) + d := by
  obtain ⟨q, hq, hqθ, hqSmall⟩ :=
    stullLocal_rational_tolerance θ hθ
  let p : ℚ := 2 * q
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨Dg, hDg, hg⟩ :=
    stullProjection_canonicalLocalInformation_le_fibre A
  obtain ⟨Ds, hDs, hs⟩ := stullLocal_canonical_le_self A
  obtain ⟨Dz, hDz, hz⟩ := stullLocal_zero_to_one A
  obtain ⟨Df, hDf, Nf, hNf, hf⟩ :=
    stullDirectional_fibreYellow_random A x C q hq
  obtain ⟨Dp, hDp, hpCost⟩ :=
    stullProjection_fibreCapParametersCost A x q
  obtain ⟨Di, hDi, Ni, hNi, hi⟩ :=
    stullProjection_fibreInformation_of_competitors A x q hq
  obtain ⟨Nb, hNb, hBudget⟩ :=
    stullDirection_cap_budget_uniform A x q hq
  obtain ⟨Nc, hNc, hCompetitor⟩ :=
    stullDirection_competitor_of_growth A x C q hq
  obtain ⟨Dpp, hDpp, hpCostP⟩ :=
    stullProjection_fibreCapParametersCost A x p
  obtain ⟨Dr, hDr, hrCost⟩ :=
    stullLocal_parameter_first_cost A q p
  obtain ⟨cChain, hChain⟩ :=
    precisionComplexity_le_coarse_add_conditional
      2 (by decide) A
  have hqPosR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq3 : (0 : ℝ) < 3 * (q : ℝ) := by positivity
  obtain ⟨Nδ, hNδ⟩ :=
    exists_nat_gt
      (pinnedDistancePrecisionProfile A x 1 / (3 * (q : ℝ)))
  let N : ℕ := Nf + Ni + Nb + Nc + Nδ + 10
  obtain ⟨B, hB, hSmall⟩ := stullLocal_small_outputs A x N
  let Epos : ℝ := Dg + Df + Dp
  let Ezero : ℝ := Dg + Di + Dpp + Dr + |cChain| + Dz
  let d : ℝ := 100 + Epos + Ezero + Ds + B + (N : ℝ)
  have hEpos : 0 ≤ Epos := by dsimp [Epos]; positivity
  have hEzero : 0 ≤ Ezero := by dsimp [Ezero]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hEposd : Epos ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hEzero, hDs, hB, hN]
  have hEzerod : Ezero ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hEpos, hDs, hB, hN]
  have hDsd : Ds ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hEpos, hEzero, hB, hN]
  have hBd : B + (N : ℝ) ≤ d := by
    dsimp only [d]
    linarith only [hEpos, hEzero, hDs]
  refine ⟨d, hd, ?_⟩
  intro t a b v hab hWidth hv hRandom hYellow
  have hbR0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hθTerm : 0 ≤ 7 * θ * (b : ℝ) := by positivity
  have hL := stullLocal_log_nonneg b
  have hBudgetAt :=
    stullLocal_tolerance_budget θ q hθ hqθ b b le_rfl
  have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hqPosR
  have hqbNonneg : 0 ≤ (q : ℝ) * (b : ℝ) :=
    mul_nonneg hqNonneg hbR0
  by_cases hShort : b < N
  · have hAt := hSmall b (by omega) v a
    have hK0 :
        (0 : ℝ) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A x x b a : ℝ) :=
      Nat.cast_nonneg _
    have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : b ≤ N)
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hErr : 0 ≤ d * Real.logb 2 ((b : ℝ) + 2) :=
      mul_nonneg hd hL
    linarith only [hAt, hK0, hbN, ha0, hθTerm, hBd, hErr]
  · have hbN : N ≤ b := by omega
    have hb : 0 < b := by omega
    have hNfAt : Nf ≤ b := by dsimp [N] at hbN; omega
    have hNiAt : Ni ≤ b := by dsimp [N] at hbN; omega
    have hNbAt : Nb ≤ b := by dsimp [N] at hbN; omega
    have hNcAt : Nc ≤ b := by dsimp [N] at hbN; omega
    have hNδAt : Nδ ≤ b := by dsimp [N] at hbN; omega
    by_cases haZero : a = 0
    · subst a
      have hOne : 1 ≤ b := by omega
      have hOneCast :
          ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hOne, Nat.cast_one]
      have hpCast : (p : ℝ) = 2 * (q : ℝ) := by
        dsimp only [p]
        push_cast
        ring
      let η : ℚ := stullLocal_yellow_rate A x p 1 b
      have hTarget :=
        stullLocal_yellow_rate_target A x p 1 b hb
      have hTargetR :
          (η : ℝ) * (b : ℝ) =
            pinnedDistancePrecisionProfile A x 1 +
              ((b - 1 : ℕ) : ℝ) -
              6 * (q : ℝ) * (b : ℝ) := by
        dsimp only [η] at hTarget ⊢
        rw [hpCast] at hTarget
        linarith only [hTarget]
      have hFzero :
          0 ≤ pinnedDistancePrecisionProfile A x 0 := by
        unfold pinnedDistancePrecisionProfile
        exact Nat.cast_nonneg _
      have hFirstGrowth := hYellow.2 1 (by omega) hOne
      have hFirst :
          pinnedDistancePrecisionProfile A x 0 + 1 ≤
            pinnedDistancePrecisionProfile A x 1 := by
        norm_num at hFirstGrowth
        linarith only [hFirstGrowth]
      have hNδR : (Nδ : ℝ) ≤ (b : ℝ) :=
        by exact_mod_cast hNδAt
      have hDivision :=
        lt_of_lt_of_le hNδ hNδR
      have hProduct := (div_lt_iff₀ hq3).mp hDivision
      have hFone :
          pinnedDistancePrecisionProfile A x 1 ≤
            3 * (q : ℝ) * (b : ℝ) := by
        linarith only [hProduct]
      have hCoeff6 : 6 * (q : ℝ) ≤ 1 := by
        linarith only [hqSmall]
      have hMult6 := mul_le_mul_of_nonneg_right hCoeff6 hbR0
      have hEtaProduct : 0 ≤ (η : ℝ) * (b : ℝ) := by
        linarith only [hTargetR, hOneCast, hFirst, hFzero, hMult6]
      have hEta : 0 ≤ η :=
        stullLocal_rate_nonneg η b hb hEtaProduct
      have hGrowth :
          ∀ s : ℕ, 1 ≤ s → s ≤ b →
            (η : ℝ) * (b : ℝ) +
              3 * (q : ℝ) * (b : ℝ) ≤
            pinnedDistancePrecisionProfile A x s +
              ((b - s : ℕ) : ℝ) := by
        intro s hs hsb
        have hYAt := hYellow.2 s (by omega) hsb
        have hSub :
            ((b - s : ℕ) : ℝ) = (b : ℝ) - (s : ℝ) :=
          Nat.cast_sub hsb
        have hProfileLower :
            pinnedDistancePrecisionProfile A x 0 ≤
              pinnedDistancePrecisionProfile A x s - (s : ℝ) := by
          simp only [Nat.cast_zero, sub_zero] at hYAt
          linarith only [hYAt]
        have hBase :
            pinnedDistancePrecisionProfile A x 1 - 1 -
              3 * (q : ℝ) * (b : ℝ) ≤
                pinnedDistancePrecisionProfile A x 0 := by
          have hFoneSub :
              pinnedDistancePrecisionProfile A x 1 -
                3 * (q : ℝ) * (b : ℝ) ≤ 0 :=
            sub_nonpos.mpr hFone
          linarith only [hFoneSub, hFzero]
        have hTargetPlus :
            (η : ℝ) * (b : ℝ) +
                3 * (q : ℝ) * (b : ℝ) =
              pinnedDistancePrecisionProfile A x 1 - 1 -
                3 * (q : ℝ) * (b : ℝ) + (b : ℝ) := by
          rw [hTargetR, hOneCast]
          ring
        calc
          (η : ℝ) * (b : ℝ) +
              3 * (q : ℝ) * (b : ℝ) =
              pinnedDistancePrecisionProfile A x 1 - 1 -
                3 * (q : ℝ) * (b : ℝ) + (b : ℝ) := hTargetPlus
          _ ≤
              (pinnedDistancePrecisionProfile A x s - (s : ℝ)) +
                (b : ℝ) :=
            by linarith only [hBase, hProfileLower]
          _ =
              pinnedDistancePrecisionProfile A x s +
                ((b : ℝ) - (s : ℝ)) := by ring
          _ = pinnedDistancePrecisionProfile A x s +
                ((b - s : ℕ) : ℝ) := by rw [hSub]
      have hWidthZero : b ≤ t := by simpa using hWidth
      have hWidthOne : b - 1 ≤ t :=
        (Nat.sub_le b 1).trans hWidthZero
      have hCapAt := hBudget η hEta b hNbAt
      have hCompAt := hCompetitor t b 1 v η
        hNcAt (by omega) hOne hWidthOne hv hRandom hEta hGrowth
      have hInfoAt := hi η hEta 1 b
        (by omega) hOne hNiAt v hv hCapAt hCompAt
      have hEndGrowth := hYellow.2 b (by omega) le_rfl
      have hEndLower :
          (b : ℝ) ≤ pinnedDistancePrecisionProfile A x b := by
        simp only [Nat.cast_zero, sub_zero] at hEndGrowth
        linarith only [hEndGrowth, hFzero]
      have hEtaUpper :
          (η : ℝ) * (b : ℝ) ≤ (b : ℝ) := by
        rw [hTargetR, hOneCast]
        have hFone'' :
            pinnedDistancePrecisionProfile A x 1 +
                ((b : ℝ) - 1) -
                6 * (q : ℝ) * (b : ℝ) ≤
              (3 * (q : ℝ) * (b : ℝ) + ((b : ℝ) - 1)) -
                6 * (q : ℝ) * (b : ℝ) := by
          linarith only [hFone]
        calc
          pinnedDistancePrecisionProfile A x 1 +
              ((b : ℝ) - 1) -
              6 * (q : ℝ) * (b : ℝ) ≤
              (3 * (q : ℝ) * (b : ℝ) + ((b : ℝ) - 1)) -
                6 * (q : ℝ) * (b : ℝ) := hFone''
          _ = (b : ℝ) - (1 + 3 * (q : ℝ) * (b : ℝ)) := by ring
          _ ≤ (b : ℝ) := sub_le_self _ (by positivity)
      have hSurplus :
          0 ≤ pinnedDistancePrecisionProfile A x b -
            (η : ℝ) * (b : ℝ) :=
        sub_nonneg.mpr (hEtaUpper.trans hEndLower)
      have hSurplusNat :
          0 ≤ (precisionComplexityNat
            (euclideanPresentation 2) A x (dyadicRadius b) : ℝ) -
              (η : ℝ) * (b : ℝ) := by
        simpa only [pinnedDistancePrecisionProfile] using hSurplus
      rw [max_eq_right hSurplusNat] at hInfoAt
      have hParAt :=
        (hpCostP 1 b (by omega) hOne).1 η hTarget
      have hParamAt := hrCost η
      have hZeroAt := hz x v b
      have hGridAt := hg x v b 1 hOne
      have hChainAt := hChain x b 0
      have hChainF :
          pinnedDistancePrecisionProfile A x b ≤
            pinnedDistancePrecisionProfile A x 0 +
              (conditionalPrecisionComplexityNat
                2 2 (by decide) (by decide) A x x b 0 : ℝ) +
              cChain := by
        simpa only [pinnedDistancePrecisionProfile] using hChainAt
      have hExtra :
          Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz +
            Di * Real.logb 2 ((b : ℝ) + 2) + Di +
            Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr +
            cChain ≤
          Ezero * Real.logb 2 ((b : ℝ) + 2) + Ezero := by
        dsimp only [Ezero]
        have hPos :
            0 ≤ (Dr + |cChain| + Dz) *
              Real.logb 2 ((b : ℝ) + 2) :=
          mul_nonneg (by positivity) hL
        linarith only [hPos, le_abs_self cChain]
      have hInfoAt' :
          (fibreConditionalComplexityNat A x v b 1 : ℝ) ≤
            3 * (q : ℝ) * (b : ℝ) +
              fibreParameterComplexity A q η +
              (pinnedDistancePrecisionProfile A x b -
                (η : ℝ) * (b : ℝ)) +
              Di * Real.logb 2 ((b : ℝ) + 2) + Di := by
        simpa only [pinnedDistancePrecisionProfile] using hInfoAt
      rw [hTargetR, hOneCast] at hInfoAt'
      have hParameterBound :
          fibreParameterComplexity A q η ≤
            Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr :=
        by linarith only [hParamAt, hParAt]
      have hInfoBound :
          (fibreConditionalComplexityNat A x v b 1 : ℝ) ≤
            3 * (q : ℝ) * (b : ℝ) +
              (Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr) +
              (pinnedDistancePrecisionProfile A x b -
                (pinnedDistancePrecisionProfile A x 1 +
                  ((b : ℝ) - 1) -
                  6 * (q : ℝ) * (b : ℝ))) +
              Di * Real.logb 2 ((b : ℝ) + 2) + Di := by
        linarith only [hInfoAt', hParameterBound]
      have hZeroGrid :
          stullProjectionCanonicalLocalInformation A x v b 0 ≤
            (fibreConditionalComplexityNat A x v b 1 : ℝ) +
              Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz := by
        linarith only [hZeroAt, hGridAt]
      have hGridBound :
          stullProjectionCanonicalLocalInformation A x v b 0 ≤
            3 * (q : ℝ) * (b : ℝ) +
              (Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr) +
              (pinnedDistancePrecisionProfile A x b -
                (pinnedDistancePrecisionProfile A x 1 +
                  ((b : ℝ) - 1) -
                  6 * (q : ℝ) * (b : ℝ))) +
              Di * Real.logb 2 ((b : ℝ) + 2) + Di +
              Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz := by
        linarith only [hZeroGrid, hInfoBound]
      have hProfileTerm :
          pinnedDistancePrecisionProfile A x b -
              (pinnedDistancePrecisionProfile A x 1 +
                ((b : ℝ) - 1) -
                6 * (q : ℝ) * (b : ℝ)) ≤
            (conditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x x b 0 : ℝ) -
              (b : ℝ) + cChain +
              6 * (q : ℝ) * (b : ℝ) := by
        linarith only [hChainF, hFirst]
      have hRawOverhead :
          stullProjectionCanonicalLocalInformation A x v b 0 ≤
            (conditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x x b 0 : ℝ) -
              (b : ℝ) + 9 * (q : ℝ) * (b : ℝ) +
              (Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz +
                Di * Real.logb 2 ((b : ℝ) + 2) + Di +
                Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr +
                cChain) := by
        linarith only [hGridBound, hProfileTerm]
      have hRaw :
          stullProjectionCanonicalLocalInformation A x v b 0 ≤
            (conditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x x b 0 : ℝ) -
              (b : ℝ) + 9 * (q : ℝ) * (b : ℝ) +
              Ezero * Real.logb 2 ((b : ℝ) + 2) + Ezero := by
        calc
          stullProjectionCanonicalLocalInformation A x v b 0 ≤
              (conditionalPrecisionComplexityNat
                2 2 (by decide) (by decide) A x x b 0 : ℝ) -
                (b : ℝ) + 9 * (q : ℝ) * (b : ℝ) +
                (Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz +
                  Di * Real.logb 2 ((b : ℝ) + 2) + Di +
                  Dpp * Real.logb 2 ((b : ℝ) + 2) + Dpp + Dr +
                  cChain) :=
            hRawOverhead
          _ ≤
              (conditionalPrecisionComplexityNat
                2 2 (by decide) (by decide) A x x b 0 : ℝ) -
                (b : ℝ) + 9 * (q : ℝ) * (b : ℝ) +
                (Ezero * Real.logb 2 ((b : ℝ) + 2) + Ezero) :=
            by linarith only [hExtra]
          _ = _ := by ring
      have hE := stullLocal_error_mono Ezero d hEzerod b
      linarith only [hRaw, hE, hBudgetAt, hqbNonneg]
    · have ha : 1 ≤ a := by omega
      let η : ℚ := stullLocal_yellow_rate A x q a b
      have hTarget := stullLocal_yellow_rate_target A x q a b hb
      have hSub :
          ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) :=
        Nat.cast_sub hab
      by_cases hCap :
          pinnedDistancePrecisionProfile A x a +
            ((b - a : ℕ) : ℝ) -
            3 * (q : ℝ) * (b : ℝ) ≤ 0
      · have hLength :=
          stullDirectional_yellow_nonpositive_length
            A x q a b hCap
        rw [hSub] at hLength
        have hSelf := hs x v b a hab
        have hE := stullLocal_error_mono Ds d hDsd b
        linarith only [hSelf, hLength, hE, hBudgetAt, hqbNonneg]
      · have hCapPos :
            0 < pinnedDistancePrecisionProfile A x a +
              ((b - a : ℕ) : ℝ) -
              3 * (q : ℝ) * (b : ℝ) :=
          lt_of_not_ge hCap
        have hEtaProduct : 0 ≤ (η : ℝ) * (b : ℝ) := by
          rw [hTarget]
          exact le_of_lt hCapPos
        have hEta : 0 ≤ η :=
          stullLocal_rate_nonneg η b hb hEtaProduct
        have hFibreAt := hf η t a b v
          hNfAt ha hab hWidth hv hRandom hEta hYellow hTarget
        have hParAt := (hpCost a b ha hab).1 η hTarget
        have hGridAt := hg x v b a hab
        have hE := stullLocal_error_mono Epos d hEposd b
        have hRaw :
            stullProjectionCanonicalLocalInformation A x v b a ≤
              (conditionalPrecisionComplexityNat
                2 2 (by decide) (by decide) A x x b a : ℝ) -
              ((b : ℝ) - (a : ℝ)) +
              6 * (q : ℝ) * (b : ℝ) +
              Epos * Real.logb 2 ((b : ℝ) + 2) + Epos := by
          dsimp only [Epos]
          linarith only [hFibreAt, hParAt, hGridAt]
        linarith only [hRaw, hE, hBudgetAt, hqbNonneg]
/-- Yellow local information for every unit direction satisfying the specified partial randomness, including the initial precision piece. Stull, Lemma 14 and Theorem 13, Section 3.3. -/
theorem stullDirectional_yellow_local
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ)
    (θ : ℝ) (hθ : 0 < θ) :
    StullDirectionalYellowLocal A x M C θ := by
  obtain ⟨d, hd, hInterval⟩ :=
    stullProjection_yellow_interval_uniform A x C θ hθ
  refine ⟨d, hd, 0, ?_⟩
  intro r t v P bad hr hv htr hCr hRandom i hi hbad hYellow
  have hab : P.endpoint i ≤ P.endpoint (i + 1) :=
    (P.strict i hi).le
  have hwidth := P.width i hi
  have hbr : P.endpoint (i + 1) ≤ r :=
    P.upper (i + 1) (by omega)
  have hIntervalAt :=
    hInterval t (P.endpoint i) (P.endpoint (i + 1)) v
      hab hwidth hv hRandom hYellow
  have hBudget :=
    mul_le_mul_of_nonneg_left
      (show ((P.endpoint (i + 1) : ℝ) ≤ (r : ℝ)) by
        exact_mod_cast hbr)
      (by positivity : (0 : ℝ) ≤ 7 * θ)
  have hError :=
    mul_le_mul_of_nonneg_left
      (stullLocal_log_mono (P.endpoint (i + 1)) r hbr) hd
  linarith only [hIntervalAt, hBudget, hError]
end
end Kolmogorov.PointToSet
