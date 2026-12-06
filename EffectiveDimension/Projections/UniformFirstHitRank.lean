/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFirstHit
import EffectiveDimension.Projections.AdvisedFibreLemma
import EffectiveDimension.Line.AdvisedPointChain
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace BigOperators

/-- The annular rank bound for the base-relative first-hit search.
Its constant is selected before the unit direction, precision,
scalar approximation, accepted output, and fibre witness.
Lutz–Stull (2018), MFCS Lemma 8; Lutz–Stull (2020), Lemma 3.1. -/
theorem advisedFibre_rank_bound_uniform_base
    (B : Set ℕ) (z : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (η ε δ : ℝ) (hη : 0 ≤ η)
    (hηdim :
      ENNReal.ofReal η <
        (staticPointDimensions (euclideanPresentation 2) B z).1)
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : PlanePoint), ‖e‖ = 1 →
      ∀ (r : ℕ) (t : ℚ) (y : BitString),
        4 ≤ r →
        |(t : ℝ) - projectionScalar e z| < dyadicRadius r →
        AdvisedFibreCondition B e z η ε δ r
          (advisedCapAdvice 2 (by norm_num) B z η r) →
        y ∈ projectionIncidenceBaseFirstHit B q₀ M
          (advisedCapAdvice 2 (by norm_num) B z η r)
          (projectionIncidenceSearchWord
            q₀ (projectionDirectionApprox e r) t 0 0 r)
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r)) →
        ∃ w : PlanePoint,
          projectionScalar e w = projectionScalar e z ∧
          ‖w - rationalEuclideanPoint
            (rationalEuclideanVectorDecode 2 y)‖ ≤
              (3 * (M : ℝ)) * dyadicRadius r ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ r →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            δ * ((r - k : ℕ) : ℝ) ≤
              ε * (r : ℝ) +
                C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Ccap, hCcap, hJoint⟩ :=
    advisedCapAdvice_joint_bounds 2 2
      (by norm_num) (by norm_num) B z
  have _hM0 : 0 ≤ (M : ℝ) := by
    have hnorm := norm_nonneg (rationalEuclideanPoint q₀)
    linarith
  obtain ⟨cNear, hNear⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      2 (by norm_num) B (3 * (M : ℝ))
  have hCanonicalComputable :
      Computable (fun s : BitString =>
        rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 s)) := by
    have h := (rationalEuclideanVectorCode_computable 2).comp
      (rationalEuclideanVectorDecode_computable 2)
    exact h.of_eq fun _ => rfl
  obtain ⟨cCanonical, hCanonical⟩ :=
    oracle_output_map_le B
      (fun s : BitString =>
        rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 s))
      hCanonicalComputable
  refine ⟨Ccap + |cNear| + (cCanonical : ℝ) + 1, ?_, ?_⟩
  · positivity
  · intro e he r t y hr hscalar hFibre hy
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hx : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
      exact hx
    have hcap :
        (advisedPrecisionComplexityNat 2 B z r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) + Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap := by
      exact (hJoint η hη hηdim r).2.1
    obtain ⟨hsoundTest, hsoundBudget⟩ :=
      projectionIncidenceBaseFirstHit_sound
        B q₀ M
        (advisedCapAdvice 2 (by norm_num) B z η r)
        (projectionIncidenceSearchWord
          q₀ (projectionDirectionApprox e r) t 0 0 r)
        (advisedPrecisionComplexityNat 2 B z r
          (advisedCapAdvice 2 (by norm_num) B z η r))
        y hy
    obtain ⟨w, hproj, hdist⟩ :=
      projectionIncidence_exact_fibre
        q₀ (projectionDirectionApprox e r) M t e z r
        he hM (projectionDirectionApprox_dist e r) hscalar y
        (by
          change projectionIncidenceCoreTest q₀ M
            (decodeFirst
              (projectionIncidenceSearchWord
                q₀ (projectionDirectionApprox e r) t 0 0 r)) y = true
            at hsoundTest
          simp only [projectionIncidenceSearchWord, decodeFirst_pairCode] at hsoundTest
          exact hsoundTest)
    have hdist' :
        dist (rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2 y)) w ≤
            (3 * (M : ℝ)) * dyadicRadius r := by
      simpa only [dist_eq_norm, norm_sub_rev] using hdist
    have hCanonicalNat :
        oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) ≤
          oraclePrefixComplexityNat B y
            (advisedCapAdvice 2 (by norm_num) B z η r) +
            cCanonical := by
      exact hCanonical y
        (advisedCapAdvice 2 (by norm_num) B z η r)
    have hCanonicalBudget :
        oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) ≤
          advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) +
            cCanonical := by
      calc
        _ ≤ oraclePrefixComplexityNat B y
            (advisedCapAdvice 2 (by norm_num) B z η r) +
              cCanonical := hCanonicalNat
        _ ≤ advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) +
              cCanonical :=
          Nat.add_le_add hsoundBudget le_rfl
    have hCanonicalBudgetReal :
        (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) := by
      exact_mod_cast hCanonicalBudget
    have hNearCost :=
      hNear (advisedCapAdvice 2 (by norm_num) B z η r)
        w (rationalEuclideanVectorDecode 2 y) r hdist'
    have hNearSlack :
        cNear * Real.logb 2 ((r : ℝ) + 2) + cNear ≤
          |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self cNear) hL)
        (le_abs_self cNear)
    have hPointCost :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
      calc
        _ ≤ (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            cNear * Real.logb 2 ((r : ℝ) + 2) + cNear := hNearCost
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            cNear * Real.logb 2 ((r : ℝ) + 2) + cNear := by
          exact add_le_add
            (add_le_add hCanonicalBudgetReal le_rfl) le_rfl
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
          calc
            ((advisedPrecisionComplexityNat 2 B z r
              (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                (cCanonical : ℝ) +
                cNear * Real.logb 2 ((r : ℝ) + 2)) + cNear =
              ((advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ)) +
                (cNear * Real.logb 2 ((r : ℝ) + 2) + cNear) := by ring
            _ ≤
              ((advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ)) +
                (|cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear|) :=
              add_le_add le_rfl hNearSlack
            _ = (advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ) +
                  |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by ring
    have hCapPointCost :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) +
            Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
      calc
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
          hPointCost
        _ ≤ _ := by
          have h := add_le_add hcap
            (le_rfl :
              (cCanonical : ℝ) +
                |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| ≤
              (cCanonical : ℝ) +
                |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear|)
          simpa [add_assoc] using h
    have hCoeff :
        Ccap + |cNear| ≤
          Ccap + |cNear| + (cCanonical : ℝ) + 1 := by
      linarith
    have hConst :
        Ccap + |cNear| + (cCanonical : ℝ) ≤
          Ccap + |cNear| + (cCanonical : ℝ) + 1 := by
      linarith
    have hScale :
        (Ccap + |cNear|) * Real.logb 2 ((r : ℝ) + 2) +
          (Ccap + |cNear| + (cCanonical : ℝ)) ≤
        (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
            Real.logb 2 ((r : ℝ) + 2) +
          (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hCoeff hL) hConst
    have hUpper :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
              Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      calc
        _ ≤ η * (r : ℝ) +
            Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
          hCapPointCost
        _ = η * (r : ℝ) +
            (Ccap + |cNear|) * Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ)) := by ring
        _ ≤ _ := by
          simpa only [add_assoc] using
            (add_le_add le_rfl hScale)
    refine ⟨w, hproj, hdist, ?_⟩
    intro k hk0 hkr hlo hhi
    have hLower := hFibre k hk0 hkr w hlo hhi hproj
    have hRank :
        δ * ((r - k : ℕ) : ℝ) ≤
          ε * (r : ℝ) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
              Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      nlinarith only [hLower, hUpper]
    exact hRank

/-- A natural precision budget has a logarithmic conditional
description from the same finite advice. The coefficient is chosen
for the fixed base oracle and point, before the advice and precision.
Lutz–Lutz (2018), Appendix A; Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedFibre_budget_description_uniform
    (B : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (r : ℕ),
        (oraclePrefixComplexityNat B
          (natBits (advisedPrecisionComplexityNat 2 B z r σ)) σ : ℝ) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  let S : ℝ := ∑ j : Fin 2, |z j|
  obtain ⟨R, hR⟩ := exists_nat_gt S
  have hzbound : ∀ j : Fin 2, |z j| ≤ (R : ℝ) := by
    intro j
    have hsum : |z j| ≤ ∑ i : Fin 2, |z i| :=
      Finset.single_le_sum
        (fun i hi => abs_nonneg (z i)) (Finset.mem_univ j)
    dsimp [S] at hR
    exact hsum.trans hR.le
  obtain ⟨M₀, hM₀, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell B 2 R
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  let M : ℝ := M₀ + (cIgnore : ℝ) + 2
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hBudgetLinear :
      ∀ (σ : BitString) (r : ℕ),
        (advisedPrecisionComplexityNat 2 B z r σ : ℝ) + 1 ≤
          M * ((r : ℝ) + 2) := by
    intro σ r
    have hPrecision := hShell z hzbound r
    have hIgnoreNat := hIgnore σ z r
    have hIgnoreReal :
        (advisedPrecisionComplexityNat 2 B z r σ : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) B z
            (dyadicRadius r) : ℝ) + (cIgnore : ℝ) := by
      exact_mod_cast hIgnoreNat
    have hrNonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hScale : 1 ≤ (r : ℝ) + 2 := by linarith
    dsimp [M]
    nlinarith
      [hPrecision, hIgnoreReal, hScale]
  obtain ⟨cCondition, hCondition⟩ :=
    oracle_condition_map_le B
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound B
  let C : ℝ :=
    2 + 2 * |Real.logb 2 M| + |cLog| + (cCondition : ℝ)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro σ r
    let b := advisedPrecisionComplexityNat 2 B z r σ
    let X : ℝ := (r : ℝ) + 2
    let L : ℝ := Real.logb 2 X
    have hX : 0 < X := by dsimp [X]; positivity
    have hL : 0 ≤ L := by
      dsimp [L, X]
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hx : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
      exact hx
    have hLinear : (b : ℝ) + 1 ≤ M * X := by
      simpa [b, X] using hBudgetLinear σ r
    have hMne : M ≠ 0 := ne_of_gt hM
    have hXne : X ≠ 0 := ne_of_gt hX
    have hLogArg :
        Real.logb 2 ((b : ℝ) + 1) ≤ Real.logb 2 M + L := by
      calc
        Real.logb 2 ((b : ℝ) + 1) ≤ Real.logb 2 (M * X) :=
          Real.logb_le_logb_of_le
            (by norm_num : (1 : ℝ) < 2) (by positivity) hLinear
        _ = Real.logb 2 M + L := by
          rw [Real.logb_mul hMne hXne]
    have hConditionNat :
        oraclePrefixComplexityNat B (natBits b) σ ≤
          oracleNatComplexity B b + cCondition := by
      simpa only [oracleNatComplexity, oracleComplexity] using
        hCondition (natBits b) σ
    have hConditionReal :
        (oraclePrefixComplexityNat B (natBits b) σ : ℝ) ≤
          (oracleNatComplexity B b : ℝ) + (cCondition : ℝ) := by
      exact_mod_cast hConditionNat
    have hNatLog := hLog b
    have hMain :
        (oraclePrefixComplexityNat B (natBits b) σ : ℝ) ≤
          2 * L +
            (2 * |Real.logb 2 M| + |cLog| + (cCondition : ℝ)) := by
      linarith [hConditionReal, hNatLog, hLogArg,
        le_abs_self (Real.logb 2 M), le_abs_self cLog]
    have hCoeff : 2 ≤ C := by
      have hTail : 0 ≤
          2 * |Real.logb 2 M| + |cLog| + (cCondition : ℝ) := by
        positivity
      dsimp [C]
      linarith
    have hConst :
        2 * |Real.logb 2 M| + |cLog| + (cCondition : ℝ) ≤ C := by
      dsimp [C]
      linarith
    have hClosing :
        2 * L +
            (2 * |Real.logb 2 M| + |cLog| + (cCondition : ℝ)) ≤
          C * L + C := by
      nlinarith [hL, hCoeff, hConst]
    simpa [b, L, X] using hMain.trans hClosing

/-- The budget also has a logarithmic description from the full
finite first-hit condition, since that condition computably reveals
the original advice string. The coefficient is fixed before the
query, and hence before the direction approximation.
Lutz–Lutz (2018), Theorem 3, conditional coding. -/
theorem advisedFibre_budget_description_with_query_uniform
    (B : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ query : BitString) (r : ℕ),
        (oraclePrefixComplexityNat B
          (natBits (advisedPrecisionComplexityNat 2 B z r σ))
          (pairCode σ query) : ℝ) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₀, hC₀, hBudget⟩ :=
    advisedFibre_budget_description_uniform B z
  obtain ⟨cMap, hMap⟩ :=
    oracle_condition_map_le B decodeFirst decodeFirst_computable
  let C : ℝ := C₀ + (cMap : ℝ) + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ query r
  let b := advisedPrecisionComplexityNat 2 B z r σ
  have hMapNat :
      oraclePrefixComplexityNat B (natBits b) (pairCode σ query) ≤
        oraclePrefixComplexityNat B (natBits b) σ + cMap := by
    simpa only [decodeFirst_pairCode] using
      hMap (natBits b) (pairCode σ query)
  have hMapReal :
      (oraclePrefixComplexityNat B (natBits b) (pairCode σ query) : ℝ) ≤
        (oraclePrefixComplexityNat B (natBits b) σ : ℝ) +
          (cMap : ℝ) := by
    exact_mod_cast hMapNat
  have hBudgetReal := hBudget σ r
  have hBudgetReal' :
      (oraclePrefixComplexityNat B (natBits b) σ : ℝ) ≤
        C₀ * Real.logb 2 ((r : ℝ) + 2) + C₀ := by
    simpa [b] using hBudgetReal
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hx : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    exact hx
  have hcMap : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg cMap
  have hCoeff : C₀ ≤ C₀ + (cMap : ℝ) + 1 := by linarith
  have hConst : C₀ + (cMap : ℝ) ≤ C₀ + (cMap : ℝ) + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hCoeff hL
  have hScale :
      C₀ * Real.logb 2 ((r : ℝ) + 2) + C₀ + (cMap : ℝ) ≤
        (C₀ + (cMap : ℝ) + 1) *
            Real.logb 2 ((r : ℝ) + 2) +
          (C₀ + (cMap : ℝ) + 1) := by
    linarith [hmul, hConst]
  have hCombined :
      (oraclePrefixComplexityNat B (natBits b) (pairCode σ query) : ℝ) ≤
        C₀ * Real.logb 2 ((r : ℝ) + 2) + C₀ + (cMap : ℝ) := by
    linarith [hMapReal, hBudgetReal']
  dsimp [C]
  exact hCombined.trans hScale

/-- The base-relative first-hit output has a logarithmic description
from its advice and finite query. The bound is uniform in the query
and the accepted output, so no exact direction oracle is used.
Lutz–Stull (2020), Lemma 3.1; Stull, Theorem 13, Section 3.3. -/
theorem projectionIncidenceBaseFirstHit_description_uniform
    (B : Set ℕ) (z : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ query : BitString) (r : ℕ) (y : BitString),
        y ∈ projectionIncidenceBaseFirstHit B q₀ M σ query
          (advisedPrecisionComplexityNat 2 B z r σ) →
        (oraclePrefixComplexityNat B y (pairCode σ query) : ℝ) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cFirst, hFirst⟩ :=
    projectionIncidenceBaseFirstHit_recoverable B q₀ M
  obtain ⟨cBudget, hcBudget, hBudget⟩ :=
    advisedFibre_budget_description_with_query_uniform B z
  let C : ℝ := (cFirst : ℝ) + cBudget + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ query r y hy
  have hFirstNat :=
    hFirst σ query
      (advisedPrecisionComplexityNat 2 B z r σ) y hy
  have hFirstReal :
      (oraclePrefixComplexityNat B y (pairCode σ query) : ℝ) ≤
        (oraclePrefixComplexityNat B
          (natBits (advisedPrecisionComplexityNat 2 B z r σ))
          (pairCode σ query) : ℝ) + (cFirst : ℝ) := by
    exact_mod_cast hFirstNat
  have hBudgetReal := hBudget σ query r
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hx : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    exact hx
  have hcFirst : (0 : ℝ) ≤ (cFirst : ℝ) := Nat.cast_nonneg cFirst
  have hCoeff : cBudget ≤ (cFirst : ℝ) + cBudget + 1 := by linarith
  have hConst : cBudget + (cFirst : ℝ) ≤
      (cFirst : ℝ) + cBudget + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hCoeff hL
  have hScale :
      cBudget * Real.logb 2 ((r : ℝ) + 2) + cBudget + (cFirst : ℝ) ≤
        ((cFirst : ℝ) + cBudget + 1) *
            Real.logb 2 ((r : ℝ) + 2) +
          ((cFirst : ℝ) + cBudget + 1) := by
    linarith [hmul, hConst]
  have hCombined :
      (oraclePrefixComplexityNat B y (pairCode σ query) : ℝ) ≤
        cBudget * Real.logb 2 ((r : ℝ) + 2) + cBudget + (cFirst : ℝ) := by
    linarith [hFirstReal, hBudgetReal]
  dsimp [C]
  exact hCombined.trans hScale

/-- The four-precision conditional information of the point given
the scalar projection, direction, and a coarser condition centre.
The maximum is over both finite condition centres; the minimum is
over output centres. Stull, Theorem 13, Section 3.3, equations
(3.4)–(3.5). -/
noncomputable def fibreConditionalComplexity
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) : ENat :=
  ⨆ j : ℕ,
    ⨆ (_hj :
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend (euclideanOne (projectionScalar e z)) e) <
          dyadicRadius r),
      ⨆ k : ℕ,
        ⨆ (_hk :
          dist ((euclideanPresentation 2).ι k) z < dyadicRadius a),
          ⨅ i : ℕ,
            ⨅ (_hi :
              dist ((euclideanPresentation 2).ι i) z < dyadicRadius r),
              (oraclePrefixComplexityNat A
                (natBits (euclideanCanonicalIndex 2 i))
                (pairCode
                  (natBits (euclideanCanonicalIndex 3 j))
                  (natBits (euclideanCanonicalIndex 2 k))) : ENat)

/-- The advised version of the same four-precision conditional
information, with the finite cap word supplied as an additional
condition rather than as an oracle. Stull, Theorem 13, Section 3.3,
equations (3.4)–(3.5). -/
noncomputable def advisedFibreConditionalComplexity
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) (σ : BitString) : ENat :=
  ⨆ j : ℕ,
    ⨆ (_hj :
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend (euclideanOne (projectionScalar e z)) e) <
          dyadicRadius r),
      ⨆ k : ℕ,
        ⨆ (_hk :
          dist ((euclideanPresentation 2).ι k) z < dyadicRadius a),
          ⨅ i : ℕ,
            ⨅ (_hi :
              dist ((euclideanPresentation 2).ι i) z < dyadicRadius r),
              (oraclePrefixComplexityNat A
                (natBits (euclideanCanonicalIndex 2 i))
                (pairCode
                  (pairCode
                    (natBits (euclideanCanonicalIndex 3 j))
                    (natBits (euclideanCanonicalIndex 2 k))
                  ) σ) : ENat)

/-- The unadvised four-precision conditional information is finite.
The output centre at precision r gives one bound uniform in both
condition centres. Stull, Theorem 13, Section 3.3. -/
private theorem fibreConditionalComplexity_finite
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) :
    fibreConditionalComplexity A z e r a ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex z r
  have hi : dist ((euclideanPresentation 2).ι i) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  let bound := oracleNatComplexity A (euclideanCanonicalIndex 2 i) + c
  have hcost (j k : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k)) ) ≤ bound := by
    simpa [bound, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k)))
  have htotal :
      fibreConditionalComplexity A z e r a ≤ (bound : ENat) := by
    unfold fibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun _hj =>
      iSup_le fun k => iSup_le fun _hk => ?_
    calc
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation 2).ι i') z < dyadicRadius r),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i'))
            (pairCode
              (natBits (euclideanCanonicalIndex 3 j))
              (natBits (euclideanCanonicalIndex 2 k))) : ENat))
          ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))) : ENat) :=
        iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      _ ≤ (bound : ENat) := by exact_mod_cast hcost j k
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top bound) htotal

/-- The advised four-precision conditional information is finite.
The same fixed output centre bounds every condition centre and every
finite advice word. Stull, Theorem 13, Section 3.3. -/
private theorem advisedFibreConditionalComplexity_finite
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) (σ : BitString) :
    advisedFibreConditionalComplexity A z e r a σ ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex z r
  have hi : dist ((euclideanPresentation 2).ι i) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  let bound := oracleNatComplexity A (euclideanCanonicalIndex 2 i) + c
  have hcost (j k : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))
          ) σ) ≤ bound := by
    simpa [bound, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))
          ) σ)
  have htotal :
      advisedFibreConditionalComplexity A z e r a σ ≤ (bound : ENat) := by
    unfold advisedFibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun _hj =>
      iSup_le fun k => iSup_le fun _hk => ?_
    calc
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation 2).ι i') z < dyadicRadius r),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i'))
            (pairCode
              (pairCode
                (natBits (euclideanCanonicalIndex 3 j))
                (natBits (euclideanCanonicalIndex 2 k))
              ) σ) : ENat))
          ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode
            (pairCode
              (natBits (euclideanCanonicalIndex 3 j))
              (natBits (euclideanCanonicalIndex 2 k))
            ) σ) : ENat) :=
        iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      _ ≤ (bound : ENat) := by exact_mod_cast hcost j k
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top bound) htotal

/-- The natural-valued form of the unadvised four-precision
conditional information. Stull, Theorem 13, Section 3.3. -/
noncomputable def fibreConditionalComplexityNat
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) : ℕ :=
  (fibreConditionalComplexity A z e r a).toNat

/-- The natural-valued form of the advised four-precision
conditional information. Stull, Theorem 13, Section 3.3. -/
noncomputable def advisedFibreConditionalComplexityNat
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) (σ : BitString) : ℕ :=
  (advisedFibreConditionalComplexity A z e r a σ).toNat

/-- The Section 3.4 lower bound on every distinct exact-fibre
competitor in the coarse 2^-a neighbourhood. The separation exponent
s is the annulus index, and the same finite advice is used for all
competitors. Stull, Theorem 13, Section 3.4. -/
def AdvisedFibreCompetitorCondition
    (A : Set ℕ) (z e : PlanePoint)
    (η θ : ℚ) (r a : ℕ) : Prop :=
  ∀ s : ℕ, a ≤ s → s ≤ r →
    ∀ w : PlanePoint,
      dist z w < dyadicRadius a →
      dyadicRadius s ≤ dist z w →
      dist z w < dyadicRadius (s - 1) →
      projectionScalar e w = projectionScalar e z →
      (η : ℝ) * (r : ℝ) +
        min ((θ : ℝ) * (r : ℝ))
          (((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ)

/-- A rational code for the two local parameters in the fibre
enumeration. Its oracle complexity is the K(theta,eta) term in
Stull, Theorem 13, equations (3.4)–(3.5). -/
private def fibreParameterCode (θ η : ℚ) : BitString :=
  pairCode
    (rationalEuclideanVectorCode 1 (fun _ : Fin 1 => θ))
    (rationalEuclideanVectorCode 1 (fun _ : Fin 1 => η))

/-- The oracle-relative description cost of the local parameters.
Stull, Theorem 13, equation (3.5). -/
noncomputable def fibreParameterComplexity
    (A : Set ℕ) (θ η : ℚ) : ℝ :=
  (oracleComplexity A (fibreParameterCode θ η) : ℝ)

/-- Exact import contract for the yellow and teal local rows.
For each fixed theta, one coefficient and one threshold are chosen
before the nonnegative rate eta, precision endpoints, direction, and advice.
The two conclusions are precisely the cap-removal estimate (3.4)
and the advised fibre estimate (3.5). The Section 3.4 competitor
hypothesis is kept explicit rather than identified with the older
linear-slack AdvisedFibreCondition.
Stull, Theorem 13, Sections 3.3–3.4. -/
def AdvisedFibreLocalEstimatesUniform
    (A : Set ℕ) (z : PlanePoint) : Prop :=
  ∀ θ : ℚ, 0 < θ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ η : ℚ, 0 ≤ η →
          ∀ (a r : ℕ), 1 ≤ a → a ≤ r → N ≤ r →
            ∀ e : PlanePoint, ‖e‖ = 1 →
              (advisedPrecisionComplexityNat 2 A z r
                (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
                ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) →
              AdvisedFibreCompetitorCondition A z e η θ r a →
              ((fibreConditionalComplexityNat A z e r a : ℝ) ≤
                (advisedFibreConditionalComplexityNat A z e r a
                  (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) +
                  max 0
                    ((precisionComplexityNat (euclideanPresentation 2) A z
                      (dyadicRadius r) : ℝ) -
                      (η : ℝ) * (r : ℝ)) +
                  C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
              ((advisedFibreConditionalComplexityNat A z e r a
                  (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
                3 * (θ : ℝ) * (r : ℝ) +
                  fibreParameterComplexity A θ η +
                  C * Real.logb 2 ((r : ℝ) + 2) + C)

/-- The minimum in the Section 3.4 competitor hypothesis forces the
annular separation exponent to be at least r - 3 theta r / 2, up
to the same additive error. This is the elementary rank calculation
behind the factor 3 in equation (3.5).
Stull, Theorem 13, Section 3.3. -/
theorem advisedFibre_separation_from_competitor
    (θ : ℝ) (r s : ℕ) (E : ℝ)
    (hsmall : E < (θ / 2) * (r : ℝ))
    (hmin :
      min (θ * (r : ℝ))
        (((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤
          (θ / 2) * (r : ℝ) + E) :
    ((r - s : ℕ) : ℝ) ≤
      (3 / 2 : ℝ) * θ * (r : ℝ) + E := by
  rcases min_le_iff.mp hmin with hfirst | hsecond
  · linarith
  · linarith

end Kolmogorov.PointToSet


