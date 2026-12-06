/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformSummation
import EffectiveDimension.Projections.UniformFirstHitRank
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.Basic
import EffectiveDimension.Euclidean.PointChainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Canonical-grid and fibre conditional information

At the output precision, the canonical dyadic floor need not lie
in the open precision ball. The conditional grid comparison performs
the required output conversion. A shifted dyadic floor is a legal
spatial condition centre, and a bounded refinement code recovers it
from the canonical coarse spatial grid.

Stull, Lemmas 14--17; Lutz--Lutz (2018), Theorem 3 and Section 4.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

noncomputable section

/-- Four-precision fibre conditional information is finite because one
output centre has a finite description uniformly over both condition
centres. Stull, Lemmas 14--15, finite conditional complexity. -/
private theorem stullProjection_fibreInformation_finite
    (A : Set ℕ) (x v : PlanePoint) (b a : ℕ) :
    fibreConditionalComplexity A x v b a ≠ ⊤ := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i : ℕ := euclideanPointIndex x b
  have hi :
      dist ((euclideanPresentation 2).ι i) x < dyadicRadius b :=
    euclideanPointIndex_spec x b
  let B : ℕ :=
    oracleNatComplexity A (euclideanCanonicalIndex 2 i) + c
  have hcost (j k : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) ≤ B := by
    simpa only [B, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k)))
  have hbound :
      fibreConditionalComplexity A x v b a ≤ (B : ENat) := by
    unfold fibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun _hj =>
      iSup_le fun k => iSup_le fun _hk => ?_
    exact
      (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
        (by exact_mod_cast hcost j k)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hbound

/-- A fixed rational spatial condition centre yields an advised
conditional complexity no greater than the four-precision fibre
maximum. Stull, Lemmas 14--15, maximum-over-centres convention. -/
private theorem stullProjection_conditional_le_fibre
    (A : Set ℕ) (x v : PlanePoint) (b a k : ℕ)
    (hk :
      dist ((euclideanPresentation 2).ι k) x < dyadicRadius a) :
    advisedConditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) A x
        (stullProjectionConditionPoint x v) b b
        (natBits (euclideanCanonicalIndex 2 k)) ≤
      fibreConditionalComplexityNat A x v b a := by
  unfold advisedConditionalPrecisionComplexityNat
    fibreConditionalComplexityNat
  apply ENat.toNat_le_toNat ?_
    (stullProjection_fibreInformation_finite A x v b a)
  unfold advisedConditionalPrecisionComplexity
    fibreConditionalComplexity stullProjectionConditionPoint
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j (le_iSup_of_le hj
    (le_iSup_of_le k (le_iSup_of_le hk le_rfl)))

/-- Refine the spatial component of a condition-first pair by a
bounded dyadic remainder, leaving its projection component unchanged.
Lutz--Lutz (2018), Theorem 3, dyadic grid refinement. -/
private def stullProjectionSpatialRefinement
    (s : BitString) (a index : ℕ) : BitString :=
  pairCode (decodeFirst s)
    (rationalConditionalRefinementCode 2 (decodeSecond s) a index)

/-- The spatial conditional-grid refinement is computable uniformly
in the pair, precision and bounded remainder.
Lutz--Lutz (2018), Theorem 3, dyadic grid refinement. -/
private theorem stullProjectionSpatialRefinement_computable :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      stullProjectionSpatialRefinement z.1.1 z.1.2 z.2) := by
  have hOuter : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hFirst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hSecond : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hIndex : Computable (@Prod.snd (BitString × ℕ) ℕ) :=
    Computable.snd
  have hWord := hFirst.comp hOuter
  have hPrecision := hSecond.comp hOuter
  have hSpatial := decodeSecond_computable.comp hWord
  have hArgs := (hSpatial.pair hPrecision).pair hIndex
  have hRefine :=
    (rationalConditionalRefinementCode_computable 2).comp hArgs
  have h := pairCode_computable.comp
    ((decodeFirst_computable.comp hWord).pair hRefine)
  exact h.of_eq (fun _ => rfl)

/-- Canonical-grid local conditional information is at most the
four-precision fibre conditional complexity with a single logarithmic
coefficient chosen before the point, direction and both precisions.
In particular this holds for all unit directions and all a ≤ b.
Stull, Lemmas 14--17; Lutz--Lutz (2018), Theorem 3. -/
theorem stullProjection_canonicalLocalInformation_le_fibre
    (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x v : PlanePoint) (b a : ℕ), a ≤ b →
        stullProjectionCanonicalLocalInformation A x v b a ≤
          (fibreConditionalComplexityNat A x v b a : ℝ) +
            D * Real.logb 2 ((b : ℝ) + 2) + D := by
  obtain ⟨cGrid, hGrid⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 3 (by decide) (by decide) A
  obtain ⟨cRefine, hRefine⟩ :=
    oracle_condition_advice_cost A
      stullProjectionSpatialRefinement
      stullProjectionSpatialRefinement_computable
      (refinementAdviceBound 2)
  let D : ℝ := 4 + |cGrid| + |cRefine|
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  refine ⟨D, hD, ?_⟩
  intro x v b a hab
  let q : Fin 2 → ℚ := realDyadicGrid x (a + dyadicGridShift 2)
  let k : ℕ := decodeBits (rationalEuclideanVectorCode 2 q)
  have hk :
      dist ((euclideanPresentation 2).ι k) x < dyadicRadius a := by
    simpa only [k, q, euclideanPresentation_rationalVectorCode_center]
      using (Metric.mem_ball.mp (realDyadicGrid_mem_ball x a))
  have hCode :
      natBits (euclideanCanonicalIndex 2 k) =
        rationalEuclideanVectorCode 2 q := by
    dsimp only [k]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hFibreNat :=
    stullProjection_conditional_le_fibre A x v b a k hk
  have hFibre :
      (advisedConditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) A x
        (stullProjectionConditionPoint x v) b b
        (rationalEuclideanVectorCode 2 q) : ℝ) ≤
      (fibreConditionalComplexityNat A x v b a : ℝ) := by
    rw [hCode] at hFibreNat
    exact_mod_cast hFibreNat
  have hGridAt :=
    (hGrid (rationalEuclideanVectorCode 2 q)
      x (stullProjectionConditionPoint x v) b b).2
  have hGridBound :
      (oraclePrefixComplexityNat A (stullProjectionOutputCode x b)
        (pairCode (stullProjectionConditionCode x v b)
          (rationalEuclideanVectorCode 2 q)) : ℝ) ≤
      (fibreConditionalComplexityNat A x v b a : ℝ) +
        cGrid * Real.logb 2 ((b : ℝ) + 2) + cGrid := by
    simp only [max_self] at hGridAt
    change
      (oraclePrefixComplexityNat A (stullProjectionOutputCode x b)
        (pairCode (stullProjectionConditionCode x v b)
          (rationalEuclideanVectorCode 2 q)) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 3 (by decide) (by decide) A x
          (stullProjectionConditionPoint x v) b b
          (rationalEuclideanVectorCode 2 q) : ℝ) +
          cGrid * Real.logb 2 ((b : ℝ) + 2) + cGrid at hGridAt
    linarith only [hGridAt, hFibre]
  obtain ⟨index, hIndex, hRefinement⟩ :=
    rationalConditionalRefinementCode_exists x a
  have hCondition :
      stullProjectionSpatialRefinement
          (pairCode (stullProjectionConditionCode x v b)
            (stullProjectionOutputCode x a)) a index =
        pairCode (stullProjectionConditionCode x v b)
          (rationalEuclideanVectorCode 2 q) := by
    simp only [stullProjectionSpatialRefinement,
      decodeFirst_pairCode, decodeSecond_pairCode,
      stullProjectionOutputCode, hRefinement, q]
  have hRefineAt :=
    hRefine (stullProjectionOutputCode x b)
      (pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a)) a index hIndex
  rw [hCondition] at hRefineAt
  have habReal : (a : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hab
  have hLog :
      Real.logb 2 ((a : ℝ) + 2) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith only [habReal]
  have hLogNonneg :
      0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith only [hb]
  have hFour :=
    mul_le_mul_of_nonneg_left hLog
      (by norm_num : (0 : ℝ) ≤ 4)
  have hCoefficient : 4 + cGrid ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self cGrid, abs_nonneg cRefine]
  have hConstant : cGrid + cRefine ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self cGrid, le_abs_self cRefine]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoefficient hLogNonneg
  dsimp only [stullProjectionCanonicalLocalInformation]
  linarith only [hRefineAt, hGridBound, hFour, hScaled, hConstant]

end

end Kolmogorov.PointToSet
