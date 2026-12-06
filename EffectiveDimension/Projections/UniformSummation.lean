/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedIntervals
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Projections.NormalRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform summation over precision intervals

The finite-partition part of Stull, Pinned Distance Sets Using Effective
Dimension, Lemma 17 and Section 3.3. Local yellow and teal estimates are
explicit hypotheses. The output complexity is at the right endpoint r,
not at r minus the direction-randomness precision.

The canonical-grid local condition is kept separate from the four-scale
max-over-conditions quantity of Stull, Lemmas 14 and 15. Relating those
quantities is a separate local-coding obligation.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace

noncomputable section

/-- The scalar-projection-and-direction condition in Stull,
Theorem 13: the scalar coordinate precedes the planar direction. -/
def stullProjectionConditionPoint
    (x v : PlanePoint) : EuclideanSpace ℝ (Fin 3) :=
  euclideanAppend (euclideanOne (projectionScalar v x)) v

/-- The full output-precision r conditional information in Stull,
Theorem 13, with condition precision r and maximum over condition
centres. -/
def stullProjectionConditionalInformation
    (A : Set ℕ) (x v : PlanePoint) (r : ℕ) : ℝ :=
  (conditionalPrecisionComplexityNat
    2 3 (by decide) (by decide) A x
    (stullProjectionConditionPoint x v) r r : ℝ)

/-- The signed dyadic-grid name of the planar output in
Lutz–Lutz (2018), Theorem 3, and Stull, Lemma 17. -/
def stullProjectionOutputCode (x : PlanePoint) (r : ℕ) :
    BitString :=
  rationalEuclideanVectorCode 2 (realDyadicGrid x r)

/-- The signed dyadic-grid name of the three-coordinate condition
in Lutz–Lutz (2018), Theorem 3, and Stull, Lemma 17. -/
def stullProjectionConditionCode
    (x v : PlanePoint) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode 3
    (realDyadicGrid (stullProjectionConditionPoint x v) r)

/-- Canonical-grid local information: output precision b, projection
condition precision b, and previously recovered point precision a.
This is the grid-coded counterpart, not a definitional identification,
of the four-scale information in Stull, Lemmas 14–17. -/
def stullProjectionCanonicalLocalInformation
    (A : Set ℕ) (x v : PlanePoint) (b a : ℕ) : ℝ :=
  (oraclePrefixComplexityNat A
    (stullProjectionOutputCode x b)
    (pairCode (stullProjectionConditionCode x v b)
      (stullProjectionOutputCode x a)) : ℝ)

/-- A strictly increasing integer partition of the full precision
interval, with bounded number of pieces and piece lengths.
Stull, Lemmas 17–18. The endpoint bounds are recorded explicitly. -/
structure StullPrecisionPartition (r t M : ℕ) where
  pieces : ℕ
  endpoint : ℕ → ℕ
  count_le : pieces ≤ M
  left : endpoint 0 = 0
  right : endpoint pieces = r
  strict : ∀ i, i < pieces → endpoint i < endpoint (i + 1)
  upper : ∀ i, i ≤ pieces → endpoint i ≤ r
  width : ∀ i, i < pieces →
    endpoint (i + 1) - endpoint i ≤ t

/-- The contribution of a non-teal interval in Stull, Lemma 17:
two-scale self-information minus the length of that interval.
Teal intervals contribute zero. -/
def stullProjectionBadContribution
    (A : Set ℕ) (x : PlanePoint) {r t M : ℕ}
    (P : StullPrecisionPartition r t M)
    (bad : ℕ → Bool) (i : ℕ) : ℝ :=
  if bad i then
    (conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A x x
      (P.endpoint (i + 1)) (P.endpoint i) : ℝ) -
      ((P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ))
  else 0

/-- The conditional prefix chain rule telescopes over any finite
sequence of finite strings, with one oracle-dependent constant
selected before the context, sequence, and number of pieces.
Lutz–Stull (2020), Lemma 2.6, and Stull, Lemma 17. -/
theorem oracle_conditional_prefix_partition_le
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (y : BitString) (w : ℕ → BitString) (m : ℕ),
        (oraclePrefixComplexityNat A (w m) y : ℝ) ≤
          (oraclePrefixComplexityNat A (w 0) y : ℝ) +
          (∑ i ∈ Finset.range m,
            (oraclePrefixComplexityNat A (w (i + 1))
              (pairCode y (w i)) : ℝ)) +
          (m : ℝ) * C := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cProject, hProject⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  let C : ℝ := max cChain 0 + (cProject : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hStep (y u w : BitString) :
      (oraclePrefixComplexityNat A w y : ℝ) ≤
        (oraclePrefixComplexityNat A u y : ℝ) +
        (oraclePrefixComplexityNat A w (pairCode y u) : ℝ) +
        C := by
    have hProjNat :
        oraclePrefixComplexityNat A w y ≤
          oraclePrefixComplexityNat A (pairCode u w) y +
            cProject := by
      simpa only [decodeSecond_pairCode] using
        hProject (pairCode u w) y
    have hProj :
        (oraclePrefixComplexityNat A w y : ℝ) ≤
          (oraclePrefixComplexityNat A (pairCode u w) y : ℝ) +
            (cProject : ℝ) := by
      exact_mod_cast hProjNat
    have hPair := (hChain y u w).1
    have hCchain : cChain ≤ max cChain 0 := le_max_left _ _
    dsimp [C]
    linarith only [hProj, hPair, hCchain]
  refine ⟨C, hC, ?_⟩
  intro y w m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hLast := hStep y (w m) (w (m + 1))
      calc
        (oraclePrefixComplexityNat A (w (m + 1)) y : ℝ) ≤
            (oraclePrefixComplexityNat A (w m) y : ℝ) +
            (oraclePrefixComplexityNat A (w (m + 1))
              (pairCode y (w m)) : ℝ) + C := hLast
        _ ≤
            ((oraclePrefixComplexityNat A (w 0) y : ℝ) +
              (∑ i ∈ Finset.range m,
                (oraclePrefixComplexityNat A (w (i + 1))
                  (pairCode y (w i)) : ℝ)) +
              (m : ℝ) * C) +
            (oraclePrefixComplexityNat A (w (m + 1))
              (pairCode y (w m)) : ℝ) + C := by
              linarith only [ih]
        _ =
            (oraclePrefixComplexityNat A (w 0) y : ℝ) +
              (∑ i ∈ Finset.range (m + 1),
                (oraclePrefixComplexityNat A (w (i + 1))
                  (pairCode y (w i)) : ℝ)) +
              ((m + 1 : ℕ) : ℝ) * C := by
              rw [Finset.sum_range_succ]
              push_cast
              ring

private noncomputable def stullProjectionCoarsenCondition
    (s : BitString) (b _ : ℕ) : BitString :=
  pairCode (rationalCoarseGridCode 3 (decodeFirst s) b)
    (decodeSecond s)

private theorem stullProjectionCoarsenCondition_computable :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      stullProjectionCoarsenCondition z.1.1 z.1.2 z.2) := by
  have hOuter : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hFirst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hSecond : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hWord : Computable
      (fun z : (BitString × ℕ) × ℕ => z.1.1) :=
    hFirst.comp hOuter
  have hPrecision : Computable
      (fun z : (BitString × ℕ) × ℕ => z.1.2) :=
    hSecond.comp hOuter
  have hCoarse := (rationalCoarseGridCode_computable 3).comp
    ((decodeFirst_computable.comp hWord).pair hPrecision)
  have hRemaining := decodeSecond_computable.comp hWord
  have h := pairCode_computable.comp (hCoarse.pair hRemaining)
  exact h.of_eq (fun _ => rfl)

private theorem stullProjectionCoarsenCondition_grid
    (x v : PlanePoint) (a b r : ℕ) (hbr : b ≤ r) :
    stullProjectionCoarsenCondition
      (pairCode (stullProjectionConditionCode x v r)
        (stullProjectionOutputCode x a)) b 0 =
      pairCode (stullProjectionConditionCode x v b)
        (stullProjectionOutputCode x a) := by
  simp only [stullProjectionCoarsenCondition,
    decodeFirst_pairCode, decodeSecond_pairCode]
  dsimp only [stullProjectionConditionCode]
  rw [rationalCoarseGridCode_vector,
    rationalDyadicGrid_realDyadicGrid
      (stullProjectionConditionPoint x v) hbr]

/-- Giving a finer projection-condition grid instead of the
interval-right-endpoint grid does not increase canonical local
conditional information beyond a uniform logarithmic coding cost.
Lutz–Lutz (2018), Theorem 3 and Appendix A; Stull, Lemma 17. -/
theorem stullProjectionLocalGrid_conditionCoarsening
    (A : Set ℕ) :
    ∃ c : ℝ,
      ∀ (x v : PlanePoint) (r a b : ℕ), b ≤ r →
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x b)
          (pairCode (stullProjectionConditionCode x v r)
            (stullProjectionOutputCode x a)) : ℝ) ≤
        stullProjectionCanonicalLocalInformation A x v b a +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracle_condition_advice_cost
    A stullProjectionCoarsenCondition
      stullProjectionCoarsenCondition_computable 1
  refine ⟨c, ?_⟩
  intro x v r a b hbr
  have hRaw := hc
    (stullProjectionOutputCode x b)
    (pairCode (stullProjectionConditionCode x v r)
      (stullProjectionOutputCode x a)) b 0 (by decide)
  rw [stullProjectionCoarsenCondition_grid x v a b r hbr] at hRaw
  have hCast : (b : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hbr
  have hLog :
      Real.logb 2 ((b : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith only [hCast]
  have hFour := mul_le_mul_of_nonneg_left hLog
    (by norm_num : (0 : ℝ) ≤ 4)
  dsimp only [stullProjectionCanonicalLocalInformation]
  linarith only [hRaw, hFour]

end

end Kolmogorov.PointToSet
