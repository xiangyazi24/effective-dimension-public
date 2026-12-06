/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.NormalRow
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Euclidean.PointChainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse information of nearby planar points

A point at distance less than twice a dyadic radius has a coarse
rational grid recoverable from the other point's coarse grid using
finitely many signed coordinate offsets. Refining the reconstructed
grid once more gives a valid center at the original precision.

The finite offsets are encoded in the output program, while the
finite advice string remains the condition of the same oracle
prefix machine.

References: Lutz--Stull, *Projection Theorems Using Effective
Dimension*, MFCS 2018, Lemma 9; Lutz--Lutz (2018), Theorem 3,
dyadic-grid coding.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability Topology

noncomputable section

private theorem nearbyLog_abs_slack
    (c : ℝ) (s r : ℕ) (hsr : s ≤ r) :
    c * Real.logb 2 ((s : ℝ) + 2) + c ≤
      |c| * Real.logb 2 ((r : ℝ) + 2) + |c| := by
  have hlog :
      Real.logb 2 ((s : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
    linarith
  have hsnonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsone : (1 : ℝ) ≤ (s : ℝ) + 2 := by
    linarith only [hsnonneg]
  have hnonneg :
      0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hsone
  have hfirst :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hnonneg
  have hsecond :=
    mul_le_mul_of_nonneg_left hlog (abs_nonneg c)
  linarith only [hfirst, hsecond, le_abs_self c]

private theorem dyadicRadius_sub_one_eq
    (k : ℕ) (hk : 2 ≤ k) :
    dyadicRadius (k - 1) = 2 * dyadicRadius k := by
  have hk1 : 1 ≤ k := by omega
  have hpow :
      ((2 : ℝ)⁻¹) ^ k =
        ((2 : ℝ)⁻¹) ^ (k - 1) * (2 : ℝ)⁻¹ := by
    calc
      ((2 : ℝ)⁻¹) ^ k =
          ((2 : ℝ)⁻¹) ^ ((k - 1) + 1) :=
        congrArg (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n)
          (Nat.sub_add_cancel hk1).symm
      _ = _ := by rw [pow_succ]
  unfold dyadicRadius
  rw [hpow]
  norm_num; ring

private theorem dyadicRadius_sub_two_eq
    (k : ℕ) (hk : 2 ≤ k) :
    dyadicRadius (k - 2) = 4 * dyadicRadius k := by
  have hpow :
      ((2 : ℝ)⁻¹) ^ k =
        ((2 : ℝ)⁻¹) ^ (k - 2) * ((2 : ℝ)⁻¹) ^ 2 := by
    calc
      ((2 : ℝ)⁻¹) ^ k =
          ((2 : ℝ)⁻¹) ^ ((k - 2) + 2) :=
        congrArg (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n)
          (Nat.sub_add_cancel hk).symm
      _ = _ := by rw [pow_add]
  unfold dyadicRadius
  rw [hpow]
  norm_num; ring

private theorem dyadicRadius_succ_half (k : ℕ) :
    dyadicRadius (k + 1) = dyadicRadius k / 2 := by
  unfold dyadicRadius
  rw [pow_succ]
  norm_num; ring

private theorem dyadicGridShift_two :
    dyadicGridShift 2 = 3 := by
  have h : Nat.clog 2 2 = 1 :=
    Nat.clog_eq_one (b := 2) (n := 2) (by norm_num) (by norm_num)
  simp [dyadicGridShift, h]

/-- A point on the signed grid one level finer than k is a strict
precision-k center in the plane. Lutz--Lutz (2018), Theorem 3. -/
private theorem rationalGrid_fine_center
    (z : PlanePoint) (k : ℕ) :
    rationalEuclideanPoint (realDyadicGrid z (k + 1)) ∈
      Metric.ball z (dyadicRadius k) := by
  have hdist := realDyadicGrid_dist_le z (k + 1)
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith
      [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg (2 : ℝ)]
  apply Metric.mem_ball.mpr
  calc
    dist (rationalEuclideanPoint (realDyadicGrid z (k + 1))) z ≤
        Real.sqrt 2 * dyadicRadius (k + 1) := hdist
    _ = Real.sqrt 2 * (dyadicRadius k / 2) := by
      rw [dyadicRadius_succ_half]
    _ < dyadicRadius k := by
      have hmul :=
        mul_lt_mul_of_pos_right hsqrt (dyadicRadius_pos k)
      nlinarith

/-- The grid of w at precision k is within the precision-(k-2)
ball of z whenever z and w are within the annular upper distance
used in Lutz--Stull (2018), Lemma 9. -/
private theorem rationalGrid_w_near_z
    (z w : PlanePoint) (k : ℕ) (hk : 2 ≤ k)
    (hnear : dist z w < dyadicRadius (k - 1)) :
    rationalEuclideanPoint (realDyadicGrid w k) ∈
      Metric.ball z (dyadicRadius (k - 2)) := by
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith
      [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg (2 : ℝ)]
  have hrad1 := dyadicRadius_sub_one_eq k hk
  have hrad2 := dyadicRadius_sub_two_eq k hk
  have hqw :
      dist (rationalEuclideanPoint (realDyadicGrid w k)) w ≤
        Real.sqrt 2 * dyadicRadius k :=
    realDyadicGrid_dist_le w k
  have hzw : dist w z < 2 * dyadicRadius k := by
    have hh : dist w z < dyadicRadius (k - 1) := by
      simpa only [dist_comm] using hnear
    rw [hrad1] at hh
    exact hh
  have hmul :=
    mul_lt_mul_of_pos_right hsqrt (dyadicRadius_pos k)
  have hsum :
      dist (rationalEuclideanPoint (realDyadicGrid w k)) z <
        4 * dyadicRadius k := by
    calc
      dist (rationalEuclideanPoint (realDyadicGrid w k)) z ≤
          dist (rationalEuclideanPoint (realDyadicGrid w k)) w +
            dist w z :=
        dist_triangle _ _ _
      _ ≤ Real.sqrt 2 * dyadicRadius k + dist w z :=
        add_le_add hqw le_rfl
      _ < Real.sqrt 2 * dyadicRadius k + 2 * dyadicRadius k :=
        by linarith only [hzw]
      _ < 4 * dyadicRadius k := by linarith
  apply Metric.mem_ball.mpr
  rw [hrad2]
  exact hsum

/-- The rational grid of a point is a legal advised output center
whenever it lies in the corresponding strict dyadic ball.
Lutz--Lutz (2020), Lemma 3.3. -/
private theorem advisedPrecisionComplexityNat_le_rational_center
    (B : Set ℕ) (z : PlanePoint) (k : ℕ) (σ : BitString)
    (q : Fin 2 → ℚ)
    (hq : dist (rationalEuclideanPoint q) z < dyadicRadius k) :
    (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
      (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode 2 q) σ : ℝ) := by
  let i : ℕ := decodeBits (rationalEuclideanVectorCode 2 q)
  have hi :
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius k := by
    simpa only [i, euclideanPresentation_rationalVectorCode_center] using hq
  have hcanonical : euclideanCanonicalIndex 2 i = i := by
    dsimp [i]
    exact euclideanCanonicalIndex_rationalVectorCode 2 q
  have hbits :
      natBits (euclideanCanonicalIndex 2 i) =
        rationalEuclideanVectorCode 2 q := by
    rw [hcanonical]
    dsimp [i]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hle :
      advisedPrecisionComplexity 2 B z k σ ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 q) σ : ENat) := by
    unfold advisedPrecisionComplexity
    calc
      _ ≤
          (oraclePrefixComplexityNat B
            (natBits (euclideanCanonicalIndex 2 i)) σ : ENat) :=
        iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      _ = _ := by rw [hbits]
  have hnat :
      advisedPrecisionComplexityNat 2 B z k σ ≤
        oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 q) σ := by
    unfold advisedPrecisionComplexityNat
    exact
      (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
  exact_mod_cast hnat

/-- The output decoder first reconstructs the nearby point's
coarse grid, then refines it using the second finite offset.
Lutz--Lutz (2018), Theorem 3, G1 and G2. -/
private def nearbyRefinementCode
    (s : BitString) (r a : ℕ) : BitString :=
  rationalConditionalRefinementCode 2
    (rationalConditionalNearbyCode 2 s r (Nat.unpair a).1)
    r (Nat.unpair a).2

/-- Composed nearby-grid and refinement codes recover the fine dyadic
grid at the next level. Lutz--Lutz (2018), Theorem 3, G1 and G2. -/
private theorem nearbyRefinementCode_fine_grid
    (z w : PlanePoint) (k aNear aRefine : ℕ)
    (hNearEq :
      rationalConditionalNearbyCode 2
        (rationalEuclideanVectorCode 2 (realDyadicGrid w k))
        (k - 2) aNear =
        rationalEuclideanVectorCode 2 (realDyadicGrid z (k - 2)))
    (hRefineEq :
      rationalConditionalRefinementCode 2
        (rationalEuclideanVectorCode 2 (realDyadicGrid z (k - 2)))
        (k - 2) aRefine =
        rationalEuclideanVectorCode 2
          (realDyadicGrid z ((k - 2) + dyadicGridShift 2)))
    (hlevel : (k - 2) + dyadicGridShift 2 = k + 1) :
    nearbyRefinementCode
      (rationalEuclideanVectorCode 2 (realDyadicGrid w k))
      (k - 2) (Nat.pair aNear aRefine) =
    rationalEuclideanVectorCode 2 (realDyadicGrid z (k + 1)) := by
  rw [nearbyRefinementCode, Nat.unpair_pair, hNearEq, hRefineEq, hlevel]

/-- The two-stage signed-grid decoder is computable in its input
string, precision and finite offset index.
Lutz--Lutz (2018), Theorem 3, G1 and G2. -/
private theorem nearbyRefinementCode_computable :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      nearbyRefinementCode z.1.1 z.1.2 z.2) := by
  have houter :
      Computable (fun z : (BitString × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hs :
      Computable (fun z : (BitString × ℕ) × ℕ => z.1.1) := by
    have h := (Computable.fst :
      Computable (fun p : BitString × ℕ => p.1)).comp houter
    exact h
  have hr :
      Computable (fun z : (BitString × ℕ) × ℕ => z.1.2) := by
    have h := (Computable.snd :
      Computable (fun p : BitString × ℕ => p.2)).comp houter
    exact h
  have ha :
      Computable (fun z : (BitString × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hUnpair :
      Computable (fun z : (BitString × ℕ) × ℕ => Nat.unpair z.2) := by
    have h := Primrec.unpair.to_comp.comp ha
    exact h
  have hUnpairFirst :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        (Nat.unpair z.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hUnpair
    exact h
  have hUnpairSecond :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        (Nat.unpair z.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hUnpair
    exact h
  have hNear :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalNearbyCode 2 z.1.1 z.1.2
          (Nat.unpair z.2).1) := by
    have h := (rationalConditionalNearbyCode_computable 2).comp
      ((hs.pair hr).pair hUnpairFirst)
    exact h
  have hRefine :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalRefinementCode 2
          (rationalConditionalNearbyCode 2 z.1.1 z.1.2
            (Nat.unpair z.2).1)
          z.1.2 (Nat.unpair z.2).2) := by
    have h := (rationalConditionalRefinementCode_computable 2).comp
      ((hNear.pair hr).pair hUnpairSecond)
    exact h
  have hFunction :
      (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalRefinementCode 2
          (rationalConditionalNearbyCode 2 z.1.1 z.1.2
            (Nat.unpair z.2).1)
          z.1.2 (Nat.unpair z.2).2) =
      (fun z : (BitString × ℕ) × ℕ =>
        nearbyRefinementCode z.1.1 z.1.2 z.2) := by
    funext z
    rw [nearbyRefinementCode]
  exact hRefine.of_eq (fun z => congrFun hFunction z)

/-- A finite index encodes both signed offsets used in the
two-stage nearby-grid reconstruction.
Lutz--Lutz (2018), Theorem 3, finite grid advice. -/
private def nearbyRefinementAdviceBound : ℕ :=
  (max (nearbyAdviceBound 2) (refinementAdviceBound 2)) ^ 2

/-- Every pair of bounded signed-grid offsets has one bounded
natural-number encoding. Lutz--Lutz (2018), Theorem 3. -/
private theorem nearbyRefinementAdviceBound_pair
    (aNear aRefine : ℕ)
    (haNear : aNear < nearbyAdviceBound 2)
    (haRefine : aRefine < refinementAdviceBound 2) :
    Nat.pair aNear aRefine < nearbyRefinementAdviceBound := by
  have hmax :
      max aNear aRefine + 1 ≤
        max (nearbyAdviceBound 2) (refinementAdviceBound 2) :=
    Nat.succ_le_of_lt
      (max_lt (lt_max_of_lt_left haNear) (lt_max_of_lt_right haRefine))
  exact lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq aNear aRefine)
    (Nat.pow_le_pow_left hmax 2)

/-- Nearby planar points have coarse advised precision complexity
bounded by one logarithmic precision overhead. The coefficient is
fixed before the advice, both precision indices, and the competing
point. Lutz--Stull (2018), Lemma 9; Lutz--Lutz (2018), Theorem 3. -/
theorem advisedPrecisionComplexity_nearby_coarse
    (B : Set ℕ) (z : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (r k : ℕ) (w : PlanePoint),
        k ≤ r →
        dist z w < dyadicRadius (k - 1) →
        (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
            D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by norm_num) B
  obtain ⟨cAdvice, hAdvice⟩ :=
    oracle_advice_cost_conditional B nearbyRefinementCode
      nearbyRefinementCode_computable nearbyRefinementAdviceBound
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  let low : ℕ :=
    max
      (precisionComplexityNat (euclideanPresentation 2) B z
        (dyadicRadius 0))
      (precisionComplexityNat (euclideanPresentation 2) B z
        (dyadicRadius 1)) + cIgnore
  let D : ℝ :=
    2 * |cGrid| + |cAdvice| + (low : ℝ) + 5
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDlow : (low : ℝ) ≤ D := by
    dsimp [D]
    linarith only [abs_nonneg cGrid, abs_nonneg cAdvice]
  have hDcoef : |cGrid| + 4 ≤ D := by
    dsimp [D]
    have hlow : (0 : ℝ) ≤ (low : ℝ) := Nat.cast_nonneg low
    linarith only [abs_nonneg cGrid, abs_nonneg cAdvice, hlow]
  have hDconst : |cGrid| + |cAdvice| ≤ D := by
    dsimp [D]
    have hlow : (0 : ℝ) ≤ (low : ℝ) := Nat.cast_nonneg low
    linarith only [abs_nonneg cGrid, hlow]
  refine ⟨D, hD, ?_⟩
  intro σ r k w hkr hnear
  have hlogR :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrone : (1 : ℝ) ≤ (r : ℝ) + 2 := by
      linarith only [hrnonneg]
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hrone
  by_cases hkSmall : k < 2
  · have hlowNat :
        advisedPrecisionComplexityNat 2 B z k σ ≤ low := by
      have hkCases : k = 0 ∨ k = 1 := by omega
      rcases hkCases with rfl | rfl
      · dsimp [low]
        exact (hIgnore σ z 0).trans
          (add_le_add (le_max_left _ _) le_rfl)
      · dsimp [low]
        exact (hIgnore σ z 1).trans
          (add_le_add (le_max_right _ _) le_rfl)
    have hlowReal :
        (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
          (low : ℝ) := by
      exact_mod_cast hlowNat
    have hwNonneg :
        0 ≤ (advisedPrecisionComplexityNat 2 B w k σ : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  · have hkLarge : 2 ≤ k := by omega
    have hinput :=
      rationalGrid_w_near_z z w k hkLarge hnear
    obtain ⟨aNear, haNear, hNearEq⟩ :=
      rationalConditionalNearbyCode_exists z
        (realDyadicGrid w k) (k - 2) hinput
    obtain ⟨aRefine, haRefine, hRefineEq⟩ :=
      rationalConditionalRefinementCode_exists z (k - 2)
    have hlevel : (k - 2) + dyadicGridShift 2 = k + 1 := by
      rw [dyadicGridShift_two]
      omega
    have ha :=
      nearbyRefinementAdviceBound_pair aNear aRefine haNear haRefine
    have hcode :=
      nearbyRefinementCode_fine_grid z w k aNear aRefine
        hNearEq hRefineEq hlevel
    have hFineCenter :
        dist (rationalEuclideanPoint (realDyadicGrid z (k + 1))) z <
          dyadicRadius k :=
      Metric.mem_ball.mp (rationalGrid_fine_center z k)
    have hKz :=
      advisedPrecisionComplexityNat_le_rational_center
        B z k σ (realDyadicGrid z (k + 1)) hFineCenter
    have hGridW := (hGrid σ w k).2
    have hTransform :=
      hAdvice
        (rationalEuclideanVectorCode 2 (realDyadicGrid w k))
        σ (k - 2) (Nat.pair aNear aRefine) ha
    rw [hcode] at hTransform
    have hGridSlack := nearbyLog_abs_slack cGrid k r hkr
    have hsub : k - 2 ≤ r :=
      (Nat.sub_le k 2).trans hkr
    have hsubCast : ((k - 2 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hsub
    have hparam :
        ((k - 2 : ℕ) : ℝ) + 2 ≤ (r : ℝ) + 2 := by
      linarith
    have hparamLog :
        Real.logb 2 (((k - 2 : ℕ) : ℝ) + 2) ≤
          Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hparam
    have hparamMul :=
      mul_le_mul_of_nonneg_left hparamLog
        (by norm_num : (0 : ℝ) ≤ 4)
    have hAdviceSlack :
        4 * Real.logb 2 (((k - 2 : ℕ) : ℝ) + 2) + cAdvice ≤
          4 * Real.logb 2 ((r : ℝ) + 2) + |cAdvice| := by
      linarith [hparamMul, le_abs_self cAdvice]
    have hraw :
        (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
            (|cGrid| + 4) * Real.logb 2 ((r : ℝ) + 2) +
              (|cGrid| + |cAdvice|) := by
      calc
        (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
            (oraclePrefixComplexityNat B
              (rationalEuclideanVectorCode 2 (realDyadicGrid z (k + 1)))
              σ : ℝ) := hKz
        _ ≤
            (oraclePrefixComplexityNat B
              (rationalEuclideanVectorCode 2 (realDyadicGrid w k))
              σ : ℝ) +
              4 * Real.logb 2 (((k - 2 : ℕ) : ℝ) + 2) + cAdvice :=
          hTransform
        _ ≤
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              |cGrid| * Real.logb 2 ((r : ℝ) + 2) +
                |cGrid| +
                4 * Real.logb 2 (((k - 2 : ℕ) : ℝ) + 2) + cAdvice := by
          linarith [hGridW, hGridSlack]
        _ ≤
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              (|cGrid| + 4) * Real.logb 2 ((r : ℝ) + 2) +
                (|cGrid| + |cAdvice|) := by
          linarith [hAdviceSlack]
    have hscaled :=
      mul_le_mul_of_nonneg_right hDcoef hlogR
    linarith [hraw, hscaled, hDconst]

end

end Kolmogorov.PointToSet
