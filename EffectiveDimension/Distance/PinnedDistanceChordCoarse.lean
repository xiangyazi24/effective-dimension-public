/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceGridTransport
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private def chordGrid (z : PlanePoint) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (realDyadicGrid z r)

private def chordCoarseCondition (i : ℕ) (z : BitString × ℕ) : BitString :=
  pairCode (rationalConditionalNearbyCode 2 (decodeFirst z.1) z.2 i)
    (decodeSecond z.1)

private theorem chordCoarseArguments_computable (i : ℕ) :
    Computable (fun z : BitString × ℕ => ((decodeFirst z.1, z.2), i)) :=
  ((decodeFirst_computable.comp Computable.fst).pair Computable.snd).pair
    (Computable.const i)

private theorem chordCoarseFirst_computable (i : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalNearbyCode 2 (decodeFirst z.1) z.2 i) := by
  have h := (rationalConditionalNearbyCode_computable 2).comp
    (chordCoarseArguments_computable i)
  exact h

private theorem chordCoarseCondition_computable (i : ℕ) :
    Computable (chordCoarseCondition i) := by
  have hsecond : Computable (fun z : BitString × ℕ => decodeSecond z.1) :=
    decodeSecond_computable.comp Computable.fst
  have h := pairCode_computable.comp ((chordCoarseFirst_computable i).pair hsecond)
  exact h

private theorem chordGrid_dist (z : PlanePoint) (b s : ℕ) (hs : s ≤ b) :
    dist (rationalEuclideanPoint (realDyadicGrid z b)) z ≤
      2 * dyadicRadius s := by
  have h := realDyadicGrid_dist_le z b
  have h₂ : Real.sqrt 2 ≤ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  calc
    _ ≤ Real.sqrt 2 * dyadicRadius b := by simpa using h
    _ ≤ 2 * dyadicRadius b := mul_le_mul_of_nonneg_right h₂ (dyadicRadius_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadicRadius_antitone hs) (by norm_num)

/-- The coarse part of the advised two-scale chain can be charged to
a nearby reference point. The fine competitor word can be conditioned
on the reference point's actual fine grid, keeping the same advice. -/
theorem pinnedDistanceChordCoarseChain (A : Set ℕ) (y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : PlanePoint) (b s : ℕ) (σ : BitString),
      s ≤ b → dist w y ≤ 2 * dyadicRadius s →
      (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 2 (realDyadicGrid w b))
          (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid y b)) σ) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A w b σ : ℝ) +
          C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨N, hN⟩ := pinnedDistanceGridOffset 4
  obtain ⟨CT, hT⟩ := oracle_advice_cost_conditional A
    (rationalConditionalNearbyCode 2) (rationalConditionalNearbyCode_computable 2) N
  let _ : Nonempty (Fin (N + 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨CD, hD⟩ := oracle_condition_precision_finite_cost A
    (fun i : Fin (N + 1) => chordCoarseCondition i.val)
    (fun i => chordCoarseCondition_computable i.val)
  obtain ⟨CG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨CQ, hQ⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv
    2 2 (by decide) (by decide) A
  obtain ⟨R, hR⟩ := exists_nat_gt (‖y‖ + 2)
  obtain ⟨CL, hL⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity_bounded 2 (by decide) A R
  let C := 6 + |CT| + |CD| + 2 * |CG| + |CQ| + |CL|
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w b s σ hs hnear
  let L := Real.logb 2 ((b : ℝ) + 2)
  let LS := Real.logb 2 ((s : ℝ) + 2)
  have hLn : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hLSn : 0 ≤ LS := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hLS : LS ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hs 2)
  have hLS₁ : Real.logb 2 ((s : ℝ) + 1) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast (show s + 1 ≤ b + 2 by omega))
  have hsrad : dyadicRadius s ≤ 1 := by
    simpa [dyadicRadius] using dyadicRadius_antitone (Nat.zero_le s)
  have hw : ∀ j : Fin 2, |w j| ≤ (R : ℝ) := by
    intro j
    have hj := euclidean_coordinate_dist_le w 0 j
    rw [dist_zero_right, PiLp.zero_apply, Real.dist_eq, sub_zero] at hj
    have ht := dist_triangle w y 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith only [hj, ht, hnear, hsrad, hR]
  let U := chordGrid w b
  let V := chordGrid w s
  let Y := chordGrid y s
  let Q := chordGrid y b
  let K (t ctx : BitString) : ℝ := oraclePrefixComplexityNat A t ctx
  have hwc : dist (rationalEuclideanPoint (realDyadicGrid w s)) y ≤
      4 * dyadicRadius s := by
    linarith only [dist_triangle (rationalEuclideanPoint (realDyadicGrid w s)) w y,
      chordGrid_dist w s s le_rfl, hnear]
  have hyc : dist (rationalEuclideanPoint (realDyadicGrid y b)) w ≤
      4 * dyadicRadius s := by
    have hsym : dist y w = dist w y := dist_comm _ _
    linarith only [dist_triangle (rationalEuclideanPoint (realDyadicGrid y b)) y w,
      chordGrid_dist y b s hs, hnear, hsym]
  have hcoarse : K Y σ ≤ K V σ + 4 * LS + CT := by
    obtain ⟨i, hi, heq⟩ := hN y _ s (by simpa using hwc)
    have h := hT V σ s i hi
    change rationalConditionalNearbyCode 2 V s i = Y at heq
    rw [heq] at h
    exact h
  have hcond : K U (pairCode Q σ) ≤ K U (pairCode V σ) + 2 * L + CD := by
    obtain ⟨i, hi, heq⟩ := hN w _ s (by simpa using hyc)
    have h := hD ⟨i, by omega⟩ U (pairCode Q σ) s
    change rationalConditionalNearbyCode 2 Q s i = V at heq
    simp only [chordCoarseCondition, decodeFirst_pairCode, decodeSecond_pairCode, heq] at h
    linarith only [h, hLS₁]
  let Wy := (advisedPrecisionComplexityNat 2 A y s σ : ℝ)
  let Ws := (advisedPrecisionComplexityNat 2 A w s σ : ℝ)
  let Wb := (advisedPrecisionComplexityNat 2 A w b σ : ℝ)
  let Wc := (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A w w b s σ : ℝ)
  have hygrid : Wy ≤ K Y σ + CG * LS + CG := (hG σ y s).1
  have hwgrid : K V σ ≤ Ws + CG * LS + CG := (hG σ w s).2
  have hcondgrid : K U (pairCode V σ) ≤ Wc + CQ * L + CQ := by
    simpa only [max_eq_left hs, U, V, chordGrid, K, Wc, L] using (hQ σ w w b s).2
  have hchain : Ws + Wc ≤ Wb + CL * L + CL := hL w hw σ b s hs
  have hgs : CG * LS ≤ |CG| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hLSn).trans
      (mul_le_mul_of_nonneg_left hLS (abs_nonneg _))
  have hq : CQ * L ≤ |CQ| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hLn
  have hl : CL * L ≤ |CL| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hLn
  have hc : (6 + 2 * |CG| + |CQ| + |CL|) * L ≤ C * L :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg CT, abs_nonneg CD]) hLn
  change Wy + K U (pairCode Q σ) ≤ Wb + C * L + C
  dsimp only [C] at hc ⊢
  nlinarith only [hygrid, hwgrid, hcoarse, hcond, hcondgrid, hchain,
    hLS, hgs, hq, hl, hc, le_abs_self CT, le_abs_self CD, le_abs_self CG,
    le_abs_self CQ, le_abs_self CL]

end

end Kolmogorov.PointToSet
