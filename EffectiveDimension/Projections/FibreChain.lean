/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedPointChain
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

/-! # Two-scale chain estimate on the projection fibre -/

namespace Kolmogorov.PointToSet

open scoped Computability BigOperators ENNReal

/-- A bound on the code length of the nearby grid offsets in {-2, ..., 2}^d. -/
noncomputable def fibreNearbyOffsetBound (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin 5)).sup
    (fun b => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((b j).val : ℚ) - 2))) + 1

private theorem fibreDyadicFloor_sub_bounds (x y : ℝ) (t : ℕ)
    (hxy : |x-y| < 2 * dyadicRadius t) :
    -2 ≤ ⌊x*(2 : ℝ)^t⌋ - ⌊y*(2 : ℝ)^t⌋ ∧
      ⌊x*(2 : ℝ)^t⌋ - ⌊y*(2 : ℝ)^t⌋ ≤ 2 := by
  have hP : 0 < (2 : ℝ)^t := by positivity
  have hrad : dyadicRadius t = ((2 : ℝ)^t)⁻¹ := by
    simp [dyadicRadius, inv_pow]
  have hscale := (mul_lt_mul_of_pos_right hxy hP)
  rw [hrad, mul_assoc, inv_mul_cancel₀ hP.ne', mul_one] at hscale
  rw [← abs_of_pos hP, ← abs_mul, sub_mul, abs_lt] at hscale
  constructor
  · have H : (⌊y * (2 : ℝ)^t⌋ : ℝ) < (⌊x * (2 : ℝ)^t⌋ : ℝ) + 3 := by
      linarith only [hscale.1, Int.floor_le (y*(2 : ℝ)^t), Int.lt_floor_add_one (x*(2 : ℝ)^t)]
    have H' : ⌊y * (2 : ℝ)^t⌋ < ⌊x * (2 : ℝ)^t⌋ + 3 := by exact_mod_cast H
    omega
  · have H : (⌊x * (2 : ℝ)^t⌋ : ℝ) < (⌊y * (2 : ℝ)^t⌋ : ℝ) + 3 := by
      linarith only [hscale.2, Int.floor_le (x*(2 : ℝ)^t), Int.lt_floor_add_one (y*(2 : ℝ)^t)]
    have H' : ⌊x * (2 : ℝ)^t⌋ < ⌊y * (2 : ℝ)^t⌋ + 3 := by exact_mod_cast H
    omega

/-- A close point's coarse dyadic grid can be computed from the first
point's fine grid, the coarse precision, and one of finitely many
dimension-only integer offset vectors. -/
theorem fibreNearbyGridCode_exists {d : ℕ}
    (w z : EuclideanSpace ℝ (Fin d)) {t r : ℕ} (htr : t ≤ r)
    (hclose : dist w z < 2 * dyadicRadius t) :
    ∃ a : ℕ, a < fibreNearbyOffsetBound d ∧
      rationalConditionalNearbyCode d
        (rationalEuclideanVectorCode d (realDyadicGrid w r)) t a =
      rationalEuclideanVectorCode d (realDyadicGrid z t) := by
  classical
  let f (j : Fin d) := ⌊z j * (2 : ℝ)^t⌋ - ⌊w j * (2 : ℝ)^t⌋
  have hf (j : Fin d) : -2 ≤ f j ∧ f j ≤ 2 := by
    apply fibreDyadicFloor_sub_bounds
    exact (by simpa only [Real.dist_eq] using
      (euclidean_coordinate_dist_le z w j).trans_lt (by simpa only [dist_comm] using hclose))
  let b : Fin d → Fin 5 := fun j => ⟨(f j + 2).toNat, by have h := hf j; omega⟩
  let u : Fin d → ℚ := fun j => ((b j).val : ℚ) - 2
  let a := decodeBits (rationalEuclideanVectorCode d u)
  have ha : a < fibreNearbyOffsetBound d :=
    Nat.lt_succ_of_le (Finset.le_sup
      (f := fun b' : Fin d → Fin 5 => decodeBits (rationalEuclideanVectorCode d
        (fun j => ((b' j).val : ℚ) - 2))) (Finset.mem_univ b))
  have hdecode : rationalEuclideanVectorDecode d (natBits a) = u := by
    have hbits : natBits a = rationalEuclideanVectorCode d u := by
      simp [a, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [hbits, rationalEuclideanVectorDecode_code]
  refine ⟨a, ha, ?_⟩
  change rationalEuclideanVectorCode d (fun j =>
    rationalEuclideanVectorDecode d
      (rationalCoarseGridCode d (rationalEuclideanVectorCode d (realDyadicGrid w r)) t) j +
    rationalEuclideanVectorDecode d (natBits a) j * ((2 : ℚ)^(t+0))⁻¹) = _
  rw [rationalCoarseGridCode_vector, rationalDyadicGrid_realDyadicGrid w htr,
    rationalEuclideanVectorDecode_code, hdecode, add_zero]
  congr 1
  funext j
  have hu : u j = (f j : ℚ) := by
    change ((b j).val : ℚ) - 2 = (f j : ℚ)
    have h := hf j
    have hi : ((b j).val : ℤ) = f j + 2 := Int.toNat_of_nonneg (by omega)
    have hh : ((b j).val : ℤ) - 2 = f j := by omega
    exact_mod_cast hh
  rw [hu]
  change ((⌊w j * (2 : ℝ)^t⌋ : ℤ) : ℚ) / (2:ℚ)^t +
    (f j : ℚ) * ((2:ℚ)^t)⁻¹ = ((⌊z j * (2 : ℝ)^t⌋ : ℤ) : ℚ) / (2:ℚ)^t
  dsimp [f]
  push_cast
  ring

private noncomputable def fibrePairNearbyCode (d : ℕ) (u : BitString) (t a : ℕ) : BitString :=
  pairCode (rationalConditionalNearbyCode d u t a) u

private theorem fibrePairNearbyCode_computable (d : ℕ) :
    Computable (fun q : (BitString × ℕ) × ℕ => fibrePairNearbyCode d q.1.1 q.1.2 q.2) := by
  have hfirst : Computable (@Prod.fst (BitString × ℕ) ℕ) := Computable.fst
  have hfirst' : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have h := pairCode_computable.comp
    ((rationalConditionalNearbyCode_computable d).pair (hfirst'.comp hfirst))
  exact h

private theorem fibreChain_condition_finer {d : ℕ} (hd : 0 < d) (B : Set ℕ)
    (w z : EuclideanSpace ℝ (Fin d)) (σ : BitString) {t r : ℕ} (htr : t ≤ r) :
    advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ ≤
      advisedConditionalPrecisionComplexityNat d d hd hd B w z r t σ := by
  unfold advisedConditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_ (advisedConditionalPrecisionComplexity_finite d d hd hd B w z r t σ)
  unfold advisedConditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j
    (le_iSup_of_le (hj.trans_le (dyadicRadius_antitone htr)) le_rfl)

private def fibreChain_swap (w : BitString) : BitString :=
  pairCode (decodeSecond w) (decodeFirst w)

private theorem fibreChain_swap_computable : Computable fibreChain_swap := by
  have h := pairCode_computable.comp (decodeSecond_computable.pair decodeFirst_computable)
  exact h

/-- The two-scale advised chain bound for a nearby point. The coarse
grid is that of the chosen source `z`, not of the competitor `w`.
The coefficient is uniform over the competitor, advice and scales.
Lutz–Stull, Section 4.1, finite-precision chain step. -/
theorem advisedCoarse_add_conditional_le_nearby_precision {d : ℕ} (hd : 0 < d)
    (B : Set ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : EuclideanSpace ℝ (Fin d)) (σ : BitString) (t r : ℕ),
      t ≤ r → dist w z < 2 * dyadicRadius t →
      (advisedPrecisionComplexityNat d B z t σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat d B w r σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨a, ha⟩ := advisedPrecisionComplexity_gridCode_equiv d hd B
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv d d hd hd B
  obtain ⟨c, hc⟩ := oracle_string_chain_in_context B
  obtain ⟨s, hs⟩ := oracle_condition_map_le B fibreChain_swap fibreChain_swap_computable
  obtain ⟨e, he⟩ := oracle_advice_cost_conditional B
    (fibrePairNearbyCode d) (fibrePairNearbyCode_computable d) (fibreNearbyOffsetBound d)
  obtain ⟨M, hM, hlin⟩ := advisedGridCode_complexity_linear_at_point d hd B z
  let C : ℝ := 6 + 2 * |a| + |b| + |c| + (s : ℝ) + |e| + 2 * |Real.logb 2 M|
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w σ t r htr hclose
  let U := rationalEuclideanVectorCode d (realDyadicGrid w r)
  let V := rationalEuclideanVectorCode d (realDyadicGrid z t)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have htr' : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
  have hlog₀ : 0 ≤ L := Real.logb_nonneg (by norm_num) (show 1 ≤ (r : ℝ) + 2 by linarith only [hr])
  have hlog₁ : 0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlog₂ : Real.logb 2 ((t : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (show (t : ℝ) + 2 ≤ (r : ℝ) + 2 by linarith only [htr'])
  obtain ⟨i, hi, hcode⟩ := fibreNearbyGridCode_exists w z htr hclose
  have hpair : (oraclePrefixComplexityNat B (pairCode V U) σ : ℝ) ≤
      (oraclePrefixComplexityNat B U σ : ℝ) + 4 * L + e := by
    have hh := he U σ t i hi
    have hEq : fibrePairNearbyCode d U t i = pairCode V U := by
      dsimp only [fibrePairNearbyCode, U, V]
      rw [hcode]
    rw [hEq] at hh
    linarith only [hh, hlog₂]
  have hswap : (oraclePrefixComplexityNat B U (pairCode V σ) : ℝ) ≤
      (oraclePrefixComplexityNat B U (pairCode σ V) : ℝ) + (s : ℝ) := by
    have hh := hs U (pairCode V σ)
    simp only [fibreChain_swap, decodeFirst_pairCode, decodeSecond_pairCode] at hh
    exact_mod_cast hh
  have hMbound : (oraclePrefixComplexityNat B V σ : ℝ) + 1 ≤ M * ((r : ℝ) + 2) :=
    (hlin σ t).trans (mul_le_mul_of_nonneg_left (by linarith only [htr']) hM.le)
  have hK : Real.logb 2 ((oraclePrefixComplexityNat B V σ : ℝ) + 1) ≤
      Real.logb 2 M + L := by
    rw [← Real.logb_mul hM.ne' (by positivity : (r : ℝ) + 2 ≠ 0)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hMbound
  have hCoarse := (ha σ z t).1
  have hFine := (ha σ w r).2
  have hCond := (hb σ w z r t).1
  simp only [max_eq_left htr] at hCond
  change (advisedPrecisionComplexityNat d B z t σ : ℝ) ≤
    (oraclePrefixComplexityNat B V σ : ℝ) + a * Real.logb 2 ((t : ℝ) + 2) + a at hCoarse
  change (oraclePrefixComplexityNat B U σ : ℝ) ≤
    (advisedPrecisionComplexityNat d B w r σ : ℝ) + a * L + a at hFine
  change (advisedConditionalPrecisionComplexityNat d d hd hd B w z r t σ : ℝ) ≤
    (oraclePrefixComplexityNat B U (pairCode V σ) : ℝ) + b * L + b at hCond
  have hCoarseErr : a * Real.logb 2 ((t : ℝ) + 2) ≤ |a| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) hlog₁).trans
      (mul_le_mul_of_nonneg_left hlog₂ (abs_nonneg a))
  have hFineErr := mul_le_mul_of_nonneg_right (le_abs_self a) hlog₀
  have hCondErr := mul_le_mul_of_nonneg_right (le_abs_self b) hlog₀
  have hMono : (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat d d hd hd B w z r t σ : ℝ) := by
    exact_mod_cast fibreChain_condition_finer hd B w z σ htr
  change _ ≤ (advisedPrecisionComplexityNat d B w r σ : ℝ) + C * L + C
  have hCoeff : 6 + 2*|a| + |b| ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg c, Nat.cast_nonneg (α := ℝ) s, abs_nonneg e, abs_nonneg (Real.logb 2 M)]
  have hConst : 2*a + b + c + (s : ℝ) + e + 2*Real.logb 2 M ≤ C := by
    dsimp [C]
    linarith only [le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self e,
      le_abs_self (Real.logb 2 M)]
  linarith only [hCoarse, hFine, hCond, hCoarseErr, hFineErr, hCondErr, hMono,
    hswap, (hc σ V U).2, hpair, hK, hConst, mul_le_mul_of_nonneg_right hCoeff hlog₀]

end Kolmogorov.PointToSet
