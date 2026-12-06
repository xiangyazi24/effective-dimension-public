/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.Basic
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Euclidean.RelativeRandomReal
import EffectiveDimension.Dimension.Mayordomo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The endpoint spectrum of affine lines

Oracle-relative finite-precision upper bounds, dyadic lower rates,
and endpoint cases in Stull (2022), Theorem 9. Parameters are in
slope/intercept order; the line point is in abscissa/ordinate order.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal Computability BigOperators
open Kolmogorov.Gale
  (natRate liminf_natRate_le_of_frequently_linear_slack
   frequently_real_lt_of_liminf_natRate_lt
   eventually_real_lt_of_limsup_natRate_lt)

private noncomputable def endpointOffsetBound (n K : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin (2 * (K + 1) + 1))).sup
    (fun v =>
      decodeBits (rationalEuclideanVectorCode n
        (fun j => ((v j).val : ℚ) - (K + 1))))) + 1

private noncomputable def endpointImageCode (n m : ℕ)
    (f : (Fin n → ℚ) → Fin m → ℚ)
    (w : BitString) (r advice : ℕ) : BitString :=
  rationalConditionalNearbyCode m
    (rationalEuclideanVectorCode m
      (f (rationalEuclideanVectorDecode n w))) r advice

private theorem endpointImageCode_computable (n m : ℕ)
    (f : (Fin n → ℚ) → Fin m → ℚ) (hf : Computable f) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      endpointImageCode n m f z.1.1 z.1.2 z.2) := by
  have hfirst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have houter : Computable (@Prod.fst (BitString × ℕ) ℕ) := Computable.fst
  have hsecond : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hlast : Computable (@Prod.snd (BitString × ℕ) ℕ) := Computable.snd
  have hword : Computable
      (fun z : (BitString × ℕ) × ℕ => z.1.1) := by
    have h := hfirst.comp houter
    exact h
  have hprecision : Computable
      (fun z : (BitString × ℕ) × ℕ => z.1.2) := by
    have h := hsecond.comp houter
    exact h
  have hdecoded : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorDecode n z.1.1) := by
    have h := (rationalEuclideanVectorDecode_computable n).comp hword
    exact h
  have himage : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        f (rationalEuclideanVectorDecode n z.1.1)) := by
    have h := hf.comp hdecoded
    exact h
  have hcode : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorCode m
          (f (rationalEuclideanVectorDecode n z.1.1))) := by
    have h := (rationalEuclideanVectorCode_computable m).comp himage
    exact h
  have hpair : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        (rationalEuclideanVectorCode m
          (f (rationalEuclideanVectorDecode n z.1.1)), z.1.2)) := by
    have h := hcode.pair hprecision
    exact h
  have hargs : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        ((rationalEuclideanVectorCode m
          (f (rationalEuclideanVectorDecode n z.1.1)), z.1.2), z.2)) := by
    have h := hpair.pair hlast
    exact h
  have hnear : Computable
      (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalNearbyCode m
          (rationalEuclideanVectorCode m
            (f (rationalEuclideanVectorDecode n z.1.1)))
          z.1.2 z.2) := by
    have h := (rationalConditionalNearbyCode_computable m).comp hargs
    exact h
  change Computable (fun z : (BitString × ℕ) × ℕ =>
    rationalConditionalNearbyCode m
      (rationalEuclideanVectorCode m
        (f (rationalEuclideanVectorDecode n z.1.1))) z.1.2 z.2)
  exact hnear
private theorem endpointDyadicRadius_mul_pow (r : ℕ) :
    dyadicRadius r * (2 : ℝ) ^ r = 1 := by
  calc
    dyadicRadius r * (2 : ℝ) ^ r =
        ((2 : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ r := by
          simp [dyadicRadius, inv_pow]
    _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem endpointDyadicRadius_le_one (r : ℕ) :
    dyadicRadius r ≤ 1 := by
  have h := dyadicRadius_antitone (Nat.zero_le r)
  simpa [dyadicRadius] using h

private theorem endpointDyadicFloor_error (u : ℝ) (r : ℕ) :
    |(realDyadicFloor u r : ℝ) - u| ≤ dyadicRadius r := by
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error u r
  rw [abs_sub_comm, abs_of_nonneg hlo]
  exact hhi.le

private theorem endpointImageCode_exists
    {n m : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m))
    (f : (Fin n → ℚ) → Fin m → ℚ) (K : ℕ)
    (hgeom : ∀ (r : ℕ) (j : Fin m),
      |((f (realDyadicGrid z r) j : ℚ) : ℝ) - y j| ≤
        (K : ℝ) * dyadicRadius r) :
    ∀ r : ℕ, ∃ advice : ℕ,
      advice < endpointOffsetBound m K ∧
      endpointImageCode n m f
        (rationalEuclideanVectorCode n (realDyadicGrid z r)) r advice =
        rationalEuclideanVectorCode m (realDyadicGrid y r) := by
  classical
  intro r
  let q : Fin m → ℚ := f (realDyadicGrid z r)
  let E : Fin m → ℤ := fun j =>
    ⌊y j * (2 : ℝ) ^ r⌋ -
      ⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋
  have hE (j : Fin m) :
      -((K + 1 : ℕ) : ℤ) ≤ E j ∧
        E j ≤ ((K + 1 : ℕ) : ℤ) := by
    have hpow : 0 < (2 : ℝ) ^ r := by positivity
    have hscaled :
        |((q j : ℚ) : ℝ) * (2 : ℝ) ^ r -
          y j * (2 : ℝ) ^ r| ≤ (K : ℝ) := by
      calc
        |((q j : ℚ) : ℝ) * (2 : ℝ) ^ r -
            y j * (2 : ℝ) ^ r| =
            |((q j : ℚ) : ℝ) - y j| * (2 : ℝ) ^ r := by
              rw [← sub_mul, abs_mul, abs_of_nonneg hpow.le]
        _ ≤ ((K : ℝ) * dyadicRadius r) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (hgeom r j) hpow.le
        _ = (K : ℝ) := by
          rw [mul_assoc, endpointDyadicRadius_mul_pow]
          ring
    have hAy : (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) ≤
        y j * (2 : ℝ) ^ r := Int.floor_le _
    have hBy : y j * (2 : ℝ) ^ r <
        (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hAq : (⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋ : ℝ) ≤
        ((q j : ℚ) : ℝ) * (2 : ℝ) ^ r := Int.floor_le _
    have hBq : ((q j : ℚ) : ℝ) * (2 : ℝ) ^ r <
        (⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    obtain ⟨hleft, hright⟩ := abs_le.mp hscaled
    have hlo :
        -(K : ℝ) - 1 ≤
          (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) -
          (⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋ : ℝ) := by
      linarith only [hleft, hright, hAy, hBy, hAq, hBq]
    have hhi :
        (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) -
          (⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋ : ℝ) ≤
          (K : ℝ) + 1 := by
      linarith only [hleft, hright, hAy, hBy, hAq, hBq]
    constructor
    · have hh :
          (-((K + 1 : ℕ) : ℤ) : ℝ) ≤ (E j : ℝ) := by
        dsimp only [E]
        push_cast
        linarith only [hlo]
      exact_mod_cast hh
    · have hh :
          (E j : ℝ) ≤ (((K + 1 : ℕ) : ℤ) : ℝ) := by
        dsimp only [E]
        push_cast
        linarith only [hhi]
      exact_mod_cast hh
  let b : Fin m → Fin (2 * (K + 1) + 1) :=
    fun j => ⟨(E j + (K + 1 : ℤ)).toNat, by
      have hlo : -((K + 1 : ℕ) : ℤ) ≤ E j := (hE j).1
      have hhi : E j ≤ ((K + 1 : ℕ) : ℤ) := (hE j).2
      have hnonneg : 0 ≤ E j + (K + 1 : ℤ) := by omega
      have hbound : E j + (K + 1 : ℤ) <
          ((2 * (K + 1) + 1 : ℕ) : ℤ) := by omega
      have hcast :
          (((E j + (K + 1 : ℤ)).toNat : ℕ) : ℤ) =
            E j + (K + 1 : ℤ) := Int.toNat_of_nonneg hnonneg
      omega⟩
  let v : Fin m → ℚ :=
    fun j => ((b j).val : ℚ) - (K + 1 : ℚ)
  let advice : ℕ := decodeBits (rationalEuclideanVectorCode m v)
  have ha : advice < endpointOffsetBound m K := by
    change advice <
      (Finset.univ : Finset (Fin m → Fin (2 * (K + 1) + 1))).sup
        (fun v' => decodeBits
          (rationalEuclideanVectorCode m
            (fun j => ((v' j).val : ℚ) - (K + 1 : ℚ)))) + 1
    exact Nat.lt_succ_of_le
      (Finset.le_sup
        (f := fun v' : Fin m → Fin (2 * (K + 1) + 1) =>
          decodeBits (rationalEuclideanVectorCode m
            (fun j => ((v' j).val : ℚ) - (K + 1 : ℚ))))
        (Finset.mem_univ b))
  have hv (j : Fin m) : v j = (E j : ℚ) := by
    have hnonneg : 0 ≤ E j + (K + 1 : ℤ) := by
      have hlo := (hE j).1
      omega
    have hbval : (((b j).val : ℕ) : ℤ) =
        E j + (K + 1 : ℤ) := by
      change ((E j + (K + 1 : ℤ)).toNat : ℤ) =
        E j + (K + 1 : ℤ)
      exact Int.toNat_of_nonneg hnonneg
    have hrat : ((b j).val : ℚ) =
        (E j : ℚ) + (K + 1 : ℚ) := by
      exact_mod_cast hbval
    change ((b j).val : ℚ) - (K + 1 : ℚ) = (E j : ℚ)
    rw [hrat]
    ring
  have hcode : natBits advice = rationalEuclideanVectorCode m v := by
    simp [advice, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hdecoded : rationalEuclideanVectorDecode m (natBits advice) = v := by
    rw [hcode]
    exact rationalEuclideanVectorDecode_code m v
  refine ⟨advice, ha, ?_⟩
  unfold endpointImageCode
  rw [rationalEuclideanVectorDecode_code n (realDyadicGrid z r)]
  change rationalConditionalNearbyCode m
      (rationalEuclideanVectorCode m q) r advice =
    rationalEuclideanVectorCode m (realDyadicGrid y r)
  change rationalEuclideanVectorCode m
      (fun j =>
        rationalEuclideanVectorDecode m
          (rationalCoarseGridCode m
            (rationalEuclideanVectorCode m q) r) j +
        rationalEuclideanVectorDecode m (natBits advice) j *
          ((2 : ℚ) ^ (r + 0))⁻¹) =
    rationalEuclideanVectorCode m (realDyadicGrid y r)
  rw [rationalCoarseGridCode_vector m q r]
  rw [rationalEuclideanVectorDecode_code m (rationalDyadicGrid q r)]
  rw [hdecoded]
  simp only [Nat.add_zero]
  congr 1
  funext j
  rw [hv j]
  have hfloor :
      ⌊((q j : ℚ) : ℝ) * (2 : ℝ) ^ r⌋ =
        ⌊(q j : ℚ) * (2 : ℚ) ^ r⌋ := by norm_cast
  have hEcast :
      (⌊y j * (2 : ℝ) ^ r⌋ : ℚ) =
        (⌊(q j : ℚ) * (2 : ℚ) ^ r⌋ : ℚ) + (E j : ℚ) := by
    dsimp only [E]
    rw [← hfloor]
    push_cast
    ring
  simp only [rationalDyadicGrid, rationalDyadicFloor,
    realDyadicGrid, realDyadicFloor]
  rw [hEcast]
  ring

private theorem endpointImage_precision_upper
    (A : Set ℕ) {n m : ℕ}
    (z : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m))
    (f : (Fin n → ℚ) → Fin m → ℚ)
    (hf : Computable f)
    (K : ℕ)
    (hgeom : ∀ (r : ℕ) (j : Fin m),
      |((f (realDyadicGrid z r) j : ℚ) : ℝ) - y j| ≤
        (K : ℝ) * dyadicRadius r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cOut, hOut⟩ :=
    euclideanPrecisionComplexity_le_coarseGridCode A m
  obtain ⟨cIn, hIn⟩ :=
    oracle_coarseGridCode_le_euclideanPrecisionComplexity A n
  obtain ⟨cDec, hDec⟩ :=
    oracle_advice_cost_pair A
      (endpointImageCode n m f)
      (endpointImageCode_computable n m f hf)
      (endpointOffsetBound m K)
  let C : ℝ := 12 + |cOut| + |cIn| + |cDec|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r
  obtain ⟨advice, ha, hdecoder⟩ :=
    endpointImageCode_exists z y f K hgeom r
  have hcode := hDec
    (rationalEuclideanVectorCode n (realDyadicGrid z r))
    r advice ha
  rw [hdecoder] at hcode
  have hleft := hOut y r
  have hright := hIn z r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  change
    (precisionComplexityNat (euclideanPresentation m) A y
      (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation n) A z
      (dyadicRadius r) : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C
  dsimp only [C]
  linarith only [hcode, hleft, hright, hlog,
    le_abs_self cOut, le_abs_self cIn, le_abs_self cDec,
    mul_nonneg (abs_nonneg cOut) hlog,
    mul_nonneg (abs_nonneg cIn) hlog,
    mul_nonneg (abs_nonneg cDec) hlog]

private def endpointLineGraph (q : Fin 3 → ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then q 0 else q 1 * q 0 + q 2

private theorem endpointLineGraph_computable :
    Computable endpointLineGraph := by
  have hread (j : Fin 3) :
      Computable (fun q : Fin 3 → ℚ => q j) :=
    Computable.fin_app.comp Computable.id (Computable.const j)
  have hcoord (j : Fin 2) :
      Computable (fun q : Fin 3 → ℚ => endpointLineGraph q j) := by
    fin_cases j
    · simpa [endpointLineGraph] using hread 0
    · have hmul : Computable (fun q : Fin 3 → ℚ => q 1 * q 0) :=
        Computable₂.comp computable₂_ratMul (hread 1) (hread 0)
      simpa [endpointLineGraph] using
        (Computable₂.comp computable₂_ratAdd hmul (hread 2))
  exact computable_rational_coordinates endpointLineGraph hcoord

private theorem endpointLineGraph_error (a b x : ℝ) :
    ∃ K : ℕ, ∀ (r : ℕ) (j : Fin 2),
      |((endpointLineGraph (realDyadicGrid
        (lineTriplePoint a b x) r) j : ℚ) : ℝ) -
          linePoint a b x j| ≤ (K : ℝ) * dyadicRadius r := by
  obtain ⟨K, hK⟩ := exists_nat_gt (|a| + |x| + 4)
  refine ⟨K, ?_⟩
  intro r j
  let q : Fin 3 → ℚ := realDyadicGrid (lineTriplePoint a b x) r
  let t : ℝ := (q 0 : ℝ)
  let u : ℝ := (q 1 : ℝ)
  let v : ℝ := (q 2 : ℝ)
  have ht : |t - x| ≤ dyadicRadius r := by
    simpa only [t, q, realDyadicGrid, lineTriplePoint_zero] using
      (endpointDyadicFloor_error x r)
  have hu : |u - a| ≤ dyadicRadius r := by
    simpa only [u, q, realDyadicGrid, lineTriplePoint_one] using
      (endpointDyadicFloor_error a r)
  have hv : |v - b| ≤ dyadicRadius r := by
    simpa only [v, q, realDyadicGrid, lineTriplePoint_two] using
      (endpointDyadicFloor_error b r)
  have hδ : 0 ≤ dyadicRadius r := (dyadicRadius_pos r).le
  have hsmall : dyadicRadius r ≤ 1 := endpointDyadicRadius_le_one r
  have hKbound : |a| + |x| + 2 ≤ (K : ℝ) := by
    have hh : |a| + |x| + 4 < (K : ℝ) := hK
    linarith only [hh]
  fin_cases j
  · have hfirst : |t - x| ≤ (K : ℝ) * dyadicRadius r := by
      calc
        |t - x| ≤ dyadicRadius r := ht
        _ = 1 * dyadicRadius r := by ring
        _ ≤ (K : ℝ) * dyadicRadius r := by
          apply mul_le_mul_of_nonneg_right _ hδ
          linarith only [hKbound, abs_nonneg a, abs_nonneg x]
    simpa [endpointLineGraph, linePoint_zero, t, q] using hfirst
  · have huBound : |u| ≤ |a| + 1 := by
      calc
        |u| = |a + (u - a)| := by
          have heq : a + (u - a) = u := by ring
          rw [heq]
        _ ≤ |a| + |u - a| := abs_add_le _ _
        _ ≤ |a| + 1 := by linarith only [hu, hsmall]
    have hprod :
        |u * t + v - (a * x + b)| ≤
          |u| * |t - x| + |u - a| * |x| + |v - b| := by
      have hid :
          u * t + v - (a * x + b) =
            u * (t - x) + (u - a) * x + (v - b) := by ring
      rw [hid]
      calc
        |u * (t - x) + (u - a) * x + (v - b)| ≤
            |u * (t - x) + (u - a) * x| + |v - b| :=
          abs_add_le _ _
        _ ≤ (|u * (t - x)| + |(u - a) * x|) + |v - b| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = |u| * |t - x| + |u - a| * |x| + |v - b| := by
          rw [abs_mul, abs_mul]
    have hfirst :
        |u| * |t - x| ≤ (|a| + 1) * dyadicRadius r := by
      calc
        |u| * |t - x| ≤ |u| * dyadicRadius r :=
          mul_le_mul_of_nonneg_left ht (abs_nonneg u)
        _ ≤ (|a| + 1) * dyadicRadius r :=
          mul_le_mul_of_nonneg_right huBound hδ
    have hsecond :
        |u - a| * |x| ≤ dyadicRadius r * |x| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg x)
    have hbound :
        |u * t + v - (a * x + b)| ≤
          (|a| + |x| + 2) * dyadicRadius r := by
      calc
        |u * t + v - (a * x + b)| ≤
            |u| * |t - x| + |u - a| * |x| + |v - b| := hprod
        _ ≤ (|a| + 1) * dyadicRadius r +
            dyadicRadius r * |x| + dyadicRadius r := by
          exact add_le_add
            (add_le_add hfirst hsecond) hv
        _ = (|a| + |x| + 2) * dyadicRadius r := by ring
    have hlast :
        |u * t + v - (a * x + b)| ≤
          (K : ℝ) * dyadicRadius r :=
      hbound.trans
        (mul_le_mul_of_nonneg_right hKbound hδ)
    simpa [endpointLineGraph, linePoint_one, u, t, v, q] using hlast

private def endpointQuadraticMap (s : ℚ)
    (q : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then q 0 else q 1 + s * q 0 * q 0

private theorem endpointQuadraticMap_computable (s : ℚ) :
    Computable (endpointQuadraticMap s) := by
  have hread (j : Fin 2) :
      Computable (fun q : Fin 2 → ℚ => q j) :=
    Computable.fin_app.comp Computable.id (Computable.const j)
  have hproduct : Computable (fun q : Fin 2 → ℚ => s * q 0) :=
    Computable₂.comp computable₂_ratMul (Computable.const s) (hread 0)
  have hsquare : Computable
      (fun q : Fin 2 → ℚ => s * q 0 * q 0) :=
    Computable₂.comp computable₂_ratMul hproduct (hread 0)
  have hcoord (j : Fin 2) :
      Computable (fun q : Fin 2 → ℚ => endpointQuadraticMap s q j) := by
    fin_cases j
    · simpa [endpointQuadraticMap] using hread 0
    · simpa [endpointQuadraticMap] using
        (Computable₂.comp computable₂_ratAdd (hread 1) hsquare)
  exact computable_rational_coordinates (endpointQuadraticMap s) hcoord

private theorem endpointQuadraticMap_error
    (a : ℝ) (s : ℚ) (hs : |(s : ℝ)| ≤ 1)
    (z y : PlanePoint)
    (hz : z 0 = a) (hy : y 0 = a)
    (hyone : y 1 = z 1 + (s : ℝ) * a ^ 2) :
    ∃ K : ℕ, ∀ (r : ℕ) (j : Fin 2),
      |((endpointQuadraticMap s (realDyadicGrid z r) j : ℚ) : ℝ) -
        y j| ≤ (K : ℝ) * dyadicRadius r := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * |a| + 4)
  refine ⟨K, ?_⟩
  intro r j
  let q : Fin 2 → ℚ := realDyadicGrid z r
  let u : ℝ := (q 0 : ℝ)
  let v : ℝ := (q 1 : ℝ)
  have hu : |u - a| ≤ dyadicRadius r := by
    simpa only [u, q, realDyadicGrid, hz] using
      (endpointDyadicFloor_error a r)
  have hv : |v - z 1| ≤ dyadicRadius r := by
    simpa only [v, q, realDyadicGrid] using
      (endpointDyadicFloor_error (z 1) r)
  have hδ : 0 ≤ dyadicRadius r := (dyadicRadius_pos r).le
  have hsmall : dyadicRadius r ≤ 1 := endpointDyadicRadius_le_one r
  have hKbound : 2 * |a| + 2 ≤ (K : ℝ) := by
    have hh : 2 * |a| + 4 < (K : ℝ) := hK
    linarith only [hh]
  fin_cases j
  · have hfirst : |u - a| ≤ (K : ℝ) * dyadicRadius r := by
      calc
        |u - a| ≤ dyadicRadius r := hu
        _ = 1 * dyadicRadius r := by ring
        _ ≤ (K : ℝ) * dyadicRadius r := by
          apply mul_le_mul_of_nonneg_right _ hδ
          linarith only [hKbound, abs_nonneg a]
    simpa [endpointQuadraticMap, hy, u, q] using hfirst
  · have huBound : |u| ≤ |a| + 1 := by
      calc
        |u| = |a + (u - a)| := by
          have heq : a + (u - a) = u := by ring
          rw [heq]
        _ ≤ |a| + |u - a| := abs_add_le _ _
        _ ≤ |a| + 1 := by linarith only [hu, hsmall]
    have hsumBound : |u + a| ≤ 2 * |a| + 1 := by
      calc
        |u + a| = |(u - a) + 2 * a| := by
          have heq : (u - a) + 2 * a = u + a := by ring
          rw [heq]
        _ ≤ |u - a| + |2 * a| := abs_add_le _ _
        _ ≤ 2 * |a| + 1 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith only [hu, hsmall]
    have hsquare :
        |u ^ 2 - a ^ 2| ≤
          dyadicRadius r * (2 * |a| + 1) := by
      have hfactor : u ^ 2 - a ^ 2 = (u - a) * (u + a) := by ring
      calc
        |u ^ 2 - a ^ 2| = |u - a| * |u + a| := by
          rw [hfactor, abs_mul]
        _ ≤ dyadicRadius r * |u + a| :=
          mul_le_mul_of_nonneg_right hu (abs_nonneg _)
        _ ≤ dyadicRadius r * (2 * |a| + 1) :=
          mul_le_mul_of_nonneg_left hsumBound hδ
    have hprod :
        |v + (s : ℝ) * u ^ 2 -
            (z 1 + (s : ℝ) * a ^ 2)| ≤
          |v - z 1| + |(s : ℝ)| * |u ^ 2 - a ^ 2| := by
      have hid :
          v + (s : ℝ) * u ^ 2 -
              (z 1 + (s : ℝ) * a ^ 2) =
            (v - z 1) + (s : ℝ) * (u ^ 2 - a ^ 2) := by ring
      rw [hid]
      calc
        |(v - z 1) + (s : ℝ) * (u ^ 2 - a ^ 2)| ≤
            |v - z 1| + |(s : ℝ) * (u ^ 2 - a ^ 2)| :=
          abs_add_le _ _
        _ = |v - z 1| + |(s : ℝ)| * |u ^ 2 - a ^ 2| := by
          rw [abs_mul]
    have hscale :
        |(s : ℝ)| * |u ^ 2 - a ^ 2| ≤
          dyadicRadius r * (2 * |a| + 1) := by
      calc
        |(s : ℝ)| * |u ^ 2 - a ^ 2| ≤
            1 * |u ^ 2 - a ^ 2| :=
          mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ dyadicRadius r * (2 * |a| + 1) := by
          simpa only [one_mul] using hsquare
    have hbound :
        |v + (s : ℝ) * u ^ 2 -
            (z 1 + (s : ℝ) * a ^ 2)| ≤
            (2 * |a| + 2) * dyadicRadius r := by
      calc
        _ ≤ |v - z 1| + |(s : ℝ)| * |u ^ 2 - a ^ 2| := hprod
        _ ≤ dyadicRadius r + dyadicRadius r * (2 * |a| + 1) :=
          add_le_add hv hscale
        _ = (2 * |a| + 2) * dyadicRadius r := by ring
    have hlast :
        |v + (s : ℝ) * u ^ 2 -
            (z 1 + (s : ℝ) * a ^ 2)| ≤
            (K : ℝ) * dyadicRadius r :=
      hbound.trans
        (mul_le_mul_of_nonneg_right hKbound hδ)
    simpa [endpointQuadraticMap, hyone, v, u, q, pow_two, mul_assoc] using hlast

/-- The finite-precision information in a point on a line is at most
the information in the parameters plus the conditional information in
the abscissa given the parameters, up to logarithmic coding overhead.
Lutz–Stull (2020), Section 3; Stull (2022), Theorem 9. -/
theorem linePoint_precision_upper_conditional (A : Set ℕ) (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) A
        (linePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A (euclideanOne x)
          (lineParameters a b) r r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨K, hgeom⟩ := endpointLineGraph_error a b x
  obtain ⟨cImage, hImage, hupper⟩ :=
    endpointImage_precision_upper A
      (lineTriplePoint a b x) (linePoint a b x)
      endpointLineGraph endpointLineGraph_computable K hgeom
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain 1 2 (by decide) (by decide) A
      (euclideanOne x) (lineParameters a b)
  let C : ℝ := 30 + |cImage| + |cChain|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r
  have hmap := hupper r
  have hchain :
      (precisionComplexityNat (euclideanPresentation 3) A
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) r r : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + cChain := by
    simpa only [lineTriplePoint, Nat.reduceAdd] using (hChain r).1
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hcoefficient : cImage + 18 ≤ C := by
    dsimp only [C]
    have hCI : cImage ≤ |cImage| := le_abs_self _
    have hCC : 0 ≤ |cChain| := abs_nonneg _
    linarith only [hCI, hCC]
  have hconstant : cImage + cChain ≤ C := by
    dsimp only [C]
    have hCI : cImage ≤ |cImage| := le_abs_self _
    have hCC : cChain ≤ |cChain| := le_abs_self _
    linarith only [hCI, hCC]
  have hmul : (cImage + 18) * Real.logb 2 ((r : ℝ) + 2) ≤
      C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hcoefficient hlog
  linarith only [hmap, hchain, hmul, hconstant]

/-- The finite-precision information in a point on a line is at most
the sum of the information in the parameters and the abscissa,
up to logarithmic coding overhead.
Stull (2022), Theorem 9, endpoint argument. -/
theorem linePoint_precision_upper (A : Set ℕ) (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) A
        (linePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) +
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne x) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨K, hgeom⟩ := endpointLineGraph_error a b x
  obtain ⟨cImage, hImage, hupper⟩ :=
    endpointImage_precision_upper A
      (lineTriplePoint a b x) (linePoint a b x)
      endpointLineGraph endpointLineGraph_computable K hgeom
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain 1 2 (by decide) (by decide) A
      (euclideanOne x) (lineParameters a b)
  obtain ⟨cIgnore, hIgnore⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat
      1 2 (by decide) (by decide) A
  let C : ℝ := 30 + |cImage| + |cChain| + (cIgnore : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r
  have hTri :
      lineTriplePoint a b x =
        euclideanAppend (euclideanOne x) (lineParameters a b) := rfl
  have hconditional :
      (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A (euclideanOne x)
          (lineParameters a b) r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne x) (dyadicRadius r) : ℝ) +
            (cIgnore : ℝ) := by
      exact_mod_cast hIgnore (euclideanOne x) (lineParameters a b) r
  have hmap := hupper r
  have hchain :
      (precisionComplexityNat (euclideanPresentation 3) A
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) r r : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + cChain := by
    simpa only [lineTriplePoint, Nat.reduceAdd] using (hChain r).1
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hcoefficient : cImage + 18 ≤ C := by
    dsimp only [C]
    have hCI : cImage ≤ |cImage| := le_abs_self _
    have hCC : 0 ≤ |cChain| := abs_nonneg _
    have hcN : (0 : ℝ) ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
    linarith only [hCI, hCC, hcN]
  have hconstant :
      cImage + cChain + (cIgnore : ℝ) ≤ C := by
    dsimp only [C]
    have hCI : cImage ≤ |cImage| := le_abs_self _
    have hCC : cChain ≤ |cChain| := le_abs_self _
    linarith only [hCI, hCC]
  have hmul : (cImage + 18) * Real.logb 2 ((r : ℝ) + 2) ≤
      C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hcoefficient hlog
  change
    (precisionComplexityNat (euclideanPresentation 2) A
      (linePoint a b x) (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) A
      (lineParameters a b) (dyadicRadius r) : ℝ) +
    (precisionComplexityNat (euclideanPresentation 1) A
      (euclideanOne x) (dyadicRadius r) : ℝ) +
    C * Real.logb 2 ((r : ℝ) + 2) + C
  linarith only [hmap, hchain, hconditional, hmul, hconstant]

private theorem endpointDimension_eq_natRate (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).1 =
      liminf (natRate (fun r : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r))) atTop := by
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞)) atTop =
      liminf (fun r : ℕ =>
        natRate (fun k : ℕ =>
          precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius k)) (r + 1)) atTop := rfl
    _ = liminf (natRate (fun k : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius k))) atTop :=
      liminf_nat_add _ 1

private theorem endpointUpperDimension_eq_natRate (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).2 =
      limsup (natRate (fun r : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r))) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation n) A z).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n) A z
            (dyadicRadius r)) atTop :=
    dimension_along_scales_upper
      (euclideanPresentation n) A z dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  rw [hscales]
  calc
    limsup (fun r : ℕ =>
      normalizedPrecisionComplexity (euclideanPresentation n) A z
        (dyadicRadius r)) atTop =
      limsup (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n) A z
          (dyadicRadius (r + 1))) atTop :=
        (limsup_nat_add _ 1).symm
    _ = limsup (fun r : ℕ =>
        natRate (fun k : ℕ =>
          precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius k)) (r + 1)) atTop := by
      congr 1
      funext r
      rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation n) A z (r + 1) (by omega)]
      have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      simp only [natRate, ENNReal.ofReal_div_of_pos hr,
        ENNReal.ofReal_natCast]
    _ = limsup (natRate (fun k : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius k))) atTop :=
      limsup_nat_add _ 1

private theorem endpointLogDiv_tendsto_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have hh := hleft.mul hright
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem endpointLogOverPrecision_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have hh :
      Tendsto
        (fun r : ℕ =>
          (C / Real.log 2) *
            (Real.log ((r : ℝ) + 2) / (r : ℝ)) +
              c / (r : ℝ))
        atTop (𝓝 ((C / Real.log 2) * 0 + 0)) :=
    (endpointLogDiv_tendsto_zero.const_mul (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at hh
  refine hh.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem endpointLogOverPrecision_succ_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + c) /
          ((r + 1 : ℕ) : ℝ)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hsucc :
      Tendsto (fun r : ℕ => r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hh :
      Tendsto (fun r : ℕ =>
        (C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + c) /
          ((r + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (endpointLogOverPrecision_zero C c).comp hsucc
  simpa using ENNReal.tendsto_ofReal hh

private theorem endpointDimension_le_of_precision
    (n m : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m))
    (C : ℝ)
    (hcost : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation m) A y).1 ≤
      (staticPointDimensions (euclideanPresentation n) A z).1 := by
  have hbound (r : ℕ) :
      (precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) ≤
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
            ((r + 1 : ℕ) : ℝ)) := by
    have hreal := hcost (r + 1)
    have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hdiv :
        (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ) +
          (C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
            ((r + 1 : ℕ) : ℝ) := by
      calc
        _ ≤
            ((precisionComplexityNat (euclideanPresentation n) A z
              (dyadicRadius (r + 1)) : ℝ) +
              C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
              ((r + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hreal hr.le
        _ = _ := by ring
    have hleft :
        ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation m) A y
            (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ)) =
        (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr]
      simp only [ENNReal.ofReal_natCast]
    have hright :
        ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ)) =
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr]
      simp only [ENNReal.ofReal_natCast]
    calc
      _ = ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation m) A y
            (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
        hleft.symm
      _ ≤ ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ) +
            (C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
              ((r + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdiv
      _ ≤ ENNReal.ofReal
            ((precisionComplexityNat (euclideanPresentation n) A z
              (dyadicRadius (r + 1)) : ℝ) / ((r + 1 : ℕ) : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
              ((r + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_add_le
      _ = _ := by rw [hright]
  calc
    (staticPointDimensions (euclideanPresentation m) A y).1 =
        liminf (fun r : ℕ =>
          (precisionComplexityNat (euclideanPresentation m) A y
            (dyadicRadius (r + 1)) : ℝ≥0∞) /
              ((r + 1 : ℕ) : ℝ≥0∞)) atTop :=
      staticPointDimension_dyadic_succ_liminf m A y
    _ ≤ liminf (fun r : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
            ((r + 1 : ℕ) : ℝ))) atTop := by
      exact liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun r : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞)) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero
        (endpointLogOverPrecision_succ_zero C C) _
    _ = (staticPointDimensions (euclideanPresentation n) A z).1 :=
      (staticPointDimension_dyadic_succ_liminf n A z).symm

/-- An eventual upper complexity rate s for the abscissa, together
with parameter lower dimension d, gives line-point lower dimension
at most d+s. Stull (2022), Theorem 9, endpoint upper bound. -/
theorem linePoint_dimension_upper_of_rate (a b d s x : ℝ)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hd : 0 ≤ d)
    (hx : ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤ (s + ζ) * r) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 ≤ ENNReal.ofReal (d + s) := by
  obtain ⟨C, hC, hupper⟩ := linePoint_precision_upper ∅ a b x
  let fP : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r)
  let fp : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅
      (lineParameters a b) (dyadicRadius r)
  have hfrequent (u : ℝ) (hu : d + s < u) :
      ∃ᶠ r : ℕ in atTop, (fP r : ℝ) ≤ u * (r : ℝ) := by
    let ζ : ℝ := (u - (d + s)) / 4
    have hζ : 0 < ζ := by dsimp [ζ]; linarith only [hu]
    have ht : d < d + ζ := by linarith only [hζ]
    have hlim :
        liminf (natRate fp) atTop < ENNReal.ofReal (d + ζ) := by
      rw [← endpointDimension_eq_natRate 2 ∅ (lineParameters a b)]
      rw [hDim]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).2 ht
    have hf :
        ∃ᶠ r : ℕ in atTop, (fp r : ℝ) < (d + ζ) * (r : ℝ) :=
      frequently_real_lt_of_liminf_natRate_lt fp (d + ζ) hlim
    obtain ⟨R, hR⟩ := hx ζ hζ
    have hxevent :
        ∀ᶠ r : ℕ in atTop,
          (precisionComplexityNat (euclideanPresentation 1) ∅
            (euclideanOne x) (dyadicRadius r) : ℝ) ≤ (s + ζ) * r := by
      filter_upwards [eventually_ge_atTop R] with r hr
      exact hR r hr
    have hlogevent :
        ∀ᶠ r : ℕ in atTop,
          C * Real.logb 2 ((r : ℝ) + 2) + C ≤ ζ * (r : ℝ) := by
      have hev :
          ∀ᶠ r : ℕ in atTop,
            (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < ζ :=
        (endpointLogOverPrecision_zero C C).eventually (gt_mem_nhds hζ)
      filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with r hr hpos
      have hrpos : (0 : ℝ) < (r : ℝ) := by
        have hnat : 0 < r := by omega
        exact_mod_cast hnat
      exact (div_le_iff₀ hrpos).mp hr.le
    have hgap : d + s + 3 * ζ < u := by
      dsimp [ζ]
      linarith only [hu]
    exact
      (hf.and_eventually (hxevent.and hlogevent)).mono
        (fun r h => by
          have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hgapmul :
              (d + s + 3 * ζ) * (r : ℝ) ≤ u * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hgap.le hrnonneg
          have hupp := hupper r
          dsimp only [fP, fp] at h ⊢
          linarith only [h.1, h.2.1, h.2.2, hupp, hgapmul])
  have hlim := liminf_natRate_le_of_frequently_linear_slack
    fP (d + s) 0 (by
      intro u hu
      simpa only [add_zero] using hfrequent u hu)
  rw [← endpointDimension_eq_natRate 2 ∅ (linePoint a b x)] at hlim
  exact hlim

/-- Arbitrarily small eventual linear lower slacks imply a lower
dimension bound by the target rate. Stull (2022), Theorem 9,
conversion of Kolmogorov complexity rates to point dimension. -/
private theorem endpointDimension_ge_of_rate
    (A : Set ℕ) (y : RealPoint) (s : ℝ)
    (hlow : ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (s - ζ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A y
          (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) A y).1 := by
  by_contra hnot
  have hlt :
      (staticPointDimensions (euclideanPresentation 1) A y).1 <
        ENNReal.ofReal s := lt_of_not_ge hnot
  obtain ⟨t, ht0, hbelow, habove⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hlt
  have ht : t < s :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp habove
  let ζ : ℝ := (s - t) / 2
  have hζ : 0 < ζ := by dsimp [ζ]; linarith only [ht]
  have htζ : t < s - ζ := by dsimp [ζ]; linarith only [ht]
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 1) A y
      (dyadicRadius r)
  have hlim :
      liminf (natRate f) atTop < ENNReal.ofReal t := by
    rw [← endpointDimension_eq_natRate 1 A y]
    exact hbelow
  have hf :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) < t * (r : ℝ) :=
    frequently_real_lt_of_liminf_natRate_lt f t hlim
  obtain ⟨R, hR⟩ := hlow ζ hζ
  have hevent :
      ∀ᶠ r : ℕ in atTop,
        (s - ζ) * (r : ℝ) ≤ (f r : ℝ) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact hR r hr
  obtain ⟨r, ⟨hrlow, hrhigh, hrpos⟩⟩ :=
    (hf.and_eventually
      (hevent.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hr : 0 < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  have hmul : t * (r : ℝ) < (s - ζ) * (r : ℝ) :=
    mul_lt_mul_of_pos_right htζ hr
  linarith only [hrlow, hrhigh, hmul]

/-- The point (a,a²+b) has the same lower effective dimension
as the line parameters (a,b). This is the slope/intercept shear
in the zero endpoint of Stull (2022), Theorem 9. -/
theorem lowDimension_lineSpectrum_zero (a b d : ℝ)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b a)).1 = ENNReal.ofReal d := by
  have hforward :
      (linePoint a b a) 1 =
        (lineParameters a b) 1 + ((1 : ℚ) : ℝ) * a ^ 2 := by
    simp [linePoint_one, lineParameters_one]
    ring
  obtain ⟨Kplus, hgeomPlus⟩ :=
    endpointQuadraticMap_error a (1 : ℚ) (by norm_num)
      (lineParameters a b) (linePoint a b a)
      (lineParameters_zero a b) (linePoint_zero a b a)
      hforward
  obtain ⟨cPlus, _, hplus⟩ :=
    endpointImage_precision_upper ∅
      (lineParameters a b) (linePoint a b a)
      (endpointQuadraticMap 1) (endpointQuadraticMap_computable 1)
      Kplus hgeomPlus
  have hlePlus :=
    endpointDimension_le_of_precision 2 2 ∅
      (lineParameters a b) (linePoint a b a) cPlus hplus
  have hbackward :
      (lineParameters a b) 1 =
        (linePoint a b a) 1 + ((-1 : ℚ) : ℝ) * a ^ 2 := by
    simp [linePoint_one, lineParameters_one]
    ring
  obtain ⟨Kminus, hgeomMinus⟩ :=
    endpointQuadraticMap_error a (-1 : ℚ) (by norm_num)
      (linePoint a b a) (lineParameters a b)
      (linePoint_zero a b a) (lineParameters_zero a b)
      hbackward
  obtain ⟨cMinus, _, hminus⟩ :=
    endpointImage_precision_upper ∅
      (linePoint a b a) (lineParameters a b)
      (endpointQuadraticMap (-1)) (endpointQuadraticMap_computable (-1))
      Kminus hgeomMinus
  have hleMinus :=
    endpointDimension_le_of_precision 2 2 ∅
      (linePoint a b a) (lineParameters a b) cMinus hminus
  rw [hDim] at hlePlus hleMinus
  exact le_antisymm hlePlus hleMinus

/-- Above the parameter dimension, matching a relative lower
abscissa rate with a plain upper abscissa rate gives exactly
the desired line-point dimension.
Stull (2022), Theorem 9, branch d ≤ s. -/
theorem lowDimension_lineSpectrum_above_parameters_of_rates
    (a b d s x : ℝ)
    (hd : 0 ≤ d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : d ≤ s ∧ s ≤ 1)
    (hlow : ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (s - ζ) * r ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne x)
          (dyadicRadius r) : ℝ))
    (hup : ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤ (s + ζ) * r) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 = ENNReal.ofReal (d + s) := by
  have hsnonneg : 0 ≤ s := hd.1.trans hs.1
  have hrel :
      ENNReal.ofReal s ≤
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne x)).1 :=
    endpointDimension_ge_of_rate
      (lineParameterOracle ∅ a b) (euclideanOne x)
      s hlow
  have hrelD :
      ENNReal.ofReal d ≤
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne x)).1 :=
    (ENNReal.ofReal_le_ofReal hs.1).trans hrel
  have hlowPoint := linePoint_dimension_lower ∅ a b x
  rw [hDim, min_eq_left hrelD] at hlowPoint
  have hsum :
      ENNReal.ofReal (d + s) =
        ENNReal.ofReal s + ENNReal.ofReal d := by
    rw [add_comm d s, ENNReal.ofReal_add hsnonneg hd.1]
  have hpointLower :
      ENNReal.ofReal (d + s) ≤
        (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b x)).1 := by
    calc
      ENNReal.ofReal (d + s) =
          ENNReal.ofReal s + ENNReal.ofReal d := hsum
      _ ≤ (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne x)).1 +
          ENNReal.ofReal d :=
        add_le_add hrel le_rfl
      _ ≤ (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b x)).1 := hlowPoint
  have hpointUpper :=
    linePoint_dimension_upper_of_rate a b d s x
      hDim hd.1 hup
  exact le_antisymm hpointUpper hpointLower

private theorem endpointRelativeRandom_lower_rate
    (B : Set ℕ) (y : RealPoint)
    (hy : IsRelativePrefixRandom B y) :
    ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (1 - ζ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B y
          (dyadicRadius r) : ℝ) := by
  rcases hy with ⟨_, _, C, _, hlower⟩
  intro ζ hζ
  have hev :
      ∀ᶠ r : ℕ in atTop,
        (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < ζ :=
    (endpointLogOverPrecision_zero C C).eventually (gt_mem_nhds hζ)
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨R, ?_⟩
  intro r hr
  obtain ⟨hsmall, hrposNat⟩ := hR r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  have hcost :
      C * Real.logb 2 ((r : ℝ) + 2) + C ≤ ζ * (r : ℝ) :=
    (div_le_iff₀ hrpos).mp hsmall.le
  linarith only [hlower r, hcost]

private theorem endpointUnitInterval_upper_rate
    (A : Set ℕ) (y : RealPoint)
    (hy0 : 0 ≤ y 0) (hy1 : y 0 < 1) :
    ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 1) A y
        (dyadicRadius r) : ℝ) ≤ (1 + ζ) * (r : ℝ) := by
  have hyEq : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  have hdim :
      (staticPointDimensions (euclideanPresentation 1) A y).2 ≤
        (1 : ℝ≥0∞) := by
    calc
      (staticPointDimensions (euclideanPresentation 1) A y).2 =
          (staticPointDimensions (euclideanPresentation 1) A
            (euclideanOne (y 0))).2 := by rw [hyEq]
      _ = (staticPointDimensions realPresentation A (y 0)).2 :=
        congrArg Prod.snd (staticPointDimensions_real_euclideanOne A (y 0))
      _ ≤ (1 : ℝ≥0∞) :=
        real_point_dimension_upper_le_one A (y 0) ⟨hy0, hy1.le⟩
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 1) A y
      (dyadicRadius r)
  have hlim :
      limsup (natRate f) atTop ≤ (1 : ℝ≥0∞) := by
    rw [← endpointUpperDimension_eq_natRate 1 A y]
    exact hdim
  intro ζ hζ
  have hone :
      (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ζ) := by
    have hreal : (1 : ℝ) < 1 + ζ := by
      linarith only [hζ]
    have hh : ENNReal.ofReal (1 : ℝ) <
        ENNReal.ofReal (1 + ζ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1)).2 hreal
    simpa only [ENNReal.ofReal_one] using hh
  have hev :
      ∀ᶠ r : ℕ in atTop, (f r : ℝ) < (1 + ζ) * (r : ℝ) :=
    eventually_real_lt_of_limsup_natRate_lt f (1 + ζ)
      (hlim.trans_lt hone)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  exact ⟨R, fun r hr => (hR r hr).le⟩

/-- The full-randomness endpoint of the line-dimension spectrum:
a relatively prefix-random abscissa produces a point of dimension
d+1 on any line whose parameter dimension is d in [0,1].
Stull (2022), Theorem 9, case s = 1. -/
theorem lowDimension_lineSpectrum_fullRandom (a b d : ℝ)
    (hd : 0 ≤ d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (d + 1) := by
  let B : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨y, hy⟩ := exists_isRelativePrefixRandom B
  have hy0 : 0 ≤ y 0 := hy.1
  have hy1 : y 0 < 1 := hy.2.1
  have hyEq : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  have hrelative :
      ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (1 - ζ) * r ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b) (euclideanOne (y 0))
            (dyadicRadius r) : ℝ) := by
    simpa only [B, hyEq] using
      (endpointRelativeRandom_lower_rate B y hy)
  have hplain :
      ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne (y 0)) (dyadicRadius r) : ℝ) ≤
            (1 + ζ) * r := by
    simpa only [hyEq] using
      (endpointUnitInterval_upper_rate ∅ y hy0 hy1)
  refine ⟨y 0, ?_⟩
  exact lowDimension_lineSpectrum_above_parameters_of_rates
    a b d 1 (y 0) hd hDim ⟨hd.2, le_rfl⟩ hrelative hplain

end Kolmogorov.PointToSet
