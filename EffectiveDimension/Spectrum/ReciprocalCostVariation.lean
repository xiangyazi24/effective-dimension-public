/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import EffectiveDimension.Spectrum.ReciprocalBlocks
import EffectiveDimension.Line.LineEnumerationBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Precision information of reciprocal continuations

Finite-grid coding compares reciprocal continuations at nearby
copy lengths, and compares line points with nearby abscissas.
Stull (2022), Lemmas 15 and 20(2).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem reciprocalMetricFloor_offset
    (z : ℝ) (q : ℚ) (M : ℝ) (r N : ℕ)
    (hN : M + 2 ≤ (N : ℝ))
    (hnear : dist (q : ℝ) z ≤ M * dyadicRadius r) :
    ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
      ⌊z * (2 : ℝ) ^ r⌋ =
        ⌊(q : ℝ) * (2 : ℝ) ^ r⌋ + e := by
  let P : ℝ := (2 : ℝ) ^ r
  have hP : 0 < P := by dsimp [P]; positivity
  have hrad : dyadicRadius r * P = 1 := by
    dsimp [dyadicRadius, P]
    simp [inv_pow]
  have hscaled :
      |(q : ℝ) * P - z * P| ≤ M := by
    have hnear' :
        |(q : ℝ) - z| ≤ M * dyadicRadius r := by
      simpa only [Real.dist_eq] using hnear
    have hmult := mul_le_mul_of_nonneg_right hnear' hP.le
    have habs :
        |(q : ℝ) * P - z * P| = |(q : ℝ) - z| * P := by
      rw [← sub_mul, abs_mul, abs_of_pos hP]
    calc
      |(q : ℝ) * P - z * P| = |(q : ℝ) - z| * P := habs
      _ ≤ (M * dyadicRadius r) * P := hmult
      _ = M := by rw [mul_assoc, hrad, mul_one]
  let a : ℤ := ⌊z * P⌋
  let b : ℤ := ⌊(q : ℝ) * P⌋
  have ha0 : (a : ℝ) ≤ z * P := by dsimp [a]; exact Int.floor_le _
  have ha1 : z * P < (a : ℝ) + 1 := by
    dsimp [a]; exact Int.lt_floor_add_one _
  have hb0 : (b : ℝ) ≤ (q : ℝ) * P := by
    dsimp [b]; exact Int.floor_le _
  have hb1 : (q : ℝ) * P < (b : ℝ) + 1 := by
    dsimp [b]; exact Int.lt_floor_add_one _
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hscaled
  have hUpperReal : (a : ℝ) - (b : ℝ) < (N : ℝ) := by
    linarith only [hN, hlow, ha0, hb1]
  have hLowerReal : -(N : ℝ) < (a : ℝ) - (b : ℝ) := by
    linarith only [hN, hhigh, ha1, hb0]
  have hUpperInt : a - b ≤ (N : ℤ) := by
    have h : a - b < (N : ℤ) := by exact_mod_cast hUpperReal
    omega
  have hLowerInt : -(N : ℤ) ≤ a - b := by
    have h : -(N : ℤ) < a - b := by exact_mod_cast hLowerReal
    omega
  refine ⟨a - b, hLowerInt, hUpperInt, ?_⟩
  change a = b + (a - b)
  omega

private noncomputable def reciprocalMetricAdviceBound (d N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin (2 * N + 1))).sup
    (fun v => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((v j).val : ℚ) - (N : ℚ)))) + 1

private theorem reciprocalMetricGrid_code
    (d : ℕ) (z : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℚ) (M : ℝ) (r N : ℕ)
    (hN : M + 2 ≤ (N : ℝ))
    (hnear : dist (rationalEuclideanPoint q) z ≤
      M * dyadicRadius r) :
    ∃ a : ℕ, a < reciprocalMetricAdviceBound d N ∧
      rationalConditionalNearbyCode d
        (rationalEuclideanVectorCode d q) r a =
      rationalEuclideanVectorCode d (realDyadicGrid z r) := by
  classical
  have hcoord (j : Fin d) :
      dist (q j : ℝ) (z j) ≤ M * dyadicRadius r := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) z j
    simpa only [rationalEuclideanPoint_apply] using h.trans hnear
  have hex (j : Fin d) :
      ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
        ⌊(z j) * (2 : ℝ) ^ r⌋ =
          ⌊(q j : ℝ) * (2 : ℝ) ^ r⌋ + e :=
    reciprocalMetricFloor_offset (z j) (q j) M r N hN (hcoord j)
  choose e hlo hhi heq using hex
  let v : Fin d → Fin (2 * N + 1) := fun j =>
    ⟨(e j + (N : ℤ)).toNat, by
      have hnonneg : 0 ≤ e j + (N : ℤ) := by
        have := hlo j
        omega
      have hcast : (((e j + (N : ℤ)).toNat : ℤ)) =
          e j + (N : ℤ) := Int.toNat_of_nonneg hnonneg
      have hbound : e j + (N : ℤ) < ((2 * N + 1 : ℕ) : ℤ) := by
        have := hhi j
        omega
      omega⟩
  let a : ℕ := decodeBits (rationalEuclideanVectorCode d
    (fun j => ((v j).val : ℚ) - (N : ℚ)))
  have ha : a < reciprocalMetricAdviceBound d N := by
    change a <
      (Finset.univ : Finset (Fin d → Fin (2 * N + 1))).sup
        (fun v' => decodeBits (rationalEuclideanVectorCode d
          (fun j => ((v' j).val : ℚ) - (N : ℚ)))) + 1
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f := fun v' : Fin d → Fin (2 * N + 1) =>
        decodeBits (rationalEuclideanVectorCode d
          (fun j => ((v' j).val : ℚ) - (N : ℚ))))
      (Finset.mem_univ v))
  have hdecode :
      rationalEuclideanVectorDecode d (natBits a) =
        (fun j => ((v j).val : ℚ) - (N : ℚ)) := by
    have hbits : natBits a = rationalEuclideanVectorCode d
        (fun j => ((v j).val : ℚ) - (N : ℚ)) := by
      simp [a, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [hbits]
    exact rationalEuclideanVectorDecode_code d _
  refine ⟨a, ha, ?_⟩
  change
    rationalEuclideanVectorCode d
      (fun j =>
        rationalEuclideanVectorDecode d
          (rationalCoarseGridCode d
            (rationalEuclideanVectorCode d q) r) j +
          rationalEuclideanVectorDecode d (natBits a) j *
            ((2 : ℚ) ^ (r + 0))⁻¹) =
      rationalEuclideanVectorCode d (realDyadicGrid z r)
  rw [rationalCoarseGridCode_vector,
    rationalEuclideanVectorDecode_code, hdecode]
  congr 1
  funext j
  have hvj : ((v j).val : ℚ) - (N : ℚ) = (e j : ℚ) := by
    have hj : (((v j).val : ℤ)) = e j + (N : ℤ) := by
      change (((e j + (N : ℤ)).toNat : ℤ)) = e j + (N : ℤ)
      exact Int.toNat_of_nonneg (by
        have := hlo j
        omega)
    have hdiff : (((v j).val : ℤ) - (N : ℤ)) = e j := by omega
    exact_mod_cast hdiff
  have heqj :
      realDyadicGrid z r j =
        (((⌊(q j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
          (2 : ℚ) ^ r) := by
    change
      ((⌊(z j) * (2 : ℝ) ^ r⌋ : ℤ) : ℚ) / (2 : ℚ) ^ r =
        (((⌊(q j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
          (2 : ℚ) ^ r)
    rw [heq j]
  change rationalDyadicGrid q r j +
      (((v j).val : ℚ) - (N : ℚ)) *
        ((2 : ℚ) ^ (r + 0))⁻¹ = realDyadicGrid z r j
  rw [add_zero, hvj, heqj]
  have hfloor : ⌊(q j : ℝ) * (2 : ℝ) ^ r⌋ =
      ⌊q j * (2 : ℚ) ^ r⌋ := by norm_cast
  rw [hfloor]
  simp only [rationalDyadicGrid, rationalDyadicFloor]
  push_cast
  ring


/-- The incidence map along a line scales the Euclidean distance
between abscissas by the norm of the direction vector.
Stull (2022), Lemma 15, line geometry. -/
theorem reciprocalLinePoint_distance (a b x y : ℝ) :
    dist (linePoint a b x) (linePoint a b y) =
      Real.sqrt (1 + a ^ 2) * |x - y| := by
  have hdistSq :
      dist (linePoint a b x) (linePoint a b y) ^ 2 =
        (1 + a ^ 2) * (x - y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, linePoint_zero, linePoint_one, sq_abs]
    ring
  have hpos : 0 ≤ 1 + a ^ 2 := by positivity
  calc
    dist (linePoint a b x) (linePoint a b y) =
        Real.sqrt (dist (linePoint a b x) (linePoint a b y) ^ 2) := by
          rw [Real.sqrt_sq dist_nonneg]
    _ = Real.sqrt ((1 + a ^ 2) * (x - y) ^ 2) := by rw [hdistSq]
    _ = Real.sqrt (1 + a ^ 2) * Real.sqrt ((x - y) ^ 2) := by
          rw [Real.sqrt_mul hpos]
    _ = Real.sqrt (1 + a ^ 2) * |x - y| := by
          rw [Real.sqrt_sq_eq_abs]

private noncomputable def reciprocalNearbyCode
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalConditionalNearbyCode 2
    (rationalEuclideanVectorCode 2
      (rationalEuclideanVectorDecode 2 z.1.1.1))
    (z.1.2 + dyadicGridShift 2) z.2

private theorem reciprocalNearbyCode_computable :
    Computable reciprocalNearbyCode := by
  have htop :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hpair :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.1) := by
    have h :=
      (Computable.fst :
        Computable (@Prod.fst (BitString × BitString) ℕ)).comp htop
    exact h
  have hword :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.1.1) := by
    have h :=
      (Computable.fst :
        Computable (@Prod.fst BitString BitString)).comp hpair
    exact h
  have hr :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.2) := by
    have h :=
      (Computable.snd :
        Computable (@Prod.snd (BitString × BitString) ℕ)).comp htop
    exact h
  have hscale :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.2 + dyadicGridShift 2) := by
    have h := Primrec.nat_add.to_comp.comp hr
      (Computable.const (dyadicGridShift 2))
    exact h
  have ha :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.2) := Computable.snd
  have hcanonical :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 z.1.1.1)) :=
    (rationalEuclideanVectorCode_computable 2).comp
      ((rationalEuclideanVectorDecode_computable 2).comp hword)
  have hargs :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        ((rationalEuclideanVectorCode 2
            (rationalEuclideanVectorDecode 2 z.1.1.1),
          z.1.2 + dyadicGridShift 2), z.2)) := by
    have h := (hcanonical.pair hscale).pair ha
    exact h
  have h := (rationalConditionalNearbyCode_computable 2).comp hargs
  exact h

private theorem reciprocalLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem reciprocalLog_mono (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hc : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith only [hc]

/-- A line-point perturbation smaller than one dyadic cell
can be reconstructed uniformly from every code of the nearby
point with a constant amount of finite grid advice.
Stull (2022), Lemma 15, precision stability. -/
theorem reciprocalLinePoint_nearby_complexity
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y : ℝ) (r : ℕ),
        |x - y| ≤ dyadicRadius r →
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b y) (dyadicRadius r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let S : ℝ := Real.sqrt (1 + a ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let M : ℝ := (S + 1) * (2 : ℝ) ^ (dyadicGridShift 2)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  have hN' : M + 2 ≤ (N : ℝ) := hN.le
  let k : ℕ := reciprocalMetricAdviceBound 2 N
  obtain ⟨C0, hC0, hCoding⟩ :=
    precisionComplexityNat_le_of_reconstruction
      ∅ 2 2 reciprocalNearbyCode
      reciprocalNearbyCode_computable k
  let C : ℝ := 4 * C0 + 4
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x y r hxy
  let p : PlanePoint := linePoint a b y
  let z : PlanePoint := linePoint a b x
  let t : ℕ := r + dyadicGridShift 2
  have hDist :
      dist p z ≤ S * dyadicRadius r := by
    rw [dist_comm, reciprocalLinePoint_distance]
    dsimp only [S]
    exact mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)
  have hRadProd :
      dyadicRadius (r + dyadicGridShift 2) =
        dyadicRadius r * dyadicRadius (dyadicGridShift 2) := by
    simp only [dyadicRadius, pow_add]
  have hRadCancel :
      (2 : ℝ) ^ (dyadicGridShift 2) *
        dyadicRadius (dyadicGridShift 2) = 1 := by
    change (2 : ℝ) ^ (dyadicGridShift 2) *
      ((2 : ℝ)⁻¹) ^ (dyadicGridShift 2) = 1
    rw [← mul_pow]
    norm_num
  have hRad :
      dyadicRadius r =
        (2 : ℝ) ^ (dyadicGridShift 2) * dyadicRadius t := by
    calc
      dyadicRadius r =
          dyadicRadius r *
            ((2 : ℝ) ^ (dyadicGridShift 2) *
              dyadicRadius (dyadicGridShift 2)) := by
                rw [hRadCancel, mul_one]
      _ = (2 : ℝ) ^ (dyadicGridShift 2) *
            (dyadicRadius r * dyadicRadius (dyadicGridShift 2)) := by ring
      _ = (2 : ℝ) ^ (dyadicGridShift 2) * dyadicRadius t := by
            rw [← hRadProd]
  have hReconstruct :
      ∀ i : ℕ,
        dist ((euclideanPresentation 2).ι i) p <
          dyadicRadius r →
        ∃ h < k, ∃ q : Fin 2 → ℚ,
          reciprocalNearbyCode
            (((natBits (euclideanCanonicalIndex 2 i), []), r), h) =
              rationalEuclideanVectorCode 2 q ∧
          dist (rationalEuclideanPoint q) z < dyadicRadius r := by
    intro i hi
    let q0 : Fin 2 → ℚ :=
      rationalEuclideanVectorDecode 2
        (natBits (euclideanCanonicalIndex 2 i))
    have hcenter :
        rationalEuclideanPoint q0 =
          (euclideanPresentation 2).ι i := by
      calc
        rationalEuclideanPoint q0 =
            (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i) := by
              rw [euclideanPresentation_center_rationalVector]
              have hm :
                  decodeBits (natBits (euclideanCanonicalIndex 2 i)) =
                    euclideanCanonicalIndex 2 i :=
                decodeBits_natBits _
              simp only [q0, rationalEuclideanVectorDecode, hm]
              rfl
        _ = (euclideanPresentation 2).ι i :=
          euclideanCanonicalIndex_center 2 i
    have hnear :
        dist (rationalEuclideanPoint q0) z ≤
          M * dyadicRadius t := by
      have hsource :
          dist (rationalEuclideanPoint q0) p ≤ dyadicRadius r := by
        rw [hcenter]
        exact hi.le
      have htriangle := dist_triangle (rationalEuclideanPoint q0) p z
      have hbase :
          dist (rationalEuclideanPoint q0) z ≤
            (S + 1) * dyadicRadius r := by
        nlinarith only [htriangle, hsource, hDist]
      calc
        dist (rationalEuclideanPoint q0) z ≤
            (S + 1) * dyadicRadius r := hbase
        _ = M * dyadicRadius t := by
          rw [hRad]
          dsimp only [M]
          ring
    obtain ⟨h, hh, hCode⟩ :=
      reciprocalMetricGrid_code 2 z q0 M t N hN' hnear
    refine ⟨h, hh, realDyadicGrid z t, ?_, ?_⟩
    · change rationalConditionalNearbyCode 2
        (rationalEuclideanVectorCode 2 q0) t h =
          rationalEuclideanVectorCode 2 (realDyadicGrid z t)
      exact hCode
    · have hz :=
        (realDyadicGrid_mem_ball z r)
      exact Metric.mem_ball.mp hz
  have hRaw :=
    hCoding p z [] r r r hReconstruct
  have hTwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    reciprocalLog_nonneg r
  have hCore :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        z (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius r) : ℝ) +
        C0 * Real.logb 2 ((r : ℝ) + 2) + 2 * C0 := by
    simp only [List.length_nil, Nat.cast_zero, zero_add, hTwo,
      mul_one] at hRaw
    linarith only [hRaw]
  have hCoeff : C0 ≤ C := by
    dsimp only [C]
    linarith only [hC0]
  have hConst : 2 * C0 ≤ C := by
    dsimp only [C]
    linarith only [hC0]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLog
  change
    (precisionComplexityNat (euclideanPresentation 2) ∅
      z (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) ∅
      p (dyadicRadius r) : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C
  linarith only [hCore, hScaled, hConst]

/-- Changing only digits after H changes r-precision
information by at most logarithmic overhead for r≤H.
Stull (2022), Lemma 15, extension stability. -/
theorem reciprocalContinuation_tail_stability
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x x' : ℝ) (H r : ℕ),
        r ≤ H → |x - x'| ≤ dyadicRadius H →
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x') (dyadicRadius r) : ℝ)| ≤
          C * Real.logb 2 ((H : ℝ) + 2) + C := by
  obtain ⟨C, hC, hBound⟩ :=
    reciprocalLinePoint_nearby_complexity a b
  refine ⟨C, hC, ?_⟩
  intro x x' H r hrH hnear
  have hRadius : dyadicRadius H ≤ dyadicRadius r :=
    dyadicRadius_antitone hrH
  have hDistance : |x - x'| ≤ dyadicRadius r :=
    hnear.trans hRadius
  have hSymmetric : |x' - x| ≤ dyadicRadius r := by
    simpa only [abs_sub_comm] using hDistance
  have hFirst := hBound x x' r hDistance
  have hSecond := hBound x' x r hSymmetric
  have hLog : Real.logb 2 ((r : ℝ) + 2) ≤
      Real.logb 2 ((H : ℝ) + 2) :=
    reciprocalLog_mono r H hrH
  have hScaled := mul_le_mul_of_nonneg_left hLog hC
  apply abs_le.mpr
  constructor <;> linarith only [hFirst, hSecond, hScaled]


/-- A longer reciprocal binary prefix consists of the shorter prefix
followed by exactly the newly revealed binary digits.
Stull (2022), Lemma 20(2), finite-word information. -/
theorem reciprocalPrefix_extension
    (β : ℝ) (n n' : ℕ) (hn : n ≤ n') :
    ∃ extra : BitString,
      extra.length = n' - n ∧
      binaryPrefix (signedBinaryBit β) n' =
        binaryPrefix (signedBinaryBit β) n ++ extra := by
  let full : BitString := binaryPrefix (signedBinaryBit β) n'
  let extra : BitString := full.drop n
  have hlen : extra.length = n' - n := by
    dsimp only [extra]
    rw [List.length_drop, binaryPrefix_length]
  have htake :
      full.take n = binaryPrefix (signedBinaryBit β) n := by
    dsimp only [full, binaryPrefix]
    rw [← List.map_take, List.take_range, Nat.min_eq_left hn]
  have hsplit : full.take n ++ full.drop n = full :=
    List.take_append_drop n full
  refine ⟨extra, hlen, ?_⟩
  dsimp only [extra, full] at *
  rw [← htake]
  exact hsplit.symm



/-- Two uniform finite-advice reconstructions in opposite directions
give an absolute precision-complexity difference bounded by their
literal additional bits and logarithmic scale metadata.
Stull (2022), Lemma 20(2), information-transfer principle. -/
theorem reciprocalPrecisionCost_variation_of_reconstruction
    (F G : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) (hG : Computable G)
    (k : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p q : PlanePoint) (wF wG : BitString)
        (nF nG r t : ℕ),
        wF.length ≤ t → wG.length ≤ t → t ≤ r →
        Real.logb 2 ((nF : ℝ) + 2) ≤
          D * Real.logb 2 ((r : ℝ) + 2) →
        Real.logb 2 ((nG : ℝ) + 2) ≤
          D * Real.logb 2 ((r : ℝ) + 2) →
        (∀ i : ℕ,
          dist ((euclideanPresentation 2).ι i) p < dyadicRadius r →
          ∃ a < k, ∃ v : Fin 2 → ℚ,
            F (((natBits (euclideanCanonicalIndex 2 i), wF), nF), a) =
              rationalEuclideanVectorCode 2 v ∧
            dist (rationalEuclideanPoint v) q < dyadicRadius r) →
        (∀ i : ℕ,
          dist ((euclideanPresentation 2).ι i) q < dyadicRadius r →
          ∃ a < k, ∃ v : Fin 2 → ℚ,
            G (((natBits (euclideanCanonicalIndex 2 i), wG), nG), a) =
              rationalEuclideanVectorCode 2 v ∧
            dist (rationalEuclideanPoint v) p < dyadicRadius r) →
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            q (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ)| ≤
          (t : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨CF, hCF, hCodingF⟩ :=
    precisionComplexityNat_le_of_reconstruction ∅ 2 2 F hF k
  obtain ⟨CG, hCG, hCodingG⟩ :=
    precisionComplexityNat_le_of_reconstruction ∅ 2 2 G hG k
  let C : ℝ := 4 + (CF + CG) * (D + 2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCoeffF : CF + CF * D ≤ C := by
    dsimp only [C]
    nlinarith only [hCF, hCG, hD,
      mul_nonneg hCG (add_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))]
  have hCoeffG : CG + CG * D ≤ C := by
    dsimp only [C]
    nlinarith only [hCF, hCG, hD,
      mul_nonneg hCF (add_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))]
  have hConstF : CF ≤ C := by
    have hsum : 0 ≤ CF + CG := add_nonneg hCF hCG
    have hprod : 0 ≤ (CF + CG) * (D + 1) :=
      mul_nonneg hsum (by linarith only [hD])
    dsimp only [C]
    nlinarith only [hprod, hCG]
  have hConstG : CG ≤ C := by
    have hsum : 0 ≤ CF + CG := add_nonneg hCF hCG
    have hprod : 0 ≤ (CF + CG) * (D + 1) :=
      mul_nonneg hsum (by linarith only [hD])
    dsimp only [C]
    nlinarith only [hprod, hCF]
  refine ⟨C, hC, ?_⟩
  intro p q wF wG nF nG r t hLenF hLenG htr hMetaF hMetaG
    hReconstructF hReconstructG
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := reciprocalLog_nonneg r
  have hLF :
      Real.logb 2 ((wF.length : ℝ) + 2) ≤ L :=
    reciprocalLog_mono wF.length r (hLenF.trans htr)
  have hLG :
      Real.logb 2 ((wG.length : ℝ) + 2) ≤ L :=
    reciprocalLog_mono wG.length r (hLenG.trans htr)
  have hLenFReal : (wF.length : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hLenF
  have hLenGReal : (wG.length : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hLenG
  have hFbound :=
    hCodingF p q wF nF r r hReconstructF
  have hGbound :=
    hCodingG q p wG nG r r hReconstructG
  have hErrorF :
      CF * Real.logb 2 ((wF.length : ℝ) + 2) +
        CF * Real.logb 2 ((nF : ℝ) + 2) + CF ≤
      C * L + C := by
    have hscaled1 := mul_le_mul_of_nonneg_left hLF hCF
    have hscaled2 := mul_le_mul_of_nonneg_left hMetaF hCF
    have hscaled3 := mul_le_mul_of_nonneg_right hCoeffF hL
    linarith only [hscaled1, hscaled2, hscaled3, hConstF]
  have hErrorG :
      CG * Real.logb 2 ((wG.length : ℝ) + 2) +
        CG * Real.logb 2 ((nG : ℝ) + 2) + CG ≤
      C * L + C := by
    have hscaled1 := mul_le_mul_of_nonneg_left hLG hCG
    have hscaled2 := mul_le_mul_of_nonneg_left hMetaG hCG
    have hscaled3 := mul_le_mul_of_nonneg_right hCoeffG hL
    linarith only [hscaled1, hscaled2, hscaled3, hConstG]
  have hForward :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        q (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius r) : ℝ) ≤
      (t : ℝ) + C * L + C := by
    linarith only [hFbound, hLenFReal, hErrorF]
  have hBackward :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation 2) ∅
        q (dyadicRadius r) : ℝ) ≤
      (t : ℝ) + C * L + C := by
    linarith only [hGbound, hLenGReal, hErrorG]
  change
    |(precisionComplexityNat (euclideanPresentation 2) ∅
        q (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius r) : ℝ)| ≤ (t : ℝ) + C * L + C
  exact abs_le.mpr ⟨by linarith only [hBackward], hForward⟩



/-- Longer reciprocal prefixes are obtained by shifting the
shorter integer numerator and adjoining fewer than 2^t digits,
where t is the difference of the two precision lengths.
Stull (2022), Lemma 20(2), prefix numerator arithmetic. -/
theorem reciprocalContinuation_numerator_shift
    (β : ℝ) (hβ : 0 ≤ β) (n n' : ℕ) (hn : n ≤ n') :
    ∃ e : ℕ, e < 2 ^ (n' - n) ∧
      Nat.floor ((2 : ℝ) ^ n' * β) =
        2 ^ (n' - n) * Nat.floor ((2 : ℝ) ^ n * β) + e := by
  let N : ℕ := Nat.floor ((2 : ℝ) ^ n * β)
  let N' : ℕ := Nat.floor ((2 : ℝ) ^ n' * β)
  let t : ℕ := n' - n
  have hnt : n + t = n' := Nat.add_sub_of_le hn
  have hpow : (2 : ℝ) ^ n' = (2 : ℝ) ^ n * (2 : ℝ) ^ t := by
    rw [← hnt, pow_add]
  have hpos : 0 < (2 : ℝ) ^ t := by positivity
  have hNonneg : 0 ≤ (2 : ℝ) ^ n * β :=
    mul_nonneg (by positivity) hβ
  have hFloorLow :
      (N : ℝ) ≤ (2 : ℝ) ^ n * β := Nat.floor_le hNonneg
  have hFloorHigh :
      (2 : ℝ) ^ n * β < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hFloorLow' :
      (2 : ℝ) ^ t * (N : ℝ) ≤ (2 : ℝ) ^ n' * β := by
    rw [hpow]
    nlinarith only [mul_le_mul_of_nonneg_left hFloorLow hpos.le]
  have hFloorHigh' :
      (2 : ℝ) ^ n' * β <
        (2 : ℝ) ^ t * ((N : ℝ) + 1) := by
    rw [hpow]
    nlinarith only [mul_lt_mul_of_pos_left hFloorHigh hpos]
  have hNNonneg : 0 ≤ (2 : ℝ) ^ n' * β :=
    mul_nonneg (by positivity) hβ
  have hNatLow : 2 ^ t * N ≤ N' := by
    apply Nat.le_floor
    have hh : ((2 ^ t * N : ℕ) : ℝ) ≤
        (2 : ℝ) ^ n' * β := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        hFloorLow'
    exact hh
  have hNatHigh : N' < 2 ^ t * (N + 1) := by
    apply (Nat.floor_lt hNNonneg).mpr
    have hh : (2 : ℝ) ^ n' * β <
        ((2 ^ t * (N + 1) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] using hFloorHigh'
    exact hh
  have hNatHigh' : N' < 2 ^ t * N + 2 ^ t := by
    calc
      N' < 2 ^ t * (N + 1) := hNatHigh
      _ = 2 ^ t * N + 2 ^ t := by ring
  refine ⟨N' - 2 ^ t * N, ?_, ?_⟩
  · change N' - 2 ^ t * N < 2 ^ t
    omega
  · change N' = 2 ^ t * N + (N' - 2 ^ t * N)
    omega

/-- The ordinate displacement between two reciprocal continuations
differs from the associated dyadic translation by at most two
H-grid errors weighted by the slope magnitude.
Stull (2022), Lemma 20(2), ordinate translation estimate. -/
theorem reciprocalContinuation_ordinate_variation
    (a β lam : ℝ) (ha : a ≠ 0)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (w : BitString) (H n n' : ℕ) :
    |a * (reciprocalContinuationAbscissa β w H n' -
        reciprocalContinuationAbscissa β w H n) -
      lam * ((2 : ℝ) ^ n' - (2 : ℝ) ^ n) *
        dyadicRadius H| ≤ 2 * |a| * dyadicRadius H := by
  let x0 : ℝ := ((Kolmogorov.bitsValue w : ℚ) : ℝ)
  let E : ℝ := |a| * dyadicRadius H
  have h1 :
      |a * (reciprocalContinuationAbscissa β w H n - x0) -
        lam * (2 : ℝ) ^ n * dyadicRadius H| ≤ E := by
    exact (reciprocalContinuation_ordinate_error
      a β lam ha hβ hlam w H n).le
  have h2 :
      |a * (reciprocalContinuationAbscissa β w H n' - x0) -
        lam * (2 : ℝ) ^ n' * dyadicRadius H| ≤ E := by
    exact (reciprocalContinuation_ordinate_error
      a β lam ha hβ hlam w H n').le
  have heq :
      a * (reciprocalContinuationAbscissa β w H n' -
        reciprocalContinuationAbscissa β w H n) -
        lam * ((2 : ℝ) ^ n' - (2 : ℝ) ^ n) * dyadicRadius H =
      (a * (reciprocalContinuationAbscissa β w H n' - x0) -
        lam * (2 : ℝ) ^ n' * dyadicRadius H) -
      (a * (reciprocalContinuationAbscissa β w H n - x0) -
        lam * (2 : ℝ) ^ n * dyadicRadius H) := by ring
  rw [heq]
  obtain ⟨h1low, h1high⟩ := abs_le.mp h1
  obtain ⟨h2low, h2high⟩ := abs_le.mp h2
  dsimp only [E] at h1low h1high h2low h2high
  apply abs_le.mpr
  constructor
  · linarith only [h1high, h2low]
  · linarith only [h1low, h2high]

end Kolmogorov.PointToSet
