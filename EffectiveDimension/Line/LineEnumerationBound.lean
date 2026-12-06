/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumeration
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Euclidean.PointChainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective dyadic enclosure of incident lines

An approximate rational line can be converted to the signed dyadic
parameter grid using finitely many integer offsets. This supplies
the coding ingredient for the separation and enumeration argument
of Lutz–Stull (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem lineEnumeration_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
    (by have h : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith)

private theorem lineEnumeration_log_succ (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  linarith

/-- An integer dyadic-floor displacement is bounded by the scaled
metric error plus a constant. See Lutz–Stull (2020), Lemma 3.1,
and Lutz–Lutz (2018), signed-grid coding. -/
private theorem lineMetricNearbyFloor_offset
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

noncomputable def lineMetricNearbyAdviceBound (d N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin (2 * N + 1))).sup
    (fun v => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((v j).val : ℚ) - (N : ℚ)))) + 1

/-- A rational point at distance at most M times the dyadic
radius determines the signed real dyadic grid after one of
finitely many coordinate-offset decodings.
See Lutz–Stull (2020), Lemma 3.1, grid reconstruction. -/
theorem lineMetricNearbyGrid_code
    (d : ℕ) (z : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℚ) (M : ℝ) (r N : ℕ)
    (hN : M + 2 ≤ (N : ℝ))
    (hnear : dist (rationalEuclideanPoint q) z ≤
      M * dyadicRadius r) :
    ∃ a : ℕ, a < lineMetricNearbyAdviceBound d N ∧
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
    lineMetricNearbyFloor_offset (z j) (q j) M r N hN (hcoord j)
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
  have ha : a < lineMetricNearbyAdviceBound d N := by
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

private theorem lineMetricNearbyCode_computable (d a : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalNearbyCode d z.1 z.2 a) := by
  have hargs :
      Computable (fun z : BitString × ℕ => (z, a)) :=
    Computable.id.pair (Computable.const a)
  have h := (rationalConditionalNearbyCode_computable d).comp hargs
  exact h

/-- For a fixed multiplicative metric tolerance, an arbitrary rational
point code describes every Euclidean point within that dyadic tolerance,
uniformly in the finite condition string, with logarithmic scale overhead.
Lutz–Stull (2020), Lemma 3.1, coding step. -/
theorem advisedPrecisionComplexityNat_le_nearby_rationalCode
    (d : ℕ) (hd : 0 < d) (A : Set ℕ)
    (M : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d))
      (q : Fin d → ℚ) (r : ℕ),
      dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius r →
      (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d q) σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨N, hN'⟩ := exists_nat_gt (M + 2)
  have hN : M + 2 ≤ (N : ℝ) := hN'.le
  let B := lineMetricNearbyAdviceBound d N
  let : Nonempty (Fin (B + 1)) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨cNearby, hNearby⟩ :=
    oracle_precision_parameter_conditional_finite_cost A
      (fun a : Fin (B + 1) => fun v : BitString × ℕ =>
        rationalConditionalNearbyCode d v.1 v.2 a.val)
      (fun a => lineMetricNearbyCode_computable d a.val)
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv d hd A
  let c : ℝ := 4 + |cGrid| + |cNearby|
  refine ⟨c, ?_⟩
  intro σ z q r hnear
  obtain ⟨a, ha, hcode⟩ :=
    lineMetricNearbyGrid_code d z q M r N hN hnear
  let j : Fin (B + 1) := ⟨a, Nat.lt_succ_of_lt ha⟩
  have hCost :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) σ : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode d q) σ : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + cNearby := by
    have hh := hNearby j (rationalEuclideanVectorCode d q) σ r
    rw [hcode] at hh
    exact hh
  have hAdvised := (hGrid σ z r).1
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    lineEnumeration_log_nonneg r
  have hLogMono := lineEnumeration_log_succ r
  have hCoeff : cGrid + 2 ≤ c := by
    dsimp [c]
    linarith [le_abs_self cGrid, abs_nonneg cNearby]
  have hConst : cGrid + cNearby ≤ c := by
    dsimp [c]
    linarith [le_abs_self cGrid, le_abs_self cNearby]
  have hCoeffScale := mul_le_mul_of_nonneg_right hCoeff hLog
  change
    (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode d q) σ : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) + c
  linarith only [hCost, hAdvised, hLogMono,
    hCoeffScale, hConst]


/-- All rational presentation centers sufficiently close to the
original slope/intercept vector pass the fixed rational incidence
test against the signed dyadic grid of a point on the line.
The enclosure center and tolerance are chosen independently of
the oracle, finite condition, presentation center, and precision.
See Lutz–Stull (2020), Lemma 3.1, enumerator completeness. -/
theorem lineEnumerationTest_complete
    (a b x : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀) (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (r : ℕ), 3 ≤ r →
        ∀ (i : ℕ),
          dist ((euclideanPresentation 2).ι i)
            (lineParameters a b) < dyadicRadius r →
          lineEnumerationTest p₀ M
            (pairCode (rationalEuclideanVectorCode 2
              (realDyadicGrid (linePoint a b x) r)) (natBits r))
            (natBits (euclideanCanonicalIndex 2 i)) = true := by
  classical
  let p : PlanePoint := lineParameters a b
  let p₀ : Fin 2 → ℚ := realDyadicGrid p (4 + dyadicGridShift 2)
  have hp₀ :
      dist (rationalEuclideanPoint p₀) p < (1 / 8 : ℝ) := by
    have h := Metric.mem_ball.mp (realDyadicGrid_mem_ball p 4)
    have hrad : dyadicRadius 4 = (1 / 16 : ℝ) := by
      norm_num [dyadicRadius]
    change
      dist (rationalEuclideanPoint p₀) p < dyadicRadius 4 at h
    linarith only [h, hrad]
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |x| + 5)
  let M : ℚ := (N : ℚ)
  have hM : |a| + |x| + 5 ≤ (M : ℝ) := by
    have hcast : ((M : ℚ) : ℝ) = (N : ℝ) := by simp [M]
    rw [hcast]
    exact le_of_lt hN
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨p₀, M, hp₀, hMnonneg, ?_⟩
  intro r hr i hi
  let u : Fin 2 → ℚ :=
    ((@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0)
  let z : Fin 2 → ℚ := realDyadicGrid (linePoint a b x) r
  have hcenter :
      (euclideanPresentation 2).ι i = rationalEuclideanPoint u :=
    euclideanPresentation_center_rationalVector 2 i
  have huDist :
      dist (rationalEuclideanPoint u) p < dyadicRadius r := by
    rw [← hcenter]
    exact hi
  have hradius : dyadicRadius r ≤ (1 / 8 : ℝ) := by
    calc
      dyadicRadius r ≤ dyadicRadius 3 := dyadicRadius_antitone hr
      _ = (1 / 8 : ℝ) := by norm_num [dyadicRadius]
  have hradiusNonneg : 0 ≤ dyadicRadius r := (dyadicRadius_pos r).le
  have huCoord (j : Fin 2) :
      |(u j : ℝ) - p j| ≤ dyadicRadius r := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint u) p j
    have ht := h.trans_lt huDist
    have ht' :
        |(u j : ℝ) - p j| < dyadicRadius r := by
      simpa only [Real.dist_eq, rationalEuclideanPoint_apply] using ht
    exact ht'.le
  have hpCoord (j : Fin 2) :
      |(p₀ j : ℝ) - p j| ≤ (1 / 8 : ℝ) := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p₀) p j
    have ht := h.trans_lt hp₀
    have ht' :
        |(p₀ j : ℝ) - p j| < (1 / 8 : ℝ) := by
      simpa only [Real.dist_eq, rationalEuclideanPoint_apply] using ht
    exact ht'.le
  have hEnclose (j : Fin 2) :
      |(u j : ℝ) - (p₀ j : ℝ)| ≤ (1 / 2 : ℝ) := by
    have ht := abs_add_le ((u j : ℝ) - p j)
      (p j - (p₀ j : ℝ))
    have hreverse :
        |p j - (p₀ j : ℝ)| ≤ (1 / 8 : ℝ) := by
      simpa only [abs_sub_comm] using hpCoord j
    have heq :
        (u j : ℝ) - (p₀ j : ℝ) =
          ((u j : ℝ) - p j) + (p j - (p₀ j : ℝ)) := by ring
    rw [heq]
    linarith only [ht, hreverse, huCoord j, hradius]
  have hLeft (j : Fin 2) : p₀ j - (1 / 2 : ℚ) ≤ u j := by
    have ht := (abs_le.mp (hEnclose j)).1
    have hreal : ((p₀ j - 1 / 2 : ℚ) : ℝ) ≤ ((u j : ℚ) : ℝ) := by
      push_cast
      linarith only [ht]
    exact Rat.cast_le.mp hreal
  have hRight (j : Fin 2) : u j ≤ p₀ j + (1 / 2 : ℚ) := by
    have ht := (abs_le.mp (hEnclose j)).2
    have hreal : ((u j : ℚ) : ℝ) ≤ ((p₀ j + 1 / 2 : ℚ) : ℝ) := by
      push_cast
      linarith only [ht]
    exact Rat.cast_le.mp hreal
  have hu₀ : |(u 0 : ℝ) - a| ≤ dyadicRadius r := by
    simpa only [p, lineParameters_zero] using huCoord (0 : Fin 2)
  have hu₁ : |(u 1 : ℝ) - b| ≤ dyadicRadius r := by
    simpa only [p, lineParameters_one] using huCoord (1 : Fin 2)
  have hxFloor :
      |(realDyadicFloor x r : ℝ) - x| ≤ dyadicRadius r := by
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error x r
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  have hyFloor :
      |(realDyadicFloor (a * x + b) r : ℝ) -
        (a * x + b)| ≤ dyadicRadius r := by
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (a * x + b) r
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  have hz₀ : |(z 0 : ℝ) - x| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_zero] using hxFloor
  have hz₁ :
      |(z 1 : ℝ) - (a * x + b)| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_one] using hyFloor
  have huBound : |(u 0 : ℝ)| ≤ |a| + 1 := by
    have ht := abs_add_le ((u 0 : ℝ) - a) a
    have heq : ((u 0 : ℝ) - a) + a = (u 0 : ℝ) := by ring
    rw [heq] at ht
    linarith only [ht, hu₀, hradius]
  have hTerm₀ :
      |(u 0 : ℝ) * ((z 0 : ℝ) - x)| ≤
        (|a| + 1) * dyadicRadius r := by
    rw [abs_mul]
    calc
      |(u 0 : ℝ)| * |(z 0 : ℝ) - x| ≤
        |(u 0 : ℝ)| * dyadicRadius r :=
          mul_le_mul_of_nonneg_left hz₀ (abs_nonneg _)
      _ ≤ (|a| + 1) * dyadicRadius r :=
          mul_le_mul_of_nonneg_right huBound hradiusNonneg
  have hTerm₁ :
      |((u 0 : ℝ) - a) * x| ≤ |x| * dyadicRadius r := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hu₀ (abs_nonneg x)
    nlinarith only [hmul]
  have hId :
      (u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ) =
        ((u 0 : ℝ) * ((z 0 : ℝ) - x) +
          ((u 0 : ℝ) - a) * x) +
        ((u 1 : ℝ) - b) +
        ((a * x + b) - (z 1 : ℝ)) := by ring
  have hTriangle :
      |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
        |(u 0 : ℝ) * ((z 0 : ℝ) - x)| +
          |((u 0 : ℝ) - a) * x| +
          |(u 1 : ℝ) - b| +
          |(a * x + b) - (z 1 : ℝ)| := by
    rw [hId]
    have h₁ := abs_add_le
      ((u 0 : ℝ) * ((z 0 : ℝ) - x))
      (((u 0 : ℝ) - a) * x)
    have h₂ := abs_add_le
      ((u 0 : ℝ) * ((z 0 : ℝ) - x) + ((u 0 : ℝ) - a) * x)
      ((u 1 : ℝ) - b)
    have h₃ := abs_add_le
      (((u 0 : ℝ) * ((z 0 : ℝ) - x) +
        ((u 0 : ℝ) - a) * x) + ((u 1 : ℝ) - b))
      ((a * x + b) - (z 1 : ℝ))
    linarith only [h₁, h₂, h₃]
  have hMscale :
      (|a| + |x| + 3) * dyadicRadius r ≤
        (M : ℝ) * dyadicRadius r := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hM])
      hradiusNonneg
  have hFitReal :
      |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
        (M : ℝ) * dyadicRadius r := by
    have hReverse :
        |(a * x + b) - (z 1 : ℝ)| ≤ dyadicRadius r := by
      simpa only [abs_sub_comm] using hz₁
    linarith only [hTriangle, hTerm₀, hTerm₁, hu₁,
      hReverse, hMscale]
  have hFitRat :
      |u 0 * z 0 + u 1 - z 1| ≤
        M * ((2 : ℚ) ^ r)⁻¹ := by
    have hcast :
        ((|u 0 * z 0 + u 1 - z 1| : ℚ) : ℝ) ≤
          ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) := by
      simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        dyadicRadius, inv_pow] using hFitReal
    exact_mod_cast hcast
  have hcode :
      natBits (euclideanCanonicalIndex 2 i) =
        rationalEuclideanVectorCode 2 u := by
    simp [u, euclideanCanonicalIndex, rationalEuclideanVectorCode,
      natBits]
  have hTest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r))
        (rationalEuclideanVectorCode 2 u) = true := by
    apply (lineEnumerationTest_at_grid p₀ z M r
      (rationalEuclideanVectorCode 2 u)).2
    simpa only [rationalEuclideanVectorDecode_code] using
      (show
        p₀ 0 - 1 / 2 ≤ u 0 ∧
        u 0 ≤ p₀ 0 + 1 / 2 ∧
        p₀ 1 - 1 / 2 ≤ u 1 ∧
        u 1 ≤ p₀ 1 + 1 / 2 ∧
        -(M * ((2 : ℚ) ^ r)⁻¹) ≤ u 0 * z 0 + u 1 - z 1 ∧
        u 0 * z 0 + u 1 - z 1 ≤ M * ((2 : ℚ) ^ r)⁻¹ from
          ⟨hLeft 0, hRight 0, hLeft 1, hRight 1,
            (abs_le.mp hFitRat).1, (abs_le.mp hFitRat).2⟩)
  simpa only [z, hcode] using hTest

/-- At the finitely many dyadic precisions below three, the
finite-advice complexity of a fixed line-parameter point is
uniformly bounded over all finite advice strings.
Lutz–Stull (2020), Lemma 3.1, bounded initial precisions. -/
theorem lineEnumeration_small_precision
    (A : Set ℕ) (a b : ℝ) :
    ∃ K : ℝ, ∀ (σ : BitString) (r : ℕ), r < 3 →
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let p : PlanePoint := lineParameters a b
  let K : ℕ :=
    precisionComplexityNat (euclideanPresentation 2) A p (dyadicRadius 0) +
    precisionComplexityNat (euclideanPresentation 2) A p (dyadicRadius 1) +
    precisionComplexityNat (euclideanPresentation 2) A p (dyadicRadius 2) + c
  refine ⟨(K : ℝ), ?_⟩
  intro σ r hr
  have hrCases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hbound :
      advisedPrecisionComplexityNat 2 A p r σ ≤ K := by
    rcases hrCases with hzero | hone | htwo
    · subst r
      have hh := hc σ p 0
      dsimp only [K]
      omega
    · subst r
      have hh := hc σ p 1
      dsimp only [K]
      omega
    · subst r
      have hh := hc σ p 2
      dsimp only [K]
      omega
  have hcast :
      (advisedPrecisionComplexityNat 2 A p r σ : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hbound
  simpa only [p] using hcast

/-- Every bounded-error rational triple has a bounded correction label
producing a centre in the strict target ball. -/
theorem rationalTripleNearbyCode_exists_strict (M : ℝ) :
    ∃ B : ℕ, 0 < B ∧
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (q : Fin 3 → ℚ) (s : ℕ),
        dist (rationalEuclideanPoint q) u ≤ M * dyadicRadius s →
        ∃ a : ℕ, a < B ∧
          dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 3
            (rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q) (s + 3) a))) u <
            dyadicRadius s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * M + 2)
  refine ⟨lineMetricNearbyAdviceBound 3 N, ?_, ?_⟩
  · unfold lineMetricNearbyAdviceBound
    omega
  intro u q s hq
  have hδ : dyadicRadius s = 8 * dyadicRadius (s + 3) := by
    simp [dyadicRadius, pow_add]
    ring
  have hnear : dist (rationalEuclideanPoint q) u ≤
      (8 * M) * dyadicRadius (s + 3) := by
    rw [hδ] at hq
    convert hq using 1; ring
  obtain ⟨a, ha, hCode⟩ := lineMetricNearbyGrid_code
    3 u q (8 * M) (s + 3) N hN.le hnear
  refine ⟨a, ha, ?_⟩
  rw [hCode, rationalEuclideanVectorDecode_code, hδ]
  have hg := realDyadicGrid_dist_le u (s + 3)
  have hs : Real.sqrt 3 < 8 := by
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact hg.trans_lt (mul_lt_mul_of_pos_right hs (dyadicRadius_pos _))


end Kolmogorov.PointToSet
