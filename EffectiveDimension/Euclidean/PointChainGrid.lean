/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Dyadic grids and rational-vector coding for the Euclidean chain rule

Signed coordinatewise dyadic floors give rational coarse codes.
A dimension-dependent precision shift places the finer grid in
the strict Euclidean precision ball. Any rational approximant in
that ball determines the coarse floor up to finitely many integer
offsets. Rational-vector codes use the Primcodable enumeration.

Coding lemmas relative to an oracle: canonical rational-vector indices have complexity bounded
by the complexity of the code, joining and condition-first orderings of grid codes agree up to
constants, and finite advice (a precision parameter, or a precision parameter together with a
stage of the condition) costs an additive term logarithmic in the parameter
(`oracle_advice_cost`, `oracle_advice_cost_conditional`). The conditional precision complexity
of a point given a point is bounded above by approximants and below by the condition
(`conditionalPrecisionComplexityNat_le_of_approximants`,
`conditionalPrecisionComplexityNat_ge_of_condition`). The chain-rule comparisons themselves are
not in this module.

Reference: J. H. Lutz and N. Lutz (2018), Section 4 and Theorem 3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The signed dyadic floor of a real coordinate, valid for negative
coordinates. See Lutz–Lutz (2018), Section 4. -/
noncomputable def realDyadicFloor (t : ℝ) (r : ℕ) : ℚ :=
  (⌊t * (2 : ℝ) ^ r⌋ : ℚ) / (2 : ℚ) ^ r

/-- A real coordinate belongs to the half-open dyadic cell
beginning at its signed floor. See Lutz–Lutz (2018), Section 4. -/
theorem realDyadicFloor_error (t : ℝ) (r : ℕ) :
    0 ≤ t - (realDyadicFloor t r : ℝ) ∧
      t - (realDyadicFloor t r : ℝ) < dyadicRadius r := by
  let P : ℝ := (2 : ℝ) ^ r
  let a : ℤ := ⌊t * P⌋
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hP0 : P ≠ 0 := ne_of_gt hP
  have hlo : (a : ℝ) ≤ t * P := by
    dsimp [a]
    exact Int.floor_le _
  have hhi : t * P < (a : ℝ) + 1 := by
    dsimp [a]
    exact Int.lt_floor_add_one _
  have hcast : (realDyadicFloor t r : ℝ) = (a : ℝ) / P := by
    simp [realDyadicFloor, a, P]
  have hrad : dyadicRadius r = 1 / P := by
    change (2 : ℝ)⁻¹ ^ r = 1 / (2 : ℝ) ^ r
    simp only [one_div, inv_pow]
  have hfrac : t - (a : ℝ) / P =
      (t * P - (a : ℝ)) / P := by
    field_simp [hP0]
  rw [hcast, hfrac, hrad]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) hP.le
  · have hdiff : t * P - (a : ℝ) < 1 := by
      linarith [hhi]
    exact (div_lt_div_iff_of_pos_right hP).mpr hdiff

/-- The coordinatewise signed dyadic floor of a Euclidean vector.
See Lutz–Lutz (2018), Section 4. -/
noncomputable def realDyadicGrid {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) : Fin d → ℚ :=
  fun j => realDyadicFloor (z j) r

/-- Coordinatewise error bounds give a native Euclidean distance
bound. See Lutz–Lutz (2018), Section 4. -/
theorem realDyadicGrid_dist_le {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    dist (rationalEuclideanPoint (realDyadicGrid z r)) z ≤
      Real.sqrt d * dyadicRadius r := by
  have hcoord : ∀ j : Fin d,
      dist ((realDyadicGrid z r j : ℚ) : ℝ) (z j) ≤
        dyadicRadius r := by
    intro j
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (z j) r
    change dist (realDyadicFloor (z j) r : ℝ) (z j) ≤
      dyadicRadius r
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  rw [EuclideanSpace.dist_eq]
  simp only [rationalEuclideanPoint_apply]
  calc
    Real.sqrt
        (∑ j : Fin d,
          dist ((realDyadicGrid z r j : ℚ) : ℝ) (z j) ^ 2) ≤
      Real.sqrt (∑ _j : Fin d, (dyadicRadius r) ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        nlinarith
          [show 0 ≤ dist ((realDyadicGrid z r j : ℚ) : ℝ) (z j)
            from dist_nonneg, hcoord j]
    _ = Real.sqrt ((d : ℝ) * (dyadicRadius r) ^ 2) := by
      simp
    _ = Real.sqrt d * dyadicRadius r := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq (dyadicRadius_pos r).le]

private theorem sqrt_card_lt_pow_dyadicGridShift (d : ℕ) :
    Real.sqrt d < (2 : ℝ) ^ dyadicGridShift d := by
  let P : ℝ := (2 : ℝ) ^ Nat.clog 2 d
  have hP : (1 : ℝ) ≤ P := by
    dsimp [P]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd : (d : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast Nat.le_pow_clog
      (by norm_num : 1 < (2 : ℕ)) d
  have hPnonneg : (0 : ℝ) ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP hPnonneg
    nlinarith
  have hroot : Real.sqrt d ≤ P :=
    (Real.sqrt_le_iff).2 ⟨hPnonneg, hd.trans hP2⟩
  have hstrict : P < P * 4 := by nlinarith
  calc
    Real.sqrt d ≤ P := hroot
    _ < P * 4 := hstrict
    _ = (2 : ℝ) ^ dyadicGridShift d := by
      dsimp [P, dyadicGridShift]
      rw [pow_add]
      norm_num

/-- The finer signed dyadic grid is contained in the strict
Euclidean radius-2⁻ʳ ball. This is the metric grid estimate
of Lutz–Lutz (2018), Theorem 3. -/
theorem realDyadicGrid_mem_ball {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    rationalEuclideanPoint
        (realDyadicGrid z (r + dyadicGridShift d)) ∈
      Metric.ball z (dyadicRadius r) := by
  have hshift : Real.sqrt d <
      (2 : ℝ) ^ dyadicGridShift d :=
    sqrt_card_lt_pow_dyadicGridShift d
  have hradius :
      dyadicRadius (r + dyadicGridShift d) =
        dyadicRadius r /
          (2 : ℝ) ^ dyadicGridShift d := by
    simp only [dyadicRadius, pow_add, inv_pow, div_eq_mul_inv]
  have hden : (2 : ℝ) ^ dyadicGridShift d ≠ 0 := by
    positivity
  have hgap :
      Real.sqrt d *
          dyadicRadius (r + dyadicGridShift d) <
        dyadicRadius r := by
    rw [hradius]
    calc
      Real.sqrt d *
          (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift d) <
        (2 : ℝ) ^ dyadicGridShift d *
          (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift d) :=
        mul_lt_mul_of_pos_right hshift
          (div_pos (dyadicRadius_pos r)
            (pow_pos (by norm_num : (0 : ℝ) < 2) _))
      _ = dyadicRadius r := by
        field_simp [hden]
  exact (realDyadicGrid_dist_le z
    (r + dyadicGridShift d)).trans_lt hgap

/-- The distance in one Euclidean coordinate does not exceed
the full Euclidean distance. See Lutz–Lutz (2018), Theorem 3. -/
theorem euclidean_coordinate_dist_le {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dist (x j) (y j) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq]
  exact Finset.single_le_sum
    (fun i _ => sq_nonneg (dist (x i) (y i)))
    (Finset.mem_univ j)

/-- When a rational is within one dyadic spacing of a real,
their scaled signed integer floors differ by at most one.
See Lutz–Lutz (2018), Theorem 3. -/
theorem realDyadicFloor_nearby_offset
    (t : ℝ) (q : ℚ) (r : ℕ)
    (hq : dist (q : ℝ) t < dyadicRadius r) :
    ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧
      ⌊t * (2 : ℝ) ^ r⌋ =
        ⌊(q : ℝ) * (2 : ℝ) ^ r⌋ + e := by
  let P : ℝ := (2 : ℝ) ^ r
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hP0 : P ≠ 0 := ne_of_gt hP
  have hrad : dyadicRadius r = 1 / P := by
    change (2 : ℝ)⁻¹ ^ r = 1 / (2 : ℝ) ^ r
    simp only [one_div, inv_pow]
  have hq' : |(q : ℝ) - t| < 1 / P := by
    simpa only [Real.dist_eq, hrad] using hq
  obtain ⟨hleft, hright⟩ := abs_lt.mp hq'
  have hmul : (1 / P) * P = 1 := by
    field_simp [hP0]
  have hscaledLower : -1 < (q : ℝ) * P - t * P := by
    have h := mul_lt_mul_of_pos_right hleft hP
    nlinarith [hmul]
  have hscaledUpper : (q : ℝ) * P - t * P < 1 := by
    have h := mul_lt_mul_of_pos_right hright hP
    nlinarith [hmul]
  let a : ℤ := ⌊t * P⌋
  let b : ℤ := ⌊(q : ℝ) * P⌋
  have ha0 : (a : ℝ) ≤ t * P := by
    dsimp [a]
    exact Int.floor_le _
  have ha1 : t * P < (a : ℝ) + 1 := by
    dsimp [a]
    exact Int.lt_floor_add_one _
  have hb0 : (b : ℝ) ≤ (q : ℝ) * P := by
    dsimp [b]
    exact Int.floor_le _
  have hb1 : (q : ℝ) * P < (b : ℝ) + 1 := by
    dsimp [b]
    exact Int.lt_floor_add_one _
  have habR : (a : ℝ) < (b : ℝ) + 2 := by
    linarith
  have hbaR : (b : ℝ) < (a : ℝ) + 2 := by
    linarith
  have hab : a < b + 2 := by exact_mod_cast habR
  have hba : b < a + 2 := by exact_mod_cast hbaR
  refine ⟨a - b, by omega, by omega, ?_⟩
  have heq : a = b + (a - b) := by omega
  simpa only [a, b, P] using heq

/-- Every rational point in an open Euclidean dyadic ball
determines its coarse-grid numerators up to ternary
coordinate offsets. See Lutz–Lutz (2018), Theorem 3. -/
theorem realDyadicGrid_nearby_offsets {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d))
    (p : Fin d → ℚ) (r : ℕ)
    (hp : rationalEuclideanPoint p ∈
      Metric.ball z (dyadicRadius r)) :
    ∀ j : Fin d, ∃ e : ℤ,
      -1 ≤ e ∧ e ≤ 1 ∧
      ⌊(z j) * (2 : ℝ) ^ r⌋ =
        ⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ + e := by
  intro j
  have hcoord :
      dist (rationalEuclideanPoint p j) (z j) <
        dyadicRadius r :=
    (euclidean_coordinate_dist_le
      (rationalEuclideanPoint p) z j).trans_lt
      (Metric.mem_ball.mp hp)
  exact realDyadicFloor_nearby_offset (z j) (p j) r
    (by simpa only [rationalEuclideanPoint_apply] using hcoord)

/-- From any rational approximant in a precision ball,
the coarse grid has a description by bounded integer offsets.
See Lutz–Lutz (2018), Theorem 3. -/
theorem realDyadicGrid_of_nearby_rational {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d))
    (p : Fin d → ℚ) (r : ℕ)
    (hp : rationalEuclideanPoint p ∈
      Metric.ball z (dyadicRadius r)) :
    ∃ e : Fin d → ℤ,
      (∀ j, -1 ≤ e j ∧ e j ≤ 1) ∧
      realDyadicGrid z r =
        (fun j : Fin d =>
          (((⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
            (2 : ℚ) ^ r)) := by
  classical
  choose e hlo hhi heq using realDyadicGrid_nearby_offsets z p r hp
  refine ⟨e, fun j => ⟨hlo j, hhi j⟩, ?_⟩
  funext j
  change
    (((⌊(z j) * (2 : ℝ) ^ r⌋ : ℤ) : ℚ) / (2 : ℚ) ^ r) =
      (((⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
        (2 : ℚ) ^ r)
  rw [heq j]

/-- A fine dyadic floor numerator equals its coarse numerator
multiplied by 2^k plus an integer in [0,2^k).
See Lutz–Lutz (2018), Section 4. -/
theorem realDyadicFloor_precision_refinement
    (t : ℝ) (r k : ℕ) :
    ∃ δ : ℤ, 0 ≤ δ ∧ δ < (2 : ℤ) ^ k ∧
      ⌊t * (2 : ℝ) ^ (r + k)⌋ =
        ⌊t * (2 : ℝ) ^ r⌋ * (2 : ℤ) ^ k + δ := by
  let a : ℤ := ⌊t * (2 : ℝ) ^ r⌋
  let b : ℤ := ⌊t * (2 : ℝ) ^ (r + k)⌋
  let Q : ℤ := (2 : ℤ) ^ k
  have hQ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hloR : ((a * Q : ℤ) : ℝ) ≤ t * (2 : ℝ) ^ (r + k) := by
    calc
      ((a * Q : ℤ) : ℝ) = (a : ℝ) * (2 : ℝ) ^ k := by
        norm_cast
      _ ≤ (t * (2 : ℝ) ^ r) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) hQ.le
      _ = t * (2 : ℝ) ^ (r + k) := by
        rw [pow_add]
        ring
  have hhiR : t * (2 : ℝ) ^ (r + k) <
      (((a + 1) * Q : ℤ) : ℝ) := by
    calc
      t * (2 : ℝ) ^ (r + k) =
          (t * (2 : ℝ) ^ r) * (2 : ℝ) ^ k := by
            rw [pow_add]
            ring
      _ < ((a : ℝ) + 1) * (2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hQ
      _ = (((a + 1) * Q : ℤ) : ℝ) := by
        norm_cast
  have hlo : a * Q ≤ b := (Int.le_floor).mpr hloR
  have hhi : b < (a + 1) * Q := (Int.floor_lt).mpr hhiR
  have hhi' : b < a * Q + Q := by
    simpa only [add_mul, one_mul] using hhi
  refine ⟨b - a * Q, by omega, by omega, ?_⟩
  change b = a * Q + (b - a * Q)
  omega

/-- Every fine vector floor is a coarse vector floor plus
one bounded remainder per coordinate.
See Lutz–Lutz (2018), Section 4. -/
theorem realDyadicGrid_precision_refinement {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r k : ℕ) :
    ∃ δ : Fin d → ℤ,
      (∀ j, 0 ≤ δ j ∧ δ j < (2 : ℤ) ^ k) ∧
      (∀ j,
        ⌊(z j) * (2 : ℝ) ^ (r + k)⌋ =
          ⌊(z j) * (2 : ℝ) ^ r⌋ * (2 : ℤ) ^ k + δ j) := by
  classical
  choose δ hlo hhi heq using
    (fun j : Fin d => realDyadicFloor_precision_refinement (z j) r k)
  exact ⟨δ, fun j => ⟨hlo j, hhi j⟩, heq⟩

/-- Decoding a rational-vector code produces the Euclidean center
at that code's Primcodable index. See Lutz–Lutz (2018),
Section 4, rational approximants. -/
theorem euclideanPresentation_rationalVectorCode_center
    (d : ℕ) (q : Fin d → ℚ) :
    (euclideanPresentation d).ι
        (decodeBits (rationalEuclideanVectorCode d q)) =
      rationalEuclideanPoint q := by
  apply PiLp.ext
  intro j
  simp [euclideanPresentation, rationalEuclideanVectorCode,
    rationalEuclideanPoint, natBits, decodeBits_natBits]

/-- Every Euclidean presentation center is the rational vector
decoded by the Primcodable enumeration.
See Lutz–Lutz (2018), Section 4. -/
theorem euclideanPresentation_center_rationalVector
    (d i : ℕ) :
    (euclideanPresentation d).ι i =
      rationalEuclideanPoint
        ((@Encodable.decode (Fin d → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0) := by
  apply PiLp.ext
  intro j
  simp [euclideanPresentation, rationalEuclideanPoint]

/-- Canonicalizing rational-center indices is computable in the
Primcodable enumeration. See Lutz–Lutz (2018), Section 4. -/
theorem euclideanCanonicalIndex_computable (d : ℕ) :
    Computable (euclideanCanonicalIndex d) := by
  exact euclideanPresentation_ratVectorIndex_computable
      (d := d) (e := d)
      (fun q : Fin d → ℚ => q) Computable.id

/-- Coarse real-grid floors commute with Euclidean concatenation.
See Lutz–Lutz (2018), Theorem 3. -/
theorem realDyadicGrid_append {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    realDyadicGrid (euclideanAppend x y) r =
      Fin.append (realDyadicGrid x r) (realDyadicGrid y r) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [realDyadicGrid]
  · intro i
    simp [realDyadicGrid]

/-- The joint coarse grid and the pair of its coordinate codes
have the same oracle prefix complexity up to a fixed constant.
See Lutz–Lutz (2018), Theorem 3. -/
theorem oracle_realDyadicGrid_join_pair_equiv
    (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ,
      ∀ (x : EuclideanSpace ℝ (Fin m))
        (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (oracleComplexity A
          (rationalEuclideanVectorCode (m + n)
            (realDyadicGrid (euclideanAppend x y) r)) ≤
        oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode m (realDyadicGrid x r))
            (rationalEuclideanVectorCode n (realDyadicGrid y r))) + c) ∧
      (oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode m (realDyadicGrid x r))
            (rationalEuclideanVectorCode n (realDyadicGrid y r))) ≤
        oracleComplexity A
          (rationalEuclideanVectorCode (m + n)
            (realDyadicGrid (euclideanAppend x y) r)) + c) := by
  obtain ⟨c, hc⟩ :=
    oracle_rationalEuclidean_join_pair_equiv A m n
  refine ⟨c, ?_⟩
  intro x y r
  simpa only [realDyadicGrid_append] using
    hc (realDyadicGrid x r) (realDyadicGrid y r)

private def rationalPairSwapCode (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem rationalPairSwapCode_computable :
    Computable rationalPairSwapCode := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

@[simp] private theorem rationalPairSwapCode_pair (u v : BitString) :
    rationalPairSwapCode (pairCode u v) = pairCode v u := by
  simp [rationalPairSwapCode, decodeSecond_pairCode, decodeFirst_pairCode]

/-- The joint coarse-grid code has the same oracle prefix
complexity, up to a fixed constant, as the pair ordered
condition first and output second.
See Lutz–Lutz (2018), Theorem 3. -/
theorem oracle_realDyadicGrid_condition_first_equiv
    (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ,
      ∀ (x : EuclideanSpace ℝ (Fin m))
        (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (oracleComplexity A
          (rationalEuclideanVectorCode (m + n)
            (realDyadicGrid (euclideanAppend x y) r)) ≤
        oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid y r))
            (rationalEuclideanVectorCode m (realDyadicGrid x r))) + c) ∧
      (oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid y r))
            (rationalEuclideanVectorCode m (realDyadicGrid x r))) ≤
        oracleComplexity A
          (rationalEuclideanVectorCode (m + n)
            (realDyadicGrid (euclideanAppend x y) r)) + c) := by
  obtain ⟨c₀, hpair⟩ := oracle_realDyadicGrid_join_pair_equiv A m n
  obtain ⟨c₁, hswap⟩ :=
    oracle_output_map_le A rationalPairSwapCode
      rationalPairSwapCode_computable
  refine ⟨c₀ + c₁, ?_⟩
  intro x y r
  let u := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let v := rationalEuclideanVectorCode n (realDyadicGrid y r)
  have hxy : oracleComplexity A (pairCode u v) ≤
      oracleComplexity A (pairCode v u) + c₁ := by
    simpa only [oracleComplexity, rationalPairSwapCode_pair] using
      hswap (pairCode v u) []
  have hyx : oracleComplexity A (pairCode v u) ≤
      oracleComplexity A (pairCode u v) + c₁ := by
    simpa only [oracleComplexity, rationalPairSwapCode_pair] using
      hswap (pairCode u v) []
  have hjoint := hpair x y r
  change
    (oracleComplexity A
        (rationalEuclideanVectorCode (m + n)
          (realDyadicGrid (euclideanAppend x y) r)) ≤
      oracleComplexity A (pairCode v u) + (c₀ + c₁)) ∧
    (oracleComplexity A (pairCode v u) ≤
      oracleComplexity A
        (rationalEuclideanVectorCode (m + n)
          (realDyadicGrid (euclideanAppend x y) r)) + (c₀ + c₁))
  constructor
  · have h := hjoint.1
    change
      oracleComplexity A
          (rationalEuclideanVectorCode (m + n)
            (realDyadicGrid (euclideanAppend x y) r)) ≤
        oracleComplexity A (pairCode u v) + c₀ at h
    omega
  · have h := hjoint.2
    change oracleComplexity A (pairCode u v) ≤
      oracleComplexity A
        (rationalEuclideanVectorCode (m + n)
          (realDyadicGrid (euclideanAppend x y) r)) + c₀ at h
    omega


/-- Canonicalizing a rational-center index does not increase its
oracle-relative prefix complexity by more than a constant uniform in
the index. Lutz–Lutz (2018), Section 4, rational codes. -/
theorem oracle_euclideanCanonicalIndex_cost (A : Set ℕ) (d : ℕ) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (euclideanCanonicalIndex d i) ≤
        oracleNatComplexity A i + c := by
  have hf : Computable (fun w : BitString =>
      natBits (euclideanCanonicalIndex d (decodeBits w))) :=
    natBits_computable.comp
      ((euclideanCanonicalIndex_computable d).comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le A
    (fun w : BitString =>
      natBits (euclideanCanonicalIndex d (decodeBits w))) hf
  refine ⟨c, ?_⟩
  intro i
  simpa [oracleNatComplexity, oracleComplexity, natBits, decodeBits_natBits] using
    (hc (natBits i) [])

/-- At any positive dyadic scale, the minimum over presentation
indices has an approximant whose canonical rational code has
complexity within a single constant of that minimum.
Lutz–Lutz (2018), Section 4, rational codes. -/
theorem euclideanPrecisionComplexity_canonical_attained
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℕ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      ∃ i : ℕ,
        dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oracleNatComplexity A (euclideanCanonicalIndex d i) ≤
          precisionComplexityNat (euclideanPresentation d) A z
            (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := oracle_euclideanCanonicalIndex_cost A d
  refine ⟨c, ?_⟩
  intro z r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation d) A z (dyadicRadius r)
      (dyadicRadius_pos r)
  refine ⟨i, hi, ?_⟩
  have hnat :
      precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) = oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  simpa only [hnat] using hc i

/-- An admissible rational center gives a direct upper bound for
the natural precision complexity through its canonical index.
See Lutz–Lutz (2018), Section 4, rational approximations. -/
theorem euclideanPrecisionComplexity_le_canonical
    (A : Set ℕ) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r i : ℕ)
    (hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r) :
    precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) ≤
      oracleNatComplexity A (euclideanCanonicalIndex d i) := by
  have hball :
      dist ((euclideanPresentation d).ι (euclideanCanonicalIndex d i)) z <
        dyadicRadius r := by
    rw [euclideanCanonicalIndex_center]
    exact hi
  have hle :
      precisionComplexity (euclideanPresentation d) A z (dyadicRadius r) ≤
        (oracleNatComplexity A (euclideanCanonicalIndex d i) : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le (euclideanCanonicalIndex d i)
      (iInf_le_of_le hball le_rfl)
  unfold precisionComplexityNat
  exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

/-- Encoding and decoding a rational vector leaves its canonical
center index unchanged, using the Primcodable enumeration.
See Lutz–Lutz (2018), Section 4. -/
theorem euclideanCanonicalIndex_rationalVectorCode
    (d : ℕ) (q : Fin d → ℚ) :
    euclideanCanonicalIndex d
        (decodeBits (rationalEuclideanVectorCode d q)) =
      decodeBits (rationalEuclideanVectorCode d q) := by
  simp [euclideanCanonicalIndex, rationalEuclideanVectorCode,
    natBits, decodeBits_natBits]

/-- A rational point inside the Euclidean precision ball bounds
precision complexity by the complexity of its canonical vector code.
See Lutz–Lutz (2018), Section 4 and Theorem 3. -/
theorem euclideanPrecisionComplexity_le_rationalVectorCode
    (A : Set ℕ) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ)
    (q : Fin d → ℚ)
    (hq : dist (rationalEuclideanPoint q) z < dyadicRadius r) :
    precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) ≤
      oracleComplexity A (rationalEuclideanVectorCode d q) := by
  let i : ℕ := decodeBits (rationalEuclideanVectorCode d q)
  have hi :
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r := by
    simpa only [i, euclideanPresentation_rationalVectorCode_center] using hq
  have h :=
    euclideanPrecisionComplexity_le_canonical A d z r i hi
  have hcan : euclideanCanonicalIndex d i = i := by
    dsimp only [i]
    exact euclideanCanonicalIndex_rationalVectorCode d q
  rw [hcan] at h
  change precisionComplexityNat (euclideanPresentation d) A z
      (dyadicRadius r) ≤ oracleComplexity A (natBits i) at h
  have hbits : natBits i = rationalEuclideanVectorCode d q := by
    simp [i, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  simpa only [hbits] using h

/-- The code of the dimension-shifted fine dyadic grid bounds
precision complexity at the original dyadic radius.
See Lutz–Lutz (2018), Theorem 3, the fine-grid estimate. -/
theorem euclideanPrecisionComplexity_le_fineGridCode
    (A : Set ℕ) {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) ≤
      oracleComplexity A
        (rationalEuclideanVectorCode d
          (realDyadicGrid z (r + dyadicGridShift d))) := by
  apply euclideanPrecisionComplexity_le_rationalVectorCode A d z r
    (realDyadicGrid z (r + dyadicGridShift d))
  exact Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)


/-- An oracle-relative description of a computable transformation
of a string and a precision has at most one self-delimiting
precision cost, 2 log₂(r+1), and a fixed additive constant.
Lutz–Lutz (2018), Theorem 3, effective coding estimate. -/
theorem oracle_precision_parameter_cost (A : Set ℕ)
    (f : BitString × ℕ → BitString) (hf : Computable f) :
    ∃ c : ℝ, ∀ (w : BitString) (r : ℕ),
      (oracleComplexity A (f (w, r)) : ℝ) ≤
        (oracleComplexity A w : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let g : BitString → BitString := fun s =>
    f (decodeFirst s, decodeBits (decodeSecond s))
  have hg : Computable g :=
    hf.comp
      (decodeFirst_computable.pair
        (decodeBits_computable.comp decodeSecond_computable))
  obtain ⟨cmap, hmap⟩ := oracle_output_map_le A g hg
  obtain ⟨cignore, hignore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cchain, hchain⟩ := oracle_string_chain_quantitative A
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  refine ⟨(cmap : ℝ) + (cignore : ℝ) + cchain + clog, ?_⟩
  intro w r
  have hgpair : g (pairCode w (natBits r)) = f (w, r) := by
    simp [g, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmapNat :
      oracleComplexity A (f (w, r)) ≤
        oracleComplexity A (pairCode w (natBits r)) + cmap := by
    simpa only [oracleComplexity, hgpair] using
      hmap (pairCode w (natBits r)) []
  have hignoreNat :
      oraclePrefixComplexityNat A (natBits r) w ≤
        oracleNatComplexity A r + cignore := by
    simpa only [oracleNatComplexity, oracleComplexity] using hignore (natBits r) w
  have hmapReal :
      (oracleComplexity A (f (w, r)) : ℝ) ≤
        (oracleComplexity A (pairCode w (natBits r)) : ℝ) + cmap := by
    exact_mod_cast hmapNat
  have hignoreReal :
      (oraclePrefixComplexityNat A (natBits r) w : ℝ) ≤
        (oracleNatComplexity A r : ℝ) + cignore := by
    exact_mod_cast hignoreNat
  have hchainReal := (hchain w (natBits r)).1
  have hlogReal := hlog r
  linarith

/-- A finite family of computable transformations shares one
oracle-relative complexity constant, independent of its finite
advice, its string argument and its precision parameter.
Lutz–Lutz (2018), Theorem 3, finite grid advice. -/
theorem oracle_precision_parameter_finite_cost
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ) (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a)) :
    ∃ c : ℝ, ∀ (a : ι) (w : BitString) (r : ℕ),
      (oracleComplexity A (f a (w, r)) : ℝ) ≤
        (oracleComplexity A w : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  classical
  let C : ι → ℝ := fun a =>
    Classical.choose (oracle_precision_parameter_cost A (f a) (hf a))
  let S : Finset ℝ := Finset.univ.image C
  let a₀ : ι := Classical.choice inferInstance
  have hS : S.Nonempty := by
    refine ⟨C a₀, ?_⟩
    exact Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩
  refine ⟨S.max' hS, ?_⟩
  intro a w r
  have hc :
      (oracleComplexity A (f a (w, r)) : ℝ) ≤
        (oracleComplexity A w : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C a :=
    (Classical.choose_spec
      (oracle_precision_parameter_cost A (f a) (hf a))) w r
  have hmem : C a ∈ S :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hmax : C a ≤ S.max' hS := Finset.le_max' S (C a) hmem
  linarith


/-- The logarithm at r+1 is bounded by the larger precision
allowance at r+2. See the numerical overhead estimates
used in Lutz–Lutz (2018), Appendix A. -/
private theorem oracle_advice_log_bound (r : ℕ) :
    2 * Real.logb 2 ((r : ℝ) + 1) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) := by
  have hle :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
      (by linarith)
  have hpos : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  linarith


/-- The square-root pairing of a precision r with one of k advice
indices has twice-logarithmic description overhead in r, with
all k-dependence absorbed into a constant.
Lutz–Lutz (2018), Appendix A, self-delimiting parameters. -/
private theorem oracle_advice_pair_log_bound (r a k : ℕ) (ha : a < k) :
    2 * Real.logb 2 ((Nat.pair r a : ℝ) + 1) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) +
        4 * Real.logb 2 ((k : ℝ) + 1) := by
  have hmax : max r a + 1 ≤ r + k := by
    rcases le_total r a with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have hpair : Nat.pair r a + 1 ≤ (r + k) ^ 2 := by
    have hlt := Nat.pair_lt_max_add_one_sq r a
    have hsq : (max r a + 1) ^ 2 ≤ (r + k) ^ 2 :=
      Nat.pow_le_pow_left hmax 2
    omega
  have hpairReal :
      (Nat.pair r a : ℝ) + 1 ≤ ((r : ℝ) + (k : ℝ)) ^ 2 := by
    exact_mod_cast hpair
  have hlarge :
      (r : ℝ) + (k : ℝ) ≤
        ((k : ℝ) + 1) * ((r : ℝ) + 2) := by
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonneg hr hk]
  have hpow :
      ((r : ℝ) + (k : ℝ)) ^ 2 ≤
        (((k : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlarge 2
  have hlog :
      Real.logb 2 ((Nat.pair r a : ℝ) + 1) ≤
        Real.logb 2
          ((((k : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
      (hpairReal.trans hpow)
  calc
    2 * Real.logb 2 ((Nat.pair r a : ℝ) + 1) ≤
        2 * Real.logb 2
          ((((k : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 4 * Real.logb 2 ((r : ℝ) + 2) +
          4 * Real.logb 2 ((k : ℝ) + 1) := by
      rw [Real.logb_pow,
        Real.logb_mul
          (show ((k : ℝ) + 1) ≠ 0 by positivity)
          (show ((r : ℝ) + 2) ≠ 0 by positivity)]
      ring

/-- The packed interpreter of a computable string-precision-advice
decoder is computable; the second natural argument uses Nat.unpair.
Lutz–Lutz (2018), Appendix A. -/
private theorem oracle_advice_pack_computable
    (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable
      (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2)) :
    Computable (fun z : BitString × ℕ =>
      F z.1 (Nat.unpair z.2).1 (Nat.unpair z.2).2) := by
  have hpair :
      Computable (fun z : BitString × ℕ => Nat.unpair z.2) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have hfirst :
      Computable (fun z : BitString × ℕ => (Nat.unpair z.2).1) :=
    Computable.fst.comp hpair
  have hsecond :
      Computable (fun z : BitString × ℕ => (Nat.unpair z.2).2) :=
    Computable.snd.comp hpair
  have hargs :
      Computable (fun z : BitString × ℕ =>
        ((z.1, (Nat.unpair z.2).1), (Nat.unpair z.2).2)) :=
    (Computable.fst.pair hfirst).pair hsecond
  exact hF.comp hargs

/-- Packing the precision and the bounded advice as Nat.pair gives
the requested four-logarithm overhead for relative plain prefix
complexity. Lutz–Lutz (2018), Appendix A. -/
theorem oracle_advice_cost_pair
    (A : Set ℕ)
    (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable
      (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ c : ℝ, ∀ (s : BitString) (r a : ℕ), a < k →
      (oracleComplexity A (F s r a) : ℝ) ≤
        (oracleComplexity A s : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_cost A
    (fun z : BitString × ℕ =>
      F z.1 (Nat.unpair z.2).1 (Nat.unpair z.2).2)
    (oracle_advice_pack_computable F hF)
  refine ⟨c + 4 * Real.logb 2 ((k : ℝ) + 1), ?_⟩
  intro s r a ha
  have h := hc s (Nat.pair r a)
  simp only [Nat.unpair_pair] at h
  have hlog := oracle_advice_pair_log_bound r a k ha
  linarith

/-- A computable decoding of one string, one precision and one of
k finite advice symbols costs at most four binary logarithms
of the precision, plus a constant fixed before the data.
This uses oracle-relative plain prefix complexity K^A(s)=K^A(s|[]).
Lutz–Lutz (2018), Theorem 3 and Appendix A, coding estimates. -/
theorem oracle_advice_cost
    (A : Set ℕ)
    (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable
      (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ c : ℝ, ∀ (s : BitString) (r a : ℕ), a < k →
      (oracleComplexity A (F s r a) : ℝ) ≤
        (oracleComplexity A s : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c :=
  oracle_advice_cost_pair A F hF k

/-- A computable transformation of a string and a precision costs
one self-delimiting description of the precision also when the
output is described relative to an arbitrary conditional string.
Lutz–Lutz (2018), Appendix A, conditional prefix coding. -/
theorem oracle_precision_parameter_conditional_cost
    (A : Set ℕ)
    (f : BitString × ℕ → BitString) (hf : Computable f) :
    ∃ c : ℝ, ∀ (s y : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A (f (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let g : BitString → BitString := fun w =>
    f (decodeFirst w, decodeBits (decodeSecond w))
  have hg : Computable g :=
    hf.comp (decodeFirst_computable.pair
      (decodeBits_computable.comp decodeSecond_computable))
  obtain ⟨cmap, hmap⟩ := oracle_output_map_le A g hg
  obtain ⟨cweak, hweak⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cchain, hchain⟩ := oracle_chain_upper A
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  refine ⟨(cmap : ℝ) + (cweak : ℝ) + (cchain : ℝ) + clog, ?_⟩
  intro s y r
  let stage := Kolmogorov.prefixCondComplexityContext y s
    (oraclePrefixComplexityNat A s y)
  have hgpair :
      g (pairCode s (natBits r)) = f (s, r) := by
    simp [g, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmapNat :
      oraclePrefixComplexityNat A (f (s, r)) y ≤
        oraclePrefixComplexityNat A (pairCode s (natBits r)) y +
          cmap := by
    simpa only [hgpair] using hmap (pairCode s (natBits r)) y
  have hchainENat :
      (oraclePrefixComplexityNat A (pairCode s (natBits r)) y : ENat) ≤
        (oraclePrefixComplexityNat A s y : ENat) +
          (oraclePrefixComplexityNat A (natBits r) stage : ENat) +
            (cchain : ENat) := by
    rw [oraclePrefixComplexity_coe A (pairCode s (natBits r)) y,
      oraclePrefixComplexity_coe A s y,
      oraclePrefixComplexity_coe A (natBits r) stage]
    exact hchain y s (natBits r)
  have hchainNat :
      oraclePrefixComplexityNat A (pairCode s (natBits r)) y ≤
        oraclePrefixComplexityNat A s y +
          oraclePrefixComplexityNat A (natBits r) stage +
            cchain :=
    ENat.natCast_le_natCast.mp
      (by simpa only [Nat.cast_add] using hchainENat)
  have hweakNat :
      oraclePrefixComplexityNat A (natBits r) stage ≤
        oracleNatComplexity A r + cweak := by
    simpa only [oracleNatComplexity, oracleComplexity] using hweak (natBits r) stage
  have hmapReal :
      (oraclePrefixComplexityNat A (f (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode s (natBits r)) y : ℝ) +
          cmap := by
    exact_mod_cast hmapNat
  have hchainReal :
      (oraclePrefixComplexityNat A (pairCode s (natBits r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          (oraclePrefixComplexityNat A (natBits r) stage : ℝ) +
            cchain := by
    exact_mod_cast hchainNat
  have hweakReal :
      (oraclePrefixComplexityNat A (natBits r) stage : ℝ) ≤
        (oracleNatComplexity A r : ℝ) + cweak := by
    exact_mod_cast hweakNat
  have hlogReal := hlog r
  linarith

/-- Uniform conditional coding for one of finitely many computable
transformations of a string and a precision. The finite choice
adds only a constant before the conditional data are known.
Lutz–Lutz (2018), Appendix A. -/
theorem oracle_precision_parameter_conditional_finite_cost
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ) (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a)) :
    ∃ c : ℝ, ∀ (a : ι) (s y : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A (f a (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  classical
  let C : ι → ℝ := fun a =>
    Classical.choose (oracle_precision_parameter_conditional_cost
      A (f a) (hf a))
  let S : Finset ℝ := Finset.univ.image C
  let a₀ : ι := Classical.choice inferInstance
  have hS : S.Nonempty := by
    refine ⟨C a₀, ?_⟩
    exact Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩
  refine ⟨S.max' hS, ?_⟩
  intro a s y r
  have hc :
      (oraclePrefixComplexityNat A (f a (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C a :=
    (Classical.choose_spec
      (oracle_precision_parameter_conditional_cost A (f a) (hf a))) s y r
  have hmem : C a ∈ S :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hmax : C a ≤ S.max' hS := Finset.le_max' S (C a) hmem
  linarith


/-- Packing a precision and one of finitely many advice values also
preserves conditional oracle prefix complexity up to four binary
logarithms and a constant independent of the condition.
Lutz–Lutz (2018), Theorem 3 and Appendix A. -/
theorem oracle_advice_cost_conditional_pair
    (A : Set ℕ)
    (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable
      (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ c : ℝ, ∀ (s y : BitString) (r a : ℕ), a < k →
      (oraclePrefixComplexityNat A (F s r a) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_conditional_cost A
    (fun z : BitString × ℕ =>
      F z.1 (Nat.unpair z.2).1 (Nat.unpair z.2).2)
    (oracle_advice_pack_computable F hF)
  refine ⟨c + 4 * Real.logb 2 ((k : ℝ) + 1), ?_⟩
  intro s y r a ha
  have h := hc s y (Nat.pair r a)
  simp only [Nat.unpair_pair] at h
  have hlog := oracle_advice_pair_log_bound r a k ha
  linarith

/-- A computable finite-advice decoder preserves relative conditional
prefix complexity up to four binary logarithms of the precision and
one fixed constant, uniformly in its output string and condition.
Lutz–Lutz (2018), Theorem 3, conditional coding estimate. -/
theorem oracle_advice_cost_conditional
    (A : Set ℕ)
    (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable
      (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ c : ℝ, ∀ (s y : BitString) (r a : ℕ), a < k →
      (oraclePrefixComplexityNat A (F s r a) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c :=
  oracle_advice_cost_conditional_pair A F hF k


/-- To bound the max-over-condition/min-over-output precision
complexity from above, it suffices to supply a legal output for
every legal rational condition, with one uniform complexity bound.
Lutz–Lutz (2018), Section 4, equation (4.2). -/
theorem conditionalPrecisionComplexityNat_le_of_approximants
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (r s B : ℕ)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s →
        ∃ i : ℕ,
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
            oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m i)
              (euclideanCanonicalIndex n j) ≤ B) :
    conditionalPrecisionComplexityNat m n hm hn A x y r s ≤ B := by
  have hb :
      conditionalPrecisionComplexity m n hm hn A x y r s ≤
        (B : ENat) := by
    unfold conditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change (conditionalPrecisionComplexity
    m n hm hn A x y r s).toNat ≤ B
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (conditionalPrecisionComplexity_finite m n hm hn A x y r s)]
  exact hb

/-- To bound the max-over-condition/min-over-output complexity
from below, choose one rational condition and lower-bound the
complexities of every legal output for that condition.
Lutz–Lutz (2018), Section 4, equation (4.2). -/
theorem conditionalPrecisionComplexityNat_ge_of_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (r s B j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s)
    (h : ∀ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r →
        B ≤ oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j)) :
    B ≤ conditionalPrecisionComplexityNat m n hm hn A x y r s := by
  have hinner :
      (B : ENat) ≤
        (⨅ i : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
            (oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m i)
              (euclideanCanonicalIndex n j) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast h i hi
  have hb :
      (B : ENat) ≤
        conditionalPrecisionComplexity m n hm hn A x y r s := by
    unfold conditionalPrecisionComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj hinner)
  change B ≤ (conditionalPrecisionComplexity
    m n hm hn A x y r s).toNat
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (conditionalPrecisionComplexity_finite m n hm hn A x y r s)]
  exact hb

end Kolmogorov.PointToSet
