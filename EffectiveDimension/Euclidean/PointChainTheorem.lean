/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison

/-!
# Conditional grid coding and the chain rule for Euclidean points

A condition-side finite-advice inequality, together with dyadic-grid
reconstruction, compares the max-min conditional precision complexity
with the conditional prefix complexity of the coarse grid codes.
The comparison is the conditional coding step in Lutz–Lutz (2018),
Section 4, Theorem 3
(`conditionalPrecisionComplexity_coarseGridCode_equiv`).

Chain rule for Euclidean points, with the condition-first order:
`euclideanPointChain_with_conditionCode` bounds the precision complexity of the appended point
by the precision complexity of `y` plus the conditional precision complexity of `x` given `y`,
up to `16 log₂ (r + 2)` and a constant; the converse inequality carries the additional term
`2 log₂ (c_y + 1)`, where `c_y` is the complexity of the coarse grid code of `y`. For `y` in the cube `[-1, 1]^n` the
complexity of the coarse grid code of `y` is linearly bounded in the precision
(`oracle_coarseGrid_complexity_linear_bounded`), which turns the logarithm of the grid-code
complexity into a logarithmic term and gives the chain rule for bounded conditions
(`euclideanPointChain_bounded_condition`) without further hypotheses.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

private theorem conditionAdvicePair_log_bound
    (r a k : ℕ) (ha : a < k) :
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
      (by positivity) (hpairReal.trans hpow)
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

/-- If a conditional string is computably obtained from the original
condition, a precision, and one of finitely many advice indices, then
the original conditional oracle prefix complexity is at most the
transformed one plus four binary logarithms of the precision and
a uniform constant. Lutz–Lutz (2018), Appendix A, condition coding. -/
theorem oracle_condition_advice_cost
    (A : Set ℕ)
    (G : BitString → ℕ → ℕ → BitString)
    (hG : Computable
      (fun z : (BitString × ℕ) × ℕ => G z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ c : ℝ, ∀ (u y : BitString) (r a : ℕ), a < k →
      (oraclePrefixComplexityNat A u y : ℝ) ≤
        (oraclePrefixComplexityNat A u (G y r a) : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  let g : BitString → BitString := fun w =>
    G (decodeFirst w)
      (Nat.unpair (decodeBits (decodeSecond w))).1
      (Nat.unpair (decodeBits (decodeSecond w))).2
  have hnat :
      Computable (fun w : BitString =>
        decodeBits (decodeSecond w)) :=
    decodeBits_computable.comp decodeSecond_computable
  have hunpair :
      Computable (fun w : BitString =>
        Nat.unpair (decodeBits (decodeSecond w))) :=
    Primrec.unpair.to_comp.comp hnat
  have hargs :
      Computable (fun w : BitString =>
        ((decodeFirst w,
          (Nat.unpair (decodeBits (decodeSecond w))).1),
          (Nat.unpair (decodeBits (decodeSecond w))).2)) :=
    (decodeFirst_computable.pair
      (Computable.fst.comp hunpair)).pair
      (Computable.snd.comp hunpair)
  have hg : Computable g := hG.comp hargs
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le A g hg
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound A
  refine ⟨(cMap : ℝ) + (cRemove : ℝ) + cLog +
    4 * Real.logb 2 ((k : ℝ) + 1), ?_⟩
  intro u y r a ha
  have heval :
      g (pairCode y (natBits (Nat.pair r a))) = G y r a := by
    simp [g, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits, Nat.unpair_pair]
  have hmap :
      oraclePrefixComplexityNat A u
          (pairCode y (natBits (Nat.pair r a))) ≤
        oraclePrefixComplexityNat A u (G y r a) + cMap := by
    simpa only [heval] using
      hMap u (pairCode y (natBits (Nat.pair r a)))
  have hremove :
      oraclePrefixComplexityNat A u y ≤
        oraclePrefixComplexityNat A u
          (pairCode y (natBits (Nat.pair r a))) +
          oracleNatComplexity A (Nat.pair r a) + cRemove := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hRemove u y (natBits (Nat.pair r a))
  have hcost :
      oraclePrefixComplexityNat A u y ≤
        oraclePrefixComplexityNat A u (G y r a) +
          oracleNatComplexity A (Nat.pair r a) +
            cRemove + cMap := by
    omega
  have hcostReal :
      (oraclePrefixComplexityNat A u y : ℝ) ≤
        (oraclePrefixComplexityNat A u (G y r a) : ℝ) +
          (oracleNatComplexity A (Nat.pair r a) : ℝ) +
            (cRemove : ℝ) + (cMap : ℝ) := by
    exact_mod_cast hcost
  have hpair := conditionAdvicePair_log_bound r a k ha
  have hlog := hLog (Nat.pair r a)
  linarith

private theorem computable_rational_grid_coordinates
    {α : Type*} [Primcodable α] {d : ℕ}
    (f : α → Fin d → ℚ)
    (hf : ∀ j : Fin d, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α =>
      List.Vector.ofFn (fun j : Fin d => f a j)) :=
    Computable.vector_ofFn hf
  exact (Primrec.vector_get'.to_comp.comp hv).of_eq
    (fun a => by funext j; simp only [List.Vector.get_ofFn])

private def rationalDyadicOffsetCode
    (d : ℕ) (s : BitString) (r k a : ℕ) : BitString :=
  rationalEuclideanVectorCode d
    (fun j =>
      rationalEuclideanVectorDecode d s j +
        rationalEuclideanVectorDecode d (natBits a) j *
          ((2 : ℚ) ^ (r + k))⁻¹)

private theorem rationalDyadicOffsetCode_computable
    (d k : ℕ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      rationalDyadicOffsetCode d z.1.1 z.1.2 k z.2) := by
  have hs :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorDecode d z.1.1) :=
    (rationalEuclideanVectorDecode_computable d).comp
      (Computable.fst.comp Computable.fst)
  have ha :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorDecode d (natBits z.2)) :=
    (rationalEuclideanVectorDecode_computable d).comp
      (natBits_computable.comp Computable.snd)
  have hr :
      Computable (fun z : (BitString × ℕ) × ℕ => z.1.2 + k) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable.snd.comp Computable.fst) (Computable.const k)
  have hpow :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        ((2 : ℚ) ^ (z.1.2 + k))⁻¹) :=
    computable_rational_dyadic_unit.comp hr
  have hcoord (j : Fin d) :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorDecode d z.1.1 j +
          rationalEuclideanVectorDecode d (natBits z.2) j *
            ((2 : ℚ) ^ (z.1.2 + k))⁻¹) := by
    have hbase := Computable.fin_app.comp hs (Computable.const j)
    have hdelta := Computable.fin_app.comp ha (Computable.const j)
    have hscaled := computable₂_ratMul.comp hdelta hpow
    exact computable₂_ratAdd.comp hbase hscaled
  have hv := computable_rational_grid_coordinates
    (fun z : (BitString × ℕ) × ℕ => fun j =>
      rationalEuclideanVectorDecode d z.1.1 j +
        rationalEuclideanVectorDecode d (natBits z.2) j *
          ((2 : ℚ) ^ (z.1.2 + k))⁻¹) hcoord
  exact (rationalEuclideanVectorCode_computable d).comp hv

/-- Decode a bounded signed offset and add it to the rational
coarse grid at precision r. The offset is supplied in its
Primcodable rational-vector code. Lutz–Lutz (2018), Theorem 3, G2. -/
noncomputable def rationalConditionalNearbyCode
    (d : ℕ) (s : BitString) (r a : ℕ) : BitString :=
  rationalDyadicOffsetCode d (rationalCoarseGridCode d s r) r 0 a

/-- The signed-offset reconstruction algorithm is computable
uniformly in its rational input code, precision and advice code.
Lutz–Lutz (2018), Theorem 3, G2. -/
theorem rationalConditionalNearbyCode_computable (d : ℕ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      rationalConditionalNearbyCode d z.1.1 z.1.2 z.2) := by
  have hc :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalCoarseGridCode d z.1.1 z.1.2) :=
    (rationalCoarseGridCode_computable d).comp Computable.fst
  have hargs :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        ((rationalCoarseGridCode d z.1.1 z.1.2, z.1.2), z.2)) :=
    (hc.pair (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hcomposite := (rationalDyadicOffsetCode_computable d 0).comp hargs
  exact hcomposite

/-- Decode bounded fractional refinement bits to reconstruct a
fine dyadic rational vector from a coarse one at precision r.
Lutz–Lutz (2018), Theorem 3, G1. -/
def rationalConditionalRefinementCode
    (d : ℕ) (s : BitString) (r a : ℕ) : BitString :=
  rationalDyadicOffsetCode d s r (dyadicGridShift d) a

/-- Refinement by an encoded finite remainder vector is computable
jointly in the coarse code, precision, and remainder code.
Lutz–Lutz (2018), Theorem 3, G1. -/
theorem rationalConditionalRefinementCode_computable (d : ℕ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      rationalConditionalRefinementCode d z.1.1 z.1.2 z.2) :=
  rationalDyadicOffsetCode_computable d (dyadicGridShift d)

/-- A dimension-only bound for the canonical codes of ternary
signed-offset vectors. Lutz–Lutz (2018), Theorem 3, G2. -/
noncomputable def nearbyAdviceBound (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin 3)).sup
    (fun b => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((b j).val : ℚ) - 1))) + 1

/-- A dimension-only bound for the canonical codes of bounded
dyadic-refinement remainder vectors. Lutz–Lutz (2018), Theorem 3, G1. -/
noncomputable def refinementAdviceBound (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin (2 ^ dyadicGridShift d))).sup
    (fun b => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((b j).val : ℚ)))) + 1

/-- Every rational approximation in the strict Euclidean r-ball
computably determines the exact signed coarse grid from one of
finitely many coordinate offsets, with a dimension-only advice
bound. Lutz–Lutz (2018), Theorem 3, G2. -/
theorem rationalConditionalNearbyCode_exists {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d))
    (p : Fin d → ℚ) (r : ℕ)
    (hp : rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r)) :
    ∃ a : ℕ, a < nearbyAdviceBound d ∧
      rationalConditionalNearbyCode d
        (rationalEuclideanVectorCode d p) r a =
      rationalEuclideanVectorCode d (realDyadicGrid z r) := by
  classical
  obtain ⟨e, he, hgrid⟩ := realDyadicGrid_of_nearby_rational z p r hp
  let b : Fin d → Fin 3 :=
    fun j => ⟨(e j + 1).toNat, by
      have h := he j
      omega⟩
  let a : ℕ := decodeBits (rationalEuclideanVectorCode d
    (fun j => ((b j).val : ℚ) - 1))
  have ha : a < nearbyAdviceBound d := by
    change a < (Finset.univ : Finset (Fin d → Fin 3)).sup
      (fun b' => decodeBits (rationalEuclideanVectorCode d
        (fun j => ((b' j).val : ℚ) - 1))) + 1
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f := fun b' : Fin d → Fin 3 => decodeBits (rationalEuclideanVectorCode d
        (fun j => ((b' j).val : ℚ) - 1))) (Finset.mem_univ b))
  have hdecode :
      rationalEuclideanVectorDecode d (natBits a) =
        (fun j => ((b j).val : ℚ) - 1) := by
    have hbits : natBits a = rationalEuclideanVectorCode d
        (fun j => ((b j).val : ℚ) - 1) := by
      simp [a, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [hbits]
    exact rationalEuclideanVectorDecode_code d _
  refine ⟨a, ha, ?_⟩
  unfold rationalConditionalNearbyCode rationalDyadicOffsetCode
  rw [rationalCoarseGridCode_vector,
    rationalEuclideanVectorDecode_code, hdecode]
  congr 1
  funext j
  have hej := he j
  have hb : (((b j).val : ℚ) - 1) = (e j : ℚ) := by
    have hv : (((b j).val : ℕ) : ℤ) = e j + 1 := by
      change ((e j + 1).toNat : ℤ) = e j + 1
      exact Int.toNat_of_nonneg (by omega)
    have hi : (((b j).val : ℤ) - 1) = e j := by omega
    exact_mod_cast hi
  have heqj :
      realDyadicGrid z r j =
        ((⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
          (2 : ℚ) ^ r :=
    congrArg (fun v : Fin d → ℚ => v j) hgrid
  change rationalDyadicGrid p r j +
    (((b j).val : ℚ) - 1) * ((2 : ℚ) ^ (r + 0))⁻¹ =
      realDyadicGrid z r j
  rw [add_zero, hb, heqj]
  have hfloor :
      ⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ =
        ⌊p j * (2 : ℚ) ^ r⌋ := by
    norm_cast
  rw [hfloor]
  simp only [rationalDyadicGrid, rationalDyadicFloor]
  push_cast
  ring

/-- The fine signed grid of any Euclidean point is reconstructed
from its coarse grid and one of finitely many refinement vectors,
with a dimension-only advice bound. Lutz–Lutz (2018), Theorem 3, G1. -/
theorem rationalConditionalRefinementCode_exists {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∃ a : ℕ, a < refinementAdviceBound d ∧
      rationalConditionalRefinementCode d
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) r a =
      rationalEuclideanVectorCode d
        (realDyadicGrid z (r + dyadicGridShift d)) := by
  classical
  obtain ⟨e, he, hnum⟩ :=
    realDyadicGrid_precision_refinement z r (dyadicGridShift d)
  let b : Fin d → Fin (2 ^ dyadicGridShift d) :=
    fun j => ⟨(e j).toNat, by
      have hpow :
          (((2 : ℕ) ^ dyadicGridShift d : ℕ) : ℤ) =
            (2 : ℤ) ^ dyadicGridShift d := by norm_cast
      have hnat : ((e j).toNat : ℤ) = e j :=
        Int.toNat_of_nonneg (he j).1
      have hbound := (he j).2
      omega⟩
  let a : ℕ := decodeBits (rationalEuclideanVectorCode d
    (fun j => ((b j).val : ℚ)))
  have ha : a < refinementAdviceBound d := by
    change a <
      (Finset.univ : Finset (Fin d → Fin (2 ^ dyadicGridShift d))).sup
        (fun b' => decodeBits (rationalEuclideanVectorCode d
          (fun j => ((b' j).val : ℚ)))) + 1
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f := fun b' : Fin d → Fin (2 ^ dyadicGridShift d) =>
        decodeBits (rationalEuclideanVectorCode d
          (fun j => ((b' j).val : ℚ)))) (Finset.mem_univ b))
  have hdecode :
      rationalEuclideanVectorDecode d (natBits a) =
        (fun j => ((b j).val : ℚ)) := by
    have hbits : natBits a = rationalEuclideanVectorCode d
        (fun j => ((b j).val : ℚ)) := by
      simp [a, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [hbits]
    exact rationalEuclideanVectorDecode_code d _
  refine ⟨a, ha, ?_⟩
  unfold rationalConditionalRefinementCode rationalDyadicOffsetCode
  rw [rationalEuclideanVectorDecode_code, hdecode]
  congr 1
  funext j
  have hb : ((b j).val : ℚ) = (e j : ℚ) := by
    have hcast : ((e j).toNat : ℤ) = e j :=
      Int.toNat_of_nonneg (he j).1
    exact_mod_cast hcast
  beta_reduce
  rw [hb]
  have hcast :
      (⌊z j * (2 : ℝ) ^ (r + dyadicGridShift d)⌋ : ℚ) =
        (⌊z j * (2 : ℝ) ^ r⌋ : ℚ) *
          (2 : ℚ) ^ dyadicGridShift d + (e j : ℚ) := by
    exact_mod_cast hnum j
  simp only [realDyadicGrid, realDyadicFloor]
  rw [hcast, pow_add]
  have hzeroR : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hzeroS : (2 : ℚ) ^ dyadicGridShift d ≠ 0 := by positivity
  field_simp [hzeroR, hzeroS]

/-- The maximum over all admissible rational conditions is bounded
by conditional complexity of the coarse-grid codes. The same
output-side refinement is legal for every condition, while a
dimension-bounded signed offset reconstructs the condition grid.
Lutz–Lutz (2018), Theorem 3, conditional grid comparison. -/
theorem conditionalPrecisionComplexityNat_le_coarseGridConditional
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨cRef, hRef⟩ := oracle_advice_cost_conditional A
    (rationalConditionalRefinementCode m)
    (rationalConditionalRefinementCode_computable m)
    (refinementAdviceBound m)
  obtain ⟨cNear, hNear⟩ := oracle_condition_advice_cost A
    (rationalConditionalNearbyCode n)
    (rationalConditionalNearbyCode_computable n)
    (nearbyAdviceBound n)
  refine ⟨|cRef| + |cNear| + 1, ?_⟩
  intro x y r
  let U := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid y r)
  let t : ℝ :=
    8 * Real.logb 2 ((r : ℝ) + 2) + |cRef| + |cNear|
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith [abs_nonneg cRef, abs_nonneg cNear]
  have hall (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius r) :
      ∃ i : ℕ,
        dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
          oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) ≤
              oraclePrefixComplexityNat A U V + ⌈t⌉₊ := by
    let q : Fin n → ℚ :=
      (@Encodable.decode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hq : rationalEuclideanPoint q ∈
        Metric.ball y (dyadicRadius r) := by
      apply Metric.mem_ball.mpr
      simpa only [q, euclideanPresentation_center_rationalVector] using hj
    obtain ⟨aNear, haNear, hbNear⟩ :=
      rationalConditionalNearbyCode_exists y q r hq
    obtain ⟨aRef, haRef, hbRef⟩ :=
      rationalConditionalRefinementCode_exists x r
    let i : ℕ := decodeBits
      (rationalEuclideanVectorCode m
        (realDyadicGrid x (r + dyadicGridShift m)))
    have hi :
        dist ((euclideanPresentation m).ι i) x < dyadicRadius r := by
      simpa only [i, euclideanPresentation_rationalVectorCode_center] using
        (Metric.mem_ball.mp (realDyadicGrid_mem_ball x r))
    refine ⟨i, hi, ?_⟩
    have hcodei :
        natBits (euclideanCanonicalIndex m i) =
          rationalEuclideanVectorCode m
            (realDyadicGrid x (r + dyadicGridShift m)) := by
      dsimp only [i]
      rw [euclideanCanonicalIndex_rationalVectorCode]
      simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    have hcodej :
        natBits (euclideanCanonicalIndex n j) =
          rationalEuclideanVectorCode n q := rfl
    have hcost :
        oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) =
          oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode m
              (realDyadicGrid x (r + dyadicGridShift m)))
            (rationalEuclideanVectorCode n q) := by
      simp only [oracleConditionalIndexComplexity, hcodei, hcodej]
    have href := hRef U (rationalEuclideanVectorCode n q)
      r aRef haRef
    rw [hbRef] at href
    have hnear := hNear U (rationalEuclideanVectorCode n q)
      r aNear haNear
    rw [hbNear] at hnear
    have hreal :
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m
            (realDyadicGrid x (r + dyadicGridShift m)))
          (rationalEuclideanVectorCode n q) : ℝ) ≤
          (oraclePrefixComplexityNat A U V : ℝ) + t := by
      dsimp only [t]
      linarith [le_abs_self cRef, le_abs_self cNear]
    have hcast :
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ℝ) ≤
          (oraclePrefixComplexityNat A U V : ℝ) + (⌈t⌉₊ : ℝ) := by
      rw [hcost]
      linarith [hreal, Nat.le_ceil t]
    exact_mod_cast hcast
  have hupper :=
    conditionalPrecisionComplexityNat_le_of_approximants
      m n hm hn A x y r r
        (oraclePrefixComplexityNat A U V + ⌈t⌉₊) hall
  have hupperR :
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (oraclePrefixComplexityNat A U V : ℝ) + (⌈t⌉₊ : ℝ) := by
    exact_mod_cast hupper
  have hceil : (⌈t⌉₊ : ℝ) < t + 1 :=
    Nat.ceil_lt_add_one ht
  dsimp only [t] at hceil
  linarith

/-- For a legal fine-grid condition, an output of conditional
complexity no greater than the max-over-conditions value exists.
The statement uses the lower eliminator, rather than interchanging
the minimum over outputs and the maximum over conditions.
See Lutz–Lutz (2018), Section 4, equation (4.2). -/
private theorem conditionalPrecisionComplexityNat_output_for_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius r) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
            conditionalPrecisionComplexityNat m n hm hn A x y r r := by
  classical
  let K := conditionalPrecisionComplexityNat m n hm hn A x y r r
  by_contra hnone
  have hbound (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r) :
      K + 1 ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) := by
    by_contra hbad
    have hle :
        oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) ≤ K := by
      omega
    exact hnone ⟨i, hi, hle⟩
  have hcontra :=
    conditionalPrecisionComplexityNat_ge_of_condition
      m n hm hn A x y r r (K + 1) j hj hbound
  change K + 1 ≤ K at hcontra
  omega


/-- The coarse-grid conditional complexity is at most the
max-over-rational-conditions precision complexity plus logarithmic
overhead. A legal fine-grid condition witnesses one member of the
maximum; an output minimizing for that condition is transformed
using bounded signed offsets. Lutz–Lutz (2018), Theorem 3, G3cond. -/
theorem oracle_coarseGridConditional_le_conditionalPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode m (realDyadicGrid x r))
        (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨cOut, hOut⟩ := oracle_advice_cost_conditional A
    (rationalConditionalNearbyCode m)
    (rationalConditionalNearbyCode_computable m)
    (nearbyAdviceBound m)
  obtain ⟨cCond, hCond⟩ := oracle_condition_advice_cost A
    (rationalConditionalRefinementCode n)
    (rationalConditionalRefinementCode_computable n)
    (refinementAdviceBound n)
  refine ⟨|cOut| + |cCond|, ?_⟩
  intro x y r
  let U := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid y r)
  let q : Fin n → ℚ :=
    realDyadicGrid y (r + dyadicGridShift n)
  let j : ℕ := decodeBits (rationalEuclideanVectorCode n q)
  have hj :
      dist ((euclideanPresentation n).ι j) y < dyadicRadius r := by
    simpa only [j, q, euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball y r))
  obtain ⟨i, hi, hcost⟩ :=
    conditionalPrecisionComplexityNat_output_for_condition
      m n hm hn A x y r j hj
  let p : Fin m → ℚ :=
    (@Encodable.decode (Fin m → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp :
      rationalEuclideanPoint p ∈ Metric.ball x (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [p, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨aOut, haOut, hbOut⟩ :=
    rationalConditionalNearbyCode_exists x p r hp
  obtain ⟨aCond, haCond, hbCond⟩ :=
    rationalConditionalRefinementCode_exists y r
  have hcodei :
      natBits (euclideanCanonicalIndex m i) =
        rationalEuclideanVectorCode m p := rfl
  have hcodej :
      natBits (euclideanCanonicalIndex n j) =
        rationalEuclideanVectorCode n q := by
    dsimp only [j]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hcostNat :
      oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m p)
          (rationalEuclideanVectorCode n q) ≤
        conditionalPrecisionComplexityNat m n hm hn A x y r r := by
    simpa only [oracleConditionalIndexComplexity, hcodei, hcodej] using
      hcost
  have hcostR :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode m p)
        (rationalEuclideanVectorCode n q) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) := by
    exact_mod_cast hcostNat
  have hout := hOut (rationalEuclideanVectorCode m p)
    (rationalEuclideanVectorCode n q) r aOut haOut
  rw [hbOut] at hout
  have hcondition := hCond U V r aCond haCond
  rw [hbCond] at hcondition
  linarith [le_abs_self cOut, le_abs_self cCond]

/-- The maximum-over-conditions conditional precision complexity
and the conditional complexity of the two signed coarse dyadic-grid
codes agree up to a logarithmic precision term, uniformly over both
points. See Lutz–Lutz (2018), Theorem 3, grid comparison. -/
theorem conditionalPrecisionComplexity_coarseGridCode_equiv
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ :=
    conditionalPrecisionComplexityNat_le_coarseGridConditional
      m n hm hn A
  obtain ⟨c₂, h₂⟩ :=
    oracle_coarseGridConditional_le_conditionalPrecisionComplexityNat
      m n hm hn A
  refine ⟨max c₁ c₂, ?_⟩
  intro x y r
  constructor
  · exact (h₁ x y r).trans (by gcongr; exact le_max_left c₁ c₂)
  · exact (h₂ x y r).trans (by gcongr; exact le_max_right c₁ c₂)

/-- The oracle-relative Euclidean point chain rule with the
precise logarithmic string-chain remainder retained. This holds
without a boundedness assumption on the conditional point.
The bounded-condition form of Lutz–Lutz (2018), Theorem 3
follows once the coarse condition-grid code has a linear
description-length estimate in the precision. -/
theorem euclideanPointChain_with_conditionCode
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          16 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          16 * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2
            ((oracleComplexity A
              (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1) +
          c) := by
  obtain ⟨cJoint, hJoint⟩ :=
    euclideanAppend_coarseGridCode_equiv A m n
  obtain ⟨cY, hY⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A n
  obtain ⟨cCond, hCond⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv m n hm hn A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  refine ⟨cJoint + cY + cCond + cChain, ?_⟩
  intro x y r
  let U := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid y r)
  have hxy := hJoint x y r
  have hy := hY y r
  have hc := hCond x y r
  have hs := hChain V U
  constructor
  · linarith [hxy.1, hy.2, hc.2, hs.1]
  · linarith [hxy.2, hy.1, hc.1, hs.2]

/-- A linear bound on the size of the condition-grid description
turns the string-chain correction into a logarithmic precision
allowance. See Lutz–Lutz (2018), Theorem 3, bounded condition. -/
theorem oracle_coarseGrid_complexity_log_of_linear_bound
    (A : Set ℕ) (n : ℕ)
    (M : ℝ) (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (h :
      (oracleComplexity A
        (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1 ≤
        M * ((r : ℝ) + 2)) :
    2 * Real.logb 2
        ((oracleComplexity A
          (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1) ≤
      2 * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 M := by
  have hlog :
      Real.logb 2
          ((oracleComplexity A
            (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1) ≤
        Real.logb 2 (M * ((r : ℝ) + 2)) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity) h
  rw [Real.logb_mul (ne_of_gt hM)
    (show (r : ℝ) + 2 ≠ 0 by positivity)] at hlog
  linarith


/-- A uniform linear description bound for signed grids of bounded
condition points implies the oracle-relative Euclidean point chain
rule with logarithmic error. The quantified estimate is uniform in
the output point, the bounded condition point and the precision.
See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanPointChain_of_linearConditionGrid
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (M : ℝ) (hM : 0 < M)
    (hlinear : ∀ (y : EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin n, -(1 : ℝ) ≤ y j ∧ y j ≤ 1) →
      ∀ r : ℕ,
        (oracleComplexity A
          (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1 ≤
          M * ((r : ℝ) + 2)) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (∀ j : Fin n, -(1 : ℝ) ≤ y j ∧ y j ≤ 1) →
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          18 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          18 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₀, hchain⟩ :=
    euclideanPointChain_with_conditionCode m n hm hn A
  refine ⟨c₀ + max 0 (2 * Real.logb 2 M), ?_⟩
  intro x y r hy
  have hpoint := hchain x y r
  have hcode :=
    oracle_coarseGrid_complexity_log_of_linear_bound A n M hM y r
      (hlinear y hy r)
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hmax₀ : 0 ≤ max (0 : ℝ) (2 * Real.logb 2 M) :=
    le_max_left _ _
  have hmaxM :
      2 * Real.logb 2 M ≤ max (0 : ℝ) (2 * Real.logb 2 M) :=
    le_max_right _ _
  constructor
  · linarith [hpoint.1, hlog, hmax₀]
  · linarith [hpoint.2, hcode, hmaxM]


/-- The numerator of a signed dyadic floor in the interval [-1,1]
becomes a natural number between zero and 2^(r+1) after a shift
by 2^r. This is the bounded-coordinate coding used in
Lutz–Lutz (2018), Theorem 3. -/
private theorem signedDyadicNumerator_bounds
    (t : ℝ) (r : ℕ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ∧
      ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ≤ (2 : ℤ) ^ (r + 1) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hlo : -(2 : ℝ) ^ r ≤ t * (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.1 hp.le
    nlinarith
  have hhi : t * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.2 hp.le
    nlinarith
  have hcast :
      (((2 : ℤ) ^ r : ℤ) : ℝ) = (2 : ℝ) ^ r := by
    norm_cast
  have hfloorLo : -((2 : ℤ) ^ r) ≤ ⌊t * (2 : ℝ) ^ r⌋ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, hcast] using hlo
  have hfloorHi : ⌊t * (2 : ℝ) ^ r⌋ ≤ (2 : ℤ) ^ r := by
    have hlt :
        ⌊t * (2 : ℝ) ^ r⌋ < (2 : ℤ) ^ r + 1 :=
      (Int.floor_lt).mpr (by
        push_cast
        linarith)
    omega
  have hpow :
      (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ r + (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  constructor
  · omega
  · rw [hpow]
    omega

private theorem nat_le_two_pow_succ (r : ℕ) :
    r ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hp : 0 < 2 ^ (r + 1) := by positivity
    calc
      r + 1 ≤ 2 ^ (r + 1) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ ((r + 1) + 1) := by
        rw [pow_succ]
        omega

private theorem logb_bounded_binary (r k : ℕ)
    (hk : k ≤ 2 ^ (r + 1)) :
    Real.logb 2 ((k : ℝ) + 1) ≤ (r : ℝ) + 2 := by
  have hp : 0 < 2 ^ (r + 1) := by positivity
  have hkn : k + 1 ≤ 2 ^ (r + 2) := by
    calc
      k + 1 ≤ 2 ^ (r + 1) + 1 := Nat.add_le_add_right hk 1
      _ ≤ 2 ^ (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
        omega
  have hkr :
      (k : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hkn
  calc
    Real.logb 2 ((k : ℝ) + 1) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hkr
    _ = (r : ℝ) + 2 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

/-- A list of binary natural codes, beginning with precision r
and followed by d shifted signed dyadic numerators, determines
a rational-vector code. The decoder does not use the real point.
See Lutz–Lutz (2018), Theorem 3, bounded grid descriptions. -/
private def boundedGridWordDecoder
    (d : ℕ) (xs : List BitString) : BitString :=
  let r := decodeBits (xs.getD 0 [])
  rationalEuclideanVectorCode d
    (fun j =>
      ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
        (((2 : ℕ) ^ r : ℕ) : ℚ)) * ((2 : ℚ) ^ r)⁻¹)

private theorem boundedGridWordDecoder_computable (d : ℕ) :
    Computable (boundedGridWordDecoder d) := by
  have hread (k : ℕ) :
      Computable (fun xs : List BitString =>
        decodeBits (xs.getD k [])) :=
    decodeBits_computable.comp
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const k)).to_comp
  have hpow :
      Computable (fun xs : List BitString =>
        (2 : ℕ) ^ decodeBits (xs.getD 0 [])) :=
    comp_pow.comp (hread 0)
  have hpowRat :
      Computable (fun xs : List BitString =>
        (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp hpow
  have hinv :
      Computable (fun xs : List BitString =>
        ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable_rational_dyadic_unit.comp (hread 0)
  have hcoord (j : Fin d) :
      Computable (fun xs : List BitString =>
        ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
          (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) := by
    have hnum :=
      computable_nat_to_rat.comp (hread (j.val + 1))
    have hsub := computable₂_ratSub.comp hnum hpowRat
    exact computable₂_ratMul.comp hsub hinv
  have hvec :
      Computable (fun xs : List BitString =>
        fun j : Fin d =>
          ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
            (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
            ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable_rational_coordinates _ hcoord
  exact (rationalEuclideanVectorCode_computable d).comp hvec

/-- The oracle complexity of the coarse signed dyadic-grid code
is bounded linearly in precision, uniformly for points in the
closed coordinate cube [-1,1]^d. The constant precedes both the
point and the precision.
See Lutz–Lutz (2018), Theorem 3, bounded condition. -/
theorem oracle_coarseGrid_complexity_linear_bounded
    (A : Set ℕ) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (y : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, y j ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ r : ℕ,
          (oracleComplexity A
            (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) + 1 ≤
              M * ((r : ℝ) + 2) := by
  classical
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound A
  let F : List BitString →. BitString :=
    fun xs => Part.some (boundedGridWordDecoder d xs)
  have hF : PartrecIn {charOracle A} F :=
    (boundedGridWordDecoder_computable d).computableIn.partrecIn
  obtain ⟨cTuple, hTuple⟩ :=
    oracle_tuple_bounds_composition A (d + 1) F hF
  let M : ℝ :=
    ((d : ℝ) + 1) * (2 + |cLog|) + (cTuple : ℝ) + 2
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro y hy r
  let e : Fin d → ℕ :=
    fun j =>
      (⌊y j * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r).toNat
  have heq (j : Fin d) :
      ((e j : ℕ) : ℤ) =
        ⌊y j * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r :=
    Int.toNat_of_nonneg
      (signedDyadicNumerator_bounds (y j) r (hy j)).1
  have hebound (j : Fin d) :
      e j ≤ (2 : ℕ) ^ (r + 1) := by
    have h := (signedDyadicNumerator_bounds (y j) r (hy j)).2
    rw [← heq j] at h
    exact_mod_cast h
  let xs : List BitString :=
    natBits r :: List.ofFn (fun j : Fin d => natBits (e j))
  have hread0 :
      decodeBits (xs.getD 0 []) = r := by
    simp [xs, natBits, decodeBits_natBits]
  have hread (j : Fin d) :
      decodeBits (xs.getD (j.val + 1) []) = e j := by
    dsimp only [xs]
    rw [List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [j.isLt, natBits, decodeBits_natBits]
  have hout :
      boundedGridWordDecoder d xs =
        rationalEuclideanVectorCode d (realDyadicGrid y r) := by
    unfold boundedGridWordDecoder
    dsimp only
    congr 1
    funext j
    rw [hread0, hread j]
    have hcast :
        (e j : ℚ) =
          (⌊y j * (2 : ℝ) ^ r⌋ : ℚ) + (2 : ℚ) ^ r := by
      exact_mod_cast heq j
    change
      ((e j : ℚ) - (((2 : ℕ) ^ r : ℕ) : ℚ)) *
          ((2 : ℚ) ^ r)⁻¹ =
        (⌊y j * (2 : ℝ) ^ r⌋ : ℚ) / (2 : ℚ) ^ r
    rw [hcast]
    push_cast
    ring
  have hlen : xs.length = d + 1 := by simp [xs]
  have hmem :
      rationalEuclideanVectorCode d (realDyadicGrid y r) ∈ F xs := by
    simp [F, hout]
  have htuple :=
    hTuple xs (rationalEuclideanVectorCode d (realDyadicGrid y r))
      hlen hmem
  have htupleR :
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) ≤
        ((xs.map (oracleComplexity A)).sum : ℝ) + (cTuple : ℝ) := by
    exact_mod_cast htuple
  have hsum :
      ((xs.map (oracleComplexity A)).sum : ℝ) =
        (oracleNatComplexity A r : ℝ) +
          ∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ) := by
    simp [xs, oracleNatComplexity, List.map_ofFn, List.sum_ofFn]
  have hlogBound (k : ℕ) (hk : k ≤ 2 ^ (r + 1)) :
      (oracleNatComplexity A k : ℝ) ≤
        2 * ((r : ℝ) + 2) + cLog := by
    have h := hLog k
    have hnum := logb_bounded_binary r k hk
    linarith
  have hrBound :
      (oracleNatComplexity A r : ℝ) ≤
        2 * ((r : ℝ) + 2) + cLog :=
    hlogBound r (nat_le_two_pow_succ r)
  have heBound (j : Fin d) :
      (oracleNatComplexity A (e j) : ℝ) ≤
        2 * ((r : ℝ) + 2) + cLog :=
    hlogBound (e j) (hebound j)
  have hsumBound :
      (∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ)) ≤
        (d : ℝ) * (2 * ((r : ℝ) + 2) + cLog) := by
    calc
      (∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ)) ≤
          ∑ _j : Fin d, (2 * ((r : ℝ) + 2) + cLog) :=
        Finset.sum_le_sum (fun j _ => heBound j)
      _ = (d : ℝ) * (2 * ((r : ℝ) + 2) + cLog) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hvalue :
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) ≤
        ((d : ℝ) + 1) * (2 * ((r : ℝ) + 2) + cLog) +
          (cTuple : ℝ) := by
    rw [hsum] at htupleR
    linarith
  have hlogAbs : cLog ≤ |cLog| := le_abs_self cLog
  have hcoeff :
      0 ≤ ((d : ℝ) + 1) * |cLog| + (cTuple : ℝ) + 2 := by
    positivity
  have hrLower : 1 ≤ (r : ℝ) + 2 := by
    have hr := Nat.cast_nonneg (α := ℝ) r
    linarith
  have hlarge :=
    mul_le_mul_of_nonneg_left hrLower hcoeff
  have hlogAbsMul :
      ((d : ℝ) + 1) * cLog ≤ ((d : ℝ) + 1) * |cLog| :=
    mul_le_mul_of_nonneg_left hlogAbs (by positivity)
  dsimp [M]
  nlinarith [hlarge, hlogAbsMul]

/-- Lutz–Lutz (2018), Theorem 3: for a bounded conditional
Euclidean point y, the joint precision complexity equals the
precision complexity of y plus the maximum-over-conditions
precision complexity of x given y, to logarithmic additive
precision accuracy. The two inequalities retain their
condition-first order and one constant for every x, y, r. -/
theorem euclideanPointChain_bounded_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)),
        (∀ j : Fin n, y j ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ r : ℕ,
          ((precisionComplexityNat (euclideanPresentation (m + n)) A
              (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation n) A y
              (dyadicRadius r) : ℝ) +
            (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
              18 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
          ((precisionComplexityNat (euclideanPresentation n) A y
              (dyadicRadius r) : ℝ) +
            (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation (m + n)) A
              (euclideanAppend x y) (dyadicRadius r) : ℝ) +
              18 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain_with_conditionCode m n hm hn A
  obtain ⟨M, hM, hGrid⟩ :=
    oracle_coarseGrid_complexity_linear_bounded A n
  refine ⟨cChain + 2 * Real.logb 2 M, ?_⟩
  intro x y hy r
  have hbase := hChain x y r
  have hlog :=
    oracle_coarseGrid_complexity_log_of_linear_bound A n
      M hM y r (hGrid y hy r)
  have hpos : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hone : 1 ≤ M * ((r : ℝ) + 2) := by
    have hnn : (0 : ℝ) ≤ (oracleComplexity A
        (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) :=
      Nat.cast_nonneg _
    linarith [hGrid y hy r]
  have hMlog : 0 ≤ Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2) := by
    rw [← Real.logb_mul hM.ne' (by positivity)]
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hone
  constructor
  · linarith [hbase.1, hMlog]
  · linarith [hbase.2, hlog]


end Kolmogorov.PointToSet
