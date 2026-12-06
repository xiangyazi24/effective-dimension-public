/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Oracle.LiteralLength

/-!
# Nearby rational codes with a literal precision header

A rational point within a fixed multiple of `2^{-r}` of a Euclidean point `z`
describes `z` at precision `r` once the precision `r` itself is supplied. The
library form `advisedPrecisionComplexityNat_le_nearby_rationalCode` charges
`c log₂ (r+2) + c` for this. Here the precision is supplied as a literal binary
string with a self-delimiting length header, so the overhead is

  `|bits r| + 2 log₂ (|bits r| + 1) + c = log₂ r + O(log log r)`,

with coefficient `1` in front of `log₂ r`. This sharper window is what lets the
Fiedler–Stull Lemma 14 enumeration reach the printed coefficient
`4(c₁+1)/σ`.

References: Lutz–Lutz (2018), Appendix A (conditional prefix coding);
Lutz–Stull (2020), Lemma 3.1 (grid reconstruction).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Length of the literal self-delimiting description of a precision `r`:
its binary digits plus a doubled length header. -/
def literalPrecisionLength (r : ℕ) : ℝ :=
  ((natBits r).length : ℝ) + 2 * Real.logb 2 (((natBits r).length : ℝ) + 1)

theorem literalPrecisionLength_nonneg (r : ℕ) : 0 ≤ literalPrecisionLength r := by
  unfold literalPrecisionLength
  have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ ((natBits r).length : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) (natBits r).length; linarith)
  positivity

/-- A computable transformation of a string and a precision costs one literal
self-delimiting description of the precision, uniformly in the condition.
Lutz–Lutz (2018), Appendix A. -/
theorem oracle_precision_parameter_conditional_literal_cost
    (A : Set ℕ)
    (f : BitString × ℕ → BitString) (hf : Computable f) :
    ∃ c : ℝ, ∀ (s y : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A (f (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) + literalPrecisionLength r + c := by
  let g : BitString → BitString := fun w =>
    f (decodeFirst w, decodeBits (decodeSecond w))
  have hg : Computable g :=
    hf.comp (decodeFirst_computable.pair
      (decodeBits_computable.comp decodeSecond_computable))
  obtain ⟨cmap, hmap⟩ := oracle_output_map_le A g hg
  obtain ⟨cchain, hchain⟩ := oracle_chain_upper A
  obtain ⟨clit, hlit⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cmap : ℝ) + (cchain : ℝ) + clit, ?_⟩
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
  have hlitR := hlit (natBits r) stage
  unfold literalPrecisionLength
  linarith

/-- The finite-choice form of
`oracle_precision_parameter_conditional_literal_cost`. -/
theorem oracle_precision_parameter_conditional_literal_finite_cost
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ) (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a)) :
    ∃ c : ℝ, ∀ (a : ι) (s y : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A (f a (s, r)) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) + literalPrecisionLength r + c := by
  classical
  let C : ι → ℝ := fun a =>
    Classical.choose (oracle_precision_parameter_conditional_literal_cost
      A (f a) (hf a))
  let S : Finset ℝ := Finset.univ.image C
  let a₀ : ι := Classical.choice inferInstance
  have hS : S.Nonempty :=
    ⟨C a₀, Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩⟩
  refine ⟨S.max' hS, ?_⟩
  intro a s y r
  have hc := (Classical.choose_spec
      (oracle_precision_parameter_conditional_literal_cost A (f a) (hf a))) s y r
  have hmax : C a ≤ S.max' hS :=
    Finset.le_max' S (C a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  change _ ≤ _ + _ + C a at hc
  linarith

private theorem literal_advisedPrecisionComplexityNat_le_of_center
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) (i : ℕ)
    (hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r) :
    advisedPrecisionComplexityNat d A z r σ ≤
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex d i)) σ := by
  have hle :
      advisedPrecisionComplexity d A z r σ ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    unfold advisedPrecisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold advisedPrecisionComplexityNat
  exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

private theorem literal_nearby_computable (d k a : ℕ) : Computable (fun v : BitString × ℕ =>
      rationalConditionalNearbyCode d v.1 (v.2 + k) a) := by
  have h1 : Computable (fun v : BitString × ℕ => v.2 + k) :=
    (Primrec.nat_add.comp Primrec.snd (Primrec.const k)).to_comp
  have h2 : Computable (fun v : BitString × ℕ => ((v.1, v.2 + k), a)) :=
    (Computable.fst.pair h1).pair (Computable.const a)
  have h3 := (rationalConditionalNearbyCode_computable d).comp h2
  exact h3

private theorem literal_dyadicRadius_add (r k : ℕ) :
    dyadicRadius r = (2 : ℝ) ^ k * dyadicRadius (r + k) := by
  unfold dyadicRadius
  rw [pow_add, mul_left_comm, ← mul_pow]
  norm_num

/-- For a fixed multiplicative tolerance `M`, any rational point within
`M·2^{-r}` of `z` describes `z` at precision `r` with the literal precision
overhead `|bits r| + 2 log₂(|bits r|+1)` and a constant, uniformly in the
finite advice string. Sharp form of
`advisedPrecisionComplexityNat_le_nearby_rationalCode`.
Lutz–Stull (2020), Lemma 3.1, coding step. -/
theorem advisedPrecisionComplexityNat_le_nearby_rationalCode_literal
    (d : ℕ) (A : Set ℕ) (M : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℚ) (r : ℕ),
      dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius r →
      (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d q) σ : ℝ) +
          literalPrecisionLength r + c := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = dyadicGridShift d := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ := exists_nat_gt (M * (2 : ℝ) ^ k + 2)
  have hN : M * (2 : ℝ) ^ k + 2 ≤ (N : ℝ) := hN'.le
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = lineMetricNearbyAdviceBound d N := ⟨_, rfl⟩
  have hcomp : ∀ a : Fin (B + 1), Computable (fun v : BitString × ℕ =>
      rationalConditionalNearbyCode d v.1 (v.2 + k) a.val) :=
    fun a => literal_nearby_computable d k a.val
  have : Nonempty (Fin (B + 1)) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨c, hc⟩ := oracle_precision_parameter_conditional_literal_finite_cost A
    (fun a : Fin (B + 1) => fun v : BitString × ℕ =>
      rationalConditionalNearbyCode d v.1 (v.2 + k) a.val)
    hcomp
  refine ⟨c, ?_⟩
  intro σ z q r hnear
  have hnear' : dist (rationalEuclideanPoint q) z ≤
      (M * (2 : ℝ) ^ k) * dyadicRadius (r + k) := by
    rw [literal_dyadicRadius_add r k] at hnear
    linarith only [hnear]
  obtain ⟨a, ha, hcode⟩ :=
    lineMetricNearbyGrid_code d z q (M * (2 : ℝ) ^ k) (r + k) N hN hnear'
  rw [← hB] at ha
  let V := rationalEuclideanVectorCode d (realDyadicGrid z (r + k))
  let i : ℕ := decodeBits V
  have hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r := by
    have h := Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)
    rw [← hk] at h
    simpa only [i, V, euclideanPresentation_rationalVectorCode_center] using h
  have hcenter := literal_advisedPrecisionComplexityNat_le_of_center d A z r σ i hi
  have hcan : natBits (euclideanCanonicalIndex d i) = V := by
    dsimp only [i]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [V, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  rw [hcan] at hcenter
  have hcenterR : (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
      (oraclePrefixComplexityNat A V σ : ℝ) := by exact_mod_cast hcenter
  have h := hc ⟨a, Nat.lt_succ_of_lt ha⟩ (rationalEuclideanVectorCode d q) σ r
  change (oraclePrefixComplexityNat A
      (rationalConditionalNearbyCode d (rationalEuclideanVectorCode d q) (r + k) a) σ : ℝ) ≤ _
    at h
  rw [hcode] at h
  exact hcenterR.trans h

end

end Kolmogorov.PointToSet
