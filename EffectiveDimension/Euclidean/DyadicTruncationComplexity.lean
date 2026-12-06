/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionPrecision
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.PrecisionOutputSensitivity
import EffectiveDimension.Line.AdvisedChain

/-!
# Sharp precision and dyadic truncation comparisons

Lutz–Stull, arXiv:1612.00143, Lemma A.1 and Corollaries A.2–A.3, and
Stull, arXiv:2102.00134, Lemma 3 and Corollaries 4–5. The comparisons charge the
prefix complexity of each precision parameter used by the decoder.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem decodeBits_natBits_eq (i : ℕ) : decodeBits (natBits i) = i :=
  decodeBits_natBits i

private theorem oracle_pair_conditional_add_plain_le (A : Set ℕ) :
    ∃ c : ℕ, ∀ u v ctx : BitString,
      oraclePrefixComplexityNat A (pairCode u v) ctx ≤
        oraclePrefixComplexityNat A u ctx + oracleComplexity A v + c := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cIgnore, hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨⌈cChain⌉₊ + cIgnore, fun u v ctx => ?_⟩
  have hNat : oraclePrefixComplexityNat A (pairCode u v) ctx ≤
      oraclePrefixComplexityNat A u ctx +
        oraclePrefixComplexityNat A v (pairCode ctx u) + ⌈cChain⌉₊ := by
    have h := (hChain ctx u v).1.trans
      (add_le_add le_rfl (Nat.le_ceil cChain))
    exact_mod_cast h
  have hPlain : oraclePrefixComplexityNat A v (pairCode ctx u) ≤
      oracleComplexity A v + cIgnore :=
    hIgnore v (pairCode ctx u)
  omega

/-- Bounded finite advice adds a constant to a shortest description of the scale.
The same decoder can be used on the program output or on the conditional input. -/
private theorem oracle_dyadic_advice_cost
    (A : Set ℕ) (F : BitString → ℕ → ℕ → BitString)
    (hF : Computable (fun z : (BitString × ℕ) × ℕ => F z.1.1 z.1.2 z.2))
    (bound : ℕ) :
    ∃ c : ℕ, ∀ (u v : BitString) (r a : ℕ), a < bound →
      (oraclePrefixComplexityNat A (F u r a) v ≤
        oraclePrefixComplexityNat A u v + oracleNatComplexity A r + c) ∧
      (oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (F v r a) + oracleNatComplexity A r + c) := by
  let G : BitString → BitString := fun w =>
    F (decodeFirst w) (decodeBits (decodeFirst (decodeSecond w)))
      (decodeBits (decodeSecond (decodeSecond w)))
  have hG : Computable G := by
    exact hF.comp ((decodeFirst_computable.pair
      (decodeBits_computable.comp
        (decodeFirst_computable.comp decodeSecond_computable))).pair
      (decodeBits_computable.comp
        (decodeSecond_computable.comp decodeSecond_computable)))
  obtain ⟨cPair, hPair⟩ := oracle_pair_conditional_add_plain_le A
  obtain ⟨cOut, hOut⟩ := oracle_output_map_le A G hG
  obtain ⟨cIn, hIn⟩ := oracle_condition_map_le A G hG
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  let M := (Finset.range bound).sup (oracleNatComplexity A)
  refine ⟨M + cPair + cPair + cOut + cIn + cRemove, ?_⟩
  intro u v r a ha
  let τ := pairCode (natBits r) (natBits a)
  have hτ : oracleComplexity A τ ≤ oracleNatComplexity A r + M + cPair := by
    have h := hPair (natBits r) (natBits a) []
    change oracleComplexity A τ ≤ oracleNatComplexity A r +
      oracleNatComplexity A a + cPair at h
    have hM : oracleNatComplexity A a ≤ M :=
      Finset.le_sup (f := oracleNatComplexity A) (Finset.mem_range.mpr ha)
    omega
  have hG_eval (w : BitString) : G (pairCode w τ) = F w r a := by
    simp only [G, τ, decodeFirst_pairCode, decodeSecond_pairCode, decodeBits_natBits_eq]
  have hout := hOut (pairCode u τ) v
  have hin := hIn u (pairCode v τ)
  rw [hG_eval] at hout hin
  have h₁ := hPair u τ v
  have h₂ := hRemove u v τ
  constructor <;> omega

/-- Precision complexity and dyadic truncation differ by at most one scale
description and a constant, uniformly over all finite conditions. -/
theorem fixedConditionPrecisionComplexity_dyadicTruncation
    (A : Set ℕ) (m : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ) (ctx : BitString),
      (fixedConditionPrecisionComplexityNat m A x r ctx ≤
        oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r)) ctx +
          oracleNatComplexity A r + c) ∧
      (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r)) ctx ≤
        fixedConditionPrecisionComplexityNat m A x r ctx +
          oracleNatComplexity A r + c) := by
  obtain ⟨cRefine, hRefine⟩ := oracle_dyadic_advice_cost A
    (rationalConditionalRefinementCode m) (rationalConditionalRefinementCode_computable m)
    (refinementAdviceBound m)
  obtain ⟨cNearby, hNearby⟩ := oracle_dyadic_advice_cost A
    (rationalConditionalNearbyCode m) (rationalConditionalNearbyCode_computable m)
    (nearbyAdviceBound m)
  refine ⟨cRefine + cNearby, fun x r ctx => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha, heq⟩ := rationalConditionalRefinementCode_exists x r
    have h := (hRefine (rationalEuclideanVectorCode m (realDyadicGrid x r)) ctx r a ha).1
    rw [heq] at h
    have hball := Metric.mem_ball.mp (realDyadicGrid_mem_ball x r)
    have hpoint := fixedConditionPrecisionComplexityNat_le m A x r ctx _ hball
    omega
  · obtain ⟨q, hq, hmin⟩ := fixedConditionPrecisionComplexityNat_attained m A x r ctx
    obtain ⟨a, ha, heq⟩ := rationalConditionalNearbyCode_exists x q r
      (Metric.mem_ball.mpr hq)
    have h := (hNearby (rationalEuclideanVectorCode m q) ctx r a ha).1
    rw [heq, ← hmin] at h
    omega

/-- Lutz–Stull, arXiv:1612.00143, Lemma A.1, relative to an arbitrary base oracle. -/
theorem lutzStull_lemmaA1 (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (q : Fin n → ℚ) (r : ℕ),
      |(rationalConditionPrecisionComplexityNat m n A x r q : ℤ) -
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n q) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + c := by
  obtain ⟨c, hc⟩ := fixedConditionPrecisionComplexity_dyadicTruncation A m
  refine ⟨c, fun x q r => ?_⟩
  have h := hc x r (rationalEuclideanVectorCode n q)
  change
    (rationalConditionPrecisionComplexityNat m n A x r q ≤ _ ∧
      _ ≤ rationalConditionPrecisionComplexityNat m n A x r q +
        oracleNatComplexity A r + c) at h
  rw [abs_le]
  omega

private theorem rationalEuclideanPoint_decode_natBits (d i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d (natBits i)) =
      (euclideanPresentation d).ι i := by
  unfold rationalEuclideanVectorDecode
  rw [decodeBits_natBits_eq i]
  rfl

private theorem rationalEuclideanVectorCode_decode_natBits (d i : ℕ) :
    rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d (natBits i)) =
      natBits (euclideanCanonicalIndex d i) := by
  unfold rationalEuclideanVectorDecode rationalEuclideanVectorCode euclideanCanonicalIndex
  rw [decodeBits_natBits_eq i]
  rfl

/-- Lutz–Stull, arXiv:1612.00143, Corollary A.2, relative to an arbitrary base oracle. -/
theorem lutzStull_corollaryA2 (A : Set ℕ) (m : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      |(precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℤ) -
        (oracleComplexity A
          (rationalEuclideanVectorCode m (realDyadicGrid x r)) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + c := by
  obtain ⟨cGrid, hGrid⟩ := fixedConditionPrecisionComplexity_dyadicTruncation A m
  obtain ⟨cCanon, hCanon⟩ := euclideanPrecisionComplexity_canonical_attained A m
  refine ⟨cGrid + cCanon, fun x r => ?_⟩
  obtain ⟨q, hq, hmin⟩ := fixedConditionPrecisionComplexityNat_attained m A x r []
  have h₁ := euclideanPrecisionComplexity_le_rationalVectorCode A m x r q hq
  change precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) ≤
    oraclePrefixComplexityNat A (rationalEuclideanVectorCode m q) [] at h₁
  obtain ⟨i, hi, hcode⟩ := hCanon x r
  have hp : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode m (natBits i))) x <
      dyadicRadius r := by rwa [rationalEuclideanPoint_decode_natBits]
  have h₂ := fixedConditionPrecisionComplexityNat_le m A x r [] _ hp
  rw [rationalEuclideanVectorCode_decode_natBits] at h₂
  change fixedConditionPrecisionComplexityNat m A x r [] ≤
    oracleNatComplexity A (euclideanCanonicalIndex m i) at h₂
  rw [← hmin] at h₁
  have h := hGrid x r []
  change
    (fixedConditionPrecisionComplexityNat m A x r [] ≤
      oracleComplexity A (rationalEuclideanVectorCode m (realDyadicGrid x r)) +
        oracleNatComplexity A r + cGrid) ∧
    (oracleComplexity A (rationalEuclideanVectorCode m (realDyadicGrid x r)) ≤
      fixedConditionPrecisionComplexityNat m A x r [] + oracleNatComplexity A r + cGrid) at h
  rw [abs_le]
  omega

/-- Lutz–Stull, arXiv:1612.00143, Corollary A.3, in all dimensions and at independent scales. -/
theorem lutzStull_corollaryA3 (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ),
      |(euclideanConditionPrecisionNat m n A x y r s : ℤ) -
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n (realDyadicGrid y s)) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + oracleNatComplexity A s + c := by
  obtain ⟨cGrid, hGrid⟩ := fixedConditionPrecisionComplexity_dyadicTruncation A m
  obtain ⟨cNearby, hNearby⟩ := oracle_dyadic_advice_cost A
    (rationalConditionalNearbyCode n) (rationalConditionalNearbyCode_computable n)
    (nearbyAdviceBound n)
  obtain ⟨cRefine, hRefine⟩ := oracle_dyadic_advice_cost A
    (rationalConditionalRefinementCode n) (rationalConditionalRefinementCode_computable n)
    (refinementAdviceBound n)
  refine ⟨cGrid + cNearby + cRefine, fun x y r s => ?_⟩
  let u := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let v := rationalEuclideanVectorCode n (realDyadicGrid y s)
  let P := euclideanConditionPrecision m n A x y r s
  let B := oraclePrefixComplexityNat A u v + oracleNatComplexity A r +
    oracleNatComplexity A s + (cGrid + cNearby + cRefine)
  have hUpper : P ≤ (B : ENat) := by
    change (⨆ j : ℕ, ⨆ (_ : dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
      fixedConditionPrecisionComplexity m A x r (natBits (euclideanCanonicalIndex n j))) ≤
      (B : ENat)
    refine iSup_le fun j => iSup_le fun hj => ?_
    let q := rationalEuclideanVectorDecode n (natBits j)
    have hball : rationalEuclideanPoint q ∈ Metric.ball y (dyadicRadius s) := by
      apply Metric.mem_ball.mpr
      dsimp only [q]
      rwa [rationalEuclideanPoint_decode_natBits]
    obtain ⟨a, ha, heq⟩ := rationalConditionalNearbyCode_exists y q s hball
    have hnear := (hNearby u (rationalEuclideanVectorCode n q) s a ha).2
    rw [heq] at hnear
    change oraclePrefixComplexityNat A u
        (rationalEuclideanVectorCode n (rationalEuclideanVectorDecode n (natBits j))) ≤
      oraclePrefixComplexityNat A u v + oracleNatComplexity A s + cNearby at hnear
    rw [rationalEuclideanVectorCode_decode_natBits] at hnear
    have hgrid := (hGrid x r (natBits (euclideanCanonicalIndex n j))).1
    change fixedConditionPrecisionComplexityNat m A x r
      (natBits (euclideanCanonicalIndex n j)) ≤
        oraclePrefixComplexityNat A u (natBits (euclideanCanonicalIndex n j)) +
          oracleNatComplexity A r + cGrid at hgrid
    have hB : fixedConditionPrecisionComplexityNat m A x r
        (natBits (euclideanCanonicalIndex n j)) ≤ B := by
      dsimp only [B]
      omega
    rw [← fixedConditionPrecisionComplexityNat_coe]
    exact_mod_cast hB
  have hP : P ≠ ⊤ := euclideanConditionPrecision_finite m n A x y r s
  have hUpperNat : P.toNat ≤ B := by
    apply ENat.natCast_le_natCast.mp
    rwa [ENat.natCast_toNat hP]
  let q := realDyadicGrid y (s + dyadicGridShift n)
  let j := decodeBits (rationalEuclideanVectorCode n q)
  have hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s := by
    simpa only [j, q, euclideanPresentation_rationalVectorCode_center] using
      Metric.mem_ball.mp (realDyadicGrid_mem_ball y s)
  have hcode : natBits (euclideanCanonicalIndex n j) = rationalEuclideanVectorCode n q := by
    dsimp only [j]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp only [rationalEuclideanVectorCode, decodeBits_natBits_eq]
  have hPj : fixedConditionPrecisionComplexity m A x r
      (rationalEuclideanVectorCode n q) ≤ P := by
    change _ ≤ (⨆ j : ℕ, ⨆ (_ : dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
      fixedConditionPrecisionComplexity m A x r (natBits (euclideanCanonicalIndex n j)))
    rw [← hcode]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  have hPjNat :
      fixedConditionPrecisionComplexityNat m A x r (rationalEuclideanVectorCode n q) ≤
        P.toNat :=
    ENat.toNat_le_toNat hPj hP
  obtain ⟨a, ha, heq⟩ := rationalConditionalRefinementCode_exists y s
  have hrefine := (hRefine u v s a ha).2
  change rationalConditionalRefinementCode n v s a =
    rationalEuclideanVectorCode n q at heq
  rw [heq] at hrefine
  have hgrid := (hGrid x r (rationalEuclideanVectorCode n q)).2
  change oraclePrefixComplexityNat A u (rationalEuclideanVectorCode n q) ≤
    fixedConditionPrecisionComplexityNat m A x r (rationalEuclideanVectorCode n q) +
      oracleNatComplexity A r + cGrid at hgrid
  change |(P.toNat : ℤ) - (oraclePrefixComplexityNat A u v : ℤ)| ≤ _
  rw [abs_le]
  dsimp only [B] at hUpperNat
  omega

/-- Stull, arXiv:2102.00134, Lemma 3, relative to an arbitrary base oracle. -/
theorem stull_lemma3 (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (q : Fin n → ℚ) (r : ℕ),
      |(rationalConditionPrecisionComplexityNat m n A x r q : ℤ) -
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n q) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + c :=
  lutzStull_lemmaA1 A m n

/-- Stull, arXiv:2102.00134, Corollary 4, relative to an arbitrary base oracle. -/
theorem stull_corollary4 (A : Set ℕ) (m : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      |(precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℤ) -
        (oracleComplexity A
          (rationalEuclideanVectorCode m (realDyadicGrid x r)) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + c :=
  lutzStull_corollaryA2 A m

/-- Stull, arXiv:2102.00134, Corollary 5, relative to an arbitrary base oracle. -/
theorem stull_corollary5 (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ),
      |(euclideanConditionPrecisionNat m n A x y r s : ℤ) -
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x r))
          (rationalEuclideanVectorCode n (realDyadicGrid y s)) : ℤ)| ≤
      (oracleNatComplexity A r : ℤ) + oracleNatComplexity A s + c :=
  lutzStull_corollaryA3 A m n

end Kolmogorov.PointToSet
