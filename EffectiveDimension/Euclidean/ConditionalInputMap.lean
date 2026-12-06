/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def inputTransferCode (d : ℕ) (g : BitString → BitString → BitString)
    (w : BitString) : BitString :=
  pairCode
    (natBits (euclideanCanonicalIndex d
      (decodeBits (g (decodeFirst (decodeFirst w)) (decodeSecond w)))))
    (decodeSecond (decodeFirst w))

private theorem inputTransferCode_computable (d : ℕ)
    (g : BitString → BitString → BitString) (hg : Computable₂ g) :
    Computable (inputTransferCode d g) := by
  have hq := decodeFirst_computable.comp decodeFirst_computable
  have hσ := decodeSecond_computable.comp decodeFirst_computable
  have hg' := (Computable₂.comp hg hq decodeSecond_computable)
  have hidx := (euclideanCanonicalIndex_computable d).comp
    (decodeBits_computable.comp hg')
  have hcode := natBits_computable.comp hidx
  have hpair := pairCode_computable.comp (hcode.pair hσ)
  exact hpair.of_eq (fun _ => rfl)

/-- Finite-centre condition transfer. The overhead is the complexity of the
additional description, not its literal length without a self-delimiting
convention. The ambient finite advice is preserved as conditional input. -/
theorem advisedConditionalPrecisionComplexityNat_le_of_input_map
    (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (A : Set ℕ) (g : BitString → BitString → BitString)
    (hg : Computable₂ g) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m))
      (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin d))
      (r a b : ℕ) (σ τ : BitString),
      (∀ j : ℕ, dist ((euclideanPresentation n).ι j) z < dyadicRadius a →
        dist ((euclideanPresentation d).ι
          (decodeBits (g (natBits (euclideanCanonicalIndex n j)) τ))) u <
            dyadicRadius b) →
      advisedConditionalPrecisionComplexityNat m n hm hn A x z r a σ ≤
        advisedConditionalPrecisionComplexityNat m d hm hd A x u r b σ +
          oracleComplexity A τ + c := by
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le A
    (inputTransferCode d g) (inputTransferCode_computable d g hg)
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  refine ⟨cMap + cRemove, ?_⟩
  intro x z u r a b σ τ hCenters
  apply advisedConditionalPrecisionComplexityNat_le_of_centers
  intro j hj
  let q := natBits (euclideanCanonicalIndex n j)
  let k := decodeBits (g q τ)
  obtain ⟨i, hi, hCost⟩ :=
    advisedConditionalPrecisionComplexityNat_output_at_condition
      m d hm hd A x u r b σ k (hCenters j hj)
  refine ⟨i, hi, ?_⟩
  let w := natBits (euclideanCanonicalIndex m i)
  have h₁ := hRemove w (pairCode q σ) τ
  have h₂ := hMap w (pairCode (pairCode q σ) τ)
  simp only [inputTransferCode, decodeFirst_pairCode, decodeSecond_pairCode] at h₂
  change oraclePrefixComplexityNat A w
    (pairCode (natBits (euclideanCanonicalIndex d k)) σ) ≤ _ at hCost
  change oraclePrefixComplexityNat A w (pairCode q σ) ≤ _
  change oraclePrefixComplexityNat A w (pairCode (pairCode q σ) τ) ≤
    oraclePrefixComplexityNat A w
      (pairCode (natBits (euclideanCanonicalIndex d k)) σ) + cMap at h₂
  omega

/-- Compose an initial conditional output with a second conditional program,
whose context is computed from the original input, first output, and an
additional finite description. No string is charged as an oracle. -/
theorem oracle_two_stage_condition_map_le
    (A : Set ℕ) (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ w q v τ : BitString,
      oraclePrefixComplexityNat A w q ≤
        oraclePrefixComplexityNat A v q +
        oraclePrefixComplexityNat A w (f (pairCode (pairCode q v) τ)) +
        oracleComplexity A τ + c := by
  obtain ⟨cProj, hProj⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le A f hf
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  refine ⟨cProj + ⌈cChain⌉₊ + cMap + cRemove, ?_⟩
  intro w q v τ
  have hP := hProj (pairCode v w) q
  rw [decodeSecond_pairCode] at hP
  have hR := hRemove w (pairCode q v) τ
  have hM := hMap w (pairCode (pairCode q v) τ)
  have hN : oraclePrefixComplexityNat A (pairCode v w) q ≤
      oraclePrefixComplexityNat A v q +
        oraclePrefixComplexityNat A w (pairCode q v) + ⌈cChain⌉₊ := by
    have h := (hChain q v w).1.trans
      (add_le_add le_rfl (Nat.le_ceil cChain))
    exact_mod_cast h
  omega

/-- A finite-precision two-stage bound. The finite second-stage description
may depend on the input centre and the first output centre, so long as its
cost has a uniform bound. The second stage need not use one fixed program. -/
theorem advisedConditionalPrecisionComplexityNat_two_stage
    (m n e d : ℕ) (hm : 0 < m) (hn : 0 < n) (he : 0 < e) (hd : 0 < d)
    (A : Set ℕ) (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin e))
      (u : EuclideanSpace ℝ (Fin d))
      (r a s b T : ℕ) (σ : BitString),
      (∀ j l : ℕ,
        dist ((euclideanPresentation n).ι j) y < dyadicRadius a →
        dist ((euclideanPresentation e).ι l) z < dyadicRadius s →
        ∃ τ : BitString, oracleComplexity A τ ≤ T ∧
          ∃ k : ℕ, dist ((euclideanPresentation d).ι k) u < dyadicRadius b ∧
            f (pairCode (pairCode
              (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
              (natBits (euclideanCanonicalIndex e l))) τ) =
              pairCode (natBits (euclideanCanonicalIndex d k)) σ) →
      advisedConditionalPrecisionComplexityNat m n hm hn A x y r a σ ≤
        advisedConditionalPrecisionComplexityNat e n he hn A z y s a σ +
        advisedConditionalPrecisionComplexityNat m d hm hd A x u r b σ + T + c := by
  obtain ⟨c, hc⟩ := oracle_two_stage_condition_map_le A f hf
  refine ⟨c, ?_⟩
  intro x y z u r a s b T σ hCenters
  apply advisedConditionalPrecisionComplexityNat_le_of_centers
  intro j hj
  obtain ⟨l, hl, h₁⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
    e n he hn A z y s a σ j hj
  obtain ⟨τ, hτ, k, hk, hMap⟩ := hCenters j l hj hl
  obtain ⟨i, hi, h₂⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
    m d hm hd A x u r b σ k hk
  refine ⟨i, hi, ?_⟩
  have h := hc (natBits (euclideanCanonicalIndex m i))
    (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
    (natBits (euclideanCanonicalIndex e l)) τ
  rw [hMap] at h
  omega

/-- Condition-ball inclusion is an exact max–min bound. This is useful
when changing a high-precision condition to a nearby coarser condition. -/
theorem advisedConditionalPrecisionComplexityNat_le_of_condition_ball
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (y z : EuclideanSpace ℝ (Fin n)) (r a b : ℕ) (σ : BitString)
    (h : dyadicRadius a + dist y z ≤ dyadicRadius b) :
    advisedConditionalPrecisionComplexityNat m n hm hn A x y r a σ ≤
      advisedConditionalPrecisionComplexityNat m n hm hn A x z r b σ := by
  apply advisedConditionalPrecisionComplexityNat_le_of_centers
  intro j hj
  have hj' : dist ((euclideanPresentation n).ι j) z < dyadicRadius b :=
    (dist_triangle _ y z).trans_lt ((add_lt_add_of_lt_of_le hj le_rfl).trans_le h)
  exact advisedConditionalPrecisionComplexityNat_output_at_condition
    m n hm hn A x z r b σ j hj'



end Kolmogorov.PointToSet
