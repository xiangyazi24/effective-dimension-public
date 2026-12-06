/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.MutualInformation
import EffectiveDimension.Euclidean.PrecisionAdvice
import EffectiveDimension.Euclidean.PointChainTheorem

/-! # Finite mutual information and short recovery advice -/
namespace Kolmogorov.PointToSet

open scoped Computability

private theorem oracle_chain_upper_nat (A : Set ℕ) :
    ∃ a : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A (pairCode v u) z ≤
        oraclePrefixComplexityNat A v z +
          oraclePrefixComplexityNat A u
            (Kolmogorov.prefixCondComplexityContext z v
              (oraclePrefixComplexityNat A v z)) + a := by
  obtain ⟨a, ha⟩ := oracle_chain_upper A
  refine ⟨a, ?_⟩
  intro z v u
  have h :
      (oraclePrefixComplexityNat A (pairCode v u) z : ENat) ≤
        (oraclePrefixComplexityNat A v z : ENat) +
        (oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) : ENat) +
          (a : ENat) := by
    rw [oraclePrefixComplexity_coe A (pairCode v u) z,
      oraclePrefixComplexity_coe A v z,
      oraclePrefixComplexity_coe A u
        (Kolmogorov.prefixCondComplexityContext z v
          (oraclePrefixComplexityNat A v z))]
    exact ha z v u
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using h)


/-- Conditional composition with fixed overhead. The second program only
needs the first output, not its program length. -/
theorem oracle_condition_compose_le (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z v u : BitString),
      oraclePrefixComplexityNat A u z ≤
        oraclePrefixComplexityNat A v z + oraclePrefixComplexityNat A u v + c := by
  obtain ⟨a, ha⟩ := oracle_chain_upper_nat A
  obtain ⟨b, hb⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  let f : BitString → BitString := fun w => decodeFirst (decodeSecond w)
  have hf : Computable f := decodeFirst_computable.comp decodeSecond_computable
  obtain ⟨d, hd⟩ := oracle_condition_map_le A f hf
  refine ⟨a + b + d, ?_⟩
  intro z v u
  have h₁ := ha z v u
  have h₂ : oraclePrefixComplexityNat A u z ≤
      oraclePrefixComplexityNat A (pairCode v u) z + b := by
    simpa only [decodeSecond_pairCode] using hb (pairCode v u) z
  let k := oraclePrefixComplexityNat A v z
  have h₃ : oraclePrefixComplexityNat A u (Kolmogorov.prefixCondComplexityContext z v k) ≤
      oraclePrefixComplexityNat A u v + d := by
    simpa only [f, Kolmogorov.prefixCondComplexityContext, decodeSecond_pairCode,
      decodeFirst_pairCode] using hd u (Kolmogorov.prefixCondComplexityContext z v k)
  change oraclePrefixComplexityNat A (pairCode v u) z ≤
    k + oraclePrefixComplexityNat A u (Kolmogorov.prefixCondComplexityContext z v k) + a at h₁
  omega

private theorem recovery_arithmetic
    (KQ Kq CQP Cqp CPp CQq CqQ CQp Kpair Kswap ell a b c : ℝ)
    (h₁ : KQ + CqQ ≤ Kpair + ell + a)
    (h₂ : Kswap ≤ Kq + CQq + a)
    (h₃ : Kpair ≤ Kswap + c)
    (h₄ : Cqp ≤ CQp + CqQ + b)
    (h₅ : CQp ≤ CPp + CQP + b) :
    KQ - CQP ≤ Kq - Cqp + CPp + CQq + ell + (2 * a + 2 * b + c) := by
  linarith

/-- If `P` and `Q` can be recovered from `p` and `q` by short conditional
programs, the signed information of the recovery is at most that of the
original pair plus the two recovery costs and a logarithm only of `K(Q)`.
No logarithm of the possibly huge `K(p)` or `K(q)` occurs. -/
theorem oracle_mutual_shortRecovery_le (A : Set ℕ) :
    ∃ C : ℝ, ∀ p q P Q : BitString,
      (oracleComplexity A Q : ℝ) - (oraclePrefixComplexityNat A Q P : ℝ) ≤
        (oracleComplexity A q : ℝ) - (oraclePrefixComplexityNat A q p : ℝ) +
          (oraclePrefixComplexityNat A P p : ℝ) +
          (oraclePrefixComplexityNat A Q q : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A Q : ℝ) + 1) + C := by
  obtain ⟨a, ha⟩ := oracle_string_chain_quantitative A
  obtain ⟨b, hb⟩ := oracle_condition_compose_le A
  let swap : BitString → BitString := fun w => pairCode (decodeSecond w) (decodeFirst w)
  have hp : Computable (fun w : BitString => (decodeSecond w, decodeFirst w)) :=
    decodeSecond_computable.pair decodeFirst_computable
  have hswap : Computable swap := by
    have h := pairCode_computable.comp hp
    exact h
  obtain ⟨c, hc⟩ := oracle_output_map_le A swap hswap
  refine ⟨2 * a + 2 * b + c, ?_⟩
  intro p q P Q
  have h₁ := (ha Q q).2
  have h₂ := (ha q Q).1
  have h₃ : (oracleComplexity A (pairCode Q q) : ℝ) ≤
      (oracleComplexity A (pairCode q Q) : ℝ) + c := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    simpa only [oracleComplexity, swap, decodeFirst_pairCode, decodeSecond_pairCode]
      using hc (pairCode q Q) []
  have h₄ : (oraclePrefixComplexityNat A q p : ℝ) ≤
      (oraclePrefixComplexityNat A Q p : ℝ) +
        (oraclePrefixComplexityNat A q Q : ℝ) + b := by
        rw [← Nat.cast_add, ← Nat.cast_add]
        exact Nat.cast_le.mpr (hb p Q q)
  have h₅ : (oraclePrefixComplexityNat A Q p : ℝ) ≤
      (oraclePrefixComplexityNat A P p : ℝ) +
        (oraclePrefixComplexityNat A Q P : ℝ) + b := by
        rw [← Nat.cast_add, ← Nat.cast_add]
        exact Nat.cast_le.mpr (hb p P Q)
  exact recovery_arithmetic (oracleComplexity A Q) (oracleComplexity A q)
    (oraclePrefixComplexityNat A Q P) (oraclePrefixComplexityNat A q p)
    (oraclePrefixComplexityNat A P p) (oraclePrefixComplexityNat A Q q)
    (oraclePrefixComplexityNat A q Q) (oraclePrefixComplexityNat A Q p)
    (oracleComplexity A (pairCode Q q)) (oracleComplexity A (pairCode q Q))
    (2 * Real.logb 2 ((oracleComplexity A Q : ℝ) + 1)) a b c h₁ h₂ h₃ h₄ h₅

/-- Copying the condition to the output has uniformly constant cost. -/
theorem oracle_copyCondition_le (A : Set ℕ) :
    ∃ c : ℕ, ∀ w : BitString, oraclePrefixComplexityNat A w w ≤ c := by
  obtain ⟨c, hc⟩ := oracle_output_context_map_le A
    (fun _ v => v) Computable.snd
  obtain ⟨b, hb⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨oraclePrefixComplexityNat A [] [] + b + c, ?_⟩
  intro w
  have h₁ := hc [] w
  have h₂ := hb [] w
  omega

/-- Convert an advice-assisted change of condition to an actual short
conditional program for the reconstructed condition. -/
private theorem oracle_recover_with_boundedAdvice
    (A : Set ℕ) (G : BitString → ℕ → ℕ → BitString)
    (hG : Computable (fun z : (BitString × ℕ) × ℕ => G z.1.1 z.1.2 z.2))
    (k : ℕ) :
    ∃ C : ℝ, ∀ (p : BitString) (r a : ℕ), a < k →
      (oraclePrefixComplexityNat A (G p r a) p : ℝ) ≤
        4 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oracle_condition_advice_cost A G hG k
  obtain ⟨b, hb⟩ := oracle_copyCondition_le A
  refine ⟨c + b, ?_⟩
  intro p r a ha
  have h₁ := hc (G p r a) p r a ha
  have h₂ : (oraclePrefixComplexityNat A (G p r a) (G p r a) : ℝ) ≤ b :=
    Nat.cast_le.mpr (hb (G p r a))
  linarith only [h₁, h₂]

/-- The legal padded dyadic representative of a point is recoverable from
any legal rational approximant using logarithmic cost in the precision.
This estimate is uniform in the point and in the complexity of the approximant. -/
theorem oracle_recover_paddedGrid_le (A : Set ℕ) (d : ℕ) :
    ∃ C : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r j : ℕ),
      dist ((euclideanPresentation d).ι j) z < dyadicRadius r →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d)))
        (natBits (euclideanCanonicalIndex d j)) : ℝ) ≤
        8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c₁, hc₁⟩ := oracle_recover_with_boundedAdvice A
    (rationalConditionalNearbyCode d) (rationalConditionalNearbyCode_computable d)
    (nearbyAdviceBound d)
  obtain ⟨c₂, hc₂⟩ := oracle_recover_with_boundedAdvice A
    (rationalConditionalRefinementCode d) (rationalConditionalRefinementCode_computable d)
    (refinementAdviceBound d)
  obtain ⟨b, hb⟩ := oracle_condition_compose_le A
  refine ⟨c₁ + c₂ + b, ?_⟩
  intro z r j hj
  let q : Fin d → ℚ :=
    (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hq : rationalEuclideanPoint q ∈ Metric.ball z (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [q, euclideanPresentation_center_rationalVector] using hj
  obtain ⟨a₁, h₁, heq₁⟩ := rationalConditionalNearbyCode_exists z q r hq
  obtain ⟨a₂, h₂, heq₂⟩ := rationalConditionalRefinementCode_exists z r
  let V := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let W := rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d))
  let Y := natBits (euclideanCanonicalIndex d j)
  have hy : Y = rationalEuclideanVectorCode d q := rfl
  have hNear := hc₁ (rationalEuclideanVectorCode d q) r a₁ h₁
  rw [heq₁, ← hy] at hNear
  have hRef := hc₂ V r a₂ h₂
  change rationalConditionalRefinementCode d V r a₂ = W at heq₂
  rw [heq₂] at hRef
  have hcomp : (oraclePrefixComplexityNat A W Y : ℝ) ≤
      (oraclePrefixComplexityNat A V Y : ℝ) +
        (oraclePrefixComplexityNat A W V : ℝ) + b := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr (hb Y V W)
  change (oraclePrefixComplexityNat A V Y : ℝ) ≤ _ at hNear
  change (oraclePrefixComplexityNat A W Y : ℝ) ≤ _
  linarith only [hNear, hRef, hcomp]

/-- The legal fine grid's presentation index. -/
noncomputable def mutualPaddedIndex {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) : ℕ :=
  decodeBits (rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d)))

/-- The padded-grid index of `z` at precision `r` presents a point within dyadic radius `r`
of `z`. -/
theorem mutualPaddedIndex_legal {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    dist ((euclideanPresentation d).ι (mutualPaddedIndex z r)) z < dyadicRadius r := by
  simpa only [mutualPaddedIndex, euclideanPresentation_rationalVectorCode_center] using
    Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)

/-- The bit code of the padded-grid index of `z` at precision `r` is the rational vector code
of the dyadic grid point of `z` at precision `r` plus the grid shift. -/
theorem mutualPaddedIndex_code {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    natBits (euclideanCanonicalIndex d (mutualPaddedIndex z r)) =
      rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d)) := by
  dsimp only [mutualPaddedIndex]
  rw [euclideanCanonicalIndex_rationalVectorCode]
  simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]

/-- The signed mutual minimum is approximated by the mutual information of
the padded grid pair. The only description-size logarithm is that of the
padded second point, never that of a minimizer of mutual information. -/
theorem euclideanMutualInformation_padded_compare (A : Set ℕ) (m n : ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
      (r : ℕ),
      let P := rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))
      let Q := rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))
      let I := (euclideanMutualInformation m n A x y r : ℝ)
      let J := (oracleComplexity A Q : ℝ) - (oraclePrefixComplexityNat A Q P : ℝ)
      I ≤ J ∧ J ≤ I + 16 * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((oracleComplexity A Q : ℝ) + 1) + C := by
  obtain ⟨c₁, hc₁⟩ := oracle_recover_paddedGrid_le A m
  obtain ⟨c₂, hc₂⟩ := oracle_recover_paddedGrid_le A n
  obtain ⟨c₃, hc₃⟩ := oracle_mutual_shortRecovery_le A
  refine ⟨c₁ + c₂ + c₃, ?_⟩
  intro x y r
  dsimp only
  let P := rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))
  let Q := rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))
  have hc (i j : ℕ) :
      (euclideanRationalMutualInformation m n A i j : ℝ) =
        (oracleComplexity A (natBits (euclideanCanonicalIndex n j)) : ℝ) -
          (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex n j))
            (natBits (euclideanCanonicalIndex m i)) : ℝ) := by
    simp only [euclideanRationalMutualInformation, oracleConditionalIndexComplexity,
      Int.cast_sub, Int.cast_natCast]
  constructor
  · have h := euclideanMutualInformation_le_of_mem m n A x y r
      (mutualPaddedIndex x r) (mutualPaddedIndex y r)
      (mutualPaddedIndex_legal x r) (mutualPaddedIndex_legal y r)
    have hh : (euclideanMutualInformation m n A x y r : ℝ) ≤
        (euclideanRationalMutualInformation m n A (mutualPaddedIndex x r)
          (mutualPaddedIndex y r) : ℝ) := Int.cast_le.mpr h
    rw [hc, mutualPaddedIndex_code, mutualPaddedIndex_code] at hh
    exact hh
  · obtain ⟨i, j, hi, hj, hij⟩ := euclideanMutualInformation_attained m n A x y r
    let p := natBits (euclideanCanonicalIndex m i)
    let q := natBits (euclideanCanonicalIndex n j)
    have hx := hc₁ x r i hi
    have hy := hc₂ y r j hj
    have ht := hc₃ p q P Q
    have he : (oracleComplexity A q : ℝ) - (oraclePrefixComplexityNat A q p : ℝ) =
        (euclideanMutualInformation m n A x y r : ℝ) := by
      have hcast := congrArg (fun k : ℤ => (k : ℝ)) hij
      change (euclideanRationalMutualInformation m n A i j : ℝ) = _ at hcast
      rw [hc] at hcast
      exact hcast
    rw [he] at ht
    change (oraclePrefixComplexityNat A P p : ℝ) ≤ _ at hx
    change (oraclePrefixComplexityNat A Q q : ℝ) ≤ _ at hy
    change (oracleComplexity A Q : ℝ) - (oraclePrefixComplexityNat A Q P : ℝ) ≤
      _ + 16 * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((oracleComplexity A Q : ℝ) + 1) + _ 
    linarith only [ht, hx, hy]

/-- The two orientations of signed finite information differ by
a constant and a log of the selected first string's complexity in each
direction. The paper's orientation remains the left-hand side. -/
theorem oracle_mutual_swap_quantitative (A : Set ℕ) :
    ∃ C : ℝ, ∀ P Q : BitString,
      let J := (oracleComplexity A Q : ℝ) - (oraclePrefixComplexityNat A Q P : ℝ)
      let J' := (oracleComplexity A P : ℝ) - (oraclePrefixComplexityNat A P Q : ℝ)
      J ≤ J' + 2 * Real.logb 2 ((oracleComplexity A Q : ℝ) + 1) + C ∧
      J' ≤ J + 2 * Real.logb 2 ((oracleComplexity A P : ℝ) + 1) + C := by
  obtain ⟨a, ha⟩ := oracle_string_chain_quantitative A
  let swap : BitString → BitString := fun w => pairCode (decodeSecond w) (decodeFirst w)
  have hp : Computable (fun w : BitString => (decodeSecond w, decodeFirst w)) :=
    decodeSecond_computable.pair decodeFirst_computable
  have hs : Computable swap := by
    have hh := pairCode_computable.comp hp
    exact hh
  obtain ⟨c, hc⟩ := oracle_output_map_le A swap hs
  have hswap (u v : BitString) : (oracleComplexity A (pairCode u v) : ℝ) ≤
      (oracleComplexity A (pairCode v u) : ℝ) + c := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    simpa only [oracleComplexity, swap, decodeFirst_pairCode, decodeSecond_pairCode]
      using hc (pairCode v u) []
  refine ⟨2 * a + c, ?_⟩
  intro P Q
  dsimp only
  have hdir (u v : BitString) :
      (oracleComplexity A v : ℝ) - (oraclePrefixComplexityNat A v u : ℝ) ≤
        (oracleComplexity A u : ℝ) - (oraclePrefixComplexityNat A u v : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) + (2 * a + c) := by
    have h₁ := (ha v u).2
    have h₂ := (ha u v).1
    have h₃ := hswap v u
    linarith only [h₁, h₂, h₃]
  exact ⟨hdir P Q, hdir Q P⟩

end Kolmogorov.PointToSet
