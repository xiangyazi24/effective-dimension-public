/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PrecisionPayload
import EffectiveDimension.Euclidean.PrecisionAdvice

/-!
# Output-precision sensitivity of precision complexity

For a point x in dimension m and a fixed condition, the precision complexity at output
precision r + h is at least that at precision r. It exceeds it by at most
m * h + 2 log₂(h+1) + K(pair r h) + O(1), where K(pair r h) is the oracle complexity of the
pair of precisions. The proof refines a minimizing rational approximant by a fixed-width
payload. The same bound holds for a condition given as a rational vector.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, Lemma A.5.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- A rational output approximation with one fixed, finite condition. -/
noncomputable def fixedConditionPrecisionComplexity
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) : ENat :=
  ⨅ i : ℕ, ⨅ (_ : dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
    (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i)) ctx : ENat)

/-- The finite natural-valued fixed-condition precision complexity. -/
noncomputable def fixedConditionPrecisionComplexityNat
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) : ℕ :=
  (fixedConditionPrecisionComplexity m A x r ctx).toNat

/-- The infimum defining the fixed-condition precision complexity is attained by an index
whose center lies within dyadic radius `r` of `x`. -/
theorem fixedConditionPrecisionComplexity_attained
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) :
    ∃ i : ℕ, dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      fixedConditionPrecisionComplexity m A x r ctx =
        (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i)) ctx : ENat) := by
  classical
  let C := fun i => oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i)) ctx
  let P : ℕ → Prop := fun k => ∃ i : ℕ,
    dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧ C i = k
  let i₀ := euclideanPointIndex x r
  have hP : ∃ k, P k := ⟨C i₀, i₀, euclideanPointIndex_spec x r, rfl⟩
  obtain ⟨i, hi, hC⟩ : P (Nat.find hP) := Nat.find_spec hP
  refine ⟨i, hi, ?_⟩
  unfold fixedConditionPrecisionComplexity
  apply le_antisymm
  · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  · apply le_iInf
    intro j
    apply le_iInf
    intro hj
    have hmin : C i ≤ C j := hC.trans_le (Nat.find_min' hP ⟨j, hj, rfl⟩)
    exact_mod_cast hmin

/-- The fixed-condition precision complexity is finite. -/
theorem fixedConditionPrecisionComplexity_finite
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) :
    fixedConditionPrecisionComplexity m A x r ctx ≠ ⊤ := by
  obtain ⟨i, _, hi⟩ := fixedConditionPrecisionComplexity_attained m A x r ctx
  rw [hi]
  simp

/-- The natural-valued complexity is attained by a rational vector within dyadic radius `r`
of `x`: it equals the complexity of that vector's code given the condition. -/
theorem fixedConditionPrecisionComplexityNat_attained
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) :
    ∃ q : Fin m → ℚ, dist (rationalEuclideanPoint q) x < dyadicRadius r ∧
      fixedConditionPrecisionComplexityNat m A x r ctx =
        oraclePrefixComplexityNat A (rationalEuclideanVectorCode m q) ctx := by
  obtain ⟨i, hi, heq⟩ := fixedConditionPrecisionComplexity_attained m A x r ctx
  let q := rationalEuclideanVectorDecode m (natBits i)
  refine ⟨q, ?_, ?_⟩
  · have hcenter : rationalEuclideanPoint q = (euclideanPresentation m).ι i := by
      unfold q rationalEuclideanVectorDecode
      have hbits : decodeBits (natBits i) = i := decodeBits_natBits i
      rw [hbits]
      rfl
    rwa [hcenter]
  · unfold fixedConditionPrecisionComplexityNat
    rw [heq, ENat.toNat_natCast]
    unfold q rationalEuclideanVectorCode rationalEuclideanVectorDecode euclideanCanonicalIndex
    have hbits : decodeBits (natBits i) = i := decodeBits_natBits i
    rw [hbits]
    rfl

/-- The natural-valued complexity is at most the complexity, given the condition, of the code
of any rational vector within dyadic radius `r` of `x`. -/
theorem fixedConditionPrecisionComplexityNat_le
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) (q : Fin m → ℚ)
    (hq : dist (rationalEuclideanPoint q) x < dyadicRadius r) :
    fixedConditionPrecisionComplexityNat m A x r ctx ≤
      oraclePrefixComplexityNat A (rationalEuclideanVectorCode m q) ctx := by
  let i := @Encodable.encode (Fin m → ℚ) (@Primcodable.toEncodable _ _) q
  have hι : (euclideanPresentation m).ι i = rationalEuclideanPoint q := by
    simp [i, euclideanPresentation, rationalEuclideanPoint]
  have hidx : euclideanCanonicalIndex m i = i := by
    simp [euclideanCanonicalIndex, i]
  have hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r :=
    hι.symm ▸ hq
  have hb : fixedConditionPrecisionComplexity m A x r ctx ≤
      (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i)) ctx : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold fixedConditionPrecisionComplexityNat
  exact (ENat.toNat_le_toNat hb (by simp)).trans_eq (by simp [hidx, rationalEuclideanVectorCode, i])

/-- The natural-valued complexity, viewed as an extended natural number, equals the
extended-valued fixed-condition precision complexity. -/
theorem fixedConditionPrecisionComplexityNat_coe
    (m : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (ctx : BitString) :
    (fixedConditionPrecisionComplexityNat m A x r ctx : ENat) =
      fixedConditionPrecisionComplexity m A x r ctx :=
  ENat.natCast_toNat (fixedConditionPrecisionComplexity_finite m A x r ctx)

/-- The conditional precision complexity of `x` given `y` is the supremum, over indices whose
center lies within dyadic radius `s` of `y`, of the fixed-condition precision complexity of
`x` at precision `r` given the code of that index. -/
theorem conditionalPrecisionComplexity_eq_iSup_perCondition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ) :
    conditionalPrecisionComplexity m n hm hn A x y r s =
      ⨆ j : ℕ, ⨆ (_ : dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
        fixedConditionPrecisionComplexity m A x r
          (natBits (euclideanCanonicalIndex n j)) := rfl

/-- Specialization to the canonical code of the rational condition. -/
noncomputable def rationalConditionPrecisionComplexityNat
    (m n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (q : Fin n → ℚ) : ℕ :=
  fixedConditionPrecisionComplexityNat m A x r (rationalEuclideanVectorCode n q)

/-- Charging a literal displacement payload at its declared width contributes
one bit per added precision per coordinate plus a dimension-only constant. -/
theorem precisionPayload_literal_overhead (m : ℕ) :
    ∃ C : ℝ, ∀ h : ℕ,
      (precisionPayloadWidth m h : ℝ) +
          2 * Real.logb 2 ((precisionPayloadWidth m h : ℝ) + 1) ≤
        (m : ℝ) * h + 2 * Real.logb 2 ((h : ℝ) + 1) + C := by
  let D : ℝ := (m : ℝ) * (dyadicGridShift m + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let L : ℝ := D + m + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨D + 2 * Real.logb 2 L, fun h => ?_⟩
  have hwidth : (precisionPayloadWidth m h : ℝ) = (m : ℝ) * h + D := by
    simp only [precisionPayloadWidth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, D]
    ring
  have hbound : (precisionPayloadWidth m h : ℝ) + 1 ≤
      ((h : ℝ) + 1) * L := by
    rw [hwidth]
    dsimp [L]
    nlinarith [mul_nonneg hD (show (0 : ℝ) ≤ h by positivity)]
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (precisionPayloadWidth m h : ℝ) + 1 by positivity) hbound
  rw [Real.logb_mul (show (h : ℝ) + 1 ≠ 0 by positivity) (ne_of_gt hL)] at hl
  linarith

private def precisionOutputRefine (m : ℕ) (p _ : BitString)
    (a : (ℕ × ℕ) × BitString) : BitString :=
  rationalPrecisionPayloadCode m p a.1.1 a.1.2 a.2

private theorem precisionOutputRefine_computable (m : ℕ) :
    Computable (fun p : BitString × BitString × ((ℕ × ℕ) × BitString) =>
      precisionOutputRefine m p.1 p.2.1 p.2.2) := by
  let β := BitString × BitString × ((ℕ × ℕ) × BitString)
  have hout : Computable (fun p : β => p.1) := Computable.fst
  have hhead : Computable (fun p : β => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hpay : Computable (fun p : β => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hbase : Computable (fun p : β => p.2.2.1.1) := Computable.fst.comp hhead
  have hinc : Computable (fun p : β => p.2.2.1.2) := Computable.snd.comp hhead
  have hpack : Computable (fun p : β => (p.1, p.2.2.1.1, p.2.2.1.2, p.2.2.2)) :=
    hout.pair (hbase.pair (hinc.pair hpay))
  have hf := (rationalPrecisionPayloadCode_computable m).comp hpack
  exact hf.of_eq (fun _ => rfl)

/-- Raising output precision with its original condition unchanged. -/
theorem fixedConditionPrecisionComplexity_output_sensitivity
    (m : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r h : ℕ) (ctx : BitString),
      fixedConditionPrecisionComplexityNat m A x r ctx ≤
        fixedConditionPrecisionComplexityNat m A x (r + h) ctx ∧
      (fixedConditionPrecisionComplexityNat m A x (r + h) ctx : ℝ) ≤
        (fixedConditionPrecisionComplexityNat m A x r ctx : ℝ) +
          (m : ℝ) * h + 2 * Real.logb 2 ((h : ℝ) + 1) +
          (oracleNatComplexity A (Nat.pair r h) : ℝ) + C := by
  obtain ⟨c, hc⟩ := oracle_precisionAdvice_refine_output_le A (precisionOutputRefine m)
    (precisionOutputRefine_computable m)
  obtain ⟨d, hd⟩ := precisionPayload_literal_overhead m
  refine ⟨c + d, fun x r h ctx => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq, heq⟩ :=
      fixedConditionPrecisionComplexityNat_attained m A x (r + h) ctx
    rw [heq]
    apply fixedConditionPrecisionComplexityNat_le
    exact hq.trans_le (dyadicRadius_antitone (by omega))
  · obtain ⟨q, hq, heq⟩ :=
      fixedConditionPrecisionComplexityNat_attained m A x r ctx
    obtain ⟨w, hw, hfine⟩ := exists_rationalPrecisionPayload_refinement x q r h hq
    let out := rationalPrecisionPayloadCode m (rationalEuclideanVectorCode m q) r h w
    have hout : rationalEuclideanVectorCode m (rationalEuclideanVectorDecode m out) = out := by
      dsimp [out]
      unfold rationalPrecisionPayloadCode
      rw [rationalEuclideanVectorDecode_code]
    have hbound := fixedConditionPrecisionComplexityNat_le m A x (r + h) ctx
      (rationalEuclideanVectorDecode m out) hfine
    rw [hout] at hbound
    have hbound' :
        (fixedConditionPrecisionComplexityNat m A x (r + h) ctx : ℝ) ≤
          (oraclePrefixComplexityNat A out ctx : ℝ) := by exact_mod_cast hbound
    have hcost := hc r h w (rationalEuclideanVectorCode m q) ctx
    change (oraclePrefixComplexityNat A out ctx : ℝ) ≤ _ at hcost
    rw [← heq, hw] at hcost
    linarith [hd h]

/-- Output precision sensitivity with a fixed rational condition. -/
theorem rationalConditionPrecisionComplexity_output_sensitivity
    (m n : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r h : ℕ) (q : Fin n → ℚ),
      rationalConditionPrecisionComplexityNat m n A x r q ≤
        rationalConditionPrecisionComplexityNat m n A x (r + h) q ∧
      (rationalConditionPrecisionComplexityNat m n A x (r + h) q : ℝ) ≤
        (rationalConditionPrecisionComplexityNat m n A x r q : ℝ) +
          (m : ℝ) * h + 2 * Real.logb 2 ((h : ℝ) + 1) +
          (oracleNatComplexity A (Nat.pair r h) : ℝ) + C := by
  obtain ⟨C, hC⟩ := fixedConditionPrecisionComplexity_output_sensitivity m A
  exact ⟨C, fun x r h q => hC x r h (rationalEuclideanVectorCode n q)⟩

end Kolmogorov.PointToSet
