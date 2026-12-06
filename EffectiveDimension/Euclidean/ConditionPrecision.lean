/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PrecisionPayload
import EffectiveDimension.Euclidean.PrecisionAdvice

/-!
# Condition-precision sensitivity of conditional precision complexity

The conditional precision complexity of x given y, at output precision r and condition
precision s, is the supremum over approximants of y at precision s of the least conditional
complexity of an approximant of x at precision r. It is finite and non-increasing in s.
Raising the condition precision from s to s + d lowers it by at most
n * d + 2 log₂(1+d) + K(pair s d) + O(1), where n is the dimension of y and K(pair s d) is the
oracle complexity of the pair of precisions.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, Lemma A.6.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem pointIndex_code (d i : ℕ) :
    natBits (euclideanCanonicalIndex d i) =
      rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d (natBits i)) := by
  have hbits (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  simp only [euclideanCanonicalIndex, rationalEuclideanVectorCode,
    rationalEuclideanVectorDecode, hbits]
  rfl

private theorem pointIndex_center (d i : ℕ) :
    (euclideanPresentation d).ι i =
      rationalEuclideanPoint (rationalEuclideanVectorDecode d (natBits i)) := by
  have hbits (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp [euclideanPresentation, rationalEuclideanPoint, rationalEuclideanVectorDecode, hbits]
  rfl

private theorem encodedIndex_code (d : ℕ) (q : Fin d → ℚ) :
    natBits (euclideanCanonicalIndex d (decodeBits (rationalEuclideanVectorCode d q))) =
      rationalEuclideanVectorCode d q := by
  have hbits (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  rw [pointIndex_code]
  congr 1
  simp only [rationalEuclideanVectorCode, hbits, rationalEuclideanVectorDecode,
    Encodable.encodek, Option.getD_some]

private theorem encodedIndex_center (d : ℕ) (q : Fin d → ℚ) :
    (euclideanPresentation d).ι (decodeBits (rationalEuclideanVectorCode d q)) =
      rationalEuclideanPoint q := by
  have hbits (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  rw [pointIndex_center]
  congr 1
  simp only [rationalEuclideanVectorCode, hbits, rationalEuclideanVectorDecode,
    Encodable.encodek, Option.getD_some]

private theorem conditionPointWitness
    (m n : ℕ)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (j : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i')
            (euclideanCanonicalIndex n j) : ENat)) =
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) = k
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  have hP : ∃ k : ℕ, P k := by
    refine ⟨oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m i₀)
      (euclideanCanonicalIndex n j), i₀, hi₀, rfl⟩
  let k₀ : ℕ := Nat.find hP
  obtain ⟨i, hi, hk⟩ : P k₀ := Nat.find_spec hP
  have hminimum (i' : ℕ)
      (hi' :
        dist ((euclideanPresentation m).ι i') x < dyadicRadius r) :
      k₀ ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i')
        (euclideanCanonicalIndex n j) := by
    exact Nat.find_min' hP ⟨i', hi', rfl⟩
  refine ⟨i, hi, ?_⟩
  apply le_antisymm
  · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  · rw [hk]
    apply le_iInf
    intro i'
    apply le_iInf
    intro hi'
    exact_mod_cast hminimum i' hi'

/-- The conditional precision complexity of `x` given `y`: the supremum, over indices `j`
whose center lies within dyadic radius `s` of `y`, of the least conditional complexity of
an index `i` whose center lies within dyadic radius `r` of `x`, given `j`. -/
noncomputable def euclideanConditionPrecision
    (m n : ℕ)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) : ENat :=
  ⨆ j : ℕ,
    ⨆ (_hj :
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
      ⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)

/-- The conditional precision complexity is finite. -/
theorem euclideanConditionPrecision_finite
    (m n : ℕ)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) :
    euclideanConditionPrecision m n A x y r s ≠ ⊤ := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  let M : ℕ :=
    oracleComplexity A (natBits (euclideanCanonicalIndex m i₀)) + c
  have hbound :
      euclideanConditionPrecision m n A x y r s ≤
        (M : ENat) := by
    unfold euclideanConditionPrecision
    refine iSup_le fun j => iSup_le fun _hj => ?_
    calc
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i₀)
          (euclideanCanonicalIndex n j) : ENat) :=
            iInf_le_of_le i₀ (iInf_le_of_le hi₀ le_rfl)
      _ ≤ (M : ENat) := by
        have hNat :=
          hc (natBits (euclideanCanonicalIndex m i₀))
            (natBits (euclideanCanonicalIndex n j))
        exact_mod_cast hNat
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hbound

/-- The finite conditional complexity for arbitrary Euclidean coordinate counts. -/
noncomputable def euclideanConditionPrecisionNat
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ) : ℕ :=
  (euclideanConditionPrecision m n A x y r s).toNat

private theorem conditionPrecision_natCast
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ) :
    (euclideanConditionPrecisionNat m n A x y r s : ENat) =
      euclideanConditionPrecision m n A x y r s :=
  ENat.natCast_toNat (euclideanConditionPrecision_finite m n A x y r s)

/-- For fixed output precision, the finite conditional precision complexity is non-increasing
in the condition precision. -/
theorem euclideanConditionPrecisionNat_antitone
    (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    Antitone (fun s => euclideanConditionPrecisionNat m n A x y r s) := by
  intro s t hst
  suffices h :
      euclideanConditionPrecision m n A x y r t ≤
        euclideanConditionPrecision m n A x y r s by
    rw [← conditionPrecision_natCast m n A x y r t,
      ← conditionPrecision_natCast m n A x y r s] at h
    exact_mod_cast h
  unfold euclideanConditionPrecision
  exact iSup_le (fun j => iSup_le (fun hj =>
    le_iSup_of_le j (le_iSup_of_le (hj.trans_le (dyadicRadius_antitone hst)) le_rfl)))

private theorem precisionPayload_overhead (n d : ℕ) :
    (precisionPayloadWidth n d : ℝ) +
        2 * Real.logb 2 ((precisionPayloadWidth n d : ℝ) + 1) ≤
      (n : ℝ) * (d : ℝ) + 2 * Real.logb 2 (1 + (d : ℝ)) +
        (n : ℝ) * ((dyadicGridShift n : ℝ) + 1) +
        2 * Real.logb 2 ((n : ℝ) * ((dyadicGridShift n : ℝ) + 1) + 1) := by
  let B : ℝ := (n : ℝ) * ((dyadicGridShift n : ℝ) + 1)
  have hpos : 0 ≤ B := by dsimp [B]; positivity
  have hnB : (n : ℝ) ≤ B := by
    dsimp [B]
    nlinarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ n)
      (by positivity : (0 : ℝ) ≤ dyadicGridShift n)]
  have hwidth : (precisionPayloadWidth n d : ℝ) = (n : ℝ) * (d : ℝ) + B := by
    simp only [precisionPayloadWidth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, B]
    ring
  have harg : (precisionPayloadWidth n d : ℝ) + 1 ≤ (B + 1) * (1 + (d : ℝ)) := by
    rw [hwidth]
    nlinarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ d) (sub_nonneg.mpr hnB)]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (precisionPayloadWidth n d : ℝ) + 1) harg
  rw [Real.logb_mul (by positivity : B + 1 ≠ 0)
    (by positivity : 1 + (d : ℝ) ≠ 0)] at hlog
  rw [hwidth] at hlog ⊢
  change _ ≤ (n : ℝ) * (d : ℝ) + 2 * Real.logb 2 (1 + (d : ℝ)) +
    B + 2 * Real.logb 2 (B + 1)
  linarith only [hlog]

private theorem conditionPayload_computable (n : ℕ) :
    Computable (fun p : BitString × ((ℕ × ℕ) × BitString) =>
      rationalPrecisionPayloadCode n p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let α := BitString × ((ℕ × ℕ) × BitString)
  have ha : Computable (fun p : α => p.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hb : Computable (fun p : α => p.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hw : Computable (fun p : α => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hargs : Computable (fun p : α => (p.1, p.2.1.1, p.2.1.2, p.2.2)) :=
    Computable.fst.pair (ha.pair (hb.pair hw))
  exact ((rationalPrecisionPayloadCode_computable n).comp hargs).of_eq (fun _ => rfl)

/-- Increasing the precision of the condition changes the finite
conditional point complexity by at most the dimension times the
increment, plus the paired precision header and logarithmic advice overhead. -/
theorem euclideanConditionPrecisionNat_increment
    (m n : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
        (r s d : ℕ),
      (euclideanConditionPrecisionNat m n A x y r (s + d) : ℝ) ≤
        (euclideanConditionPrecisionNat m n A x y r s : ℝ) ∧
      (euclideanConditionPrecisionNat m n A x y r s : ℝ) ≤
        (euclideanConditionPrecisionNat m n A x y r (s + d) : ℝ) +
        (n : ℝ) * (d : ℝ) + 2 * Real.logb 2 (1 + (d : ℝ)) +
        (oracleNatComplexity A (Nat.pair s d) : ℝ) + C := by
  obtain ⟨C, hC⟩ := oracle_precisionAdvice_remove_condition_le A
    (fun q p => rationalPrecisionPayloadCode n q p.1.1 p.1.2 p.2)
    (conditionPayload_computable n)
  let B : ℝ := (n : ℝ) * ((dyadicGridShift n : ℝ) + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let E := max C 0 + B + 2 * Real.logb 2 (B + 1)
  have hE : 0 ≤ E := by
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ B + 1)
    dsimp [E]
    linarith only [le_max_right C 0, hB, hlog]
  refine ⟨E, fun x y r s d => ⟨?_, ?_⟩⟩
  · exact_mod_cast euclideanConditionPrecisionNat_antitone m n A x y r
      (Nat.le_add_right s d)
  let fine := euclideanConditionPrecisionNat m n A x y r (s + d)
  let wBound : ℝ := (fine : ℝ) + (n : ℝ) * (d : ℝ) +
    2 * Real.logb 2 (1 + (d : ℝ)) + (oracleNatComplexity A (Nat.pair s d) : ℝ) + E
  have hwBound : 0 ≤ wBound := by
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have hn' : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith :
        1 ≤ 1 + (d : ℝ))
    dsimp [wBound]
    positivity
  let cap := ⌊wBound⌋₊
  have hcoarse : euclideanConditionPrecision m n A x y r s ≤ (cap : ENat) := by
    unfold euclideanConditionPrecision
    refine iSup_le fun j => iSup_le fun hj => ?_
    let q := rationalEuclideanVectorDecode n (natBits j)
    obtain ⟨payload,hplen,hpfine⟩ :=
      exists_rationalPrecisionPayload_refinement y q s d (by
        rw [pointIndex_center n j] at hj
        exact hj)
    let code := rationalPrecisionPayloadCode n (rationalEuclideanVectorCode n q) s d payload
    let j' := decodeBits code
    have codeEq : natBits (euclideanCanonicalIndex n j') = code := by
      unfold j' code rationalPrecisionPayloadCode
      exact encodedIndex_code n _
    have hj' : dist ((euclideanPresentation n).ι j') y < dyadicRadius (s + d) := by
      unfold j' code rationalPrecisionPayloadCode at *
      rw [encodedIndex_center]
      simpa only [rationalEuclideanVectorDecode_code] using hpfine
    obtain ⟨i,hi,himin⟩ := conditionPointWitness m n A x r j'
    have hiFine :
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i) (euclideanCanonicalIndex n j') ≤ fine := by
      have hle :
          (oracleConditionalIndexComplexity A
             (euclideanCanonicalIndex m i) (euclideanCanonicalIndex n j') : ENat) ≤
             euclideanConditionPrecision m n A x y r (s+d) := by
        rw [← himin]
        unfold euclideanConditionPrecision
        exact le_iSup_of_le j' (le_iSup_of_le hj' le_rfl)
      rw [← conditionPrecision_natCast m n A x y r (s+d)] at hle
      exact_mod_cast hle
    have hraw := hC s d payload (natBits (euclideanCanonicalIndex m i))
      (natBits (euclideanCanonicalIndex n j))
    have hform : rationalPrecisionPayloadCode n (natBits (euclideanCanonicalIndex n j)) s d payload =
        natBits (euclideanCanonicalIndex n j') := by
      rw [codeEq, pointIndex_code n j]
    rw [hform] at hraw
    change (oracleConditionalIndexComplexity A (euclideanCanonicalIndex m i)
      (euclideanCanonicalIndex n j) : ℝ) ≤
      (oracleConditionalIndexComplexity A (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j') : ℝ) +
      (oracleNatComplexity A (Nat.pair s d) : ℝ) +
      (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + C at hraw
    rw [hplen] at hraw
    have hs := precisionPayload_overhead n d
    have hiFinereal : (oracleConditionalIndexComplexity A (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j') : ℝ) ≤ (fine : ℝ) := by exact_mod_cast hiFine
    have hceil :
        oracleConditionalIndexComplexity A (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤ cap := by
      apply (Nat.le_floor_iff hwBound).2
      dsimp [wBound, E, B]
      linarith only [hraw, hs, hiFinereal, le_max_left C 0]
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans (by exact_mod_cast hceil)
  rw [← conditionPrecision_natCast m n A x y r s] at hcoarse
  have hcap : euclideanConditionPrecisionNat m n A x y r s ≤ cap := by
    exact_mod_cast hcoarse
  have hcapReal : (euclideanConditionPrecisionNat m n A x y r s : ℝ) ≤
      (cap : ℝ) := by exact_mod_cast hcap
  exact hcapReal.trans (Nat.floor_le hwBound)

/-- Compatibility with the positive-dimensional point-chain presentation. -/
theorem euclideanConditionPrecisionNat_eq
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ) :
    euclideanConditionPrecisionNat m n A x y r s =
      conditionalPrecisionComplexityNat m n hm hn A x y r s := rfl

/-- For positive dimensions and fixed output precision, the conditional precision complexity
is non-increasing in the condition precision. -/
theorem conditionalPrecisionNat_condition_antitone
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    Antitone (fun s => conditionalPrecisionComplexityNat m n hm hn A x y r s) :=
  euclideanConditionPrecisionNat_antitone m n A x y r

/-- For positive dimensions, raising the condition precision from `s` to `s + d` does not
increase the conditional precision complexity, and lowers it by at most `n * d`, a logarithmic
term in `d`, the complexity of the pair `(s, d)` and a constant. -/
theorem conditionalPrecisionNat_condition_increment
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
        (r s d : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A x y r (s + d) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r s : ℝ) ∧
      (conditionalPrecisionComplexityNat m n hm hn A x y r s : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r (s + d) : ℝ) +
        (n : ℝ) * (d : ℝ) + 2 * Real.logb 2 (1 + (d : ℝ)) +
        (oracleNatComplexity A (Nat.pair s d) : ℝ) + C :=
  euclideanConditionPrecisionNat_increment m n A

end Kolmogorov.PointToSet
