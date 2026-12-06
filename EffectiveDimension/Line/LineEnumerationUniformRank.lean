/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Line.LineEnumerationUniformPrograms

/-!
# Uniform reconstruction from a rank in a rational search

Lutz–Stull, arXiv:1612.00143, Lemma 6. The observation oracle supplies a rational
approximation, which a finite displacement converts to the exact dyadic query.
An ordinary partial recursive search returns the triple at a supplied rank.
A second finite displacement gives the strict Euclidean output precision.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def lineRankAdvice (r k a b i : ℕ) : BitString :=
  pairCode (natBits r) (pairCode (natBits k)
    (pairCode (natBits a) (pairCode (natBits b) (natBits i))))

private def lineRankTokens (w : BitString) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let k := decodeSecond w
  let a := decodeSecond k
  let b := decodeSecond a
  (decodeBits (decodeFirst w), decodeBits (decodeFirst k),
    decodeBits (decodeFirst a), decodeBits (decodeFirst b), decodeBits (decodeSecond b))

private theorem lineRankTokens_correct (r k a b i : ℕ) :
    lineRankTokens (lineRankAdvice r k a b i) = (r, k, a, b, i) := by
  have hbits (n : ℕ) : decodeBits (natBits n) = n := decodeBits_natBits n
  simp only [lineRankTokens, lineRankAdvice, decodeFirst_pairCode, decodeSecond_pairCode, hbits]

private theorem computable_lineRankTokens : Computable lineRankTokens := by
  have hK := decodeSecond_computable
  have hA := decodeSecond_computable.comp hK
  have hB := decodeSecond_computable.comp hA
  have hRead := decodeBits_computable.comp decodeFirst_computable
  exact hRead.pair ((hRead.comp hK).pair ((hRead.comp hA).pair
    ((hRead.comp hB).pair (decodeBits_computable.comp (decodeSecond_computable.comp hB)))))

private noncomputable def lineRankInput (p : BitString × BitString) : ℕ × ℕ × BitString × ℕ :=
  let h := lineRankTokens p.2
  (h.1, h.2.1, rationalConditionalNearbyCode 2 p.1 h.1 h.2.2.1, h.2.2.2.2)

private theorem computable_lineRankInput : Computable lineRankInput := by
  let β := BitString × BitString
  have h := computable_lineRankTokens.comp (Computable.snd : Computable (fun p : β => p.2))
  have hr := Computable.fst.comp h
  have hk := (Computable.fst.comp Computable.snd).comp h
  have ha := (Computable.fst.comp (Computable.snd.comp Computable.snd)).comp h
  have hi := (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd))).comp h
  have hnear := (rationalConditionalNearbyCode_computable 2).comp
    ((Computable.fst.pair hr).pair ha)
  exact hr.pair (hk.pair (hnear.pair hi))

private noncomputable def lineRankOutput (p : (BitString × BitString) × BitString) : BitString :=
  let h := lineRankTokens p.1.2
  rationalEuclideanVectorCode 3 (rationalEuclideanVectorDecode 3
    (rationalConditionalNearbyCode 3 p.2 (h.1 + 3) h.2.2.2.1))

private theorem computable_lineRankOutput : Computable lineRankOutput := by
  let β := (BitString × BitString) × BitString
  have h := computable_lineRankTokens.comp
    (Computable.snd.comp (Computable.fst : Computable (fun p : β => p.1)))
  have hr := Computable.fst.comp h
  have hshift := Computable₂.comp Primrec.nat_add.to_comp hr (Computable.const 3)
  have hb := (Computable.fst.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd))).comp h
  have hnear := (rationalConditionalNearbyCode_computable 3).comp
    ((Computable.snd.pair hshift).pair hb)
  exact (rationalEuclideanVectorCode_computable 3).comp
    ((rationalEuclideanVectorDecode_computable 3).comp hnear)

private noncomputable def lineRankDecoder (F : (ℕ × ℕ × BitString × ℕ) →. BitString)
    (p : BitString × BitString) : Part BitString :=
  (F (lineRankInput p)).map fun v => lineRankOutput (p, v)

private theorem partrec_lineRankDecoder (F : (ℕ × ℕ × BitString × ℕ) →. BitString)
    (hF : Partrec F) : Partrec (lineRankDecoder F) :=
  (hF.comp computable_lineRankInput).map computable_lineRankOutput.to₂

private theorem natBits_length_le_self (n : ℕ) : (natBits n).length ≤ n := by
  change (Nat.bits n).length ≤ n
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))

private theorem lineRankAdvice_cost (A B : ℕ) (D : ℝ) (hD : 0 ≤ D) (c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r k a b i ℓ : ℕ,
      a < A → b < B → (k : ℝ) ≤ D * ((r : ℝ) + 2) →
      ℓ ≤ k + 1 → i < 2 ^ ℓ →
      ((lineRankAdvice r k a b i).length : ℝ) +
        2 * ((natBits (lineRankAdvice r k a b i).length).length : ℝ) + c
        ≤ (ℓ : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) := by
  let H : ℝ := 10 + 3 * D + 2 * A + 2 * B
  have hH : 0 < H := by dsimp [H]; positivity
  let E : ℝ := 8 + 2 * A + 2 * B + 2 * |Real.logb 2 (D + 1)|
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let C : ℝ := 8 + E + 2 * |Real.logb 2 H| + c
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun r k a b i ℓ ha hb hk hℓ hi => ?_⟩
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  let w := lineRankAdvice r k a b i
  have hbits : (natBits i).length ≤ ℓ := by
    change (Nat.bits i).length ≤ ℓ
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hi
  have hlen : w.length = 2 * (natBits r).length + 2 * (natBits k).length +
      2 * (natBits a).length + 2 * (natBits b).length + (natBits i).length + 4 := by
    simp only [w, lineRankAdvice, length_pairCode]
    omega
  have hlenR : (w.length : ℝ) = 2 * ((natBits r).length : ℝ) +
      2 * ((natBits k).length : ℝ) + 2 * ((natBits a).length : ℝ) +
      2 * ((natBits b).length : ℝ) + ((natBits i).length : ℝ) + 4 := by
    exact_mod_cast hlen
  have hraw : (w.length : ℝ) + 1 ≤ H * ((r : ℝ) + 2) := by
    have hrR : ((natBits r).length : ℝ) ≤ r := by exact_mod_cast natBits_length_le_self r
    have hkR : ((natBits k).length : ℝ) ≤ k := by exact_mod_cast natBits_length_le_self k
    have haR : ((natBits a).length : ℝ) ≤ A := by
      exact_mod_cast (natBits_length_le_self a).trans ha.le
    have hbR : ((natBits b).length : ℝ) ≤ B := by
      exact_mod_cast (natBits_length_le_self b).trans hb.le
    have hiR : ((natBits i).length : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast hbits.trans hℓ
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    dsimp only [H]
    nlinarith only [hlenR, hrR, hkR, haR, hbR, hiR, hk, hr0,
      Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) A) hr0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hr0]
  have hrLog : ((natBits r).length : ℝ) ≤ L + 1 := by
    have h := length_bits_le_logb_add_one r
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (r : ℝ) + 1) (by linarith : (r : ℝ) + 1 ≤ (r : ℝ) + 2)
    change ((natBits r).length : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) + 1 at h
    dsimp only [L]
    linarith only [h, hh]
  have hkLog : ((natBits k).length : ℝ) ≤ L + |Real.logb 2 (D + 1)| + 1 := by
    have hp : (k : ℝ) + 1 ≤ (D + 1) * ((r : ℝ) + 2) := by
      nlinarith only [hk, Nat.cast_nonneg (α := ℝ) r]
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (k : ℝ) + 1) hp
    rw [Real.logb_mul (by positivity) (by positivity)] at hh
    have h := length_bits_le_logb_add_one k
    change ((natBits k).length : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) + 1 at h
    dsimp only [L]
    linarith only [h, hh, le_abs_self (Real.logb 2 (D + 1))]
  have hsize : (w.length : ℝ) ≤ (ℓ : ℝ) + 4 * L + E := by
    have haR : ((natBits a).length : ℝ) ≤ A := by
      exact_mod_cast (natBits_length_le_self a).trans ha.le
    have hbR : ((natBits b).length : ℝ) ≤ B := by
      exact_mod_cast (natBits_length_le_self b).trans hb.le
    have hiR : ((natBits i).length : ℝ) ≤ ℓ := by exact_mod_cast hbits
    dsimp only [E]
    linarith only [hlenR, hrLog, hkLog, haR, hbR, hiR]
  have hmeta : ((natBits w.length).length : ℝ) ≤ L + |Real.logb 2 H| + 1 := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (w.length : ℝ) + 1) hraw
    rw [Real.logb_mul hH.ne' (by positivity)] at hh
    have h := length_bits_le_logb_add_one w.length
    change ((natBits w.length).length : ℝ) ≤ Real.logb 2 ((w.length : ℝ) + 1) + 1 at h
    dsimp only [L]
    linarith only [h, hh, le_abs_self (Real.logb 2 H)]
  have hAbsorb := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ E + 2 * |Real.logb 2 H| + 2 + (c : ℝ) by positivity)
  change (w.length : ℝ) + 2 * ((natBits w.length).length : ℝ) + c ≤ (ℓ : ℝ) + C * L
  dsimp only [C]
  nlinarith only [hsize, hmeta, hAbsorb]

private theorem uniformPrecision_attained (d : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∃ i : ℕ, dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
      uPrecisionComplexityNat d A z r = uK A (natBits (euclideanCanonicalIndex d i)) [] := by
  classical
  let K := fun i => uK A (natBits (euclideanCanonicalIndex d i)) []
  let S := {b | ∃ i : ℕ, dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧ K i = b}
  have hS : S.Nonempty := by
    let j := euclideanPointIndex z r
    exact ⟨K j, j, euclideanPointIndex_spec z r, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have h : uPrecisionComplexity d A z r = (K i : ENat) := by
    unfold uPrecisionComplexity
    apply le_antisymm
    · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · refine le_iInf fun j => le_iInf fun hj => ?_
      have hK : K i ≤ K j := hmin.trans_le (Nat.sInf_le ⟨j, hj, rfl⟩)
      exact_mod_cast hK
  refine ⟨i, hi, ?_⟩
  change (uPrecisionComplexity d A z r).toNat = K i
  rw [h, ENat.toNat_natCast]

private theorem uniformPrecision_le_rationalCode
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℚ) (r : ℕ)
    (hq : dist (rationalEuclideanPoint q) z < dyadicRadius r) :
    uPrecisionComplexityNat d A z r ≤ uK A (rationalEuclideanVectorCode d q) [] := by
  let v := rationalEuclideanVectorCode d q
  let i := decodeBits v
  have hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r := by
    simpa only [i, v, euclideanPresentation_rationalVectorCode_center] using hq
  have h : uPrecisionComplexity d A z r ≤
      (uK A (natBits (euclideanCanonicalIndex d i)) [] : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hv : natBits (euclideanCanonicalIndex d i) = v := by
    dsimp only [i, v]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  rw [hv] at h
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

/-- A true compatible rank gives a strict approximation to the incident triple.
The rank is charged at its binary width and the extra logarithmic cost is uniform
in the observation oracle. The search itself is an ordinary partial computation. -/
theorem lineEnumeration_uniform_rank_bound
    (F : (ℕ × ℕ × BitString × ℕ) →. BitString) (hF : Partrec F)
    (M D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Set ℕ) (z : EuclideanSpace ℝ (Fin 2))
        (u : EuclideanSpace ℝ (Fin 3)) (r k ℓ : ℕ),
      (k : ℝ) ≤ D * ((r : ℝ) + 2) → ℓ ≤ k + 1 →
      (∃ i < 2 ^ ℓ, ∃ q : Fin 3 → ℚ,
        rationalEuclideanVectorCode 3 q ∈
          F (r, k, rationalEuclideanVectorCode 2 (realDyadicGrid z r), i) ∧
        dist (rationalEuclideanPoint q) u ≤ M * dyadicRadius r) →
      (uPrecisionComplexityNat 3 A u r : ℝ) ≤
        (uPrecisionComplexityNat 2 A z r : ℝ) + ℓ +
          C * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨B, _, hB⟩ := rationalTripleNearbyCode_exists_strict M
  obtain ⟨c, hc⟩ := uK_le_literal_advice (lineRankDecoder F) (partrec_lineRankDecoder F hF)
  obtain ⟨C, hC, hCdata⟩ := lineRankAdvice_cost (nearbyAdviceBound 2) B D hD c
  refine ⟨C, hC, fun A z u r k ℓ hk hℓ hW => ?_⟩
  obtain ⟨i, hi, q, hq, hdist⟩ := hW
  obtain ⟨j, hj, hmin⟩ := uniformPrecision_attained 2 A z r
  let p := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hp : rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [p, euclideanPresentation_center_rationalVector 2 j] using hj
  obtain ⟨a, ha, hObs⟩ := rationalConditionalNearbyCode_exists z p r hp
  obtain ⟨b, hb, hTriple⟩ := hB u q r hdist
  let w := lineRankAdvice r k a b i
  let v := rationalEuclideanVectorCode 2 p
  let out := rationalEuclideanVectorDecode 3
    (rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q) (r + 3) b)
  have hx : rationalEuclideanVectorCode 3 out ∈ lineRankDecoder F (v, w) := by
    unfold lineRankDecoder
    refine (Part.mem_map_iff _).mpr ⟨rationalEuclideanVectorCode 3 q, ?_, ?_⟩
    · simpa only [lineRankInput, v, w, lineRankTokens_correct, hObs] using hq
    · simp only [lineRankOutput, w, lineRankTokens_correct, out]
  have hCode : uK A v [] = uPrecisionComplexityNat 2 A z r := hmin.symm
  have hCost := hc A v w (rationalEuclideanVectorCode 3 out) [] hx
  have hu := uniformPrecision_le_rationalCode 3 A u out r hTriple
  have huv : (uPrecisionComplexityNat 3 A u r : ℝ) ≤
      (uPrecisionComplexityNat 2 A z r : ℝ) + (w.length : ℝ) +
        2 * ((natBits w.length).length : ℝ) + c := by
    rw [← hCode]
    exact_mod_cast hu.trans hCost
  have hWidth := hCdata r k a b i ℓ ha hb hk hℓ hi
  change (w.length : ℝ) + 2 * ((natBits w.length).length : ℝ) + c ≤ _ at hWidth
  linarith only [huv, hWidth]

/-- At finitely many scales, one fixed rational approximation bounds the cost of
the output relative to any oracle. -/
theorem lineEnumeration_uniform_bounded_precision
    (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) (R : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ), r ≤ R →
      uPrecisionComplexityNat 3 A u r ≤ uPrecisionComplexityNat 2 A z r + c := by
  let q := realDyadicGrid u (R + dyadicGridShift 3)
  let v := rationalEuclideanVectorCode 3 q
  let F : (BitString × BitString) →. BitString := fun _ => Part.some v
  have hF : Partrec F := (Computable.const v).partrec
  obtain ⟨c, hc⟩ := uK_le_literal_advice F hF
  refine ⟨c, fun A r hr => ?_⟩
  obtain ⟨i, _, hmin⟩ := uniformPrecision_attained 2 A z r
  have hq : dist (rationalEuclideanPoint q) u < dyadicRadius r :=
    (Metric.mem_ball.mp (realDyadicGrid_mem_ball u R)).trans_le (dyadicRadius_antitone hr)
  have hbound := uniformPrecision_le_rationalCode 3 A u q r hq
  have hcode := hc A (natBits (euclideanCanonicalIndex 2 i)) [] v []
    (Part.mem_some _)
  rw [← hmin] at hcode
  change uK A v [] ≤ uPrecisionComplexityNat 2 A z r + c at hcode
  exact hbound.trans hcode

end Kolmogorov.PointToSet
