/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationEffectiveCoding
import EffectiveDimension.Line.LineEnumerationCompatiblePool
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.Line.LineEnumerationUniformRank
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools

/-!
# Uniform observation bounds for the compatible line pool

Lutz–Stull, arXiv:1612.00143, Lemma 6. A true parameter approximation lies in
the unrelativized budget pool and passes the rational incidence test. Its rank
among the compatible outputs can be used with an arbitrary observation oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def lineCompatibleHeader (k : ℕ) (query : BitString) : BitString :=
  pairCode (natBits k) query

private noncomputable def lineCompatibleEmit (p₀ : Fin 2 → ℚ) (M : ℚ)
    (a : BitString × ℕ) : List BitString :=
  (lineBudgetProgramPrefix (decodeBits (decodeFirst a.1), a.2)).filter
    (lineEnumerationTest p₀ M (decodeSecond a.1))

private theorem lineCompatibleEmit_computable (p₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable (lineCompatibleEmit p₀ M) := by
  have hk := (decodeBits_computable.comp decodeFirst_computable).comp
    (Computable.fst : Computable (fun a : BitString × ℕ => a.1))
  have hprefix := lineBudgetProgramPrefix_computable.comp (hk.pair Computable.snd)
  have hquery := decodeSecond_computable.comp
    (Computable.fst : Computable (fun a : BitString × ℕ => a.1))
  have harg := hquery.comp
    (Computable.fst : Computable (fun a : (BitString × ℕ) × BitString => a.1))
  have htest := (lineEnumerationTest_computable p₀ M).comp (harg.pair Computable.snd)
  have hfilter := Kolmogorov.computable_list_filter hprefix htest.to₂
  apply hfilter.of_eq
  intro a
  rfl

private theorem lineCompatibleEmit_mem_iff (p₀ : Fin 2 → ℚ) (M : ℚ) (a w : BitString) :
    lineEffectiveEmits (lineCompatibleEmit p₀ M) a w ↔
      w ∈ lineCompatiblePool p₀ M (decodeBits (decodeFirst a)) (decodeSecond a) :=
  (lineCompatiblePool_mem_stage p₀ M (decodeBits (decodeFirst a)) (decodeSecond a) w).symm

private noncomputable def lineCompatibleSelect (p₀ : Fin 2 → ℚ) (M : ℚ)
    (k : ℕ) (query : BitString) (i : ℕ) : Part BitString :=
  lineEffectiveSelect ∅ (lineCompatibleEmit p₀ M) (lineCompatibleEmit_computable p₀ M)
    (lineCompatibleHeader k query) i

private theorem lineCompatibleSelect_partrec (p₀ : Fin 2 → ℚ) (M : ℚ) :
    Partrec (fun a : ℕ × BitString × ℕ => lineCompatibleSelect p₀ M a.1 a.2.1 a.2.2) := by
  let β := ℕ × BitString × ℕ
  have hk := natBits_computable.comp (Computable.fst : Computable (fun a : β => a.1))
  have hquery : Computable (fun a : β => a.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun a : β => a.2.2) := Computable.snd.comp Computable.snd
  have hhead := pairCode_computable.comp (hk.pair hquery)
  have hsel := (lineEffectiveSelect_partrec (lineCompatibleEmit p₀ M)
    (lineCompatibleEmit_computable p₀ M)).comp (hhead.pair hi)
  apply hsel.of_eq
  intro a
  rfl

private theorem lineCompatibleSelect_has_rank (p₀ : Fin 2 → ℚ) (M : ℚ) (k : ℕ)
    (query w : BitString) (hw : w ∈ lineCompatiblePool p₀ M k query) :
    ∃ i < (lineCompatiblePool p₀ M k query).card,
      w ∈ lineCompatibleSelect p₀ M k query i := by
  let a := lineCompatibleHeader k query
  let S : BitString → Finset BitString := fun h =>
    lineCompatiblePool p₀ M (decodeBits (decodeFirst h)) (decodeSecond h)
  have hbits : decodeBits (natBits k) = k := decodeBits_natBits k
  have ha : S a = lineCompatiblePool p₀ M k query := by
    simp only [S, a, lineCompatibleHeader, decodeFirst_pairCode, decodeSecond_pairCode, hbits]
  have hcover : ∀ h v, lineEffectiveEmits (lineCompatibleEmit p₀ M) h v → v ∈ S h :=
    fun h v => (lineCompatibleEmit_mem_iff p₀ M h v).mp
  have hmem : lineEffectiveEmits (lineCompatibleEmit p₀ M) a w := by
    apply (lineCompatibleEmit_mem_iff p₀ M a w).mpr
    change w ∈ S a
    rwa [ha]
  obtain ⟨i, hi, hv⟩ := lineEffectiveSelect_exists_lt_card ∅ (lineCompatibleEmit p₀ M)
    (lineCompatibleEmit_computable p₀ M) a w hmem S hcover
  exact ⟨i, ha ▸ hi, hv⟩

private noncomputable def lineGridTripleCode (v : BitString × BitString) : BitString :=
  rationalEuclideanJoinCode 1 2
    (pairCode (rationalEuclideanVectorCode 1
      (fun _ => rationalEuclideanVectorDecode 2 v.1 0)) v.2)

private theorem lineGridTripleCode_computable : Computable lineGridTripleCode := by
  let β := BitString × BitString
  have hdecode := (rationalEuclideanVectorDecode_computable 2).comp
    (Computable.fst : Computable (fun v : β => v.1))
  have hx := Computable.fin_app.comp hdecode (Computable.const (0 : Fin 2))
  have hvec := computable_rational_coordinates
    (fun v : β => fun _ : Fin 1 => rationalEuclideanVectorDecode 2 v.1 0) (fun _ => hx)
  have hcode := (rationalEuclideanVectorCode_computable 1).comp hvec
  have hpair := pairCode_computable.comp (hcode.pair Computable.snd)
  have hjoin := (rationalEuclideanJoinCode_computable 1 2).comp hpair
  apply hjoin.of_eq
  intro v
  rfl

private noncomputable def lineGridRankTriple (p₀ : Fin 2 → ℚ) (M : ℚ)
    (a : ℕ × ℕ × BitString × ℕ) : Part BitString :=
  (lineCompatibleSelect p₀ M a.2.1 (pairCode a.2.2.1 (natBits a.1)) a.2.2.2).map
    (fun w => lineGridTripleCode (a.2.2.1, w))

private theorem lineGridRankTriple_partrec (p₀ : Fin 2 → ℚ) (M : ℚ) :
    Partrec (lineGridRankTriple p₀ M) := by
  let β := ℕ × ℕ × BitString × ℕ
  have hk : Computable (fun a : β => a.2.1) := Computable.fst.comp Computable.snd
  have hg : Computable (fun a : β => a.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hi : Computable (fun a : β => a.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hquery := pairCode_computable.comp (hg.pair (natBits_computable.comp Computable.fst))
  have hsel := (lineCompatibleSelect_partrec p₀ M).comp (hk.pair (hquery.pair hi))
  have htriple := lineGridTripleCode_computable.comp ((hg.comp Computable.fst).pair Computable.snd)
  have hmap := hsel.map htriple.to₂
  apply hmap.of_eq
  intro a
  rfl

private theorem lineNearbyTriple_dist
    (a b x : ℝ) (r : ℕ) (p : Fin 2 → ℚ)
    (hp : dist (rationalEuclideanPoint p) (lineParameters a b) < dyadicRadius r) :
    dist (rationalEuclideanPoint
      (Fin.append (fun _ : Fin 1 => realDyadicGrid (linePoint a b x) r 0) p))
      (lineTriplePoint a b x) ≤ 2 * dyadicRadius r := by
  let t := realDyadicGrid (linePoint a b x) r 0
  have ht : t = realDyadicFloor x r := by simp [t, realDyadicGrid]
  have hx : |(t : ℝ) - x| ≤ dyadicRadius r := by
    rw [ht, abs_sub_comm]
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error x r
    rw [abs_of_nonneg hlo]
    exact hhi.le
  have hOne : rationalEuclideanPoint (fun _ : Fin 1 => t) = euclideanOne (t : ℝ) := rfl
  have hsq : dist (rationalEuclideanPoint (Fin.append (fun _ : Fin 1 => t) p))
        (lineTriplePoint a b x) ^ 2 =
      |(t : ℝ) - x| ^ 2 + dist (rationalEuclideanPoint p) (lineParameters a b) ^ 2 := by
    rw [← euclideanAppend_rationalEuclideanPoint, hOne, lineTriplePoint,
      euclideanAppend_dist_sq, euclideanOne_dist, Real.dist_eq]
  have hR : 0 ≤ 2 * dyadicRadius r := mul_nonneg (by norm_num) (dyadicRadius_pos r).le
  apply (sq_le_sq₀ dist_nonneg hR).mp
  have h₁ := (sq_le_sq₀ (abs_nonneg ((t : ℝ) - x)) (dyadicRadius_pos r).le).mpr hx
  have h₂ := (sq_le_sq₀ dist_nonneg (dyadicRadius_pos r).le).mpr hp.le
  rw [hsq]
  nlinarith only [h₁, h₂, sq_nonneg (dyadicRadius r)]

/-- The true parameter approximation can be selected by a compatible rank.
The triples are reconstructed within strict precision with an overhead
uniform over all observation oracles. -/
theorem lineEnumeration_uniform_compatible_bound
    (p₀ : Fin 2 → ℚ) (M : ℚ) (a b x : ℝ)
    (hcomplete : ∀ (r : ℕ), 3 ≤ r → ∀ i : ℕ,
      dist ((euclideanPresentation 2).ι i) (lineParameters a b) < dyadicRadius r →
      lineEnumerationTest p₀ M (linePointPrecisionWord a b x r)
        (natBits (euclideanCanonicalIndex 2 i)) = true) :
    ∃ (cCanon : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (A : Set ℕ) (r : ℕ), 3 ≤ r →
      let k := precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius r) + cCanon
      let N := (lineCompatiblePool p₀ M k (linePointPrecisionWord a b x r)).card
      0 < N ∧ N < 2 ^ (k + 1) ∧
        (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
          (uPrecisionComplexityNat 2 A (linePoint a b x) r : ℝ) +
            Real.logb 2 (N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨cCanon, hCanon⟩ := euclideanPrecisionComplexity_canonical_attained ∅ 2
  obtain ⟨R, hR⟩ := exists_nat_gt (|a| + |b|)
  obtain ⟨D₀, hD₀, hD⟩ := euclideanPrecisionComplexity_linear_shell ∅ 2 R
  let D : ℝ := D₀ + (cCanon : ℝ)
  have hbox : ∀ j : Fin 2, |lineParameters a b j| ≤ (R : ℝ) := by
    intro j
    fin_cases j
    · change |lineParameters a b (0 : Fin 2)| ≤ (R : ℝ)
      rw [lineParameters_zero]
      linarith [abs_nonneg b]
    · change |lineParameters a b (1 : Fin 2)| ≤ (R : ℝ)
      rw [lineParameters_one]
      linarith [abs_nonneg a]
  obtain ⟨C, hC, hRank⟩ := lineEnumeration_uniform_rank_bound
    (lineGridRankTriple p₀ M) (lineGridRankTriple_partrec p₀ M) 2 D
    (add_nonneg hD₀.le (Nat.cast_nonneg _))
  refine ⟨cCanon, C + 1, by positivity, fun A r hr => ?_⟩
  intro k N
  obtain ⟨j, hj, hcost⟩ := hCanon (lineParameters a b) r
  let query := linePointPrecisionWord a b x r
  let grid := rationalEuclideanVectorCode 2 (realDyadicGrid (linePoint a b x) r)
  let w := natBits (euclideanCanonicalIndex 2 j)
  have hw : w ∈ lineCompatiblePool p₀ M k query :=
    (lineCompatiblePool_mem_iff p₀ M k query w).mpr
      ⟨hcost, hcomplete r hr j hj⟩
  obtain ⟨i, hi, hselected⟩ := lineCompatibleSelect_has_rank p₀ M k query w hw
  have hN : 0 < N := (Nat.zero_le i).trans_lt hi
  have hNupper : N < 2 ^ (k + 1) := lineCompatiblePool_card_lt p₀ M k query
  let ℓ := (natBits N).length
  have hℓ : ℓ ≤ k + 1 := length_natBits_lt_pow hNupper
  have hiℓ : i < 2 ^ ℓ := hi.trans (lt_two_pow_length_natBits N)
  let p := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hq : dist (rationalEuclideanPoint p) (lineParameters a b) < dyadicRadius r := by
    simpa only [p, euclideanPresentation_center_rationalVector 2 j] using hj
  let q := Fin.append (fun _ : Fin 1 => realDyadicGrid (linePoint a b x) r 0) p
  have hGrid : query = pairCode grid (natBits r) := rfl
  have hDecoded : rationalEuclideanVectorDecode 2 w = p := by
    change rationalEuclideanVectorDecode 2 (rationalEuclideanVectorCode 2 p) = p
    exact rationalEuclideanVectorDecode_code 2 p
  have hTriple : rationalEuclideanVectorCode 3 q ∈ lineGridRankTriple p₀ M (r, k, grid, i) := by
    unfold lineGridRankTriple
    refine (Part.mem_map_iff _).mpr ⟨w, ?_, ?_⟩
    · change w ∈ lineCompatibleSelect p₀ M k (pairCode grid (natBits r)) i
      rwa [← hGrid]
    · simp only [lineGridTripleCode, grid, q, rationalEuclideanJoinCode, decodeFirst_pairCode,
        decodeSecond_pairCode, rationalEuclideanVectorDecode_code, hDecoded]
  have hk : (k : ℝ) ≤ D * ((r : ℝ) + 2) := by
    have h := hD (lineParameters a b) hbox r
    dsimp only [k, D]
    push_cast
    nlinarith only [h, Nat.cast_nonneg (α := ℝ) cCanon,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) cCanon) (Nat.cast_nonneg (α := ℝ) r)]
  have h := hRank A (linePoint a b x) (lineTriplePoint a b x) r k ℓ hk hℓ
    ⟨i, hiℓ, q, hTriple, lineNearbyTriple_dist a b x r p hq⟩
  have hlog : (ℓ : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := natBits_length_le_logb_add_one N
  have hrLog : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  exact ⟨hN, hNupper, by nlinarith only [h, hlog, hrLog]⟩

end Kolmogorov.PointToSet
