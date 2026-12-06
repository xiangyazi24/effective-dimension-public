/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Oracle.ShortestProgram
import EffectiveDimension.Line.PrecisionSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable reconstruction from rational Euclidean approximations

Computable coding of a rational output from a rational condition,
a literal binary word, a natural parameter and bounded discrete advice.
The finite-grid argument also controls a fixed refinement of the
precision. Lutz–Lutz (2018), Section 2 and Appendix A.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private def reconstructionPairedCode
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (s : BitString) (n a : ℕ) : BitString :=
  F (((decodeFirst s, decodeSecond s), n), a)

private theorem reconstructionPairedCode_computable
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      reconstructionPairedCode F z.1.1 z.1.2 z.2) := by
  have hfirst : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hs : Computable (fun z : (BitString × ℕ) × ℕ => z.1.1) :=
    Computable.fst.comp hfirst
  have hn : Computable (fun z : (BitString × ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp hfirst
  have ha : Computable (fun z : (BitString × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hl := decodeFirst_computable.comp hs
  have hr := decodeSecond_computable.comp hs
  exact (hF.comp (((hl.pair hr).pair hn).pair ha)).of_eq
    (fun _ => rfl)

/-- A computable rational reconstruction with a literal auxiliary word
has oracle-relative precision cost at most the input precision cost
plus the literal length and logarithmic encoding overhead.
Lutz–Lutz (2018), Section 2 and Appendix A.

The canonical rational-center index is encoded with natBits, since
the index itself is a natural number. -/
theorem precisionComplexityNat_le_of_reconstruction
    (A : Set ℕ) (m d : ℕ)
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (p : EuclideanSpace ℝ (Fin m))
      (z : EuclideanSpace ℝ (Fin d))
      (w : BitString) (n r t : ℕ),
      (∀ i : ℕ,
        dist ((euclideanPresentation m).ι i) p < dyadicRadius r →
        ∃ a < k, ∃ q : Fin d → ℚ,
          F (((natBits (euclideanCanonicalIndex m i), w), n), a) =
            rationalEuclideanVectorCode d q ∧
          dist (rationalEuclideanPoint q) z < dyadicRadius t) →
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius t) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius r) : ℝ) +
        (w.length : ℝ) +
        C * Real.logb 2 ((w.length : ℝ) + 2) +
        C * Real.logb 2 ((n : ℝ) + 2) + C := by
  obtain ⟨cCanon, hCanon⟩ :=
    euclideanPrecisionComplexity_canonical_attained A m
  obtain ⟨cAdvice, hAdvice⟩ :=
    oracle_advice_cost_pair A (reconstructionPairedCode F)
      (reconstructionPairedCode_computable F hF) k
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative A
  obtain ⟨cLit, hLit⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  let C : ℝ :=
    6 + (cCanon : ℝ) + |cAdvice| + |cChain| + |cLit|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCfour : 4 ≤ C := by
    dsimp [C]
    have hcanon : (0 : ℝ) ≤ (cCanon : ℝ) := Nat.cast_nonneg _
    linarith only [hcanon, abs_nonneg cAdvice, abs_nonneg cChain,
      abs_nonneg cLit]
  have hCtwo : 2 ≤ C := by linarith only [hCfour]
  have hCconst :
      (cCanon : ℝ) + cAdvice + cChain + cLit ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cAdvice, le_abs_self cChain,
      le_abs_self cLit]
  refine ⟨C, hC, ?_⟩
  intro p z w n r t hReconstruct
  obtain ⟨i, hi, hiCost⟩ := hCanon p r
  obtain ⟨a, ha, q, hOutput, hq⟩ := hReconstruct i hi
  have hPointNat :=
    euclideanPrecisionComplexity_le_rationalVectorCode
      A d z t q hq
  have hPoint :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius t) : ℝ) ≤
        (oracleComplexity A (rationalEuclideanVectorCode d q) : ℝ) := by
    exact_mod_cast hPointNat
  have hReconstructionCode :
      reconstructionPairedCode F
        (pairCode (natBits (euclideanCanonicalIndex m i)) w) n a =
          rationalEuclideanVectorCode d q := by
    simpa [reconstructionPairedCode, decodeFirst_pairCode,
      decodeSecond_pairCode] using hOutput
  have hAdviceReal :
      (oracleComplexity A (rationalEuclideanVectorCode d q) : ℝ) ≤
        (oracleComplexity A
          (pairCode (natBits (euclideanCanonicalIndex m i)) w) : ℝ) +
        4 * Real.logb 2 ((n : ℝ) + 2) + cAdvice := by
    simpa only [hReconstructionCode] using
      hAdvice (pairCode (natBits (euclideanCanonicalIndex m i)) w)
        n a ha
  have hChainReal :=
    (hChain (natBits (euclideanCanonicalIndex m i)) w).1
  have hLiteralReal := hLit w (natBits (euclideanCanonicalIndex m i))
  have hCanonReal :
      (oracleComplexity A (natBits (euclideanCanonicalIndex m i)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius r) : ℝ) + (cCanon : ℝ) := by
    have h : (oracleNatComplexity A (euclideanCanonicalIndex m i) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius r) : ℝ) + (cCanon : ℝ) := by
      exact_mod_cast hiCost
    simpa only [oracleNatComplexity] using h
  have hLogW : 0 ≤ Real.logb 2 ((w.length : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hw : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    linarith only [hw]
  have hLogN : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  have hLogWmono :
      Real.logb 2 ((w.length : ℝ) + 1) ≤
        Real.logb 2 ((w.length : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity) (by linarith)
  have hLogWtwice :
      2 * Real.logb 2 ((w.length : ℝ) + 1) ≤
        2 * Real.logb 2 ((w.length : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLogWmono (by norm_num)
  have hWcoeff :
      2 * Real.logb 2 ((w.length : ℝ) + 2) ≤
        C * Real.logb 2 ((w.length : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCtwo hLogW
  have hNcoeff :
      4 * Real.logb 2 ((n : ℝ) + 2) ≤
        C * Real.logb 2 ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCfour hLogN
  linarith only [hPoint, hAdviceReal, hChainReal,
    hLiteralReal, hCanonReal, hLogWtwice, hWcoeff, hNcoeff,
    hCconst]

private def reconstructionConditionMap
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (pr : BitString × BitString) : BitString :=
  F (((pr.2, decodeFirst pr.1),
    decodeBits (decodeFirst (decodeSecond pr.1))),
    decodeBits (decodeSecond (decodeSecond pr.1)))

private theorem reconstructionConditionMap_computable
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) :
    Computable (reconstructionConditionMap F) := by
  have hp : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hc : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hw : Computable (fun pr : BitString × BitString =>
      decodeFirst pr.1) :=
    decodeFirst_computable.comp hp
  have ht : Computable (fun pr : BitString × BitString =>
      decodeSecond pr.1) :=
    decodeSecond_computable.comp hp
  have hn : Computable (fun pr : BitString × BitString =>
      decodeBits (decodeFirst (decodeSecond pr.1))) :=
    decodeBits_computable.comp (decodeFirst_computable.comp ht)
  have ha : Computable (fun pr : BitString × BitString =>
      decodeBits (decodeSecond (decodeSecond pr.1))) :=
    decodeBits_computable.comp (decodeSecond_computable.comp ht)
  exact (hF.comp (((hc.pair hw).pair hn).pair ha)).of_eq
    (fun _ => rfl)

private theorem reconstructionConditionMap_pair
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (v w : BitString) (n a : ℕ) :
    reconstructionConditionMap F
      (pairCode w (pairCode (natBits n) (natBits a)), v) =
      F (((v, w), n), a) := by
  have hn : decodeBits (natBits n) = n := decodeBits_natBits n
  have ha : decodeBits (natBits a) = a := decodeBits_natBits a
  simp [reconstructionConditionMap, decodeFirst_pairCode,
    decodeSecond_pairCode, hn, ha]

private theorem oracle_reconstruction_condition_cost
    (A : Set ℕ)
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v w : BitString) (n a : ℕ), a < k →
        (oraclePrefixComplexityNat A (F (((v, w), n), a)) v : ℝ) ≤
          (w.length : ℝ) +
          C * Real.logb 2 ((w.length : ℝ) + 2) +
          C * Real.logb 2 ((n : ℝ) + 2) + C := by
  let G : BitString × BitString →. BitString :=
    fun pr => Part.some (reconstructionConditionMap F pr)
  have hG : PartrecIn {charOracle A} G := by
    exact (reconstructionConditionMap_computable F hF).partrecIn
  obtain ⟨cMap, hMap⟩ := oracle_partial_map_le A G hG
  let encoder : Fin (k + 1) → BitString × ℕ → BitString :=
    fun a z => pairCode z.1 (pairCode (natBits z.2) (natBits a.val))
  have hEncoder : ∀ a, Computable (encoder a) := by
    intro a
    show Computable (fun z : BitString × ℕ =>
      pairCode z.1 (pairCode (natBits z.2) (natBits a.val)))
    have hf : Computable (@Prod.fst BitString ℕ) := Computable.fst
    have hs : Computable (@Prod.snd BitString ℕ) := Computable.snd
    have hnb : Computable natBits := natBits_computable
    have hbits : Computable (fun z : BitString × ℕ => natBits z.2) := by
      have h := hnb.comp hs
      exact h
    have hconstant : Computable (fun _ : BitString × ℕ =>
        natBits a.val) := Computable.const _
    have hinner :
        Computable (fun z : BitString × ℕ =>
          pairCode (natBits z.2) (natBits a.val)) := by
      have h := pairCode_computable.comp (hbits.pair hconstant)
      exact h
    have h := pairCode_computable.comp (hf.pair hinner)
    exact h
  obtain ⟨cFinite, hFinite⟩ :=
    oracle_precision_parameter_conditional_finite_cost A encoder hEncoder
  obtain ⟨cLit, hLit⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  let C : ℝ := 6 + (cMap : ℝ) + |cFinite| + |cLit|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCtwo : 2 ≤ C := by
    dsimp [C]
    have hnonneg : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg _
    linarith only [hnonneg, abs_nonneg cFinite, abs_nonneg cLit]
  have hCconst :
      (cMap : ℝ) + cFinite + cLit ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cFinite, le_abs_self cLit]
  refine ⟨C, hC, ?_⟩
  intro v w n a ha
  let fa : Fin (k + 1) := ⟨a, by omega⟩
  have hMem :
      F (((v, w), n), a) ∈
        G (pairCode w (pairCode (natBits n) (natBits a)), v) := by
    change F (((v, w), n), a) ∈
      Part.some (reconstructionConditionMap F
        (pairCode w (pairCode (natBits n) (natBits a)), v))
    rw [reconstructionConditionMap_pair]
    exact Part.mem_some _
  have hMapNat :
      oraclePrefixComplexityNat A (F (((v, w), n), a)) v ≤
        oraclePrefixComplexityNat A
          (pairCode w (pairCode (natBits n) (natBits a))) v + cMap :=
    hMap _ _ _ hMem
  have hMapReal :
      (oraclePrefixComplexityNat A (F (((v, w), n), a)) v : ℝ) ≤
        (oraclePrefixComplexityNat A
          (pairCode w (pairCode (natBits n) (natBits a))) v : ℝ) +
        (cMap : ℝ) := by
    exact_mod_cast hMapNat
  have hFiniteReal :
      (oraclePrefixComplexityNat A
        (pairCode w (pairCode (natBits n) (natBits a))) v : ℝ) ≤
        (oraclePrefixComplexityNat A w v : ℝ) +
        2 * Real.logb 2 ((n : ℝ) + 1) + cFinite := by
    simpa [encoder, fa] using hFinite fa w v n
  have hLiteralReal := hLit w v
  have hLogW : 0 ≤ Real.logb 2 ((w.length : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hw : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    linarith only [hw]
  have hLogN : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  have hLogWmono :
      Real.logb 2 ((w.length : ℝ) + 1) ≤
        Real.logb 2 ((w.length : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hLogNmono :
      Real.logb 2 ((n : ℝ) + 1) ≤
        Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hLogWtwice :
      2 * Real.logb 2 ((w.length : ℝ) + 1) ≤
        2 * Real.logb 2 ((w.length : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLogWmono (by norm_num)
  have hLogNtwice :
      2 * Real.logb 2 ((n : ℝ) + 1) ≤
        2 * Real.logb 2 ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLogNmono (by norm_num)
  have hWcoeff :
      2 * Real.logb 2 ((w.length : ℝ) + 2) ≤
        C * Real.logb 2 ((w.length : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCtwo hLogW
  have hNcoeff :
      2 * Real.logb 2 ((n : ℝ) + 2) ≤
        C * Real.logb 2 ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCtwo hLogN
  linarith only [hMapReal, hFiniteReal, hLiteralReal,
    hLogWtwice, hLogNtwice, hWcoeff, hNcoeff, hCconst]

/-- A computable rational reconstruction working uniformly over
every rational condition approximant bounds conditional precision
complexity by the literal and parameter descriptions.
Lutz–Lutz (2018), Section 2 and Appendix A.

The canonical rational-center index is represented as natBits. -/
theorem conditionalPrecisionComplexityNat_le_of_reconstruction
    (A : Set ℕ) (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (F : ((BitString × BitString) × ℕ) × ℕ → BitString)
    (hF : Computable F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (x : EuclideanSpace ℝ (Fin d))
      (y : EuclideanSpace ℝ (Fin m))
      (w : BitString) (n t s : ℕ),
      (∀ j : ℕ,
        dist ((euclideanPresentation m).ι j) y < dyadicRadius s →
        ∃ a < k, ∃ q : Fin d → ℚ,
          F (((natBits (euclideanCanonicalIndex m j), w), n), a) =
            rationalEuclideanVectorCode d q ∧
          dist (rationalEuclideanPoint q) x < dyadicRadius t) →
      (conditionalPrecisionComplexityNat d m hd hm A x y t s : ℝ) ≤
        (w.length : ℝ) +
        C * Real.logb 2 ((w.length : ℝ) + 2) +
        C * Real.logb 2 ((n : ℝ) + 2) + C := by
  obtain ⟨C, hC, hCoding⟩ :=
    oracle_reconstruction_condition_cost A F hF k
  refine ⟨C, hC, ?_⟩
  intro x y w n t s hReconstruct
  let R : ℝ :=
    (w.length : ℝ) +
    C * Real.logb 2 ((w.length : ℝ) + 2) +
    C * Real.logb 2 ((n : ℝ) + 2) + C
  have hLogW : 0 ≤ Real.logb 2 ((w.length : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hw : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    linarith only [hw]
  have hLogN : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  have hR : 0 ≤ R := by
    dsimp [R]
    have hw : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    positivity
  have hNat :
      conditionalPrecisionComplexityNat d m hd hm A x y t s ≤
        ⌊R⌋₊ := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
      d m hd hm A x y t s ⌊R⌋₊
    intro j hj
    obtain ⟨a, ha, q, hOutput, hq⟩ := hReconstruct j hj
    let i : ℕ := decodeBits (rationalEuclideanVectorCode d q)
    have hi :
        dist ((euclideanPresentation d).ι i) x < dyadicRadius t := by
      simpa only [i, euclideanPresentation_rationalVectorCode_center] using hq
    have hCanonical : euclideanCanonicalIndex d i = i := by
      exact euclideanCanonicalIndex_rationalVectorCode d q
    have hIndexCode : natBits i = rationalEuclideanVectorCode d q := by
      simp [i, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    have hCost :
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex d i)
          (euclideanCanonicalIndex m j) : ℝ) ≤ R := by
      have hCode :=
        hCoding (natBits (euclideanCanonicalIndex m j)) w n a ha
      rw [hOutput] at hCode
      simpa only [oracleConditionalIndexComplexity,
        hCanonical, hIndexCode, R] using hCode
    refine ⟨i, hi, ?_⟩
    exact Nat.le_floor hCost
  have hCast :
      (conditionalPrecisionComplexityNat d m hd hm A x y t s : ℝ) ≤
        (⌊R⌋₊ : ℝ) := by
    exact_mod_cast hNat
  have hFloor : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  have hBound := hCast.trans hFloor
  simpa only [R] using hBound

private theorem reconstructionRationalCoordinates_computable
    {α : Type*} [Primcodable α] {d : ℕ}
    (f : α → Fin d → ℚ)
    (hf : ∀ j : Fin d, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α =>
      List.Vector.ofFn (fun j : Fin d => f a j)) :=
    Computable.vector_ofFn hf
  exact (Primrec.vector_get'.to_comp.comp hv).of_eq
    (fun a => by funext j; simp only [List.Vector.get_ofFn])

private def reconstructionDyadicOffsetCode
    (d k : ℕ) (s : BitString) (r a : ℕ) : BitString :=
  rationalEuclideanVectorCode d
    (fun j =>
      rationalEuclideanVectorDecode d s j +
        rationalEuclideanVectorDecode d (natBits a) j *
          ((2 : ℚ) ^ (r + k))⁻¹)

private theorem reconstructionDyadicOffsetCode_computable
    (d k : ℕ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      reconstructionDyadicOffsetCode d k z.1.1 z.1.2 z.2) := by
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
  have hv := reconstructionRationalCoordinates_computable
    (fun z : (BitString × ℕ) × ℕ => fun j =>
      rationalEuclideanVectorDecode d z.1.1 j +
        rationalEuclideanVectorDecode d (natBits z.2) j *
          ((2 : ℚ) ^ (z.1.2 + k))⁻¹) hcoord
  exact (rationalEuclideanVectorCode_computable d).comp hv

private noncomputable def reconstructionRemainderBound
    (d k : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d → Fin (2 ^ k))).sup
    (fun b => decodeBits (rationalEuclideanVectorCode d
      (fun j => ((b j).val : ℚ)))) + 1

private theorem reconstructionDyadicOffsetCode_exists
    {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r k : ℕ) :
    ∃ a : ℕ, a < reconstructionRemainderBound d k ∧
      reconstructionDyadicOffsetCode d k
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) r a =
      rationalEuclideanVectorCode d (realDyadicGrid z (r + k)) := by
  classical
  obtain ⟨e, he, hnum⟩ := realDyadicGrid_precision_refinement z r k
  let b : Fin d → Fin (2 ^ k) :=
    fun j => ⟨(e j).toNat, by
      have hpow :
          (((2 : ℕ) ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by norm_cast
      have hnat : ((e j).toNat : ℤ) = e j :=
        Int.toNat_of_nonneg (he j).1
      have hbound := (he j).2
      omega⟩
  let a : ℕ := decodeBits (rationalEuclideanVectorCode d
    (fun j => ((b j).val : ℚ)))
  have ha : a < reconstructionRemainderBound d k := by
    change a <
      (Finset.univ : Finset (Fin d → Fin (2 ^ k))).sup
        (fun b' => decodeBits (rationalEuclideanVectorCode d
          (fun j => ((b' j).val : ℚ)))) + 1
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f := fun b' : Fin d → Fin (2 ^ k) =>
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
  unfold reconstructionDyadicOffsetCode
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
      (⌊z j * (2 : ℝ) ^ (r + k)⌋ : ℚ) =
        (⌊z j * (2 : ℝ) ^ r⌋ : ℚ) *
          (2 : ℚ) ^ k + (e j : ℚ) := by
    exact_mod_cast hnum j
  simp only [realDyadicGrid, realDyadicFloor]
  rw [hcast, pow_add]
  have hzeroR : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hzeroK : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [hzeroR, hzeroK]

private noncomputable def reconstructionDyadicCode
    (d k : ℕ) (s : BitString) (r a : ℕ) : BitString :=
  reconstructionDyadicOffsetCode d k
    (rationalConditionalNearbyCode d
      (rationalEuclideanVectorCode d
        (rationalEuclideanVectorDecode d s))
      r (Nat.unpair a).1)
    r (Nat.unpair a).2

private theorem reconstructionDyadicCode_computable
    (d k : ℕ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      reconstructionDyadicCode d k z.1.1 z.1.2 z.2) := by
  have hfst : Computable (@Prod.fst (BitString × ℕ) ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd (BitString × ℕ) ℕ) := Computable.snd
  have hword : Computable (fun z : (BitString × ℕ) × ℕ => z.1.1) := by
    have h := (Computable.fst : Computable (@Prod.fst BitString ℕ)).comp hfst
    exact h
  have hr : Computable (fun z : (BitString × ℕ) × ℕ => z.1.2) := by
    have h := (Computable.snd : Computable (@Prod.snd BitString ℕ)).comp hfst
    exact h
  have hs :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorCode d
          (rationalEuclideanVectorDecode d z.1.1)) := by
    have h := (rationalEuclideanVectorCode_computable d).comp
      ((rationalEuclideanVectorDecode_computable d).comp hword)
    exact h
  have hunpair :
      Computable (fun z : (BitString × ℕ) × ℕ => Nat.unpair z.2) := by
    have h := Primrec.unpair.to_comp.comp hsnd
    exact h
  have hleft :
      Computable (fun z : (BitString × ℕ) × ℕ => (Nat.unpair z.2).1) := by
    have h := (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hunpair
    exact h
  have hright :
      Computable (fun z : (BitString × ℕ) × ℕ => (Nat.unpair z.2).2) := by
    have h := (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hunpair
    exact h
  have hnear :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalNearbyCode d
          (rationalEuclideanVectorCode d
            (rationalEuclideanVectorDecode d z.1.1))
          z.1.2 (Nat.unpair z.2).1) := by
    have h := (rationalConditionalNearbyCode_computable d).comp
      ((hs.pair hr).pair hleft)
    exact h
  have h := (reconstructionDyadicOffsetCode_computable d k).comp
    ((hnear.pair hr).pair hright)
  exact h

private theorem rationalEuclideanVectorDecode_canonical_center
    (d i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
        (euclideanPresentation d).ι (euclideanCanonicalIndex d i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm : decodeBits (natBits (euclideanCanonicalIndex d i)) =
              euclideanCanonicalIndex d i := decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation d).ι i :=
      euclideanCanonicalIndex_center d i

/-- A fixed dyadic precision refinement changes oracle-relative
Euclidean precision complexity by at most a logarithmic precision
description. Lutz–Lutz (2018), Section 2 and Appendix A. -/
theorem precisionComplexityNat_refine_const
    (A : Set ℕ) (d c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (r + c)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let k : ℕ := c + dyadicGridShift d
  let F : ((BitString × BitString) × ℕ) × ℕ → BitString :=
    fun v => reconstructionDyadicCode d k v.1.1.1 v.1.2 v.2
  have hF : Computable F := by
    have htop :
        Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
      Computable.fst
    have hinner :
        Computable (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1) := by
      have h := (Computable.fst :
        Computable (@Prod.fst (BitString × BitString) ℕ)).comp htop
      exact h
    have hword :
        Computable (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1.1) := by
      have h := (Computable.fst :
        Computable (@Prod.fst BitString BitString)).comp hinner
      exact h
    have hn :
        Computable (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.2) := by
      have h := (Computable.snd :
        Computable (@Prod.snd (BitString × BitString) ℕ)).comp htop
      exact h
    have ha :
        Computable (fun v : ((BitString × BitString) × ℕ) × ℕ => v.2) :=
      Computable.snd
    have h := (reconstructionDyadicCode_computable d k).comp
      ((hword.pair hn).pair ha)
    exact h
  let bound : ℕ :=
    (max (nearbyAdviceBound d) (reconstructionRemainderBound d k)) ^ 2
  obtain ⟨C, hC, hCoding⟩ :=
    precisionComplexityNat_le_of_reconstruction A d d F hF bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro z r
  have hReconstruct :
      ∀ i : ℕ,
        dist ((euclideanPresentation d).ι i) z < dyadicRadius r →
        ∃ a < bound, ∃ q : Fin d → ℚ,
          F (((natBits (euclideanCanonicalIndex d i), ([] : BitString)), r), a) =
            rationalEuclideanVectorCode d q ∧
          dist (rationalEuclideanPoint q) z < dyadicRadius (r + c) := by
    intro i hi
    let q₀ : Fin d → ℚ :=
      rationalEuclideanVectorDecode d
        (natBits (euclideanCanonicalIndex d i))
    have hcenter :
        rationalEuclideanPoint q₀ = (euclideanPresentation d).ι i := by
      exact rationalEuclideanVectorDecode_canonical_center d i
    have hnearBall :
        rationalEuclideanPoint q₀ ∈ Metric.ball z (dyadicRadius r) := by
      apply Metric.mem_ball.mpr
      simpa only [hcenter] using hi
    obtain ⟨a₀, ha₀, hnear⟩ :=
      rationalConditionalNearbyCode_exists z q₀ r hnearBall
    obtain ⟨a₁, ha₁, hfine⟩ :=
      reconstructionDyadicOffsetCode_exists z r k
    have hmax :
        max a₀ a₁ + 1 ≤
          max (nearbyAdviceBound d) (reconstructionRemainderBound d k) := by
      omega
    have hadvice : Nat.pair a₀ a₁ < bound := by
      change Nat.pair a₀ a₁ <
        (max (nearbyAdviceBound d) (reconstructionRemainderBound d k)) ^ 2
      exact (Nat.pair_lt_max_add_one_sq a₀ a₁).trans_le
        (Nat.pow_le_pow_left hmax 2)
    refine ⟨Nat.pair a₀ a₁, hadvice, realDyadicGrid z (r + k), ?_, ?_⟩
    · change reconstructionDyadicCode d k
        (natBits (euclideanCanonicalIndex d i)) r (Nat.pair a₀ a₁) =
          rationalEuclideanVectorCode d (realDyadicGrid z (r + k))
      unfold reconstructionDyadicCode
      simp only [Nat.unpair_pair]
      change reconstructionDyadicOffsetCode d k
        (rationalConditionalNearbyCode d
          (rationalEuclideanVectorCode d q₀) r a₀) r a₁ =
        rationalEuclideanVectorCode d (realDyadicGrid z (r + k))
      rw [hnear]
      exact hfine
    · have hball :
          rationalEuclideanPoint (realDyadicGrid z (r + k)) ∈
            Metric.ball z (dyadicRadius (r + c)) := by
        simpa only [k, Nat.add_assoc] using
          (realDyadicGrid_mem_ball z (r + c))
      exact Metric.mem_ball.mp hball
  have h := hCoding z z ([] : BitString) r r (r + c) hReconstruct
  have htwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hcore :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius (r + c)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + 2 * C := by
    simp only [List.length_nil, Nat.cast_zero, zero_add,
      htwo, mul_one] at h
    linarith only [h]
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith only [hr]
  have hcoeff : C * Real.logb 2 ((r : ℝ) + 2) ≤
      (2 * C) * Real.logb 2 ((r : ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_right _ hlog
    linarith only [hC]
  linarith only [hcore, hcoeff]

end Kolmogorov.PointToSet
