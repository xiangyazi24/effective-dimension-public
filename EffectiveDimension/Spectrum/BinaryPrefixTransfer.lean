/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Euclidean.ReconstructionCoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of canonical binary precision through computable decoders

A finite source prefix can be recovered uniformly from every nearby
rational center, up to finite signed-grid advice. Applying a computable
decoder and restoring the canonical rational target center transfers
oracle-relative precision complexity. The literal-word cost has
coefficient one even when the literal word is longer than the output
precision, by using a direct output-prefix description in that case.

Reference: Stull (2022), Lemma 11 and Proposition 16; Lutz–Lutz (2018),
Theorem 3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- Euclidean distance in dimension one agrees with real distance.
Lutz–Lutz (2018), Theorem 3. -/
private theorem binaryPrefixTransfer_one_distance (a b : ℝ) :
    dist (euclideanOne a) (euclideanOne b) = dist a b := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The rational value of a canonical binary prefix lies
strictly inside the dyadic precision ball of its binary real.
Stull (2022), Lemma 11, binary-grid enclosure. -/
private theorem binaryPrefixTransfer_prefix_point
    (u : ℕ → Bool) (hu : HasCanonicalBinaryExpansion u)
    (r : ℕ) :
    dist (rationalEuclideanPoint
      (fun _ : Fin 1 =>
        Kolmogorov.bitsValue (binaryPrefix u r)))
      (euclideanOne (binaryReal u)) < dyadicRadius r := by
  have hlow := (slopeRecovery_binary_prefix_bounds u r).1
  have hhigh := binaryReal_prefix_strict_upper u hu r
  have hrad :
      (1 : ℝ) / 2 ^ r = dyadicRadius r := by
    simp [dyadicRadius, inv_pow]
  have hpoint :
      rationalEuclideanPoint
        (fun _ : Fin 1 =>
          Kolmogorov.bitsValue (binaryPrefix u r)) =
        euclideanOne
          ((Kolmogorov.bitsValue (binaryPrefix u r) : ℚ) : ℝ) := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [hpoint, binaryPrefixTransfer_one_distance, Real.dist_eq,
    abs_sub_comm]
  have hnonneg :
      0 ≤ binaryReal u -
        ((Kolmogorov.bitsValue (binaryPrefix u r) : ℚ) : ℝ) := by
    linarith only [hlow]
  rw [abs_of_nonneg hnonneg]
  rw [hrad] at hhigh
  linarith only [hhigh]

/-- The canonical source prefix is recovered from any rational
center in its precision ball, with bounded neighbor advice.
Stull (2022), Lemma 11, dyadic nearby-grid decoding. -/
private theorem binaryPrefixTransfer_nearby
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r i : ℕ)
    (hi : dist ((euclideanPresentation 1).ι i)
      (euclideanOne (binaryReal w)) < dyadicRadius r) :
    ∃ e : ℕ, e < nearbyAdviceBound 1 ∧
      binaryGridCodeToPrefix
        (rationalConditionalNearbyCode 1
          (natBits (euclideanCanonicalIndex 1 i)) r e, r) =
        binaryPrefix w r := by
  let p : Fin 1 → ℚ :=
    (@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp : rationalEuclideanPoint p ∈
      Metric.ball (euclideanOne (binaryReal w)) (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [p, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨e, he, hgrid⟩ :=
    rationalConditionalNearbyCode_exists
      (euclideanOne (binaryReal w)) p r hp
  refine ⟨e, he, ?_⟩
  have hcode :
      natBits (euclideanCanonicalIndex 1 i) =
        rationalEuclideanVectorCode 1 p := rfl
  rw [hcode, hgrid]
  exact binaryGridCodeToPrefix_eq_prefix w hw r

/-- The ternary-advised rational-grid decoder returns a finite
canonical binary word from a rational condition and a precision.
Stull (2022), Lemma 11, rational prefix recovery. -/
private noncomputable def binaryPrefixTransfer_nearbyCode
    (z : (BitString × ℕ) × ℕ) : BitString :=
  binaryGridCodeToPrefix
    (rationalConditionalNearbyCode 1 z.1.1 z.1.2 z.2, z.1.2)

/-- The rational nearby-grid prefix decoder is computable.
Lutz–Lutz (2018), Theorem 3. -/
private theorem binaryPrefixTransfer_nearbyCode_computable :
    Computable binaryPrefixTransfer_nearbyCode := by
  have hfirst :
      Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hscale :
      Computable (fun z : (BitString × ℕ) × ℕ => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString ℕ)).comp hfirst
    exact h
  have hnear :
      Computable (fun z : (BitString × ℕ) × ℕ =>
        rationalConditionalNearbyCode 1 z.1.1 z.1.2 z.2) :=
    rationalConditionalNearbyCode_computable 1
  have h := binaryGridCodeToPrefix_computable.comp
    (hnear.pair hscale)
  exact h

/-- A program reconstructs the output rational grid by
recovering the condition prefix, applying the supplied decoder
to a literal word and a numerical parameter, then encoding
the finite output prefix as a rational one-coordinate center.
Stull (2022), Proposition 16, finite computable reconstruction. -/
private noncomputable def binaryPrefixTransfer_reconstruction
    (D : (BitString × BitString) × ℕ → BitString)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let p := Nat.unpair z.1.2
  binaryPrefixToGridCode
    (D ((binaryPrefixTransfer_nearbyCode
      ((z.1.1.1, p.1), z.2), z.1.1.2), p.2))

/-- The universal finite prefix transfer program is
computable from a computable word decoder.
Stull (2022), Proposition 16, rational reconstruction. -/
private theorem binaryPrefixTransfer_reconstruction_computable
    (D : (BitString × BitString) × ℕ → BitString)
    (hD : Computable D) :
    Computable (binaryPrefixTransfer_reconstruction D) := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfst : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) :=
    Computable.snd
  have hwordpair : Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfst
    exact h
  have hinput : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hwordpair
    exact h
  have hliteral : Computable (fun z : T => z.1.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hwordpair
    exact h
  have hpacked : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfst
    exact h
  have hpair : Computable (fun z : T => Nat.unpair z.1.2) := by
    have h := Primrec.unpair.to_comp.comp hpacked
    exact h
  have hr : Computable (fun z : T => (Nat.unpair z.1.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hpair
    exact h
  have hmeta : Computable (fun z : T => (Nat.unpair z.1.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hpair
    exact h
  have hnear : Computable (fun z : T =>
      binaryPrefixTransfer_nearbyCode
        ((z.1.1.1, (Nat.unpair z.1.2).1), z.2)) := by
    have h := binaryPrefixTransfer_nearbyCode_computable.comp
      ((hinput.pair hr).pair hsnd)
    exact h
  have hdecoded : Computable (fun z : T =>
      D ((binaryPrefixTransfer_nearbyCode
        ((z.1.1.1, (Nat.unpair z.1.2).1), z.2),
        z.1.1.2), (Nat.unpair z.1.2).2)) := by
    have h := hD.comp ((hnear.pair hliteral).pair hmeta)
    exact h
  have h := binaryPrefixToGridCode_computable.comp hdecoded
  exact h.of_eq (fun _ => rfl)

/-- Encoding two natural scale parameters in one integer costs
at most two of the logarithms of their separate magnitudes.
Lutz–Lutz (2018), Appendix A, integer pairing. -/
private theorem binaryPrefixTransfer_pair_log
    (r codeData : ℕ) :
    Real.logb 2 ((Nat.pair r codeData : ℝ) + 2) ≤
      2 * (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((codeData : ℝ) + 2)) := by
  have hmax :
      max r codeData + 1 ≤ (r + 2) * (codeData + 2) := by
    rcases le_total r codeData with hle | hle
    · rw [max_eq_right hle]
      have hh := Nat.mul_le_mul_right (codeData + 2)
        (show 1 ≤ r + 2 by omega)
      omega
    · rw [max_eq_left hle]
      have hh := Nat.mul_le_mul_left (r + 2)
        (show 1 ≤ codeData + 2 by omega)
      omega
  have hbound :
      Nat.pair r codeData + 2 ≤ ((r + 2) * (codeData + 2)) ^ 2 := by
    have hh := Nat.pair_lt_max_add_one_sq r codeData
    have hmax2 : max r codeData + 2 ≤ (r + 2) * (codeData + 2) := by
      rcases le_total r codeData with hle | hle
      · rw [max_eq_right hle]
        have hm := Nat.mul_le_mul_right (codeData + 2)
          (show 1 ≤ r + 2 by omega)
        omega
      · rw [max_eq_left hle]
        have hm := Nat.mul_le_mul_left (r + 2)
          (show 1 ≤ codeData + 2 by omega)
        omega
    have hp := Nat.pow_le_pow_left hmax2 2
    have hlt : (max r codeData + 1) ^ 2 < (max r codeData + 2) ^ 2 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have hcast :
      (Nat.pair r codeData : ℝ) + 2 ≤
        (((r : ℝ) + 2) * ((codeData : ℝ) + 2)) ^ 2 := by
    exact_mod_cast hbound
  calc
    Real.logb 2 ((Nat.pair r codeData : ℝ) + 2) ≤
        Real.logb 2
          ((((r : ℝ) + 2) * ((codeData : ℝ) + 2)) ^ 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hcast
    _ = 2 * (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((codeData : ℝ) + 2)) := by
      rw [Real.logb_pow, Real.logb_mul
        (by positivity : ((r : ℝ) + 2) ≠ 0)
        (by positivity : ((codeData : ℝ) + 2) ≠ 0)]
      ring

/-- Uniformly in canonical binary source and target words,
a computable finite-prefix decoder transfers oracle-relative
dyadic precision complexity with one literal bit per literal
position and logarithmic costs for precision and metadata.
Stull (2022), Lemma 11 and Proposition 16. -/
theorem precisionComplexity_le_of_prefix_decoder
    (A : Set ℕ)
    (D : (BitString × BitString) × ℕ → BitString) (hD : Computable D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u w : ℕ → Bool),
        HasCanonicalBinaryExpansion u →
        HasCanonicalBinaryExpansion w →
      ∀ (r : ℕ) (lit : BitString) (codeData : ℕ),
        D ((binaryPrefix w r, lit), codeData) = binaryPrefix u r →
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal u)) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) +
        (lit.length : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) +
          C * Real.logb 2 ((codeData : ℝ) + 2) + C := by
  obtain ⟨cRec, hcRec, hRec⟩ :=
    precisionComplexityNat_le_of_reconstruction A 1 1
      (binaryPrefixTransfer_reconstruction D)
      (binaryPrefixTransfer_reconstruction_computable D hD)
      (nearbyAdviceBound 1)
  obtain ⟨cLit, hLit⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le A
      binaryPrefixToGridCode binaryPrefixToGridCode_computable
  let C : ℝ := 10 + 4 * cRec + |cLit| + (cMap : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro u w hu hw r lit codeData hDecode
  let X : EuclideanSpace ℝ (Fin 1) := euclideanOne (binaryReal w)
  let Y : EuclideanSpace ℝ (Fin 1) := euclideanOne (binaryReal u)
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lmeta : ℝ := Real.logb 2 ((codeData : ℝ) + 2)
  let Llit : ℝ := Real.logb 2 ((lit.length : ℝ) + 2)
  let Lpair : ℝ :=
    Real.logb 2 ((Nat.pair r codeData : ℝ) + 2)
  have hLr : 0 ≤ Lr := by
    dsimp only [Lr]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hh]
  have hLmeta : 0 ≤ Lmeta := by
    dsimp only [Lmeta]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (codeData : ℝ) := Nat.cast_nonneg codeData
    linarith only [hh]
  have hpair : Lpair ≤ 2 * (Lr + Lmeta) := by
    simpa only [Lpair, Lr, Lmeta] using
      binaryPrefixTransfer_pair_log r codeData
  have hOutputPoint :
      dist (rationalEuclideanPoint
        (fun _ : Fin 1 =>
          Kolmogorov.bitsValue (binaryPrefix u r))) Y <
        dyadicRadius r := by
    simpa only [Y] using binaryPrefixTransfer_prefix_point u hu r
  have hOutputCode :
      (precisionComplexityNat (euclideanPresentation 1) A Y
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A
          (binaryPrefixToGridCode (binaryPrefix u r)) : ℝ) := by
    exact_mod_cast
      (euclideanPrecisionComplexity_le_rationalVectorCode
        A 1 Y r
        (fun _ : Fin 1 =>
          Kolmogorov.bitsValue (binaryPrefix u r)) hOutputPoint)
  by_cases hshort : lit.length ≤ r
  · have hReconstruct :
        ∀ i : ℕ,
          dist ((euclideanPresentation 1).ι i) X <
            dyadicRadius r →
          ∃ a < nearbyAdviceBound 1, ∃ q : Fin 1 → ℚ,
            binaryPrefixTransfer_reconstruction D
              (((natBits (euclideanCanonicalIndex 1 i), lit),
                Nat.pair r codeData), a) =
              rationalEuclideanVectorCode 1 q ∧
            dist (rationalEuclideanPoint q) Y < dyadicRadius r := by
      intro i hi
      obtain ⟨a, ha, hRecover⟩ :=
        binaryPrefixTransfer_nearby w hw r i
          (by simpa only [X] using hi)
      refine ⟨a, ha,
        (fun _ : Fin 1 => Kolmogorov.bitsValue (binaryPrefix u r)),
        ?_, hOutputPoint⟩
      simp only [binaryPrefixTransfer_reconstruction, Nat.unpair_pair,
        binaryPrefixTransfer_nearbyCode]
      rw [hRecover, hDecode]
      rfl
    have hRaw := hRec X Y lit (Nat.pair r codeData) r r hReconstruct
    have hLitLog : Llit ≤ Lr := by
      dsimp only [Llit, Lr]
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      have hh : (lit.length : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hshort
      linarith only [hh]
    have hLogScaled :=
      mul_le_mul_of_nonneg_left hLitLog hcRec
    have hPairScaled :=
      mul_le_mul_of_nonneg_left hpair hcRec
    have hCoeffR : 3 * cRec ≤ C := by
      dsimp only [C]
      linarith only [hcRec, abs_nonneg cLit,
        (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ))]
    have hCoeffMeta : 2 * cRec ≤ C := by
      dsimp only [C]
      linarith only [hcRec, abs_nonneg cLit,
        (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ))]
    have hConst : cRec ≤ C := by
      dsimp only [C]
      linarith only [hcRec, abs_nonneg cLit,
        (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ))]
    have hScaleR := mul_le_mul_of_nonneg_right hCoeffR hLr
    have hScaleMeta :=
      mul_le_mul_of_nonneg_right hCoeffMeta hLmeta
    change
      (precisionComplexityNat (euclideanPresentation 1) A Y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A X
        (dyadicRadius r) : ℝ) +
        (lit.length : ℝ) + C * Lr + C * Lmeta + C
    have hRaw' :
        (precisionComplexityNat (euclideanPresentation 1) A Y
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A X
          (dyadicRadius r) : ℝ) +
        (lit.length : ℝ) + cRec * Llit +
        cRec * Lpair + cRec := by
      simpa only [Llit, Lpair] using hRaw
    linarith only [hRaw', hLogScaled, hPairScaled,
      hScaleR, hScaleMeta, hConst]
  · have hlong : r < lit.length := Nat.lt_of_not_ge hshort
    have hMapNat :
        oracleComplexity A
            (binaryPrefixToGridCode (binaryPrefix u r)) ≤
          oracleComplexity A (binaryPrefix u r) + cMap := by
      simpa only [oracleComplexity] using
        hMap (binaryPrefix u r) []
    have hMapReal :
        (oracleComplexity A
          (binaryPrefixToGridCode (binaryPrefix u r)) : ℝ) ≤
          (oracleComplexity A (binaryPrefix u r) : ℝ) +
            (cMap : ℝ) := by
      exact_mod_cast hMapNat
    have hLiteral :
        (oracleComplexity A (binaryPrefix u r) : ℝ) ≤
          (r : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 1) + cLit := by
      simpa only [binaryPrefix_length] using hLit (binaryPrefix u r)
    have hLogR :
        Real.logb 2 ((r : ℝ) + 1) ≤ Lr := by
      dsimp only [Lr]
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      linarith
    have hConst : cLit + (cMap : ℝ) ≤ C := by
      dsimp only [C]
      linarith only [le_abs_self cLit, hcRec,
        (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ))]
    have hCoeff : 2 ≤ C := by
      dsimp only [C]
      linarith only [hcRec, abs_nonneg cLit,
        (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ))]
    have hScale := mul_le_mul_of_nonneg_right hCoeff hLr
    have hSize : (r : ℝ) ≤ (lit.length : ℝ) := by
      exact_mod_cast hlong.le
    have hXnonneg :
        0 ≤ (precisionComplexityNat (euclideanPresentation 1)
          A X (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
    change
      (precisionComplexityNat (euclideanPresentation 1) A Y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A X
        (dyadicRadius r) : ℝ) +
        (lit.length : ℝ) + C * Lr + C * Lmeta + C
    have hMetaTerm : 0 ≤ C * Lmeta := mul_nonneg hC hLmeta
    linarith only [hOutputCode, hMapReal, hLiteral,
      hLogR, hConst, hScale, hSize, hXnonneg, hMetaTerm]

end Kolmogorov.PointToSet
