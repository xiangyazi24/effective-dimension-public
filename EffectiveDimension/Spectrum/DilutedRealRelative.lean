/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.DilutedReal

/-!
# Oracle-relative insertion for dyadic-block dilution

For an arbitrary oracle `B`, the precision complexity of the diluted real at
precision `r` is at most the precision complexity of the source real at the
number of copied positions plus a logarithmic overhead. Together with
`dilutedReal_extraction_precision` this gives a two-sided profile comparison
for every oracle.

Reference: D. M. Stull (2022), Theorem 9, with the oracle-relative
reconstruction coding of N. Lutz and D. M. Stull (2020).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem dilutionRelative_dist (u v : ℝ) :
    dist (euclideanOne u) (euclideanOne v) = dist u v := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The length-`m` prefix of a canonical binary expansion is a rational
approximant to its real at precision `m`. -/
theorem binaryPrefix_rational_near
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w) (m : ℕ) :
    dist
        (rationalEuclideanPoint
          (fun _ : Fin 1 => Kolmogorov.bitsValue (binaryPrefix w m)))
        (euclideanOne (binaryReal w)) < dyadicRadius m := by
  have hfloor := binaryReal_realDyadicFloor w hw m
  have heq :
      rationalEuclideanPoint
        (fun _ : Fin 1 => Kolmogorov.bitsValue (binaryPrefix w m)) =
      euclideanOne
        (Kolmogorov.bitsValue (binaryPrefix w m) : ℝ) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [heq, dilutionRelative_dist, Real.dist_eq]
  have hh := realDyadicFloor_error (binaryReal w) m
  rw [← hfloor, abs_sub_comm, abs_of_nonneg hh.1]
  exact hh.2

/-- A rational approximation to a canonical binary real determines the exact
length-`r` binary prefix after one bounded coarse-grid choice. -/
theorem binaryNearbyPrefix_recovery
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w) (r i : ℕ)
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

/-- Insert the source prefix recovered from a rational approximation of the
source, using only the precision and the integer numerator of the rate. -/
noncomputable def dilutionRelativeInsertion
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  binaryPrefixToGridCode
    (dilutionInsertWord (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
      (binaryGridCodeToPrefix
        (rationalConditionalNearbyCode 1 z.1.1.1
          (dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
            (Nat.unpair z.1.2).1) z.2,
         dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
            (Nat.unpair z.1.2).1)))

theorem dilutionRelativeInsertion_computable :
    Computable dilutionRelativeInsertion := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfirst :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hpair : Computable (fun z : T => z.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have hcode : Computable (fun z : T => z.1.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact hh
  have hscale : Computable (fun z : T => z.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have he : Computable (fun z : T => z.2) := Computable.snd
  have hunpair : Computable (fun z : T => Nat.unpair z.1.2) := by
    have hh := Primrec.unpair.to_comp.comp hscale
    exact hh
  have hr : Computable (fun z : T => (Nat.unpair z.1.2).1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hunpair
    exact hh
  have ha : Computable (fun z : T => (Nat.unpair z.1.2).2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hunpair
    exact hh
  have hm : Computable (fun z : T =>
      dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
        (Nat.unpair z.1.2).1) := by
    have hh := dilutionFiniteCount_primrec.to_comp.comp
      ((hr.pair ha).pair hr)
    exact hh
  have hnear : Computable (fun z : T =>
      rationalConditionalNearbyCode 1 z.1.1.1
        (dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
          (Nat.unpair z.1.2).1) z.2) := by
    have hh := (rationalConditionalNearbyCode_computable 1).comp
      ((hcode.pair hm).pair he)
    exact hh
  have hsrc : Computable (fun z : T =>
      binaryGridCodeToPrefix
        (rationalConditionalNearbyCode 1 z.1.1.1
          (dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
            (Nat.unpair z.1.2).1) z.2,
         dilutionFiniteCount (Nat.unpair z.1.2).1 (Nat.unpair z.1.2).2
            (Nat.unpair z.1.2).1)) := by
    have hh := binaryGridCodeToPrefix_computable.comp (hnear.pair hm)
    exact hh
  have hins := dilutionInsertWord_computable.comp ((hr.pair ha).pair hsrc)
  have hh := binaryPrefixToGridCode_computable.comp hins
  exact hh.of_eq (fun _ => rfl)

/-- For every oracle, the precision complexity of the diluted real at
precision `r` is at most that of the source at the number of copied
positions, up to a logarithmic overhead. Stull (2022), Theorem 9. -/
theorem dilutedReal_insertion_precision_oracle
    (B : Set ℕ) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne t) (dyadicRadius (dilutionCount s r)) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRec, hcRec, hRec⟩ :=
    precisionComplexityNat_le_of_reconstruction
      B 1 1 dilutionRelativeInsertion dilutionRelativeInsertion_computable
      (nearbyAdviceBound 1)
  refine ⟨4 * cRec, by positivity, ?_⟩
  intro r
  let a : ℕ := dilutionBlockNumerator s (dilutionStage r)
  let m : ℕ := dilutionCount s r
  let n : ℕ := Nat.pair r a
  let X : EuclideanSpace ℝ (Fin 1) := euclideanOne (dilutedReal s t)
  let Y : EuclideanSpace ℝ (Fin 1) := euclideanOne t
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hcan := dilutedBits_canonical_of_lt_one s t hs0 hs1
  have hmeasure : m = dilutionFiniteCount r a r :=
    (dilutionFiniteCount_eq s r r le_rfl).symm
  have hReconstruct (i : ℕ)
      (hi : dist ((euclideanPresentation 1).ι i) Y < dyadicRadius m) :
      ∃ e < nearbyAdviceBound 1, ∃ q : Fin 1 → ℚ,
        dilutionRelativeInsertion
            (((natBits (euclideanCanonicalIndex 1 i), ([] : BitString)), n), e) =
          rationalEuclideanVectorCode 1 q ∧
        dist (rationalEuclideanPoint q) X < dyadicRadius r := by
    have hiY : dist ((euclideanPresentation 1).ι i)
        (euclideanOne (binaryReal (signedBinaryBit t))) < dyadicRadius m := by
      rw [binaryReal_signedBinaryBit t ht0 ht1]
      exact hi
    obtain ⟨e, he, hpref⟩ :=
      binaryNearbyPrefix_recovery (signedBinaryBit t)
        (signedBinaryBit_canonical t) m i hiY
    refine ⟨e, he, fun _ => Kolmogorov.bitsValue
      (binaryPrefix (dilutedBits s t) r), ?_, ?_⟩
    · change binaryPrefixToGridCode
        (dilutionInsertWord (Nat.unpair n).1 (Nat.unpair n).2
          (binaryGridCodeToPrefix
            (rationalConditionalNearbyCode 1
              (natBits (euclideanCanonicalIndex 1 i))
              (dilutionFiniteCount (Nat.unpair n).1 (Nat.unpair n).2
                (Nat.unpair n).1) e,
             dilutionFiniteCount (Nat.unpair n).1 (Nat.unpair n).2
                (Nat.unpair n).1))) = _
      rw [show Nat.unpair n = (r, a) by simp only [n, Nat.unpair_pair]]
      dsimp only
      rw [← hmeasure, hpref]
      have h1 := dilutionInsertWord_eq_prefix s t r
      rw [show (binaryPrefix (signedBinaryBit t) m) =
          binaryPrefix (signedBinaryBit t) (dilutionCount s r) from rfl]
      rw [h1]
      rfl
    · have hnear := binaryPrefix_rational_near (dilutedBits s t) hcan r
      simpa only [X, dilutedReal] using hnear
  have hRaw := hRec Y X [] n m r hReconstruct
  simp only [List.length_nil, Nat.cast_zero, zero_add, add_zero] at hRaw
  have hnum : a ≤ r + 1 := by
    have hlt := dilutionBlockNumerator_lt_length s (dilutionStage r) hs0 hs1
    have hstage : 2 ^ dilutionStage r ≤ r + 1 := by
      simpa only [dilutionStage, Nat.log2_eq_log_two] using
        (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r))
    have : a < 2 ^ dilutionStage r := hlt
    omega
  have hPair := dilutionPair_logarithmic r a hnum
  have hL : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [this]
  have hShift : Real.logb 2 ((r : ℝ) + 3) ≤ L + 1 := by
    have hle : (r : ℝ) + 3 ≤ 2 * ((r : ℝ) + 2) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [this]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hle
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    simp only [L]
    linarith only [hlog]
  have hLn : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * L + 2 := by
    have : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.logb 2 ((r : ℝ) + 3) := by
      simpa only [n] using hPair
    linarith only [this, hShift]
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hScaled := mul_le_mul_of_nonneg_left hLn hcRec
  change (precisionComplexityNat (euclideanPresentation 1) B X
      (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 1) B Y
      (dyadicRadius m) : ℝ) + 4 * cRec * L + 4 * cRec
  nlinarith only [hRaw, hScaled, hcRec, hL, hlog2]

end Kolmogorov.PointToSet
