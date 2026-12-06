/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertionBinaryRecovery

/-!
# Precision bounds in the fresh regions of slope insertion

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Lemma 11. Computable recovery from nearby rational centers gives the lower
bounds before each copy cut and after each copy block.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- A rational point's Euclidean distance in dimension one is
its ordinary real-coordinate distance.
Lutz–Lutz (2018), Section 4, one-dimensional presentation. -/
private theorem slopeOneDimension_distance (u v : ℝ) :
    dist (euclideanOne u) (euclideanOne v) = dist u v := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The canonical signed binary prefix of a unit-interval real
is a rational point strictly inside its dyadic precision ball.
Stull (2022), Lemma 11, dyadic endpoint recovery. -/
private theorem slopeSignedPrefix_point_mem_ball
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (r : ℕ) :
    dist (rationalEuclideanPoint
      (fun _ : Fin 1 =>
        Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit u) r)))
      (euclideanOne u) < dyadicRadius r := by
  have hfloor :
      Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit u) r) =
        realDyadicFloor u r := by
    have hh := binaryReal_realDyadicFloor
      (signedBinaryBit u) (signedBinaryBit_canonical u) r
    rw [binaryReal_signedBinaryBit u hu0 hu1] at hh
    exact hh.symm
  have heq :
      rationalEuclideanPoint
        (fun _ : Fin 1 =>
          Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit u) r)) =
        euclideanOne
          ((Kolmogorov.bitsValue
            (binaryPrefix (signedBinaryBit u) r) : ℚ) : ℝ) := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [heq, slopeOneDimension_distance, Real.dist_eq, hfloor]
  obtain ⟨hlow, hhigh⟩ := realDyadicFloor_error u r
  rw [abs_sub_comm, abs_of_nonneg hlow]
  exact hhigh

/-- An admissible rational abscissa has a finite ternary
nearby-grid advice index. Under canonicality, this index recovers
the original inserted binary prefix.
Lutz–Lutz (2018), Theorem 3; Stull (2022), Lemma 11. -/
theorem slopeNearby_prefix_recovery
    (w : ℕ → Bool) (hcan : HasCanonicalBinaryExpansion w)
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
  exact binaryGridCodeToPrefix_eq_prefix w hcan r

/-- Decode a legal rational abscissa to the finite inserted
binary prefix using a constant-size nearby-grid choice.
Lutz–Lutz (2018), Theorem 3; Stull (2022), Lemma 11. -/
noncomputable def slopeNearbyPrefix
    (z : (BitString × ℕ) × ℕ) : BitString :=
  binaryGridCodeToPrefix
    (rationalConditionalNearbyCode 1 z.1.1 z.1.2 z.2, z.1.2)

theorem slopeNearbyPrefix_computable :
    Computable slopeNearbyPrefix := by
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

/-- Reconstruct the filler prefix from the rational inserted
abscissa, a short literal filler prefix, the scale and a
bounded nearby-grid index.
Stull (2022), Lemma 11(1), finite reconstruction. -/
private noncomputable def slopeFreshReconstruction
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  binaryPrefixToGridCode
    (slopeFreshPrefixDecoder
      (pairCode
        (slopeNearbyPrefix ((z.1.1.1, z.1.2), z.2))
        z.1.1.2))

private theorem slopeFreshReconstruction_computable :
    Computable slopeFreshReconstruction := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfst : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) :=
    Computable.snd
  have hpair : Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfst
    exact h
  have hp : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact h
  have hw : Computable (fun z : T => z.1.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact h
  have hn : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfst
    exact h
  have hP : Computable (fun z : T =>
      slopeNearbyPrefix ((z.1.1.1, z.1.2), z.2)) := by
    have h := slopeNearbyPrefix_computable.comp
      ((hp.pair hn).pair hsnd)
    exact h
  have hjoin :
      Computable (fun z : T =>
        pairCode (slopeNearbyPrefix ((z.1.1.1, z.1.2), z.2))
          z.1.1.2) := by
    have h := pairCode_computable.comp (hP.pair hw)
    exact h
  have hdecode := slopeFreshPrefixDecoder_computable.comp hjoin
  have h := binaryPrefixToGridCode_computable.comp hdecode
  exact h

/-- A finite natural number packs the output scale, the current
copy cut, the copy-block end and the previous copy-block end.
Stull (2022), Lemma 11(2), logarithmic stage metadata. -/
private def slopeAfterScales (n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := Nat.unpair n
  let b := Nat.unpair a.2
  let c := Nat.unpair b.2
  ((a.1, b.1), (c.1, c.2))

private theorem slopeAfterScales_computable :
    Computable slopeAfterScales := by
  have hbase : Computable Nat.unpair := Primrec.unpair.to_comp
  have hfst : Computable (@Prod.fst ℕ ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd ℕ ℕ) := Computable.snd
  have ha1 : Computable (fun n : ℕ => (Nat.unpair n).1) :=
    hfst.comp hbase
  have ha2 : Computable (fun n : ℕ => (Nat.unpair n).2) :=
    hsnd.comp hbase
  have hb : Computable (fun n : ℕ => Nat.unpair (Nat.unpair n).2) :=
    hbase.comp ha2
  have hb1 : Computable (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).1) :=
    hfst.comp hb
  have hb2 : Computable (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).2) :=
    hsnd.comp hb
  have hc :
      Computable (fun n : ℕ =>
        Nat.unpair (Nat.unpair (Nat.unpair n).2).2) :=
    hbase.comp hb2
  have hc1 :
      Computable (fun n : ℕ =>
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1) :=
    hfst.comp hc
  have hc2 :
      Computable (fun n : ℕ =>
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2) :=
    hsnd.comp hc
  have h := (ha1.pair hb1).pair (hc1.pair hc2)
  exact h.of_eq (fun _ => rfl)

/-- The after-block reconstruction reads the literal preceding
prefix and overwritten block as one unframed word whose split
point is included in logarithmic-scale natural metadata.
Stull (2022), Lemma 11(2), finite reconstruction. -/
private noncomputable def slopeAfterReconstruction
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let scales := slopeAfterScales z.1.2
  let X := slopeNearbyPrefix ((z.1.1.1, scales.1.1), z.2)
  let head := z.1.1.2.take scales.2.2
  let block := z.1.1.2.drop scales.2.2
  binaryPrefixToGridCode
    (slopeAfterBlockPrefixDecoder
      ((X, head, block), (scales.1.2, scales.2.1)))

private theorem slopeAfterReconstruction_computable :
    Computable slopeAfterReconstruction := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfst : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) :=
    Computable.snd
  have hpair : Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfst
    exact h
  have hp : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact h
  have hw : Computable (fun z : T => z.1.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact h
  have hn : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfst
    exact h
  have hscales : Computable (fun z : T => slopeAfterScales z.1.2) :=
    slopeAfterScales_computable.comp hn
  have hscalefirst : Computable (fun z : T =>
      (slopeAfterScales z.1.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (ℕ × ℕ) (ℕ × ℕ))).comp hscales
    exact h
  have hscalesecond : Computable (fun z : T =>
      (slopeAfterScales z.1.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (ℕ × ℕ) (ℕ × ℕ))).comp hscales
    exact h
  have ht : Computable (fun z : T => (slopeAfterScales z.1.2).1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hscalefirst
    exact h
  have hq : Computable (fun z : T => (slopeAfterScales z.1.2).1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hscalefirst
    exact h
  have hH : Computable (fun z : T => (slopeAfterScales z.1.2).2.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hscalesecond
    exact h
  have hheadlen :
      Computable (fun z : T => (slopeAfterScales z.1.2).2.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hscalesecond
    exact h
  have hnear : Computable (fun z : T =>
      slopeNearbyPrefix
        ((z.1.1.1, (slopeAfterScales z.1.2).1.1), z.2)) := by
    have h := slopeNearbyPrefix_computable.comp
      ((hp.pair ht).pair hsnd)
    exact h
  have hhead :
      Computable (fun z : T =>
        z.1.1.2.take (slopeAfterScales z.1.2).2.2) := by
    have h := Primrec.list_take.to_comp.comp hheadlen hw
    exact h
  have hblock :
      Computable (fun z : T =>
        z.1.1.2.drop (slopeAfterScales z.1.2).2.2) := by
    have h := Primrec.list_drop.to_comp.comp hheadlen hw
    exact h
  have hargs : Computable (fun z : T =>
      ((slopeNearbyPrefix
           ((z.1.1.1, (slopeAfterScales z.1.2).1.1), z.2),
          z.1.1.2.take (slopeAfterScales z.1.2).2.2,
          z.1.1.2.drop (slopeAfterScales z.1.2).2.2),
        ((slopeAfterScales z.1.2).1.2,
         (slopeAfterScales z.1.2).2.1))) :=
    ((hnear.pair (hhead.pair hblock)).pair (hq.pair hH))
  have hdecode := slopeAfterBlockPrefixDecoder_computable.comp hargs
  have h := binaryPrefixToGridCode_computable.comp hdecode
  exact h

/-- The self-delimiting natural-number pairing grows at most
quadratically in its larger argument.
Lutz–Lutz (2018), Appendix A, integer metadata. -/
private theorem slopePair_plus_two_bound (u v : ℕ) :
    Nat.pair u v + 2 ≤ (max u v + 2) ^ 2 := by
  have hh := Nat.pair_lt_max_add_one_sq u v
  nlinarith only [hh, Nat.zero_le (max u v)]

/-- Three nested integer pairs encoding two block boundaries,
a split point and an output precision have length bounded by
eight logarithms of the output precision.
Stull (2022), Lemma 11, sparse-stage metadata. -/
theorem slopeAfterScale_log_bound
    (t q H prev : ℕ) (hq : q ≤ t) (hH : H ≤ t)
    (hprev : prev ≤ t) :
    Real.logb 2
      ((Nat.pair t (Nat.pair q (Nat.pair H prev)) : ℝ) + 2) ≤
      8 * Real.logb 2 ((t : ℝ) + 2) := by
  let A : ℕ := t + 2
  have hAsq : A ≤ A ^ 2 := by
    dsimp only [A]
    nlinarith only [Nat.zero_le t]
  have hinner :
      Nat.pair H prev + 2 ≤ A ^ 2 := by
    exact (slopePair_plus_two_bound H prev).trans
      (Nat.pow_le_pow_left (by dsimp only [A]; omega) 2)
  have hmiddle :
      Nat.pair q (Nat.pair H prev) + 2 ≤ A ^ 4 := by
    have hmax : max q (Nat.pair H prev) + 2 ≤ A ^ 2 := by
      have hqA : q + 2 ≤ A := by
        dsimp only [A]
        omega
      have hqSq : q + 2 ≤ A ^ 2 := hqA.trans hAsq
      rcases le_total q (Nat.pair H prev) with hle | hle
      · rw [max_eq_right hle]
        exact hinner
      · rw [max_eq_left hle]
        exact hqSq
    calc
      Nat.pair q (Nat.pair H prev) + 2 ≤
          (max q (Nat.pair H prev) + 2) ^ 2 :=
        slopePair_plus_two_bound _ _
      _ ≤ (A ^ 2) ^ 2 := Nat.pow_le_pow_left hmax 2
      _ = A ^ 4 := by ring
  have hAfour : A ≤ A ^ 4 := by
    have hApos : 0 ≤ A := Nat.zero_le A
    nlinarith only [hAsq, hApos, show 1 ≤ A from by dsimp [A]; omega]
  have houter :
      Nat.pair t (Nat.pair q (Nat.pair H prev)) + 2 ≤ A ^ 8 := by
    have hmax :
        max t (Nat.pair q (Nat.pair H prev)) + 2 ≤ A ^ 4 := by
      have htFour : t + 2 ≤ A ^ 4 := by
        simpa only [A] using hAfour
      rcases le_total t (Nat.pair q (Nat.pair H prev)) with hle | hle
      · rw [max_eq_right hle]
        exact hmiddle
      · rw [max_eq_left hle]
        exact htFour
    calc
      Nat.pair t (Nat.pair q (Nat.pair H prev)) + 2 ≤
          (max t (Nat.pair q (Nat.pair H prev)) + 2) ^ 2 :=
        slopePair_plus_two_bound _ _
      _ ≤ (A ^ 4) ^ 2 := Nat.pow_le_pow_left hmax 2
      _ = A ^ 8 := by ring
  have hcast :
      (Nat.pair t (Nat.pair q (Nat.pair H prev)) : ℝ) + 2 ≤
        ((t : ℝ) + 2) ^ 8 := by
    exact_mod_cast houter
  calc
    Real.logb 2
        ((Nat.pair t (Nat.pair q (Nat.pair H prev)) : ℝ) + 2) ≤
        Real.logb 2 (((t : ℝ) + 2) ^ 8) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hcast
    _ = 8 * Real.logb 2 ((t : ℝ) + 2) := by
      rw [Real.logb_pow]
      ring



/-- Below a copy block, the filler has only logarithmically many
bits that are not already visible in the inserted abscissa.
Stull (2022), Lemma 11(1), finite-precision lower bound. -/
theorem slopeInsertion_fresh_prefix_lower
    (B : Set ℕ) (a s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (_hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom B y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, J₀ ≤ j →
      ∀ t : ℕ, t ≤ slopeCopyCut s h j →
        (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius t) : ℝ) := by
  have hcanX :=
    slopeInsertedBits_canonical_of_random
      B a s y h J₀ hRandom hmono hgrowth hsep
  obtain ⟨hy0, hy1, cRandom, hcRandom, hRandomBound⟩ := hRandom
  obtain ⟨cRec, hcRec, hReconstruct⟩ :=
    precisionComplexityNat_le_of_reconstruction
      B 1 1 slopeFreshReconstruction
        slopeFreshReconstruction_computable
        (nearbyAdviceBound 1)
  let C : ℝ := cRandom + 3 * cRec + 3
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro j hj t ht
  let H : ℕ := h j
  let previous : ℕ := slopePreviousCopyEnd h J₀ j
  let w : BitString :=
    binaryPrefix (signedBinaryBit (y 0)) (min t previous)
  let X : EuclideanSpace ℝ (Fin 1) :=
    euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)
  let Y : EuclideanSpace ℝ (Fin 1) := euclideanOne (y 0)
  let LH : ℝ := Real.logb 2 ((H : ℝ) + 2)
  let Lt : ℝ := Real.logb 2 ((t : ℝ) + 2)
  let Lw : ℝ := Real.logb 2 ((w.length : ℝ) + 2)
  have hY : Y = y := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have hOutput (i : ℕ)
      (hi : dist ((euclideanPresentation 1).ι i) X <
        dyadicRadius t) :
      ∃ e < nearbyAdviceBound 1, ∃ q : Fin 1 → ℚ,
        slopeFreshReconstruction
            (((natBits (euclideanCanonicalIndex 1 i), w), t), e) =
          rationalEuclideanVectorCode 1 q ∧
        dist (rationalEuclideanPoint q) Y < dyadicRadius t := by
    obtain ⟨e, he, hpref⟩ :=
      slopeNearby_prefix_recovery
        (slopeInsertedBits a (y 0) s h J₀)
        hcanX t i (by simpa only [X, slopeInsertedAbscissa] using hi)
    let q : Fin 1 → ℚ := fun _ =>
      Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit (y 0)) t)
    refine ⟨e, he, q, ?_, ?_⟩
    · have hprefix :
          slopeNearbyPrefix
            ((natBits (euclideanCanonicalIndex 1 i), t), e) =
            binaryPrefix (slopeInsertedBits a (y 0) s h J₀) t := by
        simpa only [slopeNearbyPrefix] using hpref
      dsimp only [slopeFreshReconstruction]
      rw [hprefix]
      have hdecode := slopeInsertion_fresh_prefix_decoder
        a (y 0) s h J₀ hmono hsep j t hj ht
      simpa only [w, q, binaryPrefixToGridCode] using
        congrArg binaryPrefixToGridCode hdecode
    · simpa only [q, Y] using
        slopeSignedPrefix_point_mem_ball (y 0) hy0 hy1 t
  have hUpper :
      (precisionComplexityNat (euclideanPresentation 1) B Y
        (dyadicRadius t) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius t) : ℝ) +
      (w.length : ℝ) + cRec * Lw + cRec * Lt + cRec := by
    simpa only [Lw, Lt] using
      hReconstruct X Y w t t t hOutput
  have hRand :
      (t : ℝ) - cRandom * Lt - cRandom ≤
        (precisionComplexityNat (euclideanPresentation 1) B Y
          (dyadicRadius t) : ℝ) := by
    simpa only [Y, hY, Lt] using hRandomBound t
  have hqH : slopeCopyCut s h j < H := by
    simpa only [H] using (hsep j hj).2
  have hprevious :
      previous ≤ slopeCopyCut s h j := by
    simpa only [previous] using
      slopePreviousCopyEnd_le_cut s h J₀ j hsep hj
  have hwordBound : w.length ≤ H := by
    dsimp only [w]
    rw [binaryPrefix_length]
    omega
  have hwordCost : (w.length : ℝ) ≤ LH := by
    have hh := slopePreviousCopyEnd_log_bound h J₀ j hj hgrowth
    have hle : (w.length : ℝ) ≤ (previous : ℝ) := by
      exact_mod_cast (by
        simpa only [w, binaryPrefix_length] using
          (Nat.min_le_right t previous))
    dsimp only [previous, LH, H] at hh ⊢
    linarith only [hle, hh]
  have htH : t ≤ H := by omega
  have hLt : Lt ≤ LH := by
    dsimp only [Lt, LH]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hh : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH
    linarith only [hh]
  have hLw : Lw ≤ LH := by
    dsimp only [Lw, LH]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hh : (w.length : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast hwordBound
    linarith only [hh]
  have hLH : 0 ≤ LH := by
    dsimp only [LH]
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have hh : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
          linarith only [hh])
  have hRandomScaled := mul_le_mul_of_nonneg_left hLt hcRandom
  have hRecScaled := mul_le_mul_of_nonneg_left hLw hcRec
  have hRecTScaled := mul_le_mul_of_nonneg_left hLt hcRec
  have hCoeff :
      cRandom + 2 * cRec + 1 ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hConst : cRandom + cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLH
  change
    (t : ℝ) - C * LH - C ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius t) : ℝ)
  linarith only [hUpper, hRand, hwordCost,
    hRandomScaled, hRecScaled, hRecTScaled, hScaled, hConst]

/-- After a copy block the information lost from the filler is
at most the overwritten copy-region length, with logarithmic
stage metadata. Stull (2022), Lemma 11(2), lower bound. -/
theorem slopeInsertion_after_block_lower
    (B : Set ℕ) (a s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (_hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom B y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, J₀ ≤ j →
      ∀ t : ℕ, h j ≤ t →
        t ≤ slopeCopyCut s h (j + 1) →
        (slopeCopyCut s h j : ℝ) + ((t : ℝ) - (h j : ℝ)) -
          C * (Real.logb 2 ((t : ℝ) + 2) +
            Real.logb 2 ((h j : ℝ) + 2)) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius t) : ℝ) := by
  have hcanX :=
    slopeInsertedBits_canonical_of_random
      B a s y h J₀ hRandom hmono hgrowth hsep
  obtain ⟨hy0, hy1, cRandom, hcRandom, hRandomBound⟩ := hRandom
  obtain ⟨cRec, hcRec, hReconstruct⟩ :=
    precisionComplexityNat_le_of_reconstruction
      B 1 1 slopeAfterReconstruction
        slopeAfterReconstruction_computable
        (nearbyAdviceBound 1)
  let C : ℝ := cRandom + 10 * cRec + 3
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro j hj t htLower htUpper
  let H : ℕ := h j
  let q : ℕ := slopeCopyCut s h j
  let previous : ℕ := slopePreviousCopyEnd h J₀ j
  let head : BitString :=
    binaryPrefix (signedBinaryBit (y 0)) previous
  let block : BitString :=
    (binaryPrefix (signedBinaryBit (y 0)) H).drop q
  let w : BitString := head ++ block
  let n : ℕ := Nat.pair t (Nat.pair q (Nat.pair H previous))
  let X : EuclideanSpace ℝ (Fin 1) :=
    euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)
  let Y : EuclideanSpace ℝ (Fin 1) := euclideanOne (y 0)
  let LH : ℝ := Real.logb 2 ((H : ℝ) + 2)
  let Lt : ℝ := Real.logb 2 ((t : ℝ) + 2)
  let Lw : ℝ := Real.logb 2 ((w.length : ℝ) + 2)
  let Ln : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hY : Y = y := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have hqH : q ≤ H := by
    simpa only [q, H] using (hsep j hj).2.le
  have hprevious : previous ≤ q := by
    simpa only [previous, q] using
      slopePreviousCopyEnd_le_cut s h J₀ j hsep hj
  have hqT : q ≤ t := by omega
  have hpreviousT : previous ≤ t := by omega
  have hHt : H ≤ t := htLower
  have hscales :
      slopeAfterScales n = ((t, q), (H, previous)) := by
    dsimp only [n, slopeAfterScales]
    simp only [Nat.unpair_pair]
  have hheadLength : head.length = previous := by
    simp only [head, binaryPrefix_length]
  have hblockLength : block.length = H - q := by
    simp only [block, List.length_drop, binaryPrefix_length]
  have hwordLength : w.length = previous + (H - q) := by
    simp only [w, List.length_append, hheadLength, hblockLength]
  have htake : w.take previous = head := by
    change (head ++ block).take previous = head
    exact List.take_left' hheadLength
  have hdrop : w.drop previous = block := by
    change (head ++ block).drop previous = block
    exact List.drop_left' hheadLength
  have hOutput (i : ℕ)
      (hi : dist ((euclideanPresentation 1).ι i) X <
        dyadicRadius t) :
      ∃ e < nearbyAdviceBound 1, ∃ v : Fin 1 → ℚ,
        slopeAfterReconstruction
            (((natBits (euclideanCanonicalIndex 1 i), w), n), e) =
          rationalEuclideanVectorCode 1 v ∧
        dist (rationalEuclideanPoint v) Y < dyadicRadius t := by
    obtain ⟨e, he, hpref⟩ :=
      slopeNearby_prefix_recovery
        (slopeInsertedBits a (y 0) s h J₀)
        hcanX t i (by simpa only [X, slopeInsertedAbscissa] using hi)
    let v : Fin 1 → ℚ := fun _ =>
      Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit (y 0)) t)
    refine ⟨e, he, v, ?_, ?_⟩
    · have hprefix :
          slopeNearbyPrefix
            ((natBits (euclideanCanonicalIndex 1 i), t), e) =
            binaryPrefix (slopeInsertedBits a (y 0) s h J₀) t := by
        simpa only [slopeNearbyPrefix] using hpref
      dsimp only [slopeAfterReconstruction]
      rw [hscales]
      dsimp only
      rw [hprefix, htake, hdrop]
      have hdecode := slopeInsertion_after_block_decoder
        a (y 0) s h J₀ hmono hsep
          j t hj htLower htUpper
      simpa only [head, block, q, H, v, binaryPrefixToGridCode] using
        congrArg binaryPrefixToGridCode hdecode
    · simpa only [v, Y] using
        slopeSignedPrefix_point_mem_ball (y 0) hy0 hy1 t
  have hUpper :
      (precisionComplexityNat (euclideanPresentation 1) B Y
        (dyadicRadius t) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius t) : ℝ) +
      (w.length : ℝ) + cRec * Lw + cRec * Ln + cRec := by
    simpa only [Lw, Ln] using
      hReconstruct X Y w n t t hOutput
  have hRand :
      (t : ℝ) - cRandom * Lt - cRandom ≤
        (precisionComplexityNat (euclideanPresentation 1) B Y
          (dyadicRadius t) : ℝ) := by
    simpa only [Y, hY, Lt] using hRandomBound t
  have hwordSmall : w.length ≤ H := by omega
  have hwordCost :
      (w.length : ℝ) ≤ (H : ℝ) - (q : ℝ) + LH := by
    have hp := slopePreviousCopyEnd_log_bound h J₀ j hj hgrowth
    have heq :
        (w.length : ℝ) =
          (previous : ℝ) + ((H : ℝ) - (q : ℝ)) := by
      exact_mod_cast hwordLength
    linarith only [hp, heq]
  have hLw : Lw ≤ LH := by
    dsimp only [Lw, LH]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hh : (w.length : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast hwordSmall
    linarith only [hh]
  have hLn : Ln ≤ 8 * Lt := by
    simpa only [n, Ln, Lt] using
      slopeAfterScale_log_bound t q H previous hqT hHt hpreviousT
  have hLH : 0 ≤ LH := by
    dsimp only [LH]
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have hh : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
          linarith only [hh])
  have hLt : 0 ≤ Lt := by
    dsimp only [Lt]
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have hh : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          linarith only [hh])
  have hRecScaled := mul_le_mul_of_nonneg_left hLw hcRec
  have hMetaScaled := mul_le_mul_of_nonneg_left hLn hcRec
  have hCoeffT : cRandom + 8 * cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hCoeffH : 1 + cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRandom, hcRec]
  have hConst : cRandom + cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hScaledT := mul_le_mul_of_nonneg_right hCoeffT hLt
  have hScaledH := mul_le_mul_of_nonneg_right hCoeffH hLH
  change
    (q : ℝ) + ((t : ℝ) - (H : ℝ)) -
        C * (Lt + LH) - C ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius t) : ℝ)
  nlinarith only [hUpper, hRand, hwordCost,
    hRecScaled, hMetaScaled, hScaledT, hScaledH, hConst]




end Kolmogorov.PointToSet
