/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullRandomBlockTranslation

/-!
# The fresh-block bound with error at the copy scale

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Lemma 11. A nearby rational center is translated after restoring the filler
prefix at the copy endpoint. The decoder receives no output-precision header.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private abbrev BlockRestoreInput := ((BitString × BitString) × ℕ) × ℕ

private noncomputable def blockPrefixRat (u : BitString) : ℚ :=
  rationalEuclideanVectorDecode 1 (binaryPrefixToGridCode u) 0

private theorem blockPrefixRat_eq (u : BitString) : blockPrefixRat u = bitsValue u := by
  simp only [blockPrefixRat, binaryPrefixToGridCode, rationalEuclideanVectorDecode_code]

private theorem blockPrefixRat_computable : Computable blockPrefixRat := by
  have hdecode := (rationalEuclideanVectorDecode_computable 1).comp binaryPrefixToGridCode_computable
  exact Computable.fin_app.comp hdecode (Computable.const (0 : Fin 1))

private noncomputable def stullRandomBlock_restore (z : BlockRestoreInput) : BitString :=
  let scales := z.1.2.unpair
  let cut := scales.2.unpair.1
  let previous := scales.2.unpair.2.unpair.2
  let oldPrefix := slopeNearbyPrefix ((z.1.1.1, scales.1), z.2)
  let newPrefix := slopeAfterBlockPrefixDecoder
    ((oldPrefix, z.1.1.2.take previous, z.1.1.2.drop previous), (cut, scales.1))
  let center := rationalEuclideanVectorDecode 1 z.1.1.1 0
  rationalEuclideanVectorCode 1 (fun _ => center + (blockPrefixRat newPrefix - blockPrefixRat oldPrefix))

private theorem stullRandomBlock_restore_computable : Computable stullRandomBlock_restore := by
  let T := BlockRestoreInput
  have hz : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) := Computable.fst
  have hp : Computable (fun z : T => z.1.1) := Computable.fst.comp hz
  have hc : Computable (fun z : T => z.1.1.1) := Computable.fst.comp hp
  have hw : Computable (fun z : T => z.1.1.2) := Computable.snd.comp hp
  have hn : Computable (fun z : T => z.1.2) := Computable.snd.comp hz
  have hm := Computable.unpair.comp hn
  have hH : Computable (fun z : T => z.1.2.unpair.1) := Computable.fst.comp hm
  have hrest : Computable (fun z : T => z.1.2.unpair.2) := Computable.snd.comp hm
  have hrest' := Computable.unpair.comp hrest
  have hcut : Computable (fun z : T => z.1.2.unpair.2.unpair.1) := Computable.fst.comp hrest'
  have hend : Computable (fun z : T => z.1.2.unpair.2.unpair.2) := Computable.snd.comp hrest'
  have hprev : Computable (fun z : T => z.1.2.unpair.2.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp hend)
  have hprogram : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) := Computable.snd
  have hold := slopeNearbyPrefix_computable.comp ((hc.pair hH).pair hprogram)
  have hhead := Primrec.list_take.to_comp.comp hprev hw
  have hblock := Primrec.list_drop.to_comp.comp hprev hw
  have hnew := slopeAfterBlockPrefixDecoder_computable.comp
    ((hold.pair (hhead.pair hblock)).pair (hcut.pair hH))
  have hbase := Computable.fin_app.comp ((rationalEuclideanVectorDecode_computable 1).comp hc)
    (Computable.const (0 : Fin 1))
  have hshift := computable₂_ratSub.comp (blockPrefixRat_computable.comp hnew)
    (blockPrefixRat_computable.comp hold)
  have hadd := computable₂_ratAdd.comp hbase hshift
  have hv := computable_rational_coordinates (fun z (_ : Fin 1) => _) (fun _ => hadd)
  exact ((rationalEuclideanVectorCode_computable 1).comp hv).of_eq (fun _ => rfl)

private theorem blockRationalCenter_eq_one (q : Fin 1 → ℚ) :
    rationalEuclideanPoint q = euclideanOne (q 0 : ℝ) := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rw [rationalEuclideanPoint_apply]
  rfl

private theorem blockRadius_pred (r : ℕ) (hr : 0 < r) :
    dyadicRadius (r - 1) = 2 * dyadicRadius r := by
  conv_rhs => rw [show r = (r - 1) + 1 by omega]
  unfold dyadicRadius
  rw [pow_succ]
  ring

/-- The post-copy bound of Lemma 11 with its stated error at `h j`,
uniformly over the entire subsequent fresh interval. -/
theorem slopeInsertion_after_block_lower_at_copy_scale
    (B : Set ℕ) (a s : ℝ) (y : RealPoint) (h : ℕ → ℕ) (J₀ : ℕ)
    (hFiller : StullRandomBlockFiller B y) (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r, J₀ ≤ j → h j ≤ r → r ≤ slopeCopyCut s h (j + 1) →
      (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius r) : ℝ) := by
  have hcan := slopeInsertedBits_canonical_of_random B a s y h J₀
    hFiller.isRelativePrefixRandom hmono hgrowth hsep
  obtain ⟨hy₀, hy₁, D, hD, hy⟩ := hFiller
  have hyOne : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  obtain ⟨c, hc, hrec⟩ := precisionComplexityNat_le_of_reconstruction B 1 1
    stullRandomBlock_restore stullRandomBlock_restore_computable (nearbyAdviceBound 1)
  let C := 9 * c + D + 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j r hj hr hEnd
  let H := h j
  let cut := slopeCopyCut s h j
  let prev := slopePreviousCopyEnd h J₀ j
  let u := slopeInsertedBits a (y 0) s h J₀
  let v := signedBinaryBit (y 0)
  let X := euclideanOne (binaryReal u)
  let head := binaryPrefix v prev
  let block := (binaryPrefix v H).drop cut
  let w := head ++ block
  let scales := Nat.pair H (Nat.pair cut (Nat.pair H prev))
  have hcutH : cut < H := (hsep j hj).2
  have hprev : prev ≤ cut := slopePreviousCopyEnd_le_cut s h J₀ j hsep hj
  have hr0 : 0 < r := by omega
  have hHnext : H ≤ slopeCopyCut s h (j + 1) := (hsep j hj).1.le
  have hhead : head.length = prev := binaryPrefix_length _ _
  have hw : w.length = prev + (H - cut) := by
    simp only [w, List.length_append, hhead, block, List.length_drop, binaryPrefix_length]
  have htake : w.take prev = head := List.take_left' hhead
  have hdrop : w.drop prev = block := List.drop_left' hhead
  have hV : binaryReal v = y 0 := binaryReal_signedBinaryBit _ hy₀ hy₁
  have hmatch : binaryPrefix v r = binaryPrefix v H ++ (binaryPrefix u r).drop H :=
    slopeInsertion_after_block_prefix_bits a (y 0) s h J₀ hmono hsep j r hj hr hEnd
  have herror := stullBlockTranslation_error u v H r hr hmatch
  have hdecode : slopeAfterBlockPrefixDecoder
      ((binaryPrefix u H, head, block), (cut, H)) = binaryPrefix v H :=
    slopeInsertion_after_block_decoder a (y 0) s h J₀ hmono hsep j H hj le_rfl hHnext
  have hOutput (i : ℕ) (hi : dist ((euclideanPresentation 1).ι i) X < dyadicRadius r) :
      ∃ e < nearbyAdviceBound 1, ∃ q : Fin 1 → ℚ,
        stullRandomBlock_restore (((natBits (euclideanCanonicalIndex 1 i), w), scales), e) =
          rationalEuclideanVectorCode 1 q ∧
        dist (rationalEuclideanPoint q) y < dyadicRadius (r - 1) := by
    obtain ⟨e, he, hprefix⟩ := slopeNearby_prefix_recovery u hcan H i
      (hi.trans_le (dyadicRadius_antitone hr))
    have hprefix' : slopeNearbyPrefix ((natBits (euclideanCanonicalIndex 1 i), H), e) =
        binaryPrefix u H := hprefix
    let q := rationalEuclideanVectorDecode 1 (natBits (euclideanCanonicalIndex 1 i))
    let delta := bitsValue (binaryPrefix v H) - bitsValue (binaryPrefix u H)
    refine ⟨e, he, fun _ => q 0 + delta, ?_, ?_⟩
    · simp only [stullRandomBlock_restore, scales, Nat.unpair_pair, hprefix', htake, hdrop,
        hdecode, blockPrefixRat_eq, q, delta]
    · have hqi : rationalEuclideanPoint q = (euclideanPresentation 1).ι i := by
        rw [← euclideanCanonicalIndex_center 1 i, euclideanPresentation_center_rationalVector]
        have hm : decodeBits (natBits (euclideanCanonicalIndex 1 i)) =
            euclideanCanonicalIndex 1 i := decodeBits_natBits _
        simp only [q, rationalEuclideanVectorDecode, hm]
        rfl
      have hqNear : |(q 0 : ℝ) - binaryReal u| < dyadicRadius r := by
        rw [← hqi, blockRationalCenter_eq_one, euclideanOne_dist, Real.dist_eq] at hi
        exact hi
      rw [blockRationalCenter_eq_one, ← hyOne, euclideanOne_dist, Real.dist_eq, blockRadius_pred r hr0]
      change |((q 0 + delta : ℚ) : ℝ) - y 0| < 2 * dyadicRadius r
      push_cast
      rw [← hV]
      have hsum : (q 0 : ℝ) + (delta : ℝ) - binaryReal v =
          ((q 0 : ℝ) - binaryReal u) + (binaryReal u + (delta : ℝ) - binaryReal v) := by ring
      have hshift : |binaryReal u + (delta : ℝ) - binaryReal v| ≤ dyadicRadius r := herror
      rw [hsum]
      exact (abs_add_le _ _).trans_lt (by linarith only [hqNear, hshift])
  have hupper := hrec X y w scales r (r - 1) hOutput
  have hRand := hy (r - 1)
  have hrPred : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ r by omega)
  have hlength : (w.length : ℝ) = (prev : ℝ) + ((H : ℝ) - (cut : ℝ)) := by
    rw [hw, Nat.cast_add, Nat.cast_sub hcutH.le]
  have hprevLog : (prev : ℝ) ≤ Real.logb 2 ((H : ℝ) + 2) :=
    slopePreviousCopyEnd_log_bound h J₀ j hj hgrowth
  have hwordLog : Real.logb 2 ((w.length : ℝ) + 2) ≤ Real.logb 2 ((H : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show w.length + 2 ≤ H + 2 by omega)
  have hmetaLog : Real.logb 2 ((scales : ℝ) + 2) ≤ 8 * Real.logb 2 ((H : ℝ) + 2) :=
    slopeAfterScale_log_bound H cut H prev hcutH.le le_rfl (hprev.trans hcutH.le)
  have hL := stullRandomBlock_log_nonneg H
  have hwordCost := mul_le_mul_of_nonneg_left hwordLog hc
  have hscaleCost := mul_le_mul_of_nonneg_left hmetaLog hc
  have hcoeff : 9 * c + 1 ≤ C := by dsimp [C]; linarith
  have hC := mul_le_mul_of_nonneg_right hcoeff hL
  change (cut : ℝ) + ((r : ℝ) - (H : ℝ)) - C * Real.logb 2 ((H : ℝ) + 2) - C ≤
    (precisionComplexityNat (euclideanPresentation 1) B X (dyadicRadius r) : ℝ)
  linarith only [hupper, hRand, hrPred, hlength, hprevLog, hwordCost, hscaleCost, hC,
    show c + D + 1 ≤ C by dsimp [C]; linarith]

/-- Both clauses of Stull's Lemma 11 for a bounded-deficiency filler,
with the logarithmic error at the copy scale in both clauses. -/
theorem stull2102_lemma11_exact
    (B : Set ℕ) (a s : ℝ) (y : RealPoint) (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1) (hFiller : StullRandomBlockFiller B y) (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, J₀ ≤ j →
      (∀ t, t ≤ slopeCopyCut s h j →
        (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius t) : ℝ)) ∧
      (∀ r, h j ≤ r → r ≤ slopeCopyCut s h (j + 1) →
        (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius r) : ℝ)) := by
  obtain ⟨C₁, hC₁, hBefore⟩ := slopeInsertion_fresh_prefix_lower B a s y h J₀ hs
    hFiller.isRelativePrefixRandom hmono hgrowth hsep
  obtain ⟨C₂, hC₂, hAfter⟩ := slopeInsertion_after_block_lower_at_copy_scale B a s y h J₀
    hFiller hmono hgrowth hsep
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun j hj => ⟨?_, ?_⟩⟩
  · intro t ht
    have hL := stullRandomBlock_log_nonneg (h j)
    linarith only [hBefore j hj t ht, hC₂, mul_nonneg hC₂ hL]
  · intro r hr hcut
    have hL := stullRandomBlock_log_nonneg (h j)
    linarith only [hAfter j r hj hr hcut, hC₁, mul_nonneg hC₁ hL]

end Kolmogorov.PointToSet
