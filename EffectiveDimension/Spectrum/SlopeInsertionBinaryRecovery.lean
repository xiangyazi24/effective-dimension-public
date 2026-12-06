/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Line.PrecisionSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary recovery in sparse slope insertion

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Section 4.2 and Lemma 11. The separated copy schedule gives exact prefix
recovery identities and a canonical inserted binary stream.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private theorem binary_nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

/-- Signed dyadic-floor binary digits cannot be eventually all one:
the floor's strictly positive distance from the next integer rules
out an infinite string of one-bit refinements.
Stull (2022), Section 3 and Lemma 11, binary coding. -/
theorem signedBinaryBit_canonical (t : ℝ) :
    HasCanonicalBinaryExpansion (signedBinaryBit t) := by
  intro N
  by_contra hnone
  push Not at hnone
  have hall (n : ℕ) (hn : N ≤ n) :
      signedBinaryBit t n = true := by
    cases hb : signedBinaryBit t n with
    | false => exact (hnone n hn hb).elim
    | true => rfl
  let v : ℝ := (2 : ℝ) ^ N * t
  let δ : ℝ := (⌊v⌋ : ℝ) + 1 - v
  have hδ : 0 < δ := by
    dsimp only [δ]
    have hv := Int.lt_floor_add_one v
    linarith only [hv]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkn : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast binary_nat_lt_two_pow k
  have hlarge : 1 < (2 : ℝ) ^ k * δ :=
    (div_lt_iff₀ hδ).mp (lt_trans hk hkn)
  have hrec (m : ℕ) :
      ⌊(2 : ℝ) ^ (N + m) * t⌋ =
        (2 : ℤ) ^ m * (⌊v⌋ + 1) - 1 := by
    induction m with
    | zero =>
        simp [v]
    | succ m ih =>
        have hb : signedBinaryBit t (N + m) = true :=
          hall (N + m) (by omega)
        have hdigit := signedBinaryBit_floor_identity t (N + m)
        rw [hb] at hdigit
        simp only [ite_true] at hdigit
        calc
          ⌊(2 : ℝ) ^ (N + (m + 1)) * t⌋ =
              2 * ⌊(2 : ℝ) ^ (N + m) * t⌋ + 1 := by
                simpa only [Nat.add_assoc] using hdigit
          _ = (2 : ℤ) ^ (m + 1) * (⌊v⌋ + 1) - 1 := by
                rw [ih, pow_succ]
                ring
  have hfloor := Int.floor_le ((2 : ℝ) ^ (N + k) * t)
  rw [hrec k] at hfloor
  have hcast :
      (((2 : ℤ) ^ k * (⌊v⌋ + 1) - 1 : ℤ) : ℝ) =
        (2 : ℝ) ^ k * ((⌊v⌋ : ℝ) + 1) - 1 := by
    norm_cast
  have hscale : (2 : ℝ) ^ (N + k) * t =
      (2 : ℝ) ^ k * v := by
    dsimp only [v]
    rw [pow_add]
    ring
  rw [hcast, hscale] at hfloor
  have hsmall : (2 : ℝ) ^ k * δ ≤ 1 := by
    dsimp only [δ]
    nlinarith only [hfloor]
  exact (not_lt_of_ge hsmall) hlarge

private theorem real_eq_of_equal_signed_dyadic_floors
    (u v : ℝ)
    (heq : ∀ n : ℕ, realDyadicFloor u n = realDyadicFloor v n) :
    u = v := by
  by_contra hne
  have hpos : 0 < |u - v| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / |u - v|)
  have hkn : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast binary_nat_lt_two_pow k
  have hbig : 1 < (2 : ℝ) ^ k * |u - v| :=
    (div_lt_iff₀ hpos).mp (lt_trans hk hkn)
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hradsmall : 1 / (2 : ℝ) ^ k < |u - v| := by
    apply (div_lt_iff₀ hpow).mpr
    simpa only [mul_comm] using hbig
  have hrad : dyadicRadius k = 1 / (2 : ℝ) ^ k := by
    simp only [dyadicRadius, inv_pow, one_div]
  have hu := realDyadicFloor_error u k
  have hv := realDyadicFloor_error v k
  have hfloor :
      (realDyadicFloor u k : ℝ) =
        (realDyadicFloor v k : ℝ) :=
    congrArg (fun z : ℚ => (z : ℝ)) (heq k)
  have hclose : |u - v| < dyadicRadius k := by
    apply abs_lt.mpr
    constructor
    · linarith only [hu.1, hv.2, hfloor]
    · linarith only [hu.2, hv.1, hfloor]
  rw [hrad] at hclose
  exact (not_lt_of_ge hradsmall.le) hclose

/-- The signed dyadic digits of a real in the half-open unit
interval reconstruct that real exactly, including the terminating
binary expansion of a dyadic rational.
Stull (2022), Lemma 3 and Section 4.2. -/
theorem binaryReal_signedBinaryBit
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    binaryReal (signedBinaryBit t) = t := by
  have hzero : ⌊t⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa using h0
    · simpa using h1
  have hbits (r : ℕ) :
      Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit t) r) =
        realDyadicFloor t r := by
    have hh := slopeFractionalApproximation_eq_floor t r
    simpa only [slopeFractionalApproximation, hzero,
      Int.cast_zero, zero_add] using hh
  apply real_eq_of_equal_signed_dyadic_floors
  intro r
  calc
    realDyadicFloor (binaryReal (signedBinaryBit t)) r =
        Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit t) r) :=
      binaryReal_realDyadicFloor
        (signedBinaryBit t) (signedBinaryBit_canonical t) r
    _ = realDyadicFloor t r := hbits r

/-- Between the end of the preceding copy block and the
beginning of the current copy block, every digit comes from
the filler; the initial stage needs no preceding block.
Stull (2022), Lemma 11(1). -/
theorem slopeInsertedBits_fresh_before_cut
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j n : ℕ) (hj : J₀ ≤ j)
    (hn : n + 1 ≤ slopeCopyCut s h j)
    (hbefore : j = J₀ ∨ h (j - 1) ≤ n) :
    slopeInsertedBits a y s h J₀ n = signedBinaryBit y n := by
  apply slopeInsertedBits_fresh
  rintro ⟨i, hi⟩
  rcases hi with ⟨hiStart, hiLow, hiHigh⟩
  by_cases hij : i < j
  · rcases hbefore with heq | hprev
    · omega
    · have hle : i ≤ j - 1 := by omega
      have hheight : h i ≤ h (j - 1) := hmono.monotone hle
      omega
  · have hcut :
        slopeCopyCut s h j ≤ slopeCopyCut s h i :=
      slopeCopyCut_mono_of_separation s h J₀ hsep hj
        (by omega)
    omega

/-- Every digit strictly after stage j's copy block and
before the next copy cut comes from the filler.
Stull (2022), Lemma 11(2). -/
theorem slopeInsertedBits_fresh_after_block
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j n : ℕ) (hj : J₀ ≤ j)
    (hn : h j ≤ n)
    (hnCut : n + 1 ≤ slopeCopyCut s h (j + 1)) :
    slopeInsertedBits a y s h J₀ n = signedBinaryBit y n := by
  apply slopeInsertedBits_fresh
  rintro ⟨i, hi⟩
  rcases hi with ⟨hiStart, hiLow, hiHigh⟩
  by_cases hij : i ≤ j
  · have hheight : h i ≤ h j := hmono.monotone hij
    omega
  · have hcut :
        slopeCopyCut s h (j + 1) ≤ slopeCopyCut s h i :=
      slopeCopyCut_mono_of_separation s h J₀ hsep
        (by omega) (by omega)
    omega

/-- The length of the previous copy region that must be
described literally before recovering a fresh prefix.
At the first active stage this length is zero.
Stull (2022), Lemma 11(1), sparse-stage advice. -/
def slopePreviousCopyEnd (h : ℕ → ℕ) (J₀ j : ℕ) : ℕ :=
  if j = J₀ then 0 else h (j - 1)

/-- The preceding copy region ends before the current cut.
Stull (2022), Lemma 11(1). -/
theorem slopePreviousCopyEnd_le_cut
    (s : ℝ) (h : ℕ → ℕ) (J₀ j : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (hj : J₀ ≤ j) :
    slopePreviousCopyEnd h J₀ j ≤ slopeCopyCut s h j := by
  by_cases heq : j = J₀
  · simp [slopePreviousCopyEnd, heq]
  · have hprev : J₀ ≤ j - 1 := by omega
    have hgap := (hsep (j - 1) hprev).1
    have hstep : j - 1 + 1 = j := by omega
    rw [hstep] at hgap
    simpa only [slopePreviousCopyEnd, ite_eq_right heq] using hgap.le

/-- The preceding copy-block length costs at most one
binary logarithm of the present sparse scale.
Stull (2022), Lemma 11(1), logarithmic overhead. -/
theorem slopePreviousCopyEnd_log_bound
    (h : ℕ → ℕ) (J₀ j : ℕ) (hj : J₀ ≤ j)
    (hgrowth : ∀ i : ℕ, 2 ^ (h i) ≤ h (i + 1)) :
    (slopePreviousCopyEnd h J₀ j : ℝ) ≤
      Real.logb 2 ((h j : ℝ) + 2) := by
  by_cases heq : j = J₀
  · simp only [slopePreviousCopyEnd, ite_eq_left heq, Nat.cast_zero]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hnonneg : (0 : ℝ) ≤ (h j : ℝ) := Nat.cast_nonneg (h j)
    linarith only [hnonneg]
  · have hprev := sparse_dimension_scales_log_previous
      h hgrowth (j - 1)
    have hstep : j - 1 + 1 = j := by omega
    rw [hstep] at hprev
    have hg := hgrowth (j - 1)
    rw [hstep] at hg
    have hp : 0 < 2 ^ (h (j - 1)) := by positivity
    have hjpos : 0 < h j := by omega
    have hjposReal : (0 : ℝ) < (h j : ℝ) := by
      exact_mod_cast hjpos
    have hlog :
        Real.logb 2 (h j : ℝ) ≤
          Real.logb 2 ((h j : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) hjposReal
      linarith
    simpa only [slopePreviousCopyEnd, ite_eq_right heq] using
      hprev.trans hlog

private theorem binaryPrefix_range_split
    (w : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t) :
    binaryPrefix w t =
      binaryPrefix w k ++
        (List.range (t - k)).map (fun i => w (k + i)) := by
  unfold binaryPrefix
  calc
    (List.range t).map w =
        (List.range (k + (t - k))).map w := by
          rw [Nat.add_sub_of_le hkt]
    _ = (List.range k).map w ++
          (List.range (t - k)).map (fun i => w (k + i)) := by
          rw [List.range_add, List.map_append, List.map_map]
          rfl

private theorem binaryPrefix_recover_tail
    (u v : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t)
    (heq : ∀ n : ℕ, k ≤ n → n < t → u n = v n) :
    binaryPrefix u t =
      binaryPrefix u k ++ (binaryPrefix v t).drop k := by
  rw [binaryPrefix_range_split u k t hkt,
    binaryPrefix_range_split v k t hkt]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  apply heq (k + i)
  · omega
  · have hit : i < t - k := List.mem_range.mp hi
    omega

private theorem binaryPrefix_append_drop
    (w : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t) :
    binaryPrefix w t =
      binaryPrefix w k ++ (binaryPrefix w t).drop k :=
  binaryPrefix_recover_tail w w k t hkt (by intros; rfl)

private theorem binaryPrefix_take
    (w : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t) :
    (binaryPrefix w t).take k = binaryPrefix w k := by
  unfold binaryPrefix
  rw [← List.map_take, List.take_range, Nat.min_eq_left hkt]

/-- A fresh prefix is recovered by supplying at most the
preceding stage's literal filler prefix and keeping the
remainder of the inserted prefix unchanged.
Stull (2022), Lemma 11(1), reconstruction identity. -/
theorem slopeInsertion_fresh_prefix_bits
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j t : ℕ) (hj : J₀ ≤ j)
    (ht : t ≤ slopeCopyCut s h j) :
    binaryPrefix (signedBinaryBit y) t =
      binaryPrefix (signedBinaryBit y)
        (min t (slopePreviousCopyEnd h J₀ j)) ++
      (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop
        (min t (slopePreviousCopyEnd h J₀ j)) := by
  let k : ℕ := min t (slopePreviousCopyEnd h J₀ j)
  have hk : k ≤ t := Nat.min_le_left _ _
  have hbits : ∀ n : ℕ, k ≤ n → n < t →
      signedBinaryBit y n = slopeInsertedBits a y s h J₀ n := by
    intro n hkn hnt
    have hbefore : j = J₀ ∨ h (j - 1) ≤ n := by
      by_cases heq : j = J₀
      · exact Or.inl heq
      · right
        have hprev : slopePreviousCopyEnd h J₀ j ≤ n := by
          by_cases hle : slopePreviousCopyEnd h J₀ j ≤ t
          · have hkval :
                k = slopePreviousCopyEnd h J₀ j :=
              Nat.min_eq_right hle
            simpa only [hkval] using hkn
          · have hother : t ≤ slopePreviousCopyEnd h J₀ j := by
              omega
            have hkval : k = t := Nat.min_eq_left hother
            omega
        simpa only [slopePreviousCopyEnd, ite_eq_right heq] using hprev
    exact (slopeInsertedBits_fresh_before_cut
      a y s h J₀ hmono hsep j n hj (by omega) hbefore).symm
  simpa only [k] using
    (binaryPrefix_recover_tail (signedBinaryBit y)
      (slopeInsertedBits a y s h J₀) k t hk hbits)

/-- The fresh-region prefix decoder replaces an initial
part of the inserted prefix with a supplied literal filler
prefix. Stull (2022), Lemma 11(1). -/
def slopeFreshPrefixDecoder (z : BitString) : BitString :=
  decodeSecond z ++
    (decodeFirst z).drop (decodeSecond z).length

/-- The finite fresh-region prefix decoder is computable.
Stull (2022), Lemma 11(1), coding operation. -/
theorem slopeFreshPrefixDecoder_computable :
    Computable slopeFreshPrefixDecoder := by
  have hx : Computable (fun z : BitString => decodeFirst z) :=
    decodeFirst_computable
  have hy : Computable (fun z : BitString => decodeSecond z) :=
    decodeSecond_computable
  have hlength : Computable (fun z : BitString =>
      (decodeSecond z).length) := by
    have h := Computable.list_length.comp hy
    exact h
  have hdrop : Computable (fun z : BitString =>
      (decodeFirst z).drop (decodeSecond z).length) := by
    have h := Primrec.list_drop.to_comp.comp hlength hx
    exact h
  have h := Primrec.list_append.to_comp.comp hy hdrop
  exact h

/-- From the inserted prefix and the short literal filler
prefix, a fixed decoder returns the original filler prefix.
Stull (2022), Lemma 11(1), exact coding equation. -/
theorem slopeInsertion_fresh_prefix_decoder
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j t : ℕ) (hj : J₀ ≤ j)
    (ht : t ≤ slopeCopyCut s h j) :
    slopeFreshPrefixDecoder
      (pairCode
        (binaryPrefix (slopeInsertedBits a y s h J₀) t)
        (binaryPrefix (signedBinaryBit y)
          (min t (slopePreviousCopyEnd h J₀ j)))) =
      binaryPrefix (signedBinaryBit y) t := by
  have hbits := slopeInsertion_fresh_prefix_bits
    a y s h J₀ hmono hsep j t hj ht
  dsimp only [slopeFreshPrefixDecoder]
  simp only [decodeFirst_pairCode, decodeSecond_pairCode,
    binaryPrefix_length]
  exact hbits.symm

/-- After a copy block the filler and inserted streams have
identical digits until the next copy cut.
Stull (2022), Lemma 11(2), fresh suffix identity. -/
theorem slopeInsertion_after_block_prefix_bits
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j t : ℕ) (hj : J₀ ≤ j)
    (htLower : h j ≤ t)
    (htUpper : t ≤ slopeCopyCut s h (j + 1)) :
    binaryPrefix (signedBinaryBit y) t =
      binaryPrefix (signedBinaryBit y) (h j) ++
        (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop (h j) := by
  apply binaryPrefix_recover_tail (signedBinaryBit y)
    (slopeInsertedBits a y s h J₀) (h j) t htLower
  intro n hn hnt
  exact (slopeInsertedBits_fresh_after_block
    a y s h J₀ hmono hsep j n hj hn (by omega)).symm

/-- The filler prefix after a copy block is recovered from
the preceding short filler prefix, the inserted prefix, and
the overwritten filler block. Their literal lengths are
bounded by the previous stage and h_j-q_j respectively.
Stull (2022), Lemma 11(2), finite-word identity. -/
theorem slopeInsertion_after_block_prefix_splice
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j t : ℕ) (hj : J₀ ≤ j)
    (htLower : h j ≤ t)
    (htUpper : t ≤ slopeCopyCut s h (j + 1)) :
    binaryPrefix (signedBinaryBit y) t =
      ((binaryPrefix (signedBinaryBit y)
            (slopePreviousCopyEnd h J₀ j) ++
          (binaryPrefix (slopeInsertedBits a y s h J₀)
            (slopeCopyCut s h j)).drop
              (slopePreviousCopyEnd h J₀ j)) ++
        (binaryPrefix (signedBinaryBit y) (h j)).drop
          (slopeCopyCut s h j)) ++
        (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop (h j) := by
  have hq : slopeCopyCut s h j ≤ h j :=
    (hsep j hj).2.le
  have hkq : slopePreviousCopyEnd h J₀ j ≤
      slopeCopyCut s h j :=
    slopePreviousCopyEnd_le_cut s h J₀ j hsep hj
  have hhead :
      binaryPrefix (signedBinaryBit y) (slopeCopyCut s h j) =
        binaryPrefix (signedBinaryBit y)
            (slopePreviousCopyEnd h J₀ j) ++
        (binaryPrefix (slopeInsertedBits a y s h J₀)
          (slopeCopyCut s h j)).drop
            (slopePreviousCopyEnd h J₀ j) := by
    have hh := slopeInsertion_fresh_prefix_bits
      a y s h J₀ hmono hsep j (slopeCopyCut s h j) hj le_rfl
    simpa only [Nat.min_eq_right hkq] using hh
  have hmiddle :=
    binaryPrefix_append_drop (signedBinaryBit y)
      (slopeCopyCut s h j) (h j) hq
  calc
    binaryPrefix (signedBinaryBit y) t =
        binaryPrefix (signedBinaryBit y) (h j) ++
          (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop (h j) :=
      slopeInsertion_after_block_prefix_bits
        a y s h J₀ hmono hsep j t hj htLower htUpper
    _ = (binaryPrefix (signedBinaryBit y) (slopeCopyCut s h j) ++
          (binaryPrefix (signedBinaryBit y) (h j)).drop
            (slopeCopyCut s h j)) ++
          (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop (h j) := by
        conv_lhs => rw [hmiddle]
    _ = ((binaryPrefix (signedBinaryBit y)
              (slopePreviousCopyEnd h J₀ j) ++
            (binaryPrefix (slopeInsertedBits a y s h J₀)
              (slopeCopyCut s h j)).drop
                (slopePreviousCopyEnd h J₀ j)) ++
          (binaryPrefix (signedBinaryBit y) (h j)).drop
            (slopeCopyCut s h j)) ++
          (binaryPrefix (slopeInsertedBits a y s h J₀) t).drop (h j) := by
        rw [hhead]

/-- A finite decoder splices the initial filler prefix, the
unchanged inserted segment, the overwritten filler block,
and the subsequent fresh segment.
Stull (2022), Lemma 11(2). -/
def slopeAfterBlockPrefixDecoder
    (z : (BitString × BitString × BitString) × (ℕ × ℕ)) : BitString :=
  let X := z.1.1
  let head := z.1.2.1
  let block := z.1.2.2
  let q := z.2.1
  let h := z.2.2
  ((head ++ (X.take q).drop head.length) ++ block) ++ X.drop h

/-- The finite after-block prefix decoder is computable.
Stull (2022), Lemma 11(2), coding operation. -/
theorem slopeAfterBlockPrefixDecoder_computable :
    Computable slopeAfterBlockPrefixDecoder := by
  have ht : Computable
      (@Prod.fst (BitString × BitString × BitString) (ℕ × ℕ)) :=
    Computable.fst
  have hs : Computable
      (@Prod.snd (BitString × BitString × BitString) (ℕ × ℕ)) :=
    Computable.snd
  have hf : Computable
      (@Prod.fst BitString (BitString × BitString)) :=
    Computable.fst
  have hg : Computable
      (@Prod.snd BitString (BitString × BitString)) :=
    Computable.snd
  have hff : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hgg : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hnf : Computable (@Prod.fst ℕ ℕ) :=
    Computable.fst
  have hng : Computable (@Prod.snd ℕ ℕ) :=
    Computable.snd
  have hX : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.1) := by
    have h := hf.comp ht
    exact h
  have htail : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2) := by
    have h := hg.comp ht
    exact h
  have hhead : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2.1) := by
    have h := hff.comp htail
    exact h
  have hblock : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2.2) := by
    have h := hgg.comp htail
    exact h
  have hq : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.2.1) := by
    have h := hnf.comp hs
    exact h
  have hh : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.2.2) := by
    have h := hng.comp hs
    exact h
  have hheadLength : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        z.1.2.1.length) := by
    have h := Computable.list_length.comp hhead
    exact h
  have htake : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        z.1.1.take z.2.1) := by
    have h := Primrec.list_take.to_comp.comp hq hX
    exact h
  have hmiddle : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        (z.1.1.take z.2.1).drop z.1.2.1.length) := by
    have h := Primrec.list_drop.to_comp.comp hheadLength htake
    exact h
  have hafter : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        z.1.1.drop z.2.2) := by
    have h := Primrec.list_drop.to_comp.comp hh hX
    exact h
  have hjoinHead : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        z.1.2.1 ++ (z.1.1.take z.2.1).drop z.1.2.1.length) := by
    have h := Primrec.list_append.to_comp.comp hhead hmiddle
    exact h
  have hjoinBlock : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        (z.1.2.1 ++ (z.1.1.take z.2.1).drop z.1.2.1.length) ++
          z.1.2.2) := by
    have h := Primrec.list_append.to_comp.comp hjoinHead hblock
    exact h
  have h := Primrec.list_append.to_comp.comp hjoinBlock hafter
  exact h

/-- The fixed after-block decoder reproduces the entire filler
prefix using only the previous filler prefix, the overwritten
filler block, and the two stage boundaries.
Stull (2022), Lemma 11(2), exact coding equation. -/
theorem slopeInsertion_after_block_decoder
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j t : ℕ) (hj : J₀ ≤ j)
    (htLower : h j ≤ t)
    (htUpper : t ≤ slopeCopyCut s h (j + 1)) :
    slopeAfterBlockPrefixDecoder
      ((binaryPrefix (slopeInsertedBits a y s h J₀) t,
          binaryPrefix (signedBinaryBit y)
            (slopePreviousCopyEnd h J₀ j),
          (binaryPrefix (signedBinaryBit y) (h j)).drop
            (slopeCopyCut s h j)),
        (slopeCopyCut s h j, h j)) =
      binaryPrefix (signedBinaryBit y) t := by
  have hspliced := slopeInsertion_after_block_prefix_splice
    a y s h J₀ hmono hsep j t hj htLower htUpper
  have hqt : slopeCopyCut s h j ≤ t := by
    have hblock := (hsep j hj).2
    omega
  dsimp only [slopeAfterBlockPrefixDecoder]
  rw [binaryPrefix_take _ _ _ hqt, binaryPrefix_length]
  exact hspliced.symm


/-- A separated, increasing slope-copy schedule forces the copied
fraction to lie strictly between zero and one.
Stull (2022), Section 4.2, separated copy blocks. -/
private theorem slopeCopySchedule_fraction
    (s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    0 < s ∧ s < 1 := by
  have hfirst := (hsep J₀ le_rfl).1
  have hsecond := (hsep J₀ le_rfl).2
  have hfloorpos :
      0 < ⌊s * (h (J₀ + 1) : ℝ)⌋₊ := by
    change h J₀ < ⌊s * (h (J₀ + 1) : ℝ)⌋₊ at hfirst
    omega
  have hmul : (1 : ℝ) ≤ s * (h (J₀ + 1) : ℝ) :=
    Nat.floor_pos.mp hfloorpos
  have hs : 0 < s := by
    by_contra hn
    have hsle : s ≤ 0 := le_of_not_gt hn
    have hnonneg :
        (0 : ℝ) ≤ (h (J₀ + 1) : ℝ) := Nat.cast_nonneg _
    have hm := mul_nonpos_of_nonpos_of_nonneg hsle hnonneg
    linarith only [hmul, hm]
  have hheight : 0 < h J₀ := by
    dsimp only [slopeCopyCut] at hsecond
    omega
  have hheightReal : (0 : ℝ) < (h J₀ : ℝ) := by
    exact_mod_cast hheight
  have hproduct : 0 ≤ s * (h J₀ : ℝ) :=
    mul_nonneg hs.le (Nat.cast_nonneg _)
  have hlt : s * (h J₀ : ℝ) < (h J₀ : ℝ) := by
    exact (Nat.floor_lt hproduct).mp
      (by simpa only [slopeCopyCut] using hsecond)
  have hslt : s < 1 := by
    by_contra hn
    have hge : (1 : ℝ) ≤ s := le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_right hge hheightReal.le
    linarith only [hh, hlt]
  exact ⟨hs, hslt⟩

/-- Any sufficiently late copy block contains the k-th digit of
the slope at an index beyond an arbitrarily prescribed threshold.
Stull (2022), Lemma 11, expanding copy regions. -/
private theorem slopeCopySchedule_contains_digit
    (s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hmono : StrictMono h)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (N k : ℕ) :
    ∃ j : ℕ, J₀ ≤ j ∧
      N ≤ slopeCopyCut s h j ∧
      slopeCopyCut s h j + k < h j := by
  obtain ⟨hs, hslt⟩ :=
    slopeCopySchedule_fraction s h J₀ hsep
  have hgap : 0 < 1 - s := sub_pos.mpr hslt
  have hindex (i : ℕ) : i ≤ h i := by
    induction i with
    | zero => omega
    | succ i ih =>
        have hh : h i < h (i + 1) := by
          simpa only [Nat.succ_eq_add_one] using
            (hmono (Nat.lt_succ_self i))
        change i + 1 ≤ h (i + 1)
        omega
  obtain ⟨J₁, hJ₁Choice⟩ :=
    exists_nat_gt (((N : ℝ) + 1) / s)
  obtain ⟨J₂, hJ₂Choice⟩ :=
    exists_nat_gt (((k : ℝ) + 2) / (1 - s))
  let j : ℕ := max J₀ (max J₁ J₂)
  have hj : J₀ ≤ j := le_max_left _ _
  have hJ₁ : J₁ ≤ j := by dsimp only [j]; omega
  have hJ₂ : J₂ ≤ j := by dsimp only [j]; omega
  have hjheight : j ≤ h j := hindex j
  have hJ₁height : (J₁ : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast (le_trans hJ₁ hjheight)
  have hJ₂height : (J₂ : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast (le_trans hJ₂ hjheight)
  have hNlarge : (N : ℝ) + 1 < s * (J₁ : ℝ) := by
    calc
      (N : ℝ) + 1 < (J₁ : ℝ) * s :=
        (div_lt_iff₀ hs).mp hJ₁Choice
      _ = s * (J₁ : ℝ) := mul_comm _ _
  have hNlarge' : (N : ℝ) ≤ s * (h j : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hJ₁height hs.le
    nlinarith only [hm, hNlarge]
  have hqN : N ≤ slopeCopyCut s h j := by
    change N ≤ ⌊s * (h j : ℝ)⌋₊
    exact Nat.le_floor hNlarge'
  have hKlarge : (k : ℝ) + 2 <
      (1 - s) * (J₂ : ℝ) := by
    calc
      (k : ℝ) + 2 < (J₂ : ℝ) * (1 - s) :=
        (div_lt_iff₀ hgap).mp hJ₂Choice
      _ = (1 - s) * (J₂ : ℝ) := mul_comm _ _
  have hKlarge' :
      (k : ℝ) + 1 < (1 - s) * (h j : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hJ₂height hgap.le
    nlinarith only [hm, hKlarge]
  have hqUpper :
      (slopeCopyCut s h j : ℝ) ≤ s * (h j : ℝ) := by
    change (⌊s * (h j : ℝ)⌋₊ : ℝ) ≤ s * (h j : ℝ)
    exact Nat.floor_le (mul_nonneg hs.le (Nat.cast_nonneg _))
  have hcopyReal :
      (slopeCopyCut s h j : ℝ) + (k : ℝ) <
        (h j : ℝ) := by
    nlinarith only [hqUpper, hKlarge']
  have hcopy :
      slopeCopyCut s h j + k < h j := by
    exact_mod_cast hcopyReal
  exact ⟨j, hj, hqN, hcopy⟩

/-- Infinitely many copied digits are zero because every signed
binary expansion has a zero digit and the copy regions grow.
The inserted stream is canonical independently of the filler
randomness. Stull (2022), Lemma 11, binary canonicity. -/
theorem slopeInsertedBits_canonical_of_random
    (B : Set ℕ) (a s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (_hRandom : IsRelativePrefixRandom B y)
    (hmono : StrictMono h)
    (_hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    HasCanonicalBinaryExpansion (slopeInsertedBits a (y 0) s h J₀) := by
  obtain ⟨k, _, hkzero⟩ := signedBinaryBit_canonical a 0
  intro N
  obtain ⟨j, hj, hlate, hcopy⟩ :=
    slopeCopySchedule_contains_digit s h J₀ hmono hsep N k
  let n : ℕ := slopeCopyCut s h j + k
  have hpos : IsSlopeCopyPosition s h J₀ n j := by
    dsimp only [IsSlopeCopyPosition, n]
    exact ⟨hj, by omega, by omega⟩
  have hbit := slopeInsertedBits_copy
    a (y 0) s h J₀ hsep n j hpos
  have hzero :
      slopeInsertedBits a (y 0) s h J₀ n = false := by
    have hindexBit :
        slopeInsertedBits a (y 0) s h J₀ n =
          signedBinaryBit a k := by
      simpa only [n, Nat.add_sub_cancel_left] using hbit
    exact hindexBit.trans hkzero
  exact ⟨n, by dsimp only [n]; omega, hzero⟩


end Kolmogorov.PointToSet
