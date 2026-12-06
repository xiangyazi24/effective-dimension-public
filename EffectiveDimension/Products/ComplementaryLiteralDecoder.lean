/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryScheduleComputability
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Infix

/-!
# Literal descriptions of complementary blocks

N. Lutz, Section 6, Lemma 12. The decoder reads four finite
fields: precision, schedule rank, branch switches, and random
bits. Zero blocks are generated without a literal payload. The
decoder has no oracle and no real-valued parameter.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- A coherent family is legal when it has the prescribed initial
word and uses a permitted block at each geometric stage.
N. Lutz, Section 6, complementary block construction. -/
def ComplementaryLegalWords {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n) : Prop :=
  W.word (complementaryStageScale P 0) = List.replicate n false ∧
  ∀ j, ∃ v ∈ complementaryBlockChoices P j (W.word (complementaryStageScale P j)),
    W.word (complementaryStageScale P (j + 1)) =
      W.word (complementaryStageScale P j) ++ v

/-- The natural data for a description: horizon, precision, rank,
switch word, and literal word. N. Lutz, Section 6, Lemma 12. -/
abbrev ComplementaryDescriptionData :=
  (ℕ × ℕ × ℕ) × (BitString × BitString)

/-- The length of the visible part of an integer-decoded block.
N. Lutz, Section 6, finite precision within a geometric stage. -/
def complementaryDecodedGap (n : ℕ) (p : ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  n * (min p.2.1 (complementaryRankDecodedScale p.1 p.2.2 (i + 1)) -
    min p.2.1 (complementaryRankDecodedScale p.1 p.2.2 i))

private theorem complementaryDecodedGap_primrec (n : ℕ) :
    Primrec₂ (complementaryDecodedGap n) := by
  have hJ : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.2) :=
    Primrec.snd
  have hlo := complementaryRankDecodedScale_primrec.comp
    (hJ.pair (hq.pair hi))
  have hhi := complementaryRankDecodedScale_primrec.comp
    (hJ.pair (hq.pair (Primrec.succ.comp hi)))
  have hd := Primrec.nat_sub.comp (Primrec.nat_min.comp hr hhi)
    (Primrec.nat_min.comp hr hlo)
  have h := Primrec.nat_mul.comp (Primrec.const n) hd
  exact h.to₂.of_eq (fun _ _ => rfl)

/-- The decoder state is an accumulated word and the number of
literal bits already consumed. True switches read literal bits;
false switches append zeros. N. Lutz, Section 6, Lemma 12. -/
def complementaryDecodeStep (n : ℕ) (z : ComplementaryDescriptionData)
    (i : ℕ) (s : BitString × ℕ) : BitString × ℕ :=
  let d := complementaryDecodedGap n z.1 i
  if z.2.1.getD i false then
    (s.1 ++ (z.2.2.drop s.2).take d, s.2 + d)
  else
    (s.1 ++ List.replicate d false, s.2)

private theorem complementaryDecodeStep_primrec (n : ℕ) :
    Primrec₂ (fun (z : ComplementaryDescriptionData) (a : ℕ × (BitString × ℕ)) =>
      complementaryDecodeStep n z a.1 a.2) := by
  have hp : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.2.1) := Primrec.fst.comp Primrec.snd
  have hflags : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hlit : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hout : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hconsumed : Primrec (fun z : ComplementaryDescriptionData × (ℕ × (BitString × ℕ)) =>
      z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := (complementaryDecodedGap_primrec n).comp hp hi
  have hflag := (Primrec.list_getD false).comp hflags hi
  have htake := Primrec.list_take.comp hd (Primrec.list_drop.comp hconsumed hlit)
  have hrandom := (Primrec.list_append.comp hout htake).pair
    (Primrec.nat_add.comp hconsumed hd)
  have hzeros := Primrec.list_replicate.comp hd (Primrec.const false)
  have hzero := (Primrec.list_append.comp hout hzeros).pair hconsumed
  have h := Primrec.cond hflag hrandom hzero
  exact h.to₂.of_eq (fun z a => by
    dsimp [complementaryDecodeStep]
    cases z.2.1.getD a.1 false <;> rfl)

/-- Apply the description decoder to a prescribed number of blocks.
N. Lutz, Section 6, finite reconstruction. -/
def complementaryDecodeState (n : ℕ) (z : ComplementaryDescriptionData) :
    ℕ → BitString × ℕ
  | 0 => (List.replicate n false, 0)
  | i + 1 => complementaryDecodeStep n z i (complementaryDecodeState n z i)

private theorem complementaryDecodeState_primrec (n : ℕ) :
    Primrec₂ (complementaryDecodeState n) := by
  have hb : Primrec (fun _ : ComplementaryDescriptionData =>
      (List.replicate n false, (0 : ℕ))) := Primrec.const _
  have h := Primrec.nat_rec hb (complementaryDecodeStep_primrec n)
  exact h.of_eq (fun z i => by
    induction i with
    | zero => rfl
    | succ i ih =>
        change complementaryDecodeStep n z i _ = _
        rw [complementaryDecodeState, ← ih])

/-- Decode a four-field finite description. The switch word's
length is the horizon. All malformed inputs have a total
interpretation, so no partiality or oracle access is needed.
N. Lutz, Section 6, Lemma 12. -/
def complementaryDescriptionDecoder (n : ℕ) (fs : List BitString) : BitString :=
  let flags := fs.getD 2 []
  let z : ComplementaryDescriptionData :=
    ((flags.length, decodeBits (fs.getD 0 []), decodeBits (fs.getD 1 [])),
      (flags, fs.getD 3 []))
  (complementaryDecodeState n z flags.length).1

/-- The finite description decoder is computable without an oracle.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryDescriptionDecoder_computable (n : ℕ) :
    Computable (complementaryDescriptionDecoder n) := by
  have hf := fun k : ℕ =>
    (Primrec.list_getD ([] : BitString)).comp
      (Primrec.id : Primrec (fun fs : List BitString => fs)) (Primrec.const k)
  have hJ := Primrec.list_length.comp (hf 2)
  have hr := primrec_decodeBits.comp (hf 0)
  have hq := primrec_decodeBits.comp (hf 1)
  have hz := (hJ.pair (hr.pair hq)).pair ((hf 2).pair (hf 3))
  have hs := (complementaryDecodeState_primrec n).comp hz hJ
  have h := (Primrec.fst.comp hs).to_comp
  exact h.of_eq (fun _ => rfl)

private theorem complementaryWord_take {n : ℕ} (W : CoherentInterleavedWords n)
    {a b : ℕ} (hab : a ≤ b) :
    (W.word b).take (n * a) = W.word a := by
  have h := List.prefix_iff_eq_take.mp (W.word_isPrefix hab)
  rw [W.word_length] at h
  exact h.symm

/-- The visible length of a block starting at stage i, with
the right endpoint clipped at precision r.
N. Lutz, Section 6, partial blocks. -/
def complementaryVisibleGap {n : ℕ} (P : ComplementaryBlockParameters n)
    (r i : ℕ) : ℕ :=
  n * (min r (complementaryStageScale P (i + 1)) -
    complementaryStageScale P i)

/-- The visible suffix of a legal stage word, at precision r.
N. Lutz, Section 6, literal information in a partial block. -/
def complementaryVisibleBlock {n : ℕ} (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (r i : ℕ) : BitString :=
  (W.word (min r (complementaryStageScale P (i + 1)))).drop
    (complementaryStageThreshold P i)

private theorem complementaryVisibleBlock_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r i : ℕ) :
    (complementaryVisibleBlock P W r i).length = complementaryVisibleGap P r i := by
  unfold complementaryVisibleBlock complementaryVisibleGap complementaryStageThreshold
  rw [List.length_drop, W.word_length, Nat.mul_sub_left_distrib]

private theorem complementaryVisibleBlock_append {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r i : ℕ) (hi : complementaryStageScale P i ≤ r) :
    W.word (complementaryStageScale P i) ++ complementaryVisibleBlock P W r i =
      W.word (min r (complementaryStageScale P (i + 1))) := by
  have hnext : complementaryStageScale P i ≤
      min r (complementaryStageScale P (i + 1)) :=
    le_min hi (complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ i))
  unfold complementaryVisibleBlock complementaryStageThreshold
  rw [← complementaryWord_take W hnext, List.take_append_drop]

private theorem complementaryVisibleBlock_zero {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hW : ComplementaryLegalWords P W) (r i : ℕ)
    (hi : complementaryStageScale P i ≤ r)
    (hz : complementaryStageThreshold P i <
      complementaryStageJointComplexity P i (W.word (complementaryStageScale P i))) :
    complementaryVisibleBlock P W r i =
      List.replicate (complementaryVisibleGap P r i) false := by
  obtain ⟨v, hv, he⟩ := hW.2 i
  have hvzero : v = List.replicate (complementaryBlockBitLength P i) false := by
    unfold complementaryBlockChoices at hv
    simp only [hz, ↓reduceIte] at hv
    exact Finset.mem_singleton.mp hv
  have hmin : complementaryStageScale P i ≤
      min r (complementaryStageScale P (i + 1)) :=
    le_min hi (complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ i))
  have htake := complementaryWord_take W
    (min_le_right r (complementaryStageScale P (i + 1)))
  rw [he, hvzero] at htake
  have hpre :
      W.word (min r (complementaryStageScale P (i + 1))) =
        W.word (complementaryStageScale P i) ++
          List.replicate (complementaryVisibleGap P r i) false := by
    have hcut : (W.word (complementaryStageScale P i)).length ≤
        n * min r (complementaryStageScale P (i + 1)) := by
      rw [W.word_length]
      exact Nat.mul_le_mul_left n hmin
    have hdiff : n * min r (complementaryStageScale P (i + 1)) -
        (W.word (complementaryStageScale P i)).length =
          complementaryVisibleGap P r i := by
      unfold complementaryVisibleGap
      rw [W.word_length, ← Nat.mul_sub_left_distrib]
    have hle : complementaryVisibleGap P r i ≤ complementaryBlockBitLength P i := by
      unfold complementaryVisibleGap complementaryBlockBitLength complementaryBlockGap
      exact Nat.mul_le_mul_left n (Nat.sub_le_sub_right (min_le_right _ _) _)
    rw [← htake, List.take_append, List.take_of_length_le hcut,
      hdiff, List.take_replicate, min_eq_left hle]
  have hth : complementaryStageThreshold P i =
      (W.word (complementaryStageScale P i)).length := by
    unfold complementaryStageThreshold
    rw [W.word_length]
  unfold complementaryVisibleBlock
  rw [hpre, hth]
  exact List.drop_left

/-- A finite description trace records exactly one switch per
stage and appends a literal suffix only on the random branch.
N. Lutz, Section 6, Lemma 12. -/
def complementaryDescriptionTrace {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r : ℕ) : ℕ → BitString × BitString
  | 0 => ([], [])
  | i + 1 =>
      let t := complementaryDescriptionTrace P W r i
      if complementaryStageThreshold P i <
          complementaryStageJointComplexity P i (W.word (complementaryStageScale P i))
      then (t.1 ++ [false], t.2)
      else (t.1 ++ [true], t.2 ++ complementaryVisibleBlock P W r i)

/-- The switch word has exactly one bit for each processed stage.
N. Lutz, Section 6, description length. -/
theorem complementaryDescriptionTrace_switch_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r i : ℕ) :
    (complementaryDescriptionTrace P W r i).1.length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [complementaryDescriptionTrace]
      split_ifs <;> simp only [List.length_append, List.length_singleton, ih]

private theorem complementaryDecodedGap_eq {n : ℕ}
    (P : ComplementaryBlockParameters n) (J r i : ℕ)
    (hi : i < J) (hir : complementaryStageScale P i ≤ r) :
    complementaryDecodedGap n
      (J,r,complementaryScheduleRank (1 + P.ratio) J) i =
      complementaryVisibleGap P r i := by
  have hir' : complementaryScale P.ratio i ≤ r := hir
  unfold complementaryDecodedGap complementaryVisibleGap complementaryStageScale
  dsimp only
  rw [complementaryRankDecodedScale_eq P.ratio P.ratio_pos P.ratio_lt_one
    J (i + 1) (by omega),
    complementaryRankDecodedScale_eq P.ratio P.ratio_pos P.ratio_lt_one
      J i hi.le, min_eq_right hir']

private theorem complementaryDecodeState_trace {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hW : ComplementaryLegalWords P W) (J r : ℕ) (hr : 1 ≤ r)
    (hleft : ∀ i < J, complementaryStageScale P i ≤ r) :
    ∀ i ≤ J, ∀ flags payload : BitString,
      complementaryDecodeState n
        ((J,r,complementaryScheduleRank (1 + P.ratio) J),
          ((complementaryDescriptionTrace P W r i).1 ++ flags,
           (complementaryDescriptionTrace P W r i).2 ++ payload)) i =
      (W.word (min r (complementaryStageScale P i)),
        (complementaryDescriptionTrace P W r i).2.length) := by
  intro i
  induction i with
  | zero =>
      intro _ flags payload
      have hs : complementaryStageScale P 0 = 1 := complementaryScale_zero P.ratio
      simp only [complementaryDecodeState, complementaryDescriptionTrace,
        List.length_nil, hs, min_eq_right hr]
      simpa only [hs] using congrArg (fun w : BitString => (w, (0 : ℕ))) hW.1.symm
  | succ i ih =>
      intro hi flags payload
      let t := complementaryDescriptionTrace P W r i
      let b := complementaryVisibleBlock P W r i
      have hri := hleft i (by omega)
      have hmode : t.1.length = i :=
        complementaryDescriptionTrace_switch_length P W r i
      have hb : b.length = complementaryVisibleGap P r i :=
        complementaryVisibleBlock_length P W r i
      have hd := complementaryDecodedGap_eq P J r i (by omega) hri
      have happ := complementaryVisibleBlock_append P W r i hri
      by_cases hz : complementaryStageThreshold P i <
          complementaryStageJointComplexity P i (W.word (complementaryStageScale P i))
      · have ht : complementaryDescriptionTrace P W r (i + 1) =
            (t.1 ++ [false], t.2) := by
          simp only [complementaryDescriptionTrace, hz, ↓reduceIte, t]
        have hf : (t.1 ++ ([false] ++ flags)).getD i false = false := by
          rw [List.getD_append_right _ _ _ _ (by rw [hmode])]
          simp [hmode]
        have hprev := ih (by omega) ([false] ++ flags) payload
        have hbzero := complementaryVisibleBlock_zero P W hW r i hri hz
        rw [ht, complementaryDecodeState, List.append_assoc]
        change complementaryDecodeStep n
          ((J,r,complementaryScheduleRank (1 + P.ratio) J),
            (t.1 ++ ([false] ++ flags), t.2 ++ payload)) i _ = _
        rw [show complementaryDecodeState n
          ((J,r,complementaryScheduleRank (1 + P.ratio) J),
            (t.1 ++ ([false] ++ flags), t.2 ++ payload)) i =
          (W.word (min r (complementaryStageScale P i)), t.2.length) from hprev]
        simp only [complementaryDecodeStep, hf, Bool.false_eq_true, ↓reduceIte,
          hd, min_eq_right hri]
        rw [← hbzero, happ]
      · have ht : complementaryDescriptionTrace P W r (i + 1) =
            (t.1 ++ [true], t.2 ++ b) := by
          simp only [complementaryDescriptionTrace, hz, ↓reduceIte, t, b]
        have hf : (t.1 ++ ([true] ++ flags)).getD i false = true := by
          rw [List.getD_append_right _ _ _ _ (by rw [hmode])]
          simp [hmode]
        have hprev := ih (by omega) ([true] ++ flags) (b ++ payload)
        have hread : ((t.2 ++ (b ++ payload)).drop t.2.length).take
            (complementaryVisibleGap P r i) = b := by
          rw [List.drop_left, ← hb, List.take_left]
        rw [ht, complementaryDecodeState]
        simp only [List.append_assoc]
        change complementaryDecodeStep n
          ((J,r,complementaryScheduleRank (1 + P.ratio) J),
            (t.1 ++ ([true] ++ flags), t.2 ++ (b ++ payload))) i _ = _
        rw [show complementaryDecodeState n
          ((J,r,complementaryScheduleRank (1 + P.ratio) J),
            (t.1 ++ ([true] ++ flags), t.2 ++ (b ++ payload))) i =
          (W.word (min r (complementaryStageScale P i)), t.2.length) from hprev]
        simp only [complementaryDecodeStep, hf, ↓reduceIte, hd, min_eq_right hri,
          hread, List.length_append, hb]
        rw [happ]

/-- A legal coherent word at precision r is reconstructed by the
four-field description with the actual rank, switches and literals.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryDescriptionDecoder_trace {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hW : ComplementaryLegalWords P W) (r : ℕ) (hr : 1 ≤ r) :
    let J := complementaryPrecisionStage P r + 1
    let t := complementaryDescriptionTrace P W r J
    complementaryDescriptionDecoder n
      [natBits r, natBits (complementaryScheduleRank (1 + P.ratio) J), t.1, t.2] =
        W.word r := by
  dsimp only
  let j := complementaryPrecisionStage P r
  let J := j + 1
  let t := complementaryDescriptionTrace P W r J
  obtain ⟨hl, hh⟩ := complementaryPrecisionStage_spec P r hr
  have hleft : ∀ i < J, complementaryStageScale P i ≤ r := by
    intro i hi
    exact (complementaryScale_monotone P.ratio P.ratio_pos
      (show i ≤ j by omega)).trans hl
  have ht := complementaryDecodeState_trace P W hW J r hr hleft J le_rfl [] []
  have hlen : t.1.length = J := complementaryDescriptionTrace_switch_length P W r J
  change complementaryDescriptionDecoder n
      [natBits r, natBits (complementaryScheduleRank (1 + P.ratio) J), t.1, t.2] =
    W.word r
  unfold complementaryDescriptionDecoder
  have hmin : min r (complementaryStageScale P J) = r := min_eq_left hh.le
  have hstate : complementaryDecodeState n
      ((J,r,complementaryScheduleRank (1 + P.ratio) J), (t.1,t.2)) J =
        (W.word r,t.2.length) := by
    simpa only [List.append_nil, hmin, t] using ht
  change (complementaryDecodeState n
      ((t.1.length, decodeBits (natBits r),
        decodeBits (natBits (complementaryScheduleRank (1 + P.ratio) J))),
        (t.1, t.2)) t.1.length).1 = W.word r
  have hdec : ∀ m : ℕ, decodeBits (natBits m) = m := fun m => by
    simpa only [natBits] using decodeBits_natBits m
  rw [hdec r, hdec (complementaryScheduleRank (1 + P.ratio) J), hlen, hstate]

end

end Kolmogorov.PointToSet
