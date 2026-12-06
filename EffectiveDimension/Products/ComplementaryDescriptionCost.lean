/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryLiteralDecoder
import EffectiveDimension.Products.ComplementaryKraftPrecision
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic description cost of complementary words

N. Lutz, Section 6, Lemma 12. The only literal payload is the
visible portion of the random blocks. The schedule rank and the
switch word together cost a linear number of bits in the stage
index, hence a logarithmic number in the precision.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

private theorem descriptionWord_take {n : ℕ} (W : CoherentInterleavedWords n)
    {a b : ℕ} (hab : a ≤ b) :
    (W.word b).take (n * a) = W.word a := by
  have h := List.prefix_iff_eq_take.mp (W.word_isPrefix hab)
  rw [W.word_length] at h
  exact h.symm

private theorem descriptionVisibleLength {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r i : ℕ) :
    (complementaryVisibleBlock P W r i).length =
      n * min r (complementaryStageScale P (i + 1)) -
        complementaryStageThreshold P i := by
  unfold complementaryVisibleBlock
  rw [List.length_drop, W.word_length]

private theorem descriptionPayload_stage_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r i : ℕ) (hi : complementaryStageScale P i ≤ r) :
    (complementaryDescriptionTrace P W r i).2.length =
      complementaryHistoryRandomBits P i (W.word (complementaryStageScale P i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hm := complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ i)
      have hprev := ih (hm.trans hi)
      have ht := descriptionWord_take W hm
      have htake : (W.word (complementaryStageScale P (i + 1))).take
          (complementaryStageThreshold P i) = W.word (complementaryStageScale P i) := ht
      have hlen : (complementaryVisibleBlock P W r i).length =
          complementaryBlockBitLength P i := by
        rw [descriptionVisibleLength, min_eq_right hi]
        unfold complementaryStageThreshold complementaryBlockBitLength complementaryBlockGap
        rw [Nat.mul_sub_left_distrib]
      rw [complementaryHistoryRandomBits]
      simp only [htake]
      by_cases hz : complementaryStageThreshold P i <
          complementaryStageJointComplexity P i (W.word (complementaryStageScale P i))
      · simp only [complementaryDescriptionTrace, hz, ↓reduceIte,
          Nat.add_zero, hprev]
      · simp only [complementaryDescriptionTrace, hz, ↓reduceIte,
          List.length_append, hprev, hlen]

/-- The literal part of the four-field description has exactly the
visible random-bit count, with no copies of oracle data.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryDescriptionTrace_payload_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r : ℕ) (hr : 1 ≤ r) :
    (complementaryDescriptionTrace P W r (complementaryPrecisionStage P r + 1)).2.length =
      complementaryPrecisionRandomBits P r (W.word r) := by
  let j := complementaryPrecisionStage P r
  obtain ⟨hl, hh⟩ := complementaryPrecisionStage_spec P r hr
  have hp := descriptionPayload_stage_length P W r j hl
  have ht : (W.word r).take (complementaryStageThreshold P j) =
      W.word (complementaryStageScale P j) := descriptionWord_take W hl
  have hlen : (complementaryVisibleBlock P W r j).length =
      (W.word r).length - complementaryStageThreshold P j := by
    rw [descriptionVisibleLength, min_eq_left hh.le, W.word_length]
  change (complementaryDescriptionTrace P W r (j + 1)).2.length =
    complementaryPartialRandomBits P j (W.word r)
  unfold complementaryPartialRandomBits
  simp only [ht]
  by_cases hz : complementaryStageThreshold P j <
      complementaryStageJointComplexity P j (W.word (complementaryStageScale P j))
  · simp only [complementaryDescriptionTrace, hz, ↓reduceIte, Nat.add_zero, hp]
  · simp only [complementaryDescriptionTrace, hz, ↓reduceIte, List.length_append, hp, hlen]

private theorem descriptionHistoryBits_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (i : ℕ) (u : BitString)
    (hu : u.length = complementaryStageThreshold P i) :
    complementaryHistoryRandomBits P i u ≤ u.length := by
  induction i generalizing u with
  | zero => exact Nat.zero_le _
  | succ i ih =>
      have hle : complementaryStageThreshold P i ≤ u.length := by
        rw [hu]
        exact complementaryStageThreshold_mono P (Nat.le_succ i)
      have hlen : (u.take (complementaryStageThreshold P i)).length =
          complementaryStageThreshold P i := by
        rw [List.length_take, min_eq_left hle]
      have hprev := ih (u.take (complementaryStageThreshold P i)) hlen
      rw [hlen] at hprev
      rw [complementaryHistoryRandomBits]
      split_ifs
      · omega
      · rw [hu, ← complementaryStageThreshold_add_block]
        omega

/-- The visible random-bit count never exceeds the length of the
observed interleaved word. N. Lutz, Section 6, literal budget. -/
theorem complementaryPrecisionRandomBits_le_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (r : ℕ) (hr : 1 ≤ r) :
    complementaryPrecisionRandomBits P r (W.word r) ≤ n * r := by
  let j := complementaryPrecisionStage P r
  have hl := (complementaryPrecisionStage_spec P r hr).1
  have hle : complementaryStageThreshold P j ≤ (W.word r).length := by
    rw [W.word_length]
    exact Nat.mul_le_mul_left n hl
  have hlen : ((W.word r).take (complementaryStageThreshold P j)).length =
      complementaryStageThreshold P j := by
    rw [List.length_take, min_eq_left hle]
  have hp := descriptionHistoryBits_le P j _ hlen
  rw [hlen] at hp
  change complementaryPartialRandomBits P j (W.word r) ≤ n * r
  unfold complementaryPartialRandomBits
  dsimp only
  rw [W.word_length] at hle
  split_ifs
  · omega
  · rw [W.word_length]
    omega

private theorem descriptionRank_bits_le (a : ℝ) (J : ℕ) :
    ((natBits (complementaryScheduleRank a J)).length : ℝ) ≤ (J : ℝ) + 2 := by
  have hq := complementaryScheduleRank_lt a J
  have hreal : (complementaryScheduleRank a J : ℝ) + 1 ≤
      (2 : ℝ) ^ (J + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt hq)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (complementaryScheduleRank a J : ℝ) + 1) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, Nat.cast_succ] at hlog
  have hb := length_bits_le_logb_add_one (complementaryScheduleRank a J)
  change ((natBits (complementaryScheduleRank a J)).length : ℝ) ≤
    (J : ℝ) + 2
  change ((natBits (complementaryScheduleRank a J)).length : ℝ) ≤
    Real.logb 2 ((complementaryScheduleRank a J : ℝ) + 1) + 1 at hb
  linarith only [hlog, hb]

private theorem descriptionPrecision_bits_le (r : ℕ) :
    ((natBits r).length : ℝ) ≤ complementaryConditionalLog r + 1 := by
  have h := length_bits_le_logb_add_one r
  have hm : Real.logb 2 ((r : ℝ) + 1) ≤ complementaryConditionalLog r := by
    unfold complementaryConditionalLog
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  change ((natBits r).length : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) + 1 at h
  linarith only [h, hm]

/-- Ordinary complexity of every legal coherent complementary word
is bounded by its visible random bits with a uniform logarithmic
cost. The constant is selected before the branch and precision.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryLegalWords_description_bound {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : CoherentInterleavedWords n,
      ComplementaryLegalWords P W → ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (complementaryPrecisionRandomBits P r (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨D, hD, hstage⟩ :=
    complementaryScale_stage_log_bound P.ratio P.ratio_pos
  obtain ⟨c, hc⟩ := oracleComplexity_framed_le_length_add_log
    (∅ : Set ℕ) 4 (complementaryDescriptionDecoder n)
      (complementaryDescriptionDecoder_computable n)
  let M : ℝ := n + (2 * D + 1) / Real.log 2 + 8
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  let C : ℝ := 2 * D + 9 + |8 * Real.logb 2 M + c| + 5
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro W hW r hr
  let j := complementaryPrecisionStage P r
  let J := j + 1
  let t := complementaryDescriptionTrace P W r J
  let fs : List BitString :=
    [natBits r, natBits (complementaryScheduleRank (1 + P.ratio) J), t.1, t.2]
  let N : ℕ := (fs.map List.length).sum
  let L := complementaryConditionalLog r
  have hdecode : complementaryDescriptionDecoder n fs = W.word r := by
    simpa only [fs, t, J, j] using complementaryDescriptionDecoder_trace P W hW r hr
  have hcost : (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
      (N : ℝ) + 8 * Real.logb 2 ((N : ℝ) + 2) + c := by
    have h := hc fs (by rfl)
    rw [hdecode] at h
    refine h.trans (le_of_eq ?_)
    simp only [N]
    norm_num
  have hs := hstage j r (complementaryPrecisionStage_spec P r hr).1
  change (j : ℝ) ≤ D * L at hs
  have hswitch : t.1.length = J := complementaryDescriptionTrace_switch_length P W r J
  have hpayload : t.2.length = complementaryPrecisionRandomBits P r (W.word r) :=
    complementaryDescriptionTrace_payload_length P W r hr
  have hrank := descriptionRank_bits_le (1 + P.ratio) J
  have hprec := descriptionPrecision_bits_le r
  have hN : (N : ℝ) ≤
      (complementaryPrecisionRandomBits P r (W.word r) : ℝ) +
        (2 * D + 1) * L + 5 := by
    have he : N = (natBits r).length +
        (natBits (complementaryScheduleRank (1 + P.ratio) J)).length +
          t.1.length + t.2.length := by
      simp only [N, fs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    rw [he, hswitch, hpayload]
    push_cast
    dsimp only [J] at hrank ⊢
    change ((natBits r).length : ℝ) ≤ L + 1 at hprec
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    nlinarith only [hs, hrank, hprec, hj1]
  have hb := complementaryPrecisionRandomBits_le_length P W r hr
  have hbR : (complementaryPrecisionRandomBits P r (W.word r) : ℝ) ≤
      (n : ℝ) * (r : ℝ) := by exact_mod_cast hb
  have hL : 0 ≤ L := complementaryConditionalLog_nonneg r
  have hLbound : L ≤ ((r : ℝ) + 2) / Real.log 2 := by
    dsimp only [L, complementaryConditionalLog, Real.logb]
    apply div_le_div_of_nonneg_right _ hlogtwo.le
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (r : ℝ) + 2)
    linarith only [h]
  have hscale := mul_le_mul_of_nonneg_left hLbound
    (by positivity : 0 ≤ 2 * D + 1)
  have hscale' : (2 * D + 1) * L ≤
      ((2 * D + 1) / Real.log 2) * ((r : ℝ) + 2) := by
    calc
      _ ≤ (2 * D + 1) * (((r : ℝ) + 2) / Real.log 2) := hscale
      _ = _ := by ring
  have hNr : (N : ℝ) + 2 ≤ M * ((r : ℝ) + 2) := by
    dsimp only [M]
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    nlinarith only [hN, hbR, hscale', hn, hr0]
  have hlogN : Real.logb 2 ((N : ℝ) + 2) ≤ Real.logb 2 M + L := by
    calc
      _ ≤ Real.logb 2 (M * ((r : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hNr
      _ = _ := by
        change Real.logb 2 (M * ((r : ℝ) + 2)) =
          Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2)
        rw [Real.logb_mul hM.ne' (by positivity)]
  have hcoef : 2 * D + 9 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg (8 * Real.logb 2 M + c)]
  have hconst : 5 + 8 * Real.logb 2 M + c ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self (8 * Real.logb 2 M + c), hD]
  have hscaled := mul_le_mul_of_nonneg_right hcoef hL
  change _ ≤ _ + C * L + C
  linarith only [hcost, hN, hlogN, hconst, hscaled]

/-- For every legal branch satisfying the global Kraft lower bound,
the ordinary word comparison has a logarithmic error.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryLegalWords_oraclePreservation {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hW : ComplementaryLegalWords P W)
    (hgood : ∀ r : ℕ, 1 ≤ r →
      complementaryPrecisionRandomBits P r (W.word r) ≤
        oracleComplexity (complementaryJoinedOracle P) (W.word r) +
          (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨C, hC, hc⟩ := complementaryLegalWords_description_bound P
  exact complementaryKraftWord_oraclePreservation P W hgood ⟨C,hC,hc W hW⟩

end

end Kolmogorov.PointToSet
