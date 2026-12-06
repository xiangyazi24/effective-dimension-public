/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryPairComplexity
import EffectiveDimension.Products.ComplementaryLegalHistory

/-!
# Lemma 11 for every legal complementary family

N. Lutz, *Fractal Intersections and Products via Algorithmic Dimension*, Section 6. The paper's
construction appends, at each stage, either a zero block (when the joint complexity is already
above the threshold) or *any* word that is incompressible relative to the joined oracle and the
current prefix. `ComplementaryLegalWords P W` records exactly this freedom.

`ComplementaryPairComplexity` proves Lemma 11 for one classical choice of random blocks. Here the
same argument is run for every legal family: full incompressibility of a block gives the
all-prefix bounds with one uniform logarithmic loss (`oraclePrefixComplexityNat_prefix_loss`).
Combined with `exists_complementaryLegalWords_logarithmicRetention`, one point `y` satisfies
Lemma 11 and the printed sharp form of Lemma 12 (`K_r(y) ≤ K_r^A(y | x) + O(log r)`).
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

variable {n : ℕ}

/-- The second coordinate word of a legal family at geometric stage `j`. -/
def legalStageWord (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (j : ℕ) : BitString :=
  W.word (complementaryStageScale P j)

/-- The block a legal family appends between stages `j` and `j + 1`. -/
def legalStageBlock (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (j : ℕ) : BitString :=
  (W.word (complementaryStageScale P (j + 1))).drop (n * complementaryStageScale P j)

/-- Base-oracle complexity of the two coordinate prefixes of a legal family. -/
def legalPairWordComplexity (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (r : ℕ) : ℝ :=
  (oracleComplexity P.baseOracle (pairCode (P.sourceWords.word r) (W.word r)) : ℝ)

theorem legalCoherentWord_append (W : CoherentInterleavedWords n) {s r : ℕ} (hsr : s ≤ r) :
    W.word s ++ (W.word r).drop (n * s) = W.word r := by
  have h := List.prefix_iff_eq_take.mp (W.word_isPrefix hsr)
  rw [W.word_length] at h
  rw [h]
  exact List.take_append_drop _ _

theorem legalCoherentWord_suffix_length (W : CoherentInterleavedWords n) (s r : ℕ) :
    ((W.word r).drop (n * s)).length = n * (r - s) := by
  simp only [List.length_drop, W.word_length, Nat.mul_sub_left_distrib]

theorem legalStageWord_length (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (j : ℕ) :
    (legalStageWord P W j).length = n * complementaryStageScale P j :=
  W.word_length _

theorem legalPartialBlock (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    {j r : ℕ} (hr : r ≤ complementaryStageScale P (j + 1)) :
    (W.word r).drop (n * complementaryStageScale P j) =
      (legalStageBlock P W j).take (n * (r - complementaryStageScale P j)) := by
  have h := List.prefix_iff_eq_take.mp (W.word_isPrefix hr)
  rw [W.word_length] at h
  rw [h, List.drop_take, Nat.mul_sub_left_distrib]
  rfl

theorem legalPairWordComplexity_stage (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (j : ℕ) :
    legalPairWordComplexity P W (complementaryStageScale P j) =
      (complementaryStageJointComplexity P j (legalStageWord P W j) : ℝ) := by
  simp only [legalPairWordComplexity, complementaryStageJointComplexity,
    complementarySourceStageWord, legalStageWord]

/-- The block of a legal family is one of the legal choices for its stage. -/
theorem legalStageBlock_mem (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) (j : ℕ) :
    legalStageBlock P W j ∈ complementaryBlockChoices P j (legalStageWord P W j) := by
  obtain ⟨v, hv, hnext⟩ := hW.2 j
  have hblock : legalStageBlock P W j = v := by
    unfold legalStageBlock
    rw [hnext, ← W.word_length (complementaryStageScale P j), List.drop_left]
  rw [hblock]
  exact hv

/-- Zero stages append the zero block. -/
theorem legalStageBlock_zero (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) (j : ℕ)
    (hswitch : complementaryStageThreshold P j <
      complementaryStageJointComplexity P j (legalStageWord P W j)) :
    legalStageBlock P W j = List.replicate (complementaryBlockBitLength P j) false := by
  have h := legalStageBlock_mem P W hW j
  unfold complementaryBlockChoices at h
  simp only [hswitch, ↓reduceIte] at h
  exact Finset.mem_singleton.mp h

/-- Random stages append a fully incompressible block of the stage length. -/
theorem legalStageBlock_random (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) (j : ℕ)
    (hswitch : complementaryStageJointComplexity P j (legalStageWord P W j) ≤
      complementaryStageThreshold P j) :
    (legalStageBlock P W j).length = complementaryBlockBitLength P j ∧
      complementaryBlockBitLength P j ≤
        oraclePrefixComplexityNat (complementaryJoinedOracle P) (legalStageBlock P W j)
          (legalStageWord P W j) := by
  have h := legalStageBlock_mem P W hW j
  unfold complementaryBlockChoices at h
  simp only [not_lt.mpr hswitch, ↓reduceIte] at h
  exact (mem_complementaryAdmissibleWords _ _ _ _).mp h

private theorem legalRandomBlock_pair_increment (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (j t : ℕ) (a : BitString),
      t ≤ complementaryBlockBitLength P j →
      complementaryStageJointComplexity P j (legalStageWord P W j) ≤
        complementaryStageThreshold P j →
      (complementaryStageJointComplexity P j (legalStageWord P W j) : ℝ) + (t : ℝ) ≤
        (oracleComplexity P.baseOracle
          (pairCode (complementarySourceStageWord P j ++ a)
            (legalStageWord P W j ++ (legalStageBlock P W j).take t)) : ℝ) +
          E * ((j : ℝ) + 1) := by
  obtain ⟨S, hS, hSim⟩ :=
    joinedOracle_conditional_interleavedSimulation_of_expansion
      n P.positive P.baseOracle P.sourceWords
  obtain ⟨c, hAppend⟩ := oracle_pair_append_lower P.baseOracle
  obtain ⟨D, hD, hLogStage⟩ :=
    complementaryScale_word_log_bound n P.ratio P.ratio_pos
  obtain ⟨I, hI, hLoss⟩ := oraclePrefixComplexityNat_prefix_loss (complementaryJoinedOracle P)
  refine ⟨(4 + S + I) * D + |S + I + c|, by positivity, ?_⟩
  intro j t a ht hSwitch
  obtain ⟨hlen, hfull⟩ := legalStageBlock_random P W hW j hSwitch
  have hscale : complementaryStageScale P j ≤
      complementaryStageScale P (j + 1) :=
    complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
  have hcut := Nat.mul_le_mul_left n hscale
  have hJ : complementaryStageJointComplexity P j (legalStageWord P W j) ≤
      n * complementaryStageScale P (j + 1) := hSwitch.trans hcut
  have hSource : complementaryStageScale P j ≤
      n * complementaryStageScale P (j + 1) := by
    calc
      complementaryStageScale P j ≤ complementaryStageScale P (j + 1) := hscale
      _ = 1 * complementaryStageScale P (j + 1) := (one_mul _).symm
      _ ≤ n * complementaryStageScale P (j + 1) :=
        Nat.mul_le_mul_right _ P.positive
  have hBlock : complementaryBlockBitLength P j ≤
      n * complementaryStageScale P (j + 1) :=
    Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have hJLog := (complementaryStage_log_bound P hLogStage j _ hJ).1
  have hCutLog := (complementaryStage_log_bound P hLogStage j _ hcut).1
  have hSourceLog := (complementaryStage_log_bound P hLogStage j _ hSource).2
  have hBlockLog := (complementaryStage_log_bound P hLogStage j _ hBlock).2
  have hSourceScaled := mul_le_mul_of_nonneg_left hSourceLog hS
  have hBlockScaled := mul_le_mul_of_nonneg_left hBlockLog hI
  have hlength :
      (P.sourceWords.word (complementaryStageScale P j)).length =
        (legalStageWord P W j).length := by
    rw [P.sourceWords.word_length, legalStageWord_length]
  have hLower := hAppend
    (P.sourceWords.word (complementaryStageScale P j))
    (legalStageWord P W j) a
    ((legalStageBlock P W j).take t) hlength
  rw [P.sourceWords.word_length] at hLower
  have hSimAt := hSim (complementaryStageScale P j)
    ((legalStageBlock P W j).take t) (legalStageWord P W j)
  have hPrefix0 := hLoss (legalStageWord P W j) (legalStageBlock P W j) t (by rw [hlen]; exact ht)
  rw [hlen] at hPrefix0
  have hfullR : (complementaryBlockBitLength P j : ℝ) ≤
      (oraclePrefixComplexityNat (complementaryJoinedOracle P) (legalStageBlock P W j)
        (legalStageWord P W j) : ℝ) := by exact_mod_cast hfull
  have hPrefix : (t : ℝ) - I * Real.logb 2 ((complementaryBlockBitLength P j : ℝ) + 2) - I ≤
      (oraclePrefixComplexityNat (complementaryJoinedOracle P)
        ((legalStageBlock P W j).take t) (legalStageWord P W j) : ℝ) := by
    linarith only [hPrefix0, hfullR]
  have hConst := le_abs_self (S + I + c)
  have hExtra := mul_nonneg (abs_nonneg (S + I + c))
    (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))
  dsimp only [complementaryStageJointComplexity, complementarySourceStageWord] at hJLog ⊢
  change (t : ℝ) - I * Real.logb 2 ((complementaryBlockBitLength P j : ℝ) + 2) - I ≤
    (oraclePrefixComplexityNat
      (oracleJoin P.baseOracle
        (euclideanPointOracle n (coherentInterleavedPoint P.positive P.sourceWords)))
      ((legalStageBlock P W j).take t) (legalStageWord P W j) : ℝ)
    at hPrefix
  linarith only [hLower, hSimAt, hPrefix, hJLog, hCutLog,
    hSourceScaled, hBlockScaled, hConst, hExtra]

private theorem legalPairWord_upper_increments (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      (legalPairWordComplexity P W (complementaryStageScale P j) -
          E * ((j : ℝ) + 1) ≤ legalPairWordComplexity P W r) ∧
      (legalPairWordComplexity P W r ≤
        legalPairWordComplexity P W (complementaryStageScale P j) +
          2 * (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) +
          E * ((j : ℝ) + 1)) ∧
      (complementaryStageThreshold P j <
          complementaryStageJointComplexity P j (legalStageWord P W j) →
        legalPairWordComplexity P W r ≤
          legalPairWordComplexity P W (complementaryStageScale P j) +
            (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) +
            E * ((j : ℝ) + 1)) := by
  obtain ⟨cPast, hPast⟩ := oracle_pair_prefix_le P.baseOracle
  obtain ⟨cBoth, hBoth⟩ := oracle_pair_append_upper P.baseOracle
  obtain ⟨cZero, hZero⟩ := oracle_pair_append_zero_upper P.baseOracle
  obtain ⟨D, hD, hLog⟩ := complementaryScale_word_log_bound n P.ratio P.ratio_pos
  refine ⟨4 * D + |cPast| + |cBoth| + |cZero|, by positivity, ?_⟩
  intro j r hleft hright
  have hscale : complementaryStageScale P j ≤
      complementaryStageScale P (j + 1) := hleft.trans hright
  have hcut := Nat.mul_le_mul_left n hscale
  have ht : n * (r - complementaryStageScale P j) ≤
      complementaryBlockBitLength P j :=
    Nat.mul_le_mul_left n (Nat.sub_le_sub_right hright _)
  have htmax : n * (r - complementaryStageScale P j) ≤
      n * complementaryStageScale P (j + 1) :=
    (Nat.mul_le_mul_left n (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_left n hright)
  have hcutLog := (complementaryStage_log_bound P hLog j _ hcut).1
  have htLog := (complementaryStage_log_bound P hLog j _ htmax).1
  have hDterm := mul_nonneg hD
    (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
  have hExtra := mul_nonneg
    (add_nonneg (add_nonneg (abs_nonneg cPast) (abs_nonneg cBoth))
      (abs_nonneg cZero))
    (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))
  have hpay (c : ℝ) (hc : c ≤ |cPast| + |cBoth| + |cZero|) :
      4 * D * ((j : ℝ) + 1) + c ≤
        (4 * D + |cPast| + |cBoth| + |cZero|) * ((j : ℝ) + 1) := by
    nlinarith only [hc, hExtra]
  have hpayPast := hpay cPast (by
    linarith only [le_abs_self cPast, abs_nonneg cBoth, abs_nonneg cZero])
  have hpayBoth := hpay cBoth (by
    linarith only [le_abs_self cBoth, abs_nonneg cPast, abs_nonneg cZero])
  have hpayZero := hpay cZero (by
    linarith only [le_abs_self cZero, abs_nonneg cPast, abs_nonneg cBoth])
  have hx := legalCoherentWord_append P.sourceWords hleft
  have hy := legalCoherentWord_append W hleft
  have hlength :
      (P.sourceWords.word (complementaryStageScale P j)).length =
        (W.word (complementaryStageScale P j)).length := by
    rw [P.sourceWords.word_length, W.word_length]
  have hp := hPast
    (P.sourceWords.word (complementaryStageScale P j))
    (W.word (complementaryStageScale P j))
    ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    ((W.word r).drop (n * complementaryStageScale P j))
    hlength
  rw [hx, hy, P.sourceWords.word_length] at hp
  have hu := hBoth
    (P.sourceWords.word (complementaryStageScale P j))
    (W.word (complementaryStageScale P j))
    ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    ((W.word r).drop (n * complementaryStageScale P j))
  rw [hx, hy, legalCoherentWord_suffix_length, legalCoherentWord_suffix_length] at hu
  have htcast : ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) =
      (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hleft]
  change legalPairWordComplexity P W (complementaryStageScale P j) ≤
    legalPairWordComplexity P W r +
      2 * Real.logb 2 (((n * complementaryStageScale P j : ℕ) : ℝ) + 1) +
      cPast at hp
  change legalPairWordComplexity P W r ≤
    legalPairWordComplexity P W (complementaryStageScale P j) +
      ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
      ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
      2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
      2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
      cBoth at hu
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp, hcutLog, hDterm, hpayPast]
  · linarith only [hu, htLog, hpayBoth, htcast]
  · intro hswitch
    have hz := legalStageBlock_zero P W hW j hswitch
    have hpartial := legalPartialBlock P W hright
    rw [hz, List.take_replicate, min_eq_left ht] at hpartial
    have hyzero :
        W.word (complementaryStageScale P j) ++
          List.replicate
            ((P.sourceWords.word r).drop (n * complementaryStageScale P j)).length
            false =
          W.word r := by
      rw [legalCoherentWord_suffix_length, ← hpartial]
      exact hy
    have hzAt := hZero
      (P.sourceWords.word (complementaryStageScale P j))
      (W.word (complementaryStageScale P j))
      ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    rw [hx, hyzero, legalCoherentWord_suffix_length] at hzAt
    change legalPairWordComplexity P W r ≤
      legalPairWordComplexity P W (complementaryStageScale P j) +
        ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
        2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
        cZero at hzAt
    linarith only [hzAt, htLog, hDterm, hpayZero, htcast]

/-- **Lemma 11, word form, for every legal family.** All intermediate pair-prefix complexities
lie in one quadratic stage band. -/
theorem legalPairWord_complexity_band (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      ((n : ℝ) - P.ratio * (n : ℝ)) * (r : ℝ) -
          C * ((j : ℝ) + 1) ^ 2 ≤ legalPairWordComplexity P W r ∧
        legalPairWordComplexity P W r ≤
          ((n : ℝ) + 2 * P.ratio * (n : ℝ)) * (r : ℝ) +
            C * ((j : ℝ) + 1) ^ 2 := by
  obtain ⟨E, hE, hLower⟩ := legalRandomBlock_pair_increment P W hW
  obtain ⟨F, hF, hOther⟩ := legalPairWord_upper_increments P W hW
  apply complementaryScale_complexity_band_of_increments P.ratio
    P.ratio_pos P.ratio_lt_one (n : ℝ) (Nat.cast_nonneg n)
    (legalPairWordComplexity P W) (E + F) (add_nonneg hE hF)
  · intro j r hleft hright hswitch
    obtain ⟨hp, _, hz⟩ := hOther j r hleft hright
    have hswitchNat : complementaryStageThreshold P j <
        complementaryStageJointComplexity P j (legalStageWord P W j) := by
      have hStage : legalPairWordComplexity P W (complementaryScale P.ratio j) =
          (complementaryStageJointComplexity P j (legalStageWord P W j) : ℝ) :=
        legalPairWordComplexity_stage P W j
      rw [hStage] at hswitch
      change n * complementaryScale P.ratio j <
        complementaryStageJointComplexity P j (legalStageWord P W j)
      exact_mod_cast hswitch
    have hzero := hz hswitchNat
    have hExtra := mul_nonneg hE
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    dsimp only [complementaryStageScale] at hp hzero
    constructor <;> linarith only [hp, hzero, hExtra]
  · intro j r hleft hright hswitch
    obtain ⟨_, hu, _⟩ := hOther j r hleft hright
    have hswitchNat :
        complementaryStageJointComplexity P j (legalStageWord P W j) ≤
          complementaryStageThreshold P j := by
      have hStage : legalPairWordComplexity P W (complementaryScale P.ratio j) =
          (complementaryStageJointComplexity P j (legalStageWord P W j) : ℝ) :=
        legalPairWordComplexity_stage P W j
      rw [hStage] at hswitch
      change complementaryStageJointComplexity P j
        (legalStageWord P W j) ≤ n * complementaryScale P.ratio j
      exact_mod_cast hswitch
    have ht : n * (r - complementaryStageScale P j) ≤
        complementaryBlockBitLength P j :=
      Nat.mul_le_mul_left n (Nat.sub_le_sub_right hright _)
    have hx :
        P.sourceWords.word (complementaryStageScale P j) ++
            (P.sourceWords.word r).drop (n * complementaryStageScale P j) =
          P.sourceWords.word r :=
      legalCoherentWord_append P.sourceWords hleft
    have hy :
        W.word (complementaryStageScale P j) ++
            (W.word r).drop (n * complementaryStageScale P j) = W.word r :=
      legalCoherentWord_append W hleft
    rw [legalPartialBlock P W hright] at hy
    have hl := hLower j (n * (r - complementaryStageScale P j))
      ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
      ht hswitchNat
    rw [complementarySourceStageWord, hx] at hl
    change _ ≤ (oracleComplexity P.baseOracle (pairCode (P.sourceWords.word r)
      (W.word (complementaryStageScale P j) ++ (legalStageBlock P W j).take
        (n * (r - complementaryStageScale P j)))) : ℝ) + _ at hl
    rw [hy, ← legalPairWordComplexity_stage P W j] at hl
    change legalPairWordComplexity P W (complementaryStageScale P j) +
        ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) ≤
      legalPairWordComplexity P W r + E * ((j : ℝ) + 1) at hl
    have htcast : ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) =
        (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (show complementaryStageScale P j ≤ r from hleft)]
    have hExtraE := mul_nonneg hE
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    have hExtraF := mul_nonneg hF
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    dsimp only [complementaryStageScale] at hl hu htcast
    constructor <;> linarith only [hl, hu, htcast, hExtraE, hExtraF]

/-- **Lemma 11, precision form, for every legal family.** -/
theorem legalPair_precisionComplexity_band (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      ((n : ℝ) - P.ratio * (n : ℝ)) * (r : ℝ) - C * ((j : ℝ) + 1) ^ 2 ≤
          (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
            (euclideanAppend (complementarySourcePoint P)
              (coherentInterleavedPoint P.positive W)) (dyadicRadius r) : ℝ) ∧
        (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P)
            (coherentInterleavedPoint P.positive W)) (dyadicRadius r) : ℝ) ≤
          ((n : ℝ) + 2 * P.ratio * (n : ℝ)) * (r : ℝ) +
            C * ((j : ℝ) + 1) ^ 2 := by
  obtain ⟨Cword, hCword, hWord⟩ := legalPairWord_complexity_band P W hW
  obtain ⟨Cpoint, hCpoint, hPoint⟩ :=
    coherentInterleavedPair_precisionComplexity_equiv n P.positive P.baseOracle
  obtain ⟨D, hD, hLog⟩ := complementaryScale_word_log_bound n P.ratio P.ratio_pos
  refine ⟨Cword + Cpoint * (D + 1), by positivity, ?_⟩
  intro j r hleft hright
  have hrmax : r ≤ n * complementaryStageScale P (j + 1) := by
    calc
      r ≤ complementaryStageScale P (j + 1) := hright
      _ = 1 * complementaryStageScale P (j + 1) := (one_mul _).symm
      _ ≤ n * complementaryStageScale P (j + 1) :=
        Nat.mul_le_mul_right _ P.positive
  have hlog := (complementaryStage_log_bound P hLog j r hrmax).2
  have hscaled := mul_le_mul_of_nonneg_left hlog hCpoint
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlinear :
      Cpoint * Real.logb 2 ((r : ℝ) + 2) + Cpoint ≤
        Cpoint * (D + 1) * ((j : ℝ) + 1) := by
    have hextra := mul_nonneg hCpoint hj
    nlinarith only [hscaled, hextra]
  have hsquare : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by
    nlinarith only [sq_nonneg (j : ℝ), hj]
  have hbudget := mul_le_mul_of_nonneg_left hsquare
    (mul_nonneg hCpoint (by linarith only [hD] : 0 ≤ D + 1))
  have hcost := hlinear.trans hbudget
  have hCompare := hPoint P.sourceWords W r
  have hBand := hWord j r hleft hright
  dsimp only [legalPairWordComplexity] at hBand
  dsimp only [complementarySourcePoint]
  constructor <;> linarith only [hBand.1, hBand.2, hCompare.1, hCompare.2, hcost]

/-- **Lemma 11 for every legal family.** The pair `(x, y)` has lower point dimension at least
`n - δ n` and upper point dimension at most `n + 2 δ n` at the base oracle. -/
theorem legalPair_pointDimensions (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ENNReal.ofReal ((n : ℝ) - P.ratio * (n : ℝ)) ≤
        (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P)
            (coherentInterleavedPoint P.positive W))).1 ∧
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P)
          (coherentInterleavedPoint P.positive W))).2 ≤
        ENNReal.ofReal ((n : ℝ) + 2 * P.ratio * (n : ℝ)) := by
  set z := euclideanAppend (complementarySourcePoint P) (coherentInterleavedPoint P.positive W)
  obtain ⟨C, hC, hband⟩ := legalPair_precisionComplexity_band P W hW
  have hlimits := complementaryScale_rate_bounds_of_quadratic_band
    P.ratio P.ratio_pos (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle z
        (dyadicRadius r) : ℝ))
    ((n : ℝ) - P.ratio * (n : ℝ)) ((n : ℝ) + 2 * P.ratio * (n : ℝ)) C hC hband
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity
        (euclideanPresentation (n + n)) P.baseOracle z (dyadicRadius r)) =ᶠ[atTop]
      (fun r : ℕ => ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle z
          (dyadicRadius r) : ℝ) / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div _ _ _ r hr
  have hloweq := dimension_along_scales (euclideanPresentation (n + n)) P.baseOracle z
    dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  have hupeq := dimension_along_scales_upper (euclideanPresentation (n + n)) P.baseOracle z
    dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  constructor
  · rw [hloweq, Filter.liminf_congr hdyadic]
    exact hlimits.1
  · rw [hupeq, Filter.limsup_congr hdyadic]
    exact hlimits.2

/-- **N. Lutz, Lemmas 11 and 12 at printed strength, for one point.** For the complementary
construction there is a legal family `W` (every random block fully incompressible relative to
the joined oracle, as in the paper) whose point `y` satisfies Lemma 11,
`n - δ n ≤ d^A(x, y) ≤ D^A(x, y) ≤ n + 2 δ n`, and the printed sharp form of Lemma 12,
`K_r(y) ≤ K_r^A(y | x) + O(log r)`. -/
theorem exists_complementaryLegalPoint_lemmas11_12 (P : ComplementaryBlockParameters n) :
    ∃ W : CoherentInterleavedWords n,
      ComplementaryLegalWords P W ∧
      (ENNReal.ofReal ((n : ℝ) - P.ratio * (n : ℝ)) ≤
          (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
            (euclideanAppend (complementarySourcePoint P)
              (coherentInterleavedPoint P.positive W))).1 ∧
        (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P)
            (coherentInterleavedPoint P.positive W))).2 ≤
          ENNReal.ofReal ((n : ℝ) + 2 * P.ratio * (n : ℝ))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
          (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (coherentInterleavedPoint P.positive W)
          (complementarySourcePoint P) r r : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨W, hW, -, -, hret⟩ := exists_complementaryLegalWords_logarithmicRetention P
  exact ⟨W, hW, legalPair_pointDimensions P W hW, hret⟩

end

end Kolmogorov.PointToSet
