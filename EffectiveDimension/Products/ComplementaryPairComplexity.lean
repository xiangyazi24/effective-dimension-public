/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryPairEstimates
import EffectiveDimension.Products.ComplementaryCanonicality

/-!
# Pair complexity of the complementary point

A finite-word induction controls every precision between consecutive
geometric boundaries. The same constant pays the initial discrepancy,
the floor errors, and all coding costs. Finite adjacent-cell advice
transfers the band to Euclidean precision complexity. Uniform sublinearity
of the quadratic stage error yields the lower and upper dimension bounds.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, Lemma 11 and invariant (32).
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

/-- The base-oracle complexity of the two finite coordinate prefixes
at an arbitrary precision. N. Lutz, Section 6, Lemma 11. -/
noncomputable def complementaryPairWordComplexity {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) : ℝ :=
  (oracleComplexity P.baseOracle
    (pairCode (P.sourceWords.word r)
      ((complementaryCoherentWords P).word r)) : ℝ)

private theorem complementaryPairWordComplexity_stage {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    complementaryPairWordComplexity P (complementaryStageScale P j) =
      (complementaryStageJointComplexity P j (complementaryStageWord P j) : ℝ) := by
  simp only [complementaryPairWordComplexity, complementaryCoherentWords_stage,
    complementaryStageJointComplexity, complementarySourceStageWord]

private theorem coherentWord_append {n : ℕ}
    (W : CoherentInterleavedWords n) {s r : ℕ} (hsr : s ≤ r) :
    W.word s ++ (W.word r).drop (n * s) = W.word r := by
  have h := List.prefix_iff_eq_take.mp (W.word_isPrefix hsr)
  rw [W.word_length] at h
  rw [h]
  exact List.take_append_drop _ _

private theorem coherentWord_suffix_length {n : ℕ}
    (W : CoherentInterleavedWords n) (s r : ℕ) :
    ((W.word r).drop (n * s)).length = n * (r - s) := by
  simp only [List.length_drop, W.word_length, Nat.mul_sub_left_distrib]

private theorem complementaryWord_partial_block {n : ℕ}
    (P : ComplementaryBlockParameters n) {j r : ℕ}
    (hr : r ≤ complementaryStageScale P (j + 1)) :
    ((complementaryCoherentWords P).word r).drop
        (n * complementaryStageScale P j) =
      (complementaryStageBlock P j).take
        (n * (r - complementaryStageScale P j)) := by
  have h := List.prefix_iff_eq_take.mp
    ((complementaryCoherentWords P).word_isPrefix hr)
  rw [(complementaryCoherentWords P).word_length] at h
  rw [h, List.drop_take, complementaryCoherentWords_stageSlice,
    Nat.mul_sub_left_distrib]

theorem complementaryStage_log_bound {n : ℕ}
    (P : ComplementaryBlockParameters n) {D : ℝ}
    (hD : ∀ j : ℕ,
      Real.logb 2 (((n * complementaryScale P.ratio (j + 1) : ℕ) : ℝ) + 2) ≤
        D * ((j : ℝ) + 1))
    (j q : ℕ) (hq : q ≤ n * complementaryStageScale P (j + 1)) :
    Real.logb 2 ((q : ℝ) + 1) ≤ D * ((j : ℝ) + 1) ∧
      Real.logb 2 ((q : ℝ) + 2) ≤ D * ((j : ℝ) + 1) := by
  have hqReal : (q : ℝ) ≤
      ((n * complementaryStageScale P (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hq
  have hStageLog :
      Real.logb 2 (((n * complementaryStageScale P (j + 1) : ℕ) : ℝ) + 2) ≤
        D * ((j : ℝ) + 1) := hD j
  refine ⟨le_trans ?_ hStageLog, le_trans ?_ hStageLog⟩
  · exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) (by linarith only [hqReal])
  · exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) (by linarith only [hqReal])

private theorem complementaryRandomBlock_pair_increment
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (j t : ℕ) (a : BitString),
      t ≤ complementaryBlockBitLength P j →
      complementaryStageJointComplexity P j (complementaryStageWord P j) ≤
        complementaryStageThreshold P j →
      IsComplementaryIncompressibleBlock P (complementaryStageWord P j)
        (complementaryBlockBitLength P j) (complementaryStageBlock P j) →
      (complementaryStageJointComplexity P j
          (complementaryStageWord P j) : ℝ) + (t : ℝ) ≤
        (oracleComplexity P.baseOracle
          (pairCode (complementarySourceStageWord P j ++ a)
            (complementaryStageWord P j ++
              (complementaryStageBlock P j).take t)) : ℝ) +
          E * ((j : ℝ) + 1) := by
  obtain ⟨S, hS, hSim⟩ :=
    joinedOracle_conditional_interleavedSimulation_of_expansion
      n P.positive P.baseOracle P.sourceWords
  obtain ⟨c, hAppend⟩ := oracle_pair_append_lower P.baseOracle
  obtain ⟨D, hD, hLogStage⟩ :=
    complementaryScale_word_log_bound n P.ratio P.ratio_pos
  have hI := complementaryIncompressibilityConstant_nonneg P
  refine ⟨(4 + S + complementaryIncompressibilityConstant P) * D +
      |S + complementaryIncompressibilityConstant P + c|,
    by positivity, ?_⟩
  intro j t a ht hSwitch hRandom
  have hscale : complementaryStageScale P j ≤
      complementaryStageScale P (j + 1) :=
    complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
  have hcut := Nat.mul_le_mul_left n hscale
  have hJ : complementaryStageJointComplexity P j
      (complementaryStageWord P j) ≤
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
        (complementaryStageWord P j).length := by
    rw [P.sourceWords.word_length, complementaryStageWord_length]
  have hLower := hAppend
    (P.sourceWords.word (complementaryStageScale P j))
    (complementaryStageWord P j) a
    ((complementaryStageBlock P j).take t) hlength
  rw [P.sourceWords.word_length] at hLower
  have hSimAt := hSim (complementaryStageScale P j)
    ((complementaryStageBlock P j).take t) (complementaryStageWord P j)
  have hPrefix := hRandom.2.2 t ht
  have hConst := le_abs_self (S + complementaryIncompressibilityConstant P + c)
  have hExtra := mul_nonneg
    (abs_nonneg (S + complementaryIncompressibilityConstant P + c))
    (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))
  dsimp only [complementaryStageJointComplexity, complementarySourceStageWord] at hJLog ⊢
  change (t : ℝ) - complementaryIncompressibilityConstant P *
      Real.logb 2 ((complementaryBlockBitLength P j : ℝ) + 2) -
      complementaryIncompressibilityConstant P ≤
    (oraclePrefixComplexityNat
      (oracleJoin P.baseOracle
        (euclideanPointOracle n (coherentInterleavedPoint P.positive P.sourceWords)))
      ((complementaryStageBlock P j).take t) (complementaryStageWord P j) : ℝ)
    at hPrefix
  linarith only [hLower, hSimAt, hPrefix, hJLog, hCutLog,
    hSourceScaled, hBlockScaled, hConst, hExtra]

private theorem complementaryPairWord_upper_increments {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      (complementaryPairWordComplexity P (complementaryStageScale P j) -
          E * ((j : ℝ) + 1) ≤ complementaryPairWordComplexity P r) ∧
      (complementaryPairWordComplexity P r ≤
        complementaryPairWordComplexity P (complementaryStageScale P j) +
          2 * (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) +
          E * ((j : ℝ) + 1)) ∧
      (complementaryStageUsesZero P j →
        complementaryPairWordComplexity P r ≤
          complementaryPairWordComplexity P (complementaryStageScale P j) +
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
  have hx := coherentWord_append P.sourceWords hleft
  have hy := coherentWord_append (complementaryCoherentWords P) hleft
  have hlength :
      (P.sourceWords.word (complementaryStageScale P j)).length =
        ((complementaryCoherentWords P).word (complementaryStageScale P j)).length := by
    rw [P.sourceWords.word_length, (complementaryCoherentWords P).word_length]
  have hp := hPast
    (P.sourceWords.word (complementaryStageScale P j))
    ((complementaryCoherentWords P).word (complementaryStageScale P j))
    ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    (((complementaryCoherentWords P).word r).drop (n * complementaryStageScale P j))
    hlength
  rw [hx, hy, P.sourceWords.word_length] at hp
  have hu := hBoth
    (P.sourceWords.word (complementaryStageScale P j))
    ((complementaryCoherentWords P).word (complementaryStageScale P j))
    ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    (((complementaryCoherentWords P).word r).drop (n * complementaryStageScale P j))
  rw [hx, hy, coherentWord_suffix_length, coherentWord_suffix_length] at hu
  have htcast : ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) =
      (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hleft]
  change complementaryPairWordComplexity P (complementaryStageScale P j) ≤
    complementaryPairWordComplexity P r +
      2 * Real.logb 2 (((n * complementaryStageScale P j : ℕ) : ℝ) + 1) +
      cPast at hp
  change complementaryPairWordComplexity P r ≤
    complementaryPairWordComplexity P (complementaryStageScale P j) +
      ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
      ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
      2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
      2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
      cBoth at hu
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp, hcutLog, hDterm, hpayPast]
  · linarith only [hu, htLog, hpayBoth, htcast]
  · intro hswitch
    have hz : complementaryStageBlock P j =
        List.replicate (complementaryBlockBitLength P j) false := by
      rcases (complementaryStage_description P j).alternatives with hz | hr
      · exact hz.2
      · change complementaryStageThreshold P j <
          complementaryStageJointComplexity P j (complementaryStageWord P j) at hswitch
        omega
    have hpartial := complementaryWord_partial_block P hright
    rw [hz, List.take_replicate, min_eq_left ht] at hpartial
    have hyzero :
        (complementaryCoherentWords P).word (complementaryStageScale P j) ++
          List.replicate
            ((P.sourceWords.word r).drop (n * complementaryStageScale P j)).length
            false =
          (complementaryCoherentWords P).word r := by
      rw [coherentWord_suffix_length, ← hpartial]
      exact hy
    have hzAt := hZero
      (P.sourceWords.word (complementaryStageScale P j))
      ((complementaryCoherentWords P).word (complementaryStageScale P j))
      ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
    rw [hx, hyzero, coherentWord_suffix_length] at hzAt
    change complementaryPairWordComplexity P r ≤
      complementaryPairWordComplexity P (complementaryStageScale P j) +
        ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) +
        2 * Real.logb 2 (((n * (r - complementaryStageScale P j) : ℕ) : ℝ) + 1) +
        cZero at hzAt
    linarith only [hzAt, htLog, hDterm, hpayZero, htcast]

theorem complementaryScale_complexity_band_of_increments
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (d : ℝ) (hd : 0 ≤ d) (J : ℕ → ℝ)
    (e : ℝ) (he : 0 ≤ e)
    (hzero : ∀ j r : ℕ,
      complementaryScale δ j ≤ r →
      r ≤ complementaryScale δ (j + 1) →
      d * (complementaryScale δ j : ℝ) < J (complementaryScale δ j) →
      J (complementaryScale δ j) - e * ((j : ℝ) + 1) ≤ J r ∧
        J r ≤ J (complementaryScale δ j) +
          d * ((r : ℝ) - (complementaryScale δ j : ℝ)) + e * ((j : ℝ) + 1))
    (hrandom : ∀ j r : ℕ,
      complementaryScale δ j ≤ r →
      r ≤ complementaryScale δ (j + 1) →
      J (complementaryScale δ j) ≤ d * (complementaryScale δ j : ℝ) →
      J (complementaryScale δ j) +
          d * ((r : ℝ) - (complementaryScale δ j : ℝ)) -
          e * ((j : ℝ) + 1) ≤ J r ∧
        J r ≤ J (complementaryScale δ j) +
          2 * d * ((r : ℝ) - (complementaryScale δ j : ℝ)) +
          e * ((j : ℝ) + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      complementaryScale δ j ≤ r →
      r ≤ complementaryScale δ (j + 1) →
      (d - δ * d) * (r : ℝ) - C * ((j : ℝ) + 1) ^ 2 ≤ J r ∧
        J r ≤ (d + 2 * δ * d) * (r : ℝ) + C * ((j : ℝ) + 1) ^ 2 := by
  let D : ℝ := |J 1| + 5 * d + e + 1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDcoeff : e + 4 * d ≤ D := by
    dsimp only [D]
    linarith only [abs_nonneg (J 1), hd]
  have hDinitial : |J 1| + d ≤ D := by
    dsimp only [D]
    linarith only [hd, he]
  have hδd : 0 ≤ δ * d := mul_nonneg hδ.le hd
  have hstep : ∀ j r : ℕ,
      complementaryScale δ j ≤ r →
      r ≤ complementaryScale δ (j + 1) →
      ((d - δ * d) * (complementaryScale δ j : ℝ) -
          D * ((j : ℝ) + 1) ^ 2 ≤ J (complementaryScale δ j) ∧
        J (complementaryScale δ j) ≤
          (d + 2 * δ * d) * (complementaryScale δ j : ℝ) +
            D * ((j : ℝ) + 1) ^ 2) →
      (d - δ * d) * (r : ℝ) - D * ((j : ℝ) + 2) ^ 2 ≤ J r ∧
        J r ≤ (d + 2 * δ * d) * (r : ℝ) + D * ((j : ℝ) + 2) ^ 2 := by
    intro j r hleft hright hprevious
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hleftR : (complementaryScale δ j : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hleft
    have hrightR : (r : ℝ) ≤
        (1 + δ) * (complementaryScale δ j : ℝ) + (1 + δ) := by
      have hcast : (r : ℝ) ≤ (complementaryScale δ (j + 1) : ℝ) := by
        exact_mod_cast hright
      exact hcast.trans (complementaryScale_step_upper δ hδ j)
    have hgap : D * ((j : ℝ) + 1) ^ 2 +
        e * ((j : ℝ) + 1) + 4 * d ≤ D * ((j : ℝ) + 2) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hDcoeff
        (by linarith only [hj] : (0 : ℝ) ≤ (j : ℝ) + 1)
      have hmarg := mul_le_mul_of_nonneg_left
        (by linarith only [hj] : (1 : ℝ) ≤ (j : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ 4 * d)
      have hrest := mul_nonneg hD
        (by linarith only [hj] : (0 : ℝ) ≤ (j : ℝ) + 2)
      have hidentity : D * ((j : ℝ) + 2) ^ 2 =
          D * ((j : ℝ) + 1) ^ 2 +
            D * ((j : ℝ) + 1) + D * ((j : ℝ) + 2) := by ring
      rw [hidentity]
      nlinarith only [hm, hmarg, hrest]
    have hbudget : 0 ≤ D * ((j : ℝ) + 1) ^ 2 := mul_nonneg hD (sq_nonneg _)
    have hgain : 0 ≤ δ * d *
        ((r : ℝ) - (complementaryScale δ j : ℝ)) :=
      mul_nonneg hδd (sub_nonneg.mpr hleftR)
    by_cases hswitch : J (complementaryScale δ j) ≤ d * (complementaryScale δ j : ℝ)
    · obtain ⟨hlower, hupper⟩ := hrandom j r hleft hright hswitch
      have hgrowth := mul_le_mul_of_nonneg_left hrightR
        (by positivity : (0 : ℝ) ≤ 2 * d)
      have hmono := mul_le_mul_of_nonneg_left hleftR
        (by nlinarith only [hd, hδd] : 0 ≤ d + 2 * δ * d)
      have hcost := mul_le_mul_of_nonneg_left hδone.le
        (by positivity : (0 : ℝ) ≤ 2 * d)
      have htarget : d * (complementaryScale δ j : ℝ) +
          2 * d * ((r : ℝ) - (complementaryScale δ j : ℝ)) ≤
          (d + 2 * δ * d) * (r : ℝ) + 4 * d := by
        nlinarith only [hgrowth, hmono, hcost]
      constructor
      · nlinarith only [hprevious.1, hlower, hgain, hgap, hd]
      · nlinarith only [hupper, hswitch, htarget, hgap, hbudget]
    · have hstrict : d * (complementaryScale δ j : ℝ) <
          J (complementaryScale δ j) := lt_of_not_ge hswitch
      obtain ⟨hlower, hupper⟩ := hzero j r hleft hright hstrict
      have hscaled := mul_le_mul_of_nonneg_left hrightR (sub_nonneg.mpr hδone.le)
      have hdiscard : 0 ≤ δ ^ 2 * ((complementaryScale δ j : ℝ) + 1) := by positivity
      have hscalar : (1 - δ) * (r : ℝ) ≤ (complementaryScale δ j : ℝ) + 1 := by
        nlinarith only [hscaled, hdiscard]
      have htarget := mul_le_mul_of_nonneg_left hscalar hd
      constructor
      · nlinarith only [hlower, hstrict, htarget, hgap, hbudget, hd]
      · nlinarith only [hprevious.2, hupper, hgain, hgap, hd]
  have hboundary : ∀ j : ℕ,
      (d - δ * d) * (complementaryScale δ j : ℝ) -
          D * ((j : ℝ) + 1) ^ 2 ≤ J (complementaryScale δ j) ∧
        J (complementaryScale δ j) ≤
          (d + 2 * δ * d) * (complementaryScale δ j : ℝ) +
            D * ((j : ℝ) + 1) ^ 2 := by
    intro j
    induction j with
    | zero =>
        have hfirst : (d - δ * d) - D ≤ J 1 ∧
            J 1 ≤ (d + 2 * δ * d) + D := by
          have hl := neg_abs_le (J 1)
          have hu := le_abs_self (J 1)
          constructor <;> nlinarith only [hl, hu, hDinitial, hδd, hd]
        simpa only [complementaryScale_zero, Nat.cast_zero,
          Nat.cast_one, zero_add, one_pow, mul_one] using hfirst
    | succ j ih =>
        have hnext := hstep j (complementaryScale δ (j + 1))
          (complementaryScale_monotone δ hδ (Nat.le_succ j)) le_rfl ih
        have hcast : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by
          push_cast
          ring
        simpa only [hcast] using hnext
  refine ⟨4 * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro j r hleft hright
  have h := hstep j r hleft hright (hboundary j)
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsquare : ((j : ℝ) + 2) ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 := by
    nlinarith only [sq_nonneg (j : ℝ), hj]
  have hbudget := mul_le_mul_of_nonneg_left hsquare hD
  constructor <;> nlinarith only [h.1, h.2, hbudget]

/-- All intermediate pair-prefix complexities lie in one quadratic
stage band. The random lower estimate uses the selected block's
incompressibility, the random upper estimate uses the weak switch,
the zero lower estimate uses the strict switch, and the zero upper
estimate preserves the preceding upper bound.
N. Lutz, Section 6, Lemma 11 and invariant (32). -/
theorem complementaryPairWord_complexity_band {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      ((n : ℝ) - P.ratio * (n : ℝ)) * (r : ℝ) -
          C * ((j : ℝ) + 1) ^ 2 ≤ complementaryPairWordComplexity P r ∧
        complementaryPairWordComplexity P r ≤
          ((n : ℝ) + 2 * P.ratio * (n : ℝ)) * (r : ℝ) +
            C * ((j : ℝ) + 1) ^ 2 := by
  obtain ⟨E, hE, hLower⟩ := complementaryRandomBlock_pair_increment P
  obtain ⟨F, hF, hOther⟩ := complementaryPairWord_upper_increments P
  apply complementaryScale_complexity_band_of_increments P.ratio
    P.ratio_pos P.ratio_lt_one (n : ℝ) (Nat.cast_nonneg n)
    (complementaryPairWordComplexity P) (E + F) (add_nonneg hE hF)
  · intro j r hleft hright hswitch
    obtain ⟨hp, _, hz⟩ := hOther j r hleft hright
    have hswitchNat : complementaryStageUsesZero P j := by
      change complementaryStageThreshold P j <
        complementaryStageJointComplexity P j (complementaryStageWord P j)
      have hStage :
          complementaryPairWordComplexity P (complementaryScale P.ratio j) =
            (complementaryStageJointComplexity P j
              (complementaryStageWord P j) : ℝ) :=
        complementaryPairWordComplexity_stage P j
      rw [hStage] at hswitch
      change n * complementaryScale P.ratio j <
        complementaryStageJointComplexity P j (complementaryStageWord P j)
      exact_mod_cast hswitch
    have hzero := hz hswitchNat
    have hExtra := mul_nonneg hE
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    dsimp only [complementaryStageScale] at hp hzero
    constructor <;> linarith only [hp, hzero, hExtra]
  · intro j r hleft hright hswitch
    obtain ⟨_, hu, _⟩ := hOther j r hleft hright
    have hswitchNat :
        complementaryStageJointComplexity P j (complementaryStageWord P j) ≤
          complementaryStageThreshold P j := by
      have hStage :
          complementaryPairWordComplexity P (complementaryScale P.ratio j) =
            (complementaryStageJointComplexity P j
              (complementaryStageWord P j) : ℝ) :=
        complementaryPairWordComplexity_stage P j
      rw [hStage] at hswitch
      change complementaryStageJointComplexity P j
        (complementaryStageWord P j) ≤ n * complementaryScale P.ratio j
      exact_mod_cast hswitch
    have hRandom :
        IsComplementaryIncompressibleBlock P (complementaryStageWord P j)
          (complementaryBlockBitLength P j) (complementaryStageBlock P j) := by
      rcases (complementaryStage_description P j).alternatives with hz | hr
      · omega
      · exact hr.2
    have ht : n * (r - complementaryStageScale P j) ≤
        complementaryBlockBitLength P j :=
      Nat.mul_le_mul_left n (Nat.sub_le_sub_right hright _)
    have hx :
        P.sourceWords.word (complementaryStageScale P j) ++
            (P.sourceWords.word r).drop (n * complementaryStageScale P j) =
          P.sourceWords.word r :=
      coherentWord_append P.sourceWords hleft
    have hy :
        (complementaryCoherentWords P).word (complementaryStageScale P j) ++
            ((complementaryCoherentWords P).word r).drop
              (n * complementaryStageScale P j) =
          (complementaryCoherentWords P).word r :=
      coherentWord_append (complementaryCoherentWords P) hleft
    have hStageWord :
        (complementaryCoherentWords P).word
            (complementaryStageScale P j) =
          complementaryStageWord P j :=
      complementaryCoherentWords_stage P j
    have hStageSlice :
        ((complementaryCoherentWords P).word r).drop
            (n * complementaryStageScale P j) =
          (complementaryStageBlock P j).take
            (n * (r - complementaryStageScale P j)) :=
      complementaryWord_partial_block P hright
    rw [hStageWord, hStageSlice] at hy
    have hl := hLower j (n * (r - complementaryStageScale P j))
      ((P.sourceWords.word r).drop (n * complementaryStageScale P j))
      ht hswitchNat hRandom
    rw [complementarySourceStageWord, hx, hy,
      ← complementaryPairWordComplexity_stage P j] at hl
    change complementaryPairWordComplexity P (complementaryStageScale P j) +
        ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) ≤
      complementaryPairWordComplexity P r + E * ((j : ℝ) + 1) at hl
    have htcast : ((n * (r - complementaryStageScale P j) : ℕ) : ℝ) =
        (n : ℝ) * ((r : ℝ) - (complementaryStageScale P j : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (show complementaryStageScale P j ≤ r from hleft)]
    have hExtraE := mul_nonneg hE
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    have hExtraF := mul_nonneg hF
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    dsimp only [complementaryStageScale] at hl hu htcast
    constructor <;> linarith only [hl, hu, htcast, hExtraE, hExtraF]

/-- The dyadic precision complexity of the constructed Euclidean pair
has one quadratic stage-error constant at all intermediate precisions.
N. Lutz, Section 6, Lemma 11 and invariant (32). -/
theorem complementaryPair_precisionComplexity_band {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      complementaryStageScale P j ≤ r →
      r ≤ complementaryStageScale P (j + 1) →
      ((n : ℝ) - P.ratio * (n : ℝ)) * (r : ℝ) - C * ((j : ℝ) + 1) ^ 2 ≤
          (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
            (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
            (dyadicRadius r) : ℝ) ∧
        (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
          (dyadicRadius r) : ℝ) ≤
          ((n : ℝ) + 2 * P.ratio * (n : ℝ)) * (r : ℝ) +
            C * ((j : ℝ) + 1) ^ 2 := by
  obtain ⟨Cword, hCword, hWord⟩ := complementaryPairWord_complexity_band P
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
  have hCompare := hPoint P.sourceWords (complementaryCoherentWords P) r
  have hBand := hWord j r hleft hright
  dsimp only [complementaryPairWordComplexity] at hBand
  dsimp only [complementarySourcePoint, complementaryPoint]
  constructor <;> linarith only [hBand.1, hBand.2, hCompare.1, hCompare.2, hcost]

theorem complementaryScale_rate_bounds_of_quadratic_band
    (δ : ℝ) (hδ : 0 < δ) (K : ℕ → ℝ) (a b C : ℝ) (hC : 0 ≤ C)
    (hband : ∀ j r : ℕ,
      complementaryScale δ j ≤ r →
      r ≤ complementaryScale δ (j + 1) →
      a * (r : ℝ) - C * ((j : ℝ) + 1) ^ 2 ≤ K r ∧
        K r ≤ b * (r : ℝ) + C * ((j : ℝ) + 1) ^ 2) :
    ENNReal.ofReal a ≤
        liminf (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop ∧
      limsup (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop ≤
        ENNReal.ofReal b := by
  have hevent : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      a - ε ≤ K r / (r : ℝ) ∧ K r / (r : ℝ) ≤ b + ε := by
    intro ε hε
    have hCpos : 0 < C + 1 := by linarith only [hC]
    obtain ⟨R, hR⟩ := complementaryScale_quadratic_uniform_sublinear
      δ hδ (ε / (C + 1)) (div_pos hε hCpos)
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hrR : R ≤ r := (le_max_left R 1).trans hr
    have hrone : 1 ≤ r := (le_max_right R 1).trans hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hrone)
    obtain ⟨j, hjleft, hjright⟩ :=
      complementaryScale_interval_cover_positive δ hδ r hrone
    have hsq : ((j : ℝ) + 1) ^ 2 ≤ (ε / (C + 1)) * (r : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hR r j hrR hjleft
    have hscaled := mul_le_mul_of_nonneg_left hsq hCpos.le
    have hcancel : (C + 1) * ((ε / (C + 1)) * (r : ℝ)) =
        ε * (r : ℝ) := by
      field_simp [ne_of_gt hCpos]
    rw [hcancel] at hscaled
    have hcharge : C * ((j : ℝ) + 1) ^ 2 ≤ ε * (r : ℝ) := by
      nlinarith only [hscaled, sq_nonneg ((j : ℝ) + 1)]
    obtain ⟨hlower, hupper⟩ := hband j r hjleft hjright.le
    constructor
    · apply (le_div_iff₀ hrpos).2
      nlinarith only [hlower, hcharge]
    · apply (div_le_iff₀ hrpos).2
      nlinarith only [hupper, hcharge]
  have hlower : ∀ k : ℕ,
      ENNReal.ofReal (a - 1 / ((k : ℝ) + 1)) ≤
        liminf (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop := by
    intro k
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hevent (1 / ((k : ℝ) + 1)) (by positivity)] with r hr
    exact ENNReal.ofReal_le_ofReal hr.1
  have hupper : ∀ k : ℕ,
      limsup (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop ≤
        ENNReal.ofReal (b + 1 / ((k : ℝ) + 1)) := by
    intro k
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [hevent (1 / ((k : ℝ) + 1)) (by positivity)] with r hr
    exact ENNReal.ofReal_le_ofReal hr.2
  have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1))
      atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlowReal : Tendsto (fun k : ℕ => a - 1 / ((k : ℝ) + 1))
      atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hinv
  have hupReal : Tendsto (fun k : ℕ => b + 1 / ((k : ℝ) + 1))
      atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add hinv
  exact ⟨le_of_tendsto' (ENNReal.tendsto_ofReal hlowReal) hlower,
    ge_of_tendsto' (ENNReal.tendsto_ofReal hupReal) hupper⟩

/-- The constructed pair has lower point dimension at least
n - δ n and upper point dimension at most n + 2 δ n, at the base
oracle. Every positive dyadic precision enters the limiting argument.
N. Lutz, Section 6, Lemma 11. -/
theorem complementaryPair_pointDimensions {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ENNReal.ofReal ((n : ℝ) - P.ratio * (n : ℝ)) ≤
        (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).1 ∧
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).2 ≤
        ENNReal.ofReal ((n : ℝ) + 2 * P.ratio * (n : ℝ)) := by
  obtain ⟨C, hC, hband⟩ := complementaryPair_precisionComplexity_band P
  have hlimits := complementaryScale_rate_bounds_of_quadratic_band
    P.ratio P.ratio_pos (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
        (dyadicRadius r) : ℝ))
    ((n : ℝ) - P.ratio * (n : ℝ)) ((n : ℝ) + 2 * P.ratio * (n : ℝ)) C hC hband
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity
        (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
        (dyadicRadius r)) =ᶠ[atTop]
      (fun r : ℕ => ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
          (dyadicRadius r) : ℝ) / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div _ _ _ r hr
  have hloweq := dimension_along_scales (euclideanPresentation (n + n)) P.baseOracle
    (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
    dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  have hupeq := dimension_along_scales_upper (euclideanPresentation (n + n)) P.baseOracle
    (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
    dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div
  constructor
  · rw [hloweq, Filter.liminf_congr hdyadic]
    exact hlimits.1
  · rw [hupeq, Filter.limsup_congr hdyadic]
    exact hlimits.2

/-- In real-valued notation the constructed pair satisfies
n - δ n ≤ d ≤ D ≤ n + 2 δ n; both point dimensions are finite.
N. Lutz, Section 6, Lemma 11. -/
theorem complementaryPair_pointDimensions_toReal {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ((n : ℝ) - P.ratio * (n : ℝ)) ≤
        (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).1.toReal ∧
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).1.toReal ≤
        (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
          (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).2.toReal ∧
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).2.toReal ≤
        (n : ℝ) + 2 * P.ratio * (n : ℝ) := by
  obtain ⟨hlower, hupper⟩ := complementaryPair_pointDimensions P
  have horder :
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).1 ≤
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))).2 := by
    change liminf (normalizedPrecisionComplexity (euclideanPresentation (n + n))
        P.baseOracle (euclideanAppend (complementarySourcePoint P) (complementaryPoint P)))
        (𝓝[>] (0 : ℝ)) ≤
      limsup (normalizedPrecisionComplexity (euclideanPresentation (n + n))
        P.baseOracle (euclideanAppend (complementarySourcePoint P) (complementaryPoint P)))
        (𝓝[>] (0 : ℝ))
    exact liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hfiniteUpper := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hfiniteLower := ne_top_of_le_ne_top hfiniteUpper horder
  have ha : 0 ≤ (n : ℝ) - P.ratio * (n : ℝ) := by
    have h := mul_nonneg (sub_nonneg.mpr P.ratio_lt_one.le)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
    nlinarith only [h]
  have hb : 0 ≤ (n : ℝ) + 2 * P.ratio * (n : ℝ) := by
    have hratio := P.ratio_pos
    positivity
  refine ⟨?_, ENNReal.toReal_mono hfiniteUpper horder, ?_⟩
  · simpa only [ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono hfiniteLower hlower
  · simpa only [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper

end Kolmogorov.PointToSet
