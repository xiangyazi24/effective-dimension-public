/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullLogDeficientFiller
import EffectiveDimension.Spectrum.StullZeroRunUpper
import EffectiveDimension.Spectrum.StullCopyRuleCounterexample
import EffectiveDimension.Spectrum.LowDimensionUpper

/-!
# Logarithmic filler deficiency at widely separated scales

Stull, arXiv:2102.00134v3, Lemma 11(2). The logarithmic deficiency
hypothesis alone does not support an error logarithmic in the preceding
copy endpoint. The zero runs can be placed independently of the actual
first-hitting schedule.
-/

namespace Kolmogorov.PointToSet

open Filter Set
open scoped ENNReal

private theorem square_le_two_pow (n : ℕ) (hn : 4 ≤ n) :
    n ^ 2 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ (2 : ℕ)]
    have hs : ((4 + k) + 1) ^ 2 ≤ 2 * (4 + k) ^ 2 := by nlinarith
    omega

private theorem half_rate_run (H N : ℕ) (hH : 64 ≤ H) (hN : 2 ^ H ≤ N) :
    ∃ k L p r : ℕ,
      L = 2 ^ k ∧ p = epochStart k ∧ r = p + 16 * L ∧
      H ≤ p ∧ 2 * r ≤ N ∧ r ≤ epochStart (k + 1) ∧
      H < 4 * L + 2 ∧ 2 ≤ L ∧
      Real.logb 2 ((p : ℝ) + 2) ≤ (L : ℝ) + 1 := by
  let k := Nat.log 2 (H / 2)
  let L := 2 ^ k
  let p := epochStart k
  let r := p + 16 * L
  have hLlow : L ≤ H / 2 := Nat.pow_log_le_self 2 (by omega)
  have hLhigh : H / 2 < 2 * L := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (H / 2)
    simpa only [k, L, pow_succ, mul_comm] using hh
  have hHlow : 2 * L ≤ H := by omega
  have hHhigh : H < 4 * L + 2 := by omega
  have hL : 16 ≤ L := by omega
  have hp : p = 2 ^ L := rfl
  have hsq : L ^ 2 ≤ p := by rw [hp]; exact square_le_two_pow L (by omega)
  have hHp : H ≤ p := by
    have hh : 4 * L + 2 ≤ L ^ 2 := by nlinarith
    omega
  have h16 : 16 * L ≤ p := by
    have hh : 16 * L ≤ L ^ 2 := by nlinarith
    omega
  have hrp : r ≤ 2 * p := by dsimp [r]; omega
  have hrN : 2 * r ≤ N := by
    have hpow : 2 ^ (L + 2) ≤ 2 ^ H :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have heq : 2 ^ (L + 2) = 4 * p := by rw [hp, pow_add]; norm_num; ring
    omega
  have hrEpoch : r ≤ epochStart (k + 1) := by
    rw [epochStart_succ]
    change r ≤ p ^ 2
    have hp2 : 2 * p ≤ p ^ 2 := by nlinarith
    exact hrp.trans hp2
  have hp2 : (p : ℝ) + 2 ≤ (2 : ℝ) ^ (L + 1) := by
    have hcast : (p : ℝ) = (2 : ℝ) ^ L := by exact_mod_cast hp
    rw [pow_succ, ← hcast]
    have hpos : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
    (by positivity : 0 < (p : ℝ) + 2) hp2
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ)),
    mul_one, Nat.cast_add, Nat.cast_one] at hlog
  exact ⟨k, L, p, r, rfl, rfl, rfl, hHp, hrN, hrEpoch, hHhigh, by omega, hlog⟩

/-- Stull (2022), Lemma 11(2): the displayed logarithmic-deficiency
condition on the filler is insufficient, independently of how digits
in copy blocks are chosen. Only the fresh-digit rule is used. The
filler is chosen before the stream, stage threshold and error constant. -/
theorem stull2102_lemma11_log_deficiency_fresh_stream_false
    (B : Set ℕ) (h : ℕ → ℕ)
    (hmono : StrictMono h) (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) :
    ∃ y : RealPoint, IsRelativePrefixRandom B y ∧
      ∀ (J₀ : ℕ) (w : ℕ → Bool),
        (∀ j n : ℕ, J₀ ≤ j → h j ≤ n → n + 1 ≤ slopeCopyCut (1 / 2) h (j + 1) →
          w n = signedBinaryBit (y 0) n) →
        HasCanonicalBinaryExpansion w ∧
        ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, J₀ ≤ j →
          h j ≤ r → r ≤ slopeCopyCut (1 / 2) h (j + 1) →
          (slopeCopyCut (1 / 2) h j : ℝ) + (r : ℝ) - (h j : ℝ) -
            C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
            (precisionComplexityNat (euclideanPresentation 1) B
              (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) := by
  obtain ⟨y, hy, hzeros⟩ := exists_stullLogDeficientFiller B 16
  obtain ⟨D, hD, hupper⟩ := stullZeroRun_precision_upper B
  refine ⟨y, hy, fun J₀ w hfresh => ?_⟩
  have hw : HasCanonicalBinaryExpansion w := by
    intro N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hmono.tendsto_atTop.eventually (eventually_ge_atTop (max 64 N)))
    let j := max J₀ K
    have hj : J₀ ≤ j := le_max_left _ _
    have hH := hK j (le_max_right _ _)
    obtain ⟨k, L, p, r, hL, hp, hr, hHp, hrN, hrEpoch, _, hL2, _⟩ :=
      half_rate_run (h j) (h (j + 1)) (le_trans (le_max_left _ _) hH) (hgrowth j)
    have hcut : r ≤ slopeCopyCut (1 / 2) h (j + 1) := by
      unfold slopeCopyCut
      apply Nat.le_floor
      have hc : (2 : ℝ) * r ≤ (h (j + 1) : ℝ) := by exact_mod_cast hrN
      linarith
    refine ⟨p, (le_trans (le_max_right _ _) hH).trans hHp, ?_⟩
    rw [hfresh j p hj hHp (by omega)]
    apply hzeros k p (by omega)
    · rw [← hL]; omega
    · omega
  refine ⟨hw, ?_⟩
  rintro ⟨C, hC, hlower⟩
  have hlimit := sparse_dimension_scales_log_ratio h hmono (2 * C + D + 2)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (hlimit.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hmono.tendsto_atTop.eventually (eventually_ge_atTop 64))
  let j := max J₀ (max J K)
  have hj : J₀ ≤ j := le_max_left _ _
  have hjJ : J ≤ j := (le_max_left J K).trans (le_max_right _ _)
  have hjK : K ≤ j := (le_max_right J K).trans (le_max_right _ _)
  have hH : 64 ≤ h j := hK j hjK
  obtain ⟨k, L, p, r, hL, hp, hr, hHp, hrN, hrEpoch, hHhigh, hL2, hlog⟩ :=
    half_rate_run (h j) (h (j + 1)) hH (hgrowth j)
  have hpr : p ≤ r := by omega
  have hcut : r ≤ slopeCopyCut (1 / 2) h (j + 1) := by
    unfold slopeCopyCut
    apply Nat.le_floor
    have hc : (2 : ℝ) * r ≤ (h (j + 1) : ℝ) := by exact_mod_cast hrN
    linarith
  have hwzero (n : ℕ) (hn : p ≤ n) (hnr : n < r) : w n = false := by
    rw [hfresh j n hj (hHp.trans hn) (by omega)]
    apply hzeros k n (by omega)
    · rw [← hL]; omega
    · omega
  have hu := hupper w p r hw hpr hwzero
  have hl := hlower j r hj (hHp.trans hpr) hcut
  have hratio : (2 * C + D + 2) * Real.logb 2 ((h j : ℝ) + 2) / (h j : ℝ) < 1 :=
    hJ j hjJ
  have hpos : 0 < (h j : ℝ) := by exact_mod_cast (show 0 < h j by omega)
  have hsmall := (div_lt_iff₀ hpos).mp hratio
  rw [one_mul] at hsmall
  have hone : 1 ≤ Real.logb 2 ((h j : ℝ) + 2) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by linarith only [Nat.cast_nonneg (α := ℝ) (h j)])
  have hcost : C + D + 2 ≤ (C + D + 2) * Real.logb 2 ((h j : ℝ) + 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ C + D + 2)
  have hrR : (r : ℝ) = (p : ℝ) + 16 * (L : ℝ) := by exact_mod_cast hr
  have hHR : (h j : ℝ) < 4 * (L : ℝ) + 2 := by exact_mod_cast hHhigh
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  linarith only [hu, hl, hsmall, hcost, hrR, hHR, hLR, hlog,
    Nat.cast_nonneg (α := ℝ) (slopeCopyCut (1 / 2) h j)]

/-- Stull (2022), Lemma 11(2): the logarithmic-deficiency condition on
the filler is insufficient, even for half-rate separated copy blocks.
The counterexample filler is fixed before the separation threshold. -/
theorem stull2102_lemma11_log_deficiency_false
    (B : Set ℕ) (a : ℝ) (h : ℕ → ℕ)
    (hmono : StrictMono h) (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) :
    ∃ y : RealPoint, IsRelativePrefixRandom B y ∧
      ∀ J₀ : ℕ, IsSeparatedSlopeBlockSchedule (1 / 2) h J₀ →
        ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, J₀ ≤ j →
          h j ≤ r → r ≤ slopeCopyCut (1 / 2) h (j + 1) →
          (slopeCopyCut (1 / 2) h j : ℝ) + (r : ℝ) - (h j : ℝ) -
            C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
            (precisionComplexityNat (euclideanPresentation 1) B
              (euclideanOne (slopeInsertedAbscissa a (y 0) (1 / 2) h J₀))
              (dyadicRadius r) : ℝ) := by
  obtain ⟨y, hy, hfalse⟩ := stull2102_lemma11_log_deficiency_fresh_stream_false B h hmono hgrowth
  refine ⟨y, hy, fun J₀ hsep => ?_⟩
  exact (hfalse J₀ (slopeInsertedBits a (y 0) (1 / 2) h J₀)
    (fun j n hj hn hc =>
      slopeInsertedBits_fresh_after_block a (y 0) (1 / 2) h J₀ hmono hsep j n hj hn hc)).2

/-- Stull (2022), Lemma 11(2): on an actual dimension-one line with
first-hitting scales, there is a logarithmically deficient relative
filler for which the separated abscissa violates the asserted
post-copy bound for every candidate constant. -/
theorem stull2102_lemma11_log_deficiency_counterexample :
    ∃ (b : ℝ) (h : ℕ → ℕ) (y : RealPoint) (J₀ : ℕ),
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters (1 / 4 : ℝ) b)).1 = 1 ∧
      IsSparseDimensionScales ∅ (lineParameters (1 / 4 : ℝ) b) 1 h ∧
      IsRelativePrefixRandom (lineParameterOracle ∅ (1 / 4 : ℝ) b) y ∧
      IsSeparatedSlopeBlockSchedule (1 / 2) h J₀ ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, J₀ ≤ j →
        h j ≤ r → r ≤ slopeCopyCut (1 / 2) h (j + 1) →
        (slopeCopyCut (1 / 2) h j : ℝ) + (r : ℝ) - (h j : ℝ) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ (1 / 4 : ℝ) b)
            (euclideanOne (slopeInsertedAbscissa (1 / 4) (y 0) (1 / 2) h J₀))
            (dyadicRadius r) : ℝ) := by
  obtain ⟨b, _, h, _, hDim, _, _, hStage, _, _, _, _⟩ :=
    stull2102_low_copy_rule_inconsistent
  obtain ⟨y, hy, hfalse⟩ :=
    stull2102_lemma11_log_deficiency_false
      (lineParameterOracle ∅ (1 / 4 : ℝ) b) (1 / 4) h hStage.2.1 hStage.growth
  obtain ⟨J₀, hsep⟩ := exists_separatedSlopeBlockSchedule hStage
    (show (0 : ℝ) < 1 / 2 ∧ 1 / 2 < 1 by norm_num)
  exact ⟨b, h, y, J₀, hDim, hStage, hy, hsep, hfalse J₀ hsep⟩

private theorem half_rate_cut_mono (h : ℕ → ℕ) (hmono : StrictMono h) :
    Monotone (slopeCopyCut (1 / 2) h) := by
  intro i j hij
  unfold slopeCopyCut
  apply Nat.floor_mono
  have hc : (h i : ℝ) ≤ h j := by exact_mod_cast hmono.monotone hij
  linarith

private theorem twice_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [pow_succ]
      omega

private theorem half_rate_weak_gap (h : ℕ → ℕ)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) (j : ℕ) :
    h j ≤ slopeCopyCut (1 / 2) h (j + 1) := by
  unfold slopeCopyCut
  apply Nat.le_floor
  have hc : (2 : ℝ) * (h j : ℝ) ≤ h (j + 1) := by
    exact_mod_cast (twice_le_two_pow (h j)).trans (hgrowth j)
  linarith

private theorem half_rate_copy_unique (h : ℕ → ℕ) (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) {n i j : ℕ}
    (hi : IsSlopeCopyPosition (1 / 2) h 0 n i)
    (hj : IsSlopeCopyPosition (1 / 2) h 0 n j) : i = j := by
  rcases hi with ⟨_, hil, hiu⟩
  rcases hj with ⟨_, hjl, hju⟩
  rcases lt_trichotomy i j with hij | he | hji
  · have hgap := (half_rate_weak_gap h hgrowth i).trans
      (half_rate_cut_mono h hmono (show i + 1 ≤ j by omega))
    omega
  · exact he
  · have hgap := (half_rate_weak_gap h hgrowth j).trans
      (half_rate_cut_mono h hmono (show j + 1 ≤ i by omega))
    omega

private theorem half_rate_fresh (a y : ℝ) (h : ℕ → ℕ)
    (hmono : StrictMono h) (j n : ℕ)
    (hn : h j ≤ n) (hc : n + 1 ≤ slopeCopyCut (1 / 2) h (j + 1)) :
    slopeInsertedBits a y (1 / 2) h 0 n = signedBinaryBit y n := by
  apply slopeInsertedBits_fresh
  rintro ⟨i, _, hil, hiu⟩
  by_cases hi : i ≤ j
  · have hheight := hmono.monotone hi
    omega
  · have hcut := half_rate_cut_mono h hmono (show j + 1 ≤ i by omega)
    omega

/-- Stull (2022), Lemma 11(2), with the original half-rate copy
rule at every stage, including the initial stages. The half-rate
blocks do not overlap, so the literal copy construction exists.
There is a logarithmically deficient filler on an actual first-hitting
schedule for which no constant in the asserted error term works.
This refutes the implication from the displayed randomness estimate,
not the existential construction using a bounded-deficiency filler. -/
theorem stull2102_lemma11_log_deficiency_printed_counterexample :
    ∃ (b : ℝ) (h : ℕ → ℕ) (y : RealPoint),
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters (1 / 4 : ℝ) b)).1 = 1 ∧
      IsSparseDimensionScales ∅ (lineParameters (1 / 4 : ℝ) b) 1 h ∧
      IsRelativePrefixRandom (lineParameterOracle ∅ (1 / 4 : ℝ) b) y ∧
      let w := slopeInsertedBits (1 / 4) (y 0) (1 / 2) h 0
      HasCanonicalBinaryExpansion w ∧
      (∀ j n : ℕ, slopeCopyCut (1 / 2) h j ≤ n → n < h j →
        w n = signedBinaryBit (1 / 4) (n - slopeCopyCut (1 / 2) h j)) ∧
      (∀ n : ℕ, (∀ j : ℕ, n < slopeCopyCut (1 / 2) h j ∨ h j ≤ n) →
        w n = signedBinaryBit (y 0) n) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
        h j ≤ r → r ≤ slopeCopyCut (1 / 2) h (j + 1) →
        (slopeCopyCut (1 / 2) h j : ℝ) + (r : ℝ) - (h j : ℝ) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ (1 / 4 : ℝ) b)
            (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) := by
  obtain ⟨b, _, h, _, hDim, _, _, hStage, _, _, _, _⟩ :=
    stull2102_low_copy_rule_inconsistent
  obtain ⟨y, hy, hfalse⟩ := stull2102_lemma11_log_deficiency_fresh_stream_false
    (lineParameterOracle ∅ (1 / 4 : ℝ) b) h hStage.2.1 hStage.growth
  let w := slopeInsertedBits (1 / 4) (y 0) (1 / 2) h 0
  obtain ⟨hw, hb⟩ := hfalse 0 w (fun j n _ hn hc =>
    half_rate_fresh (1 / 4) (y 0) h hStage.2.1 j n hn hc)
  refine ⟨b, h, y, hDim, hStage, hy, hw, ?_, ?_, ?_⟩
  · intro j n hlow hhigh
    classical
    unfold slopeInsertedBits
    split_ifs with hc
    · have hj : IsSlopeCopyPosition (1 / 2) h 0 n j := ⟨by omega, by omega, by omega⟩
      have he := half_rate_copy_unique h hStage.2.1 hStage.growth (Nat.find_spec hc) hj
      rw [he]
    · exact (hc ⟨j, by omega, by omega, by omega⟩).elim
  · intro n hn
    apply slopeInsertedBits_fresh
    rintro ⟨j, _, hjl, hju⟩
    rcases hn j with hh | hh <;> omega
  · intro hC
    obtain ⟨C, hC0, hC⟩ := hC
    exact hb ⟨C, hC0, fun j r _ hj hr => hC j r hj hr⟩



end Kolmogorov.PointToSet
