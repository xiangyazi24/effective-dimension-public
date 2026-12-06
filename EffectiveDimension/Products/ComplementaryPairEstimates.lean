/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.InterleavedPairBinaryComplexity
import EffectiveDimension.Products.ComplementaryScales
import Mathlib.Tactic.Choose

/-!
# Complexity of chosen binary expansions and finite pairs

Finite adjacent-cell advice compares arbitrary coherent binary expansions
with signed dyadic grids, including both expansions at dyadic endpoints.
Finite pair decoders give uniform upper and lower costs for appending
blocks. All coding constants precede the words and precision parameters.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, finite prefixes and Lemma 11.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology ENNReal Computability

private theorem binaryPrefix_floor_offset (w : ℕ → Bool) (r : ℕ) :
    ∃ b : Fin 2,
      realDyadicFloor (binaryReal w) r =
        bitsValue (binaryPrefix w r) +
          (b.val : ℚ) * ((2 : ℚ) ^ r)⁻¹ := by
  have hlow :
      ((bitsValue (binaryPrefix w r) : ℚ) : ℝ) ≤ binaryReal w := by
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact bitsValue_cantorPrefix_le w r
  have hhigh :
      binaryReal w ≤ ((bitsValue (binaryPrefix w r) : ℚ) : ℝ) +
        (1 : ℝ) / 2 ^ r := by
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact le_bitsValue_cantorPrefix_add w r
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hscale :
      ((bitsValue (binaryPrefix w r) : ℚ) : ℝ) * (2 : ℝ) ^ r =
        (bitsNum (binaryPrefix w r) : ℝ) := by
    simp only [bitsValue, binaryPrefix_length, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    field_simp [ne_of_gt hpow]
  have hunit : ((1 : ℝ) / 2 ^ r) * (2 : ℝ) ^ r = 1 := by
    field_simp [ne_of_gt hpow]
  have hscaledLow := mul_le_mul_of_nonneg_right hlow hpow.le
  have hscaledHigh := mul_le_mul_of_nonneg_right hhigh hpow.le
  rw [hscale] at hscaledLow
  rw [add_mul, hscale, hunit] at hscaledHigh
  have hfloorLow :
      (bitsNum (binaryPrefix w r) : ℤ) ≤
        ⌊binaryReal w * (2 : ℝ) ^ r⌋ := by
    apply Int.le_floor.mpr
    exact_mod_cast hscaledLow
  have hfloorHigh :
      ⌊binaryReal w * (2 : ℝ) ^ r⌋ ≤
        (bitsNum (binaryPrefix w r) : ℤ) + 1 := by
    have h := (Int.floor_le (binaryReal w * (2 : ℝ) ^ r)).trans hscaledHigh
    exact_mod_cast h
  let b : Fin 2 :=
    ⟨(⌊binaryReal w * (2 : ℝ) ^ r⌋ -
        (bitsNum (binaryPrefix w r) : ℤ)).toNat, by omega⟩
  have hb :
      (b.val : ℤ) =
        ⌊binaryReal w * (2 : ℝ) ^ r⌋ -
          (bitsNum (binaryPrefix w r) : ℤ) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hfloorLow)
  have hfloor :
      (⌊binaryReal w * (2 : ℝ) ^ r⌋ : ℚ) =
        (bitsNum (binaryPrefix w r) : ℚ) + (b.val : ℚ) := by
    have h :
        ⌊binaryReal w * (2 : ℝ) ^ r⌋ =
          (bitsNum (binaryPrefix w r) : ℤ) + (b.val : ℤ) := by omega
    exact_mod_cast h
  refine ⟨b, ?_⟩
  simp only [realDyadicFloor, bitsValue, binaryPrefix_length, hfloor]
  ring

private def interleavedGridOffsetCode
    (n : ℕ) (b : Fin n → ℚ) (z : BitString × ℕ) : BitString :=
  rationalEuclideanVectorCode n
    (fun c => rationalEuclideanVectorDecode n z.1 c +
      b c * ((2 : ℚ) ^ z.2)⁻¹)

private theorem interleavedGridOffsetCode_computable
    (n : ℕ) (b : Fin n → ℚ) :
    Computable (interleavedGridOffsetCode n b) := by
  have hword := (Computable.fst :
    Computable (fun z : BitString × ℕ => z.1))
  have hscale := (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have hunit := computable_rational_dyadic_unit.comp hscale
  have hcoord : ∀ c : Fin n,
      Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode n z.1 c +
          b c * ((2 : ℚ) ^ z.2)⁻¹) := by
    intro c
    have hdecode := Computable.fin_app.comp
      ((rationalEuclideanVectorDecode_computable n).comp hword)
      (Computable.const c)
    have hmul := computable₂_ratMul.comp (Computable.const (b c)) hunit
    have h := computable₂_ratAdd.comp hdecode hmul
    exact h.of_eq (fun _ => rfl)
  have hvec := computable_rational_coordinates
    (fun z : BitString × ℕ => fun c =>
      rationalEuclideanVectorDecode n z.1 c +
        b c * ((2 : ℚ) ^ z.2)⁻¹) hcoord
  have h := (rationalEuclideanVectorCode_computable n).comp hvec
  exact h.of_eq (fun _ => rfl)

private def interleavedGridFromWord
    (n : ℕ) (b : Fin n → Fin 2) (z : BitString × ℕ) : BitString :=
  interleavedGridOffsetCode n (fun c => ((b c).val : ℚ))
    (interleavedPrefixToGridCode n z.1 z.2, z.2)

private theorem interleavedGridFromWord_computable
    (n : ℕ) (b : Fin n → Fin 2) :
    Computable (interleavedGridFromWord n b) := by
  have hscale := (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have harg := (interleavedPrefixToGridCode_computable n).pair hscale
  have h := (interleavedGridOffsetCode_computable n
    (fun c => ((b c).val : ℚ))).comp harg
  exact h.of_eq (fun _ => rfl)

private def interleavedWordFromGrid
    (n : ℕ) (hn : 0 < n) (b : Fin n → Fin 2)
    (z : BitString × ℕ) : BitString :=
  gridCodeToInterleavedPrefix n hn
    (interleavedGridOffsetCode n (fun c => -((b c).val : ℚ)) z, z.2)

private theorem interleavedWordFromGrid_computable
    (n : ℕ) (hn : 0 < n) (b : Fin n → Fin 2) :
    Computable (interleavedWordFromGrid n hn b) := by
  have hscale := (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have harg := (interleavedGridOffsetCode_computable n
    (fun c => -((b c).val : ℚ))).pair hscale
  have h := (gridCodeToInterleavedPrefix_computable n hn).comp harg
  exact h.of_eq (fun _ => rfl)

private theorem interleavedGridWord_choice
    {n : ℕ} (hn : 0 < n) (W : CoherentInterleavedWords n) (r : ℕ) :
    ∃ b : Fin n → Fin 2,
      interleavedGridFromWord n b (W.word r, r) =
        rationalEuclideanVectorCode n
          (realDyadicGrid (coherentInterleavedPoint hn W) r) ∧
      interleavedWordFromGrid n hn b
        (rationalEuclideanVectorCode n
          (realDyadicGrid (coherentInterleavedPoint hn W) r), r) =
        W.word r := by
  classical
  choose b hb using
    (fun c : Fin n =>
      binaryPrefix_floor_offset (coherentCoordinateWord hn W c) r)
  have hforward :
      interleavedGridFromWord n b (W.word r, r) =
        rationalEuclideanVectorCode n
          (realDyadicGrid (coherentInterleavedPoint hn W) r) := by
    unfold interleavedGridFromWord interleavedGridOffsetCode
      interleavedPrefixToGridCode
    rw [rationalEuclideanVectorDecode_code]
    congr 1
    funext c
    rw [deinterleaveCoordinate_coherentWord hn W r c]
    simpa only [realDyadicGrid, coherentInterleavedPoint_apply] using
      (hb c).symm
  have hcancel :
      interleavedGridOffsetCode n (fun c => -((b c).val : ℚ))
        (interleavedGridFromWord n b (W.word r, r), r) =
      interleavedPrefixToGridCode n (W.word r) r := by
    unfold interleavedGridFromWord interleavedGridOffsetCode
      interleavedPrefixToGridCode
    simp only [rationalEuclideanVectorDecode_code]
    congr 1
    funext c
    ring
  refine ⟨b, hforward, ?_⟩
  unfold interleavedWordFromGrid
  rw [← hforward, hcancel]
  exact gridCodeToInterleavedPrefix_prefixToGrid hn (W.word r) (W.word_length r)

private def interleavedGridComparisonConstant (a b c : ℝ) : ℝ :=
  6 + |a| + |b| + |c|

private theorem interleavedGridComparisonConstant_nonneg (a b c : ℝ) :
    0 ≤ interleavedGridComparisonConstant a b c := by
  unfold interleavedGridComparisonConstant
  positivity

private theorem interleavedPrecisionLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem interleavedGridComparison_cost
    (r : ℕ) (w g p a b c : ℝ)
    (hf : g ≤ w + 2 * Real.logb 2 ((r : ℝ) + 1) + a)
    (hb : w ≤ g + 2 * Real.logb 2 ((r : ℝ) + 1) + b)
    (hp : p ≤ g + 4 * Real.logb 2 ((r : ℝ) + 2) + c ∧
      g ≤ p + 4 * Real.logb 2 ((r : ℝ) + 2) + c) :
    (w ≤ p + interleavedGridComparisonConstant a b c *
        Real.logb 2 ((r : ℝ) + 2) +
          interleavedGridComparisonConstant a b c) ∧
    (p ≤ w + interleavedGridComparisonConstant a b c *
        Real.logb 2 ((r : ℝ) + 2) +
          interleavedGridComparisonConstant a b c) := by
  have hlog :
      Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hcoeff : (6 : ℝ) ≤ interleavedGridComparisonConstant a b c := by
    unfold interleavedGridComparisonConstant
    linarith only [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hscaled := mul_le_mul_of_nonneg_right hcoeff
    (interleavedPrecisionLog_nonneg r)
  have ha : a + c ≤ interleavedGridComparisonConstant a b c := by
    unfold interleavedGridComparisonConstant
    linarith only [le_abs_self a, le_abs_self c, abs_nonneg b]
  have hbconst : b + c ≤ interleavedGridComparisonConstant a b c := by
    unfold interleavedGridComparisonConstant
    linarith only [le_abs_self b, le_abs_self c, abs_nonneg a]
  constructor <;> linarith only [hf, hb, hp.1, hp.2, hlog, hscaled, ha, hbconst]

/-- Every chosen coherent binary expansion has the same complexity as
its Euclidean realization up to logarithmic precision cost. A finite
choice of the two adjacent dyadic cells handles boundary expansions.
N. Lutz, Section 6, finite prefix versus ball complexity. -/
theorem coherentInterleavedWord_precisionComplexity_equiv_of_expansion
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : CoherentInterleavedWords n) (r : ℕ),
      ((oracleComplexity A (W.word r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A
          (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation n) A
          (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A (W.word r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨a, hf⟩ := oracle_precision_parameter_finite_cost A
    (interleavedGridFromWord n) (interleavedGridFromWord_computable n)
  obtain ⟨b, hb⟩ := oracle_precision_parameter_finite_cost A
    (interleavedWordFromGrid n hn) (interleavedWordFromGrid_computable n hn)
  obtain ⟨c, hp⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A n
  refine ⟨interleavedGridComparisonConstant a b c,
    interleavedGridComparisonConstant_nonneg a b c, ?_⟩
  intro W r
  obtain ⟨e, he, hd⟩ := interleavedGridWord_choice hn W r
  have hfAt := hf e (W.word r) r
  have hbAt := hb e (rationalEuclideanVectorCode n
    (realDyadicGrid (coherentInterleavedPoint hn W) r)) r
  rw [he] at hfAt
  rw [hd] at hbAt
  exact interleavedGridComparison_cost r _ _ _ a b c
    hfAt hbAt (hp (coherentInterleavedPoint hn W) r)

/-- The join of the base oracle with the selected point oracle gives
logarithmic descriptions of every chosen interleaved source prefix,
including expansions at dyadic boundaries.
N. Lutz, Section 6, information available in the block construction. -/
theorem joinedOracle_interleavedWord_log_of_expansion
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) (W : CoherentInterleavedWords n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (oracleComplexity
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        (W.word r) : ℝ) ≤
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hCompare⟩ :=
    coherentInterleavedWord_precisionComplexity_equiv_of_expansion n hn
      (euclideanPointOracle n (coherentInterleavedPoint hn W))
  obtain ⟨c, hPoint⟩ :=
    euclideanPointOracle_precision_log n (coherentInterleavedPoint hn W)
  obtain ⟨d, hMono⟩ := oracle_monotonicity
    (euclideanPointOracle n (coherentInterleavedPoint hn W))
    (oracleJoin A
      (euclideanPointOracle n (coherentInterleavedPoint hn W)))
    (euclideanPointOracle_join_point A n (coherentInterleavedPoint hn W))
  refine ⟨C + 2 + |c| + (d : ℝ), by positivity, ?_⟩
  intro r
  have hMonoAt :
      (oracleComplexity
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        (W.word r) : ℝ) ≤
      (oracleComplexity
        (euclideanPointOracle n (coherentInterleavedPoint hn W))
        (W.word r) : ℝ) + (d : ℝ) := by
    exact_mod_cast hMono (W.word r)
  have hlog :
      Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hcoeff : C + 2 ≤ C + 2 + |c| + (d : ℝ) := by
    linarith only [abs_nonneg c, (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
  have hscaled := mul_le_mul_of_nonneg_right hcoeff
    (interleavedPrecisionLog_nonneg r)
  have hconst : C + c + (d : ℝ) ≤ C + 2 + |c| + (d : ℝ) := by
    linarith only [le_abs_self c]
  linarith only [hMonoAt, (hCompare W r).1, hPoint r, hlog, hscaled, hconst]

private def interleavedConditionSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem interleavedConditionSwap_computable :
    Computable interleavedConditionSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h.of_eq (fun _ => rfl)

/-- Conditioning on any chosen source prefix is simulated by the
joined point oracle with one logarithmic constant uniform in precision,
output and remaining finite condition.
N. Lutz, Section 6, conditional simulation for incompressible blocks. -/
theorem joinedOracle_conditional_interleavedSimulation_of_expansion
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) (W : CoherentInterleavedWords n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (v Y : BitString),
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v Y : ℝ) ≤
      (oraclePrefixComplexityNat A v (pairCode (W.word r) Y) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hShort⟩ :=
    joinedOracle_interleavedWord_log_of_expansion n hn A W
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info
    (oracleJoin A (euclideanPointOracle n (coherentInterleavedPoint hn W)))
  obtain ⟨cSwap, hSwap⟩ := oracle_condition_map_le
    (oracleJoin A (euclideanPointOracle n (coherentInterleavedPoint hn W)))
    interleavedConditionSwap interleavedConditionSwap_computable
  obtain ⟨cMono, hMono⟩ := oraclePrefixComplexityNat_mono_turing A
    (oracleJoin A (euclideanPointOracle n (coherentInterleavedPoint hn W)))
    (euclideanPointOracle_join_base A n (coherentInterleavedPoint hn W))
  refine ⟨C + ((cRemove + cSwap + cMono : ℕ) : ℝ), by positivity, ?_⟩
  intro r v Y
  have hRemoveAt := hRemove v Y (W.word r)
  have hSwapAt := hSwap v (pairCode Y (W.word r))
  simp only [interleavedConditionSwap, decodeFirst_pairCode,
    decodeSecond_pairCode] at hSwapAt
  have hMonoAt := hMono v (pairCode (W.word r) Y)
  have hNat :
      oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W))) v Y ≤
      oraclePrefixComplexityNat A v (pairCode (W.word r) Y) +
        oracleComplexity
          (oracleJoin A
            (euclideanPointOracle n (coherentInterleavedPoint hn W)))
          (W.word r) + (cRemove + cSwap + cMono) := by omega
  have hReal :
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W))) v Y : ℝ) ≤
      (oraclePrefixComplexityNat A v (pairCode (W.word r) Y) : ℝ) +
        (oracleComplexity
          (oracleJoin A
            (euclideanPointOracle n (coherentInterleavedPoint hn W)))
          (W.word r) : ℝ) + ((cRemove + cSwap + cMono : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hscaled := mul_nonneg
    (Nat.cast_nonneg (cRemove + cSwap + cMono) :
      (0 : ℝ) ≤ ((cRemove + cSwap + cMono : ℕ) : ℝ))
    (interleavedPrecisionLog_nonneg r)
  linarith only [hReal, hShort r, hscaled]

private def interleavedPairGridFromWord
    (n : ℕ) (e : (Fin n → Fin 2) × (Fin n → Fin 2))
    (z : BitString × ℕ) : BitString :=
  pairCode
    (interleavedGridFromWord n e.2 (decodeSecond z.1, z.2))
    (interleavedGridFromWord n e.1 (decodeFirst z.1, z.2))

private theorem interleavedPairGridFromWord_computable
    (n : ℕ) (e : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    Computable (interleavedPairGridFromWord n e) := by
  have hw := (Computable.fst :
    Computable (fun z : BitString × ℕ => z.1))
  have hr := (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have hx := (decodeFirst_computable.comp hw).pair hr
  have hy := (decodeSecond_computable.comp hw).pair hr
  have hleft := (interleavedGridFromWord_computable n e.2).comp hy
  have hright := (interleavedGridFromWord_computable n e.1).comp hx
  have h := pairCode_computable.comp (hleft.pair hright)
  exact h.of_eq (fun _ => rfl)

private def interleavedPairWordFromGrid
    (n : ℕ) (hn : 0 < n) (e : (Fin n → Fin 2) × (Fin n → Fin 2))
    (z : BitString × ℕ) : BitString :=
  pairCode
    (interleavedWordFromGrid n hn e.1 (decodeSecond z.1, z.2))
    (interleavedWordFromGrid n hn e.2 (decodeFirst z.1, z.2))

private theorem interleavedPairWordFromGrid_computable
    (n : ℕ) (hn : 0 < n) (e : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    Computable (interleavedPairWordFromGrid n hn e) := by
  have hw := (Computable.fst :
    Computable (fun z : BitString × ℕ => z.1))
  have hr := (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have hx := (decodeSecond_computable.comp hw).pair hr
  have hy := (decodeFirst_computable.comp hw).pair hr
  have hleft := (interleavedWordFromGrid_computable n hn e.1).comp hx
  have hright := (interleavedWordFromGrid_computable n hn e.2).comp hy
  have h := pairCode_computable.comp (hleft.pair hright)
  exact h.of_eq (fun _ => rfl)

/-- The pair of arbitrary chosen interleaved prefixes and the
concatenated Euclidean point have complexities differing by a uniform
logarithmic precision term. Finite adjacent-cell advice covers both
canonical and noncanonical expansions.
N. Lutz, Section 6, paired prefixes and the precision band of Lemma 11. -/
theorem coherentInterleavedPair_precisionComplexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X Y : CoherentInterleavedWords n) (r : ℕ),
        ((oracleComplexity A (pairCode (X.word r) (Y.word r)) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation (n + n)) A
            (euclideanAppend (coherentInterleavedPoint hn X)
              (coherentInterleavedPoint hn Y)) (dyadicRadius r) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((precisionComplexityNat (euclideanPresentation (n + n)) A
            (euclideanAppend (coherentInterleavedPoint hn X)
              (coherentInterleavedPoint hn Y)) (dyadicRadius r) : ℝ) ≤
          (oracleComplexity A (pairCode (X.word r) (Y.word r)) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨a, hf⟩ := oracle_precision_parameter_finite_cost A
    (interleavedPairGridFromWord n) (interleavedPairGridFromWord_computable n)
  obtain ⟨b, hb⟩ := oracle_precision_parameter_finite_cost A
    (interleavedPairWordFromGrid n hn)
    (interleavedPairWordFromGrid_computable n hn)
  obtain ⟨c, hp⟩ := euclideanAppend_coarseGridCode_equiv A n n
  refine ⟨interleavedGridComparisonConstant a b c,
    interleavedGridComparisonConstant_nonneg a b c, ?_⟩
  intro X Y r
  obtain ⟨eX, hfX, hbX⟩ := interleavedGridWord_choice hn X r
  obtain ⟨eY, hfY, hbY⟩ := interleavedGridWord_choice hn Y r
  have hfAt := hf (eX, eY) (pairCode (X.word r) (Y.word r)) r
  have hbAt := hb (eX, eY)
    (pairCode
      (rationalEuclideanVectorCode n
        (realDyadicGrid (coherentInterleavedPoint hn Y) r))
      (rationalEuclideanVectorCode n
        (realDyadicGrid (coherentInterleavedPoint hn X) r))) r
  simp only [interleavedPairGridFromWord, decodeFirst_pairCode,
    decodeSecond_pairCode, hfX, hfY] at hfAt
  simp only [interleavedPairWordFromGrid, decodeFirst_pairCode,
    decodeSecond_pairCode, hbX, hbY] at hbAt
  exact interleavedGridComparison_cost r _ _ _ a b c hfAt hbAt
    (hp (coherentInterleavedPoint hn X) (coherentInterleavedPoint hn Y) r)

private def pairedAppend (s : BitString) : BitString :=
  pairCode
    (decodeFirst (decodeFirst s) ++ decodeFirst (decodeSecond s))
    (decodeSecond (decodeFirst s) ++ decodeSecond (decodeSecond s))

private theorem pairedAppend_computable : Computable pairedAppend := by
  have hll := decodeFirst_computable.comp decodeFirst_computable
  have hlr := decodeFirst_computable.comp decodeSecond_computable
  have hrl := decodeSecond_computable.comp decodeFirst_computable
  have hrr := decodeSecond_computable.comp decodeSecond_computable
  have hl := Primrec.list_append.to_comp.comp hll hlr
  have hr := Primrec.list_append.to_comp.comp hrl hrr
  have h := pairCode_computable.comp (hl.pair hr)
  exact h.of_eq (fun _ => rfl)

/-- Appending two suffixes costs their total literal length and
logarithmic length headers, uniformly in all four words.
N. Lutz, Section 6, the random-block upper estimate in Lemma 11. -/
theorem oracle_pair_append_upper (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v a b : BitString,
      (oracleComplexity A (pairCode (u ++ a) (v ++ b)) : ℝ) ≤
        (oracleComplexity A (pairCode u v) : ℝ) +
          (a.length : ℝ) + (b.length : ℝ) +
          2 * Real.logb 2 ((a.length : ℝ) + 1) +
          2 * Real.logb 2 ((b.length : ℝ) + 1) + c := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le A pairedAppend pairedAppend_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cPair, hPair⟩ := oraclePrefixComplexityNat_pair_chain_upper A
  obtain ⟨cLiteral, hLiteral⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cMap : ℝ) + cChain + (cPair : ℝ) + 2 * cLiteral, ?_⟩
  intro u v a b
  have hMapNat :
      oracleComplexity A (pairCode (u ++ a) (v ++ b)) ≤
        oracleComplexity A (pairCode (pairCode u v) (pairCode a b)) + cMap := by
    simpa only [oracleComplexity, pairedAppend,
      decodeFirst_pairCode, decodeSecond_pairCode] using
      hMap (pairCode (pairCode u v) (pairCode a b)) []
  have hMapReal :
      (oracleComplexity A (pairCode (u ++ a) (v ++ b)) : ℝ) ≤
        (oracleComplexity A (pairCode (pairCode u v) (pairCode a b)) : ℝ) +
          (cMap : ℝ) := by exact_mod_cast hMapNat
  have hPairReal :
      (oraclePrefixComplexityNat A (pairCode a b) (pairCode u v) : ℝ) ≤
        (oraclePrefixComplexityNat A a (pairCode u v) : ℝ) +
          (oraclePrefixComplexityNat A b
            (prefixCondComplexityContext (pairCode u v) a
              (oraclePrefixComplexityNat A a (pairCode u v))) : ℝ) +
          (cPair : ℝ) := by
    exact_mod_cast hPair (pairCode u v) a b
  have hFirst := hLiteral a (pairCode u v)
  have hSecond := hLiteral b
    (prefixCondComplexityContext (pairCode u v) a
      (oraclePrefixComplexityNat A a (pairCode u v)))
  have hChainAt := (hChain (pairCode u v) (pairCode a b)).1
  linarith only [hMapReal, hPairReal, hFirst, hSecond, hChainAt]

private def pairedZeroAppend (s : BitString) : BitString :=
  pairCode
    (decodeFirst (decodeFirst s) ++ decodeSecond s)
    (decodeSecond (decodeFirst s) ++
      List.replicate (decodeSecond s).length false)

private theorem pairedZeroAppend_computable : Computable pairedZeroAppend := by
  have hleft := decodeFirst_computable.comp decodeFirst_computable
  have hright := decodeSecond_computable.comp decodeFirst_computable
  have hsuffix := decodeSecond_computable
  have hlength := Primrec.list_length.to_comp.comp hsuffix
  have hzeros := Primrec.list_replicate.to_comp.comp hlength
    (Computable.const false)
  have hl := Primrec.list_append.to_comp.comp hleft hsuffix
  have hr := Primrec.list_append.to_comp.comp hright hzeros
  have h := pairCode_computable.comp (hl.pair hr)
  exact h.of_eq (fun _ => rfl)

/-- Appending a zero block to the second word requires only the
literal suffix of the first word and its length header.
N. Lutz, Section 6, the zero-block upper estimate in Lemma 11. -/
theorem oracle_pair_append_zero_upper (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v a : BitString,
      (oracleComplexity A
        (pairCode (u ++ a) (v ++ List.replicate a.length false)) : ℝ) ≤
        (oracleComplexity A (pairCode u v) : ℝ) + (a.length : ℝ) +
          2 * Real.logb 2 ((a.length : ℝ) + 1) + c := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le A pairedZeroAppend pairedZeroAppend_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cLiteral, hLiteral⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cMap : ℝ) + cChain + cLiteral, ?_⟩
  intro u v a
  have hMapNat :
      oracleComplexity A
        (pairCode (u ++ a) (v ++ List.replicate a.length false)) ≤
      oracleComplexity A (pairCode (pairCode u v) a) + cMap := by
    simpa only [oracleComplexity, pairedZeroAppend,
      decodeFirst_pairCode, decodeSecond_pairCode] using
      hMap (pairCode (pairCode u v) a) []
  have hMapReal :
      (oracleComplexity A
        (pairCode (u ++ a) (v ++ List.replicate a.length false)) : ℝ) ≤
      (oracleComplexity A (pairCode (pairCode u v) a) : ℝ) + (cMap : ℝ) := by
    exact_mod_cast hMapNat
  have hChainAt := (hChain (pairCode u v) a).1
  have hLiteralAt := hLiteral a (pairCode u v)
  linarith only [hMapReal, hChainAt, hLiteralAt]

private def pairedPrefix (z : BitString × ℕ) : BitString :=
  pairCode ((decodeFirst z.1).take z.2) ((decodeSecond z.1).take z.2)

private theorem pairedPrefix_computable : Computable pairedPrefix := by
  have hword := (Computable.fst : Computable (fun z : BitString × ℕ => z.1))
  have hcut := (Computable.snd : Computable (fun z : BitString × ℕ => z.2))
  have hl := Primrec.list_take.to_comp.comp hcut
    (decodeFirst_computable.comp hword)
  have hr := Primrec.list_take.to_comp.comp hcut
    (decodeSecond_computable.comp hword)
  have h := pairCode_computable.comp (hl.pair hr)
  exact h.of_eq (fun _ => rfl)

/-- A pair of equally long prefixes is recovered by supplying their
common length, with logarithmic overhead independent of all words.
N. Lutz, Section 6, the zero-block lower estimate in Lemma 11. -/
theorem oracle_pair_prefix_le (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v a b : BitString, u.length = v.length →
      (oracleComplexity A (pairCode u v) : ℝ) ≤
        (oracleComplexity A (pairCode (u ++ a) (v ++ b)) : ℝ) +
          2 * Real.logb 2 ((u.length : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_cost A
    pairedPrefix pairedPrefix_computable
  refine ⟨c, ?_⟩
  intro u v a b huv
  have h := hc (pairCode (u ++ a) (v ++ b)) u.length
  have heq :
      pairedPrefix (pairCode (u ++ a) (v ++ b), u.length) = pairCode u v := by
    simp only [pairedPrefix, decodeFirst_pairCode, decodeSecond_pairCode]
    rw [List.take_left, huv, List.take_left]
  rw [heq] at h
  exact h

private def pairedPrefixSecondSuffix (z : BitString × ℕ) : BitString :=
  pairCode
    (pairCode ((decodeFirst z.1).take z.2)
      ((decodeSecond z.1).take z.2))
    ((decodeSecond z.1).drop z.2)

private theorem pairedPrefixSecondSuffix_computable :
    Computable pairedPrefixSecondSuffix := by
  have hword := (Computable.fst : Computable (fun z : BitString × ℕ => z.1))
  have hcut := (Computable.snd : Computable (fun z : BitString × ℕ => z.2))
  have hleft := decodeFirst_computable.comp hword
  have hright := decodeSecond_computable.comp hword
  have htakeLeft := Primrec.list_take.to_comp.comp hcut hleft
  have htakeRight := Primrec.list_take.to_comp.comp hcut hright
  have hdropRight := Primrec.list_drop.to_comp.comp hcut hright
  have hpair := pairCode_computable.comp (htakeLeft.pair htakeRight)
  have h := pairCode_computable.comp (hpair.pair hdropRight)
  exact h.of_eq (fun _ => rfl)

/-- The second suffix contributes its conditional information
beyond the preceding pair, with explicit logarithmic extraction costs.
N. Lutz, Section 6, the random-block lower estimate in Lemma 11. -/
theorem oracle_pair_append_lower (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v a b : BitString, u.length = v.length →
      (oracleComplexity A (pairCode u v) : ℝ) +
          (oraclePrefixComplexityNat A b (pairCode u v) : ℝ) ≤
        (oracleComplexity A (pairCode (u ++ a) (v ++ b)) : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A (pairCode u v) : ℝ) + 1) +
          2 * Real.logb 2 ((u.length : ℝ) + 1) + c := by
  obtain ⟨cExtract, hExtract⟩ := oracle_precision_parameter_cost A
    pairedPrefixSecondSuffix pairedPrefixSecondSuffix_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  refine ⟨cExtract + cChain, ?_⟩
  intro u v a b huv
  have hExtractAt := hExtract (pairCode (u ++ a) (v ++ b)) u.length
  have heq :
      pairedPrefixSecondSuffix (pairCode (u ++ a) (v ++ b), u.length) =
        pairCode (pairCode u v) b := by
    simp only [pairedPrefixSecondSuffix, decodeFirst_pairCode, decodeSecond_pairCode]
    rw [List.take_left, huv, List.take_left, List.drop_left]
  rw [heq] at hExtractAt
  have hChainAt := (hChain (pairCode u v) b).2
  linarith only [hExtractAt, hChainAt]

/-- One constant bounds the logarithm of every block endpoint length
by its stage index. N. Lutz, Section 6, the accumulated coding error
in Lemmas 11 and 12. -/
theorem complementaryScale_word_log_bound
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ,
      Real.logb 2 (((n * complementaryScale δ (j + 1) : ℕ) : ℝ) + 2) ≤
        D * ((j : ℝ) + 1) := by
  have hnLog : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hn]
  have hbLog : 0 ≤ Real.logb 2 (1 + δ) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hδ])
  refine ⟨Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (1 + δ),
    add_nonneg hnLog hbLog, ?_⟩
  intro j
  have hpow : (1 : ℝ) ≤ (1 + δ) ^ (j + 1) :=
    one_le_pow₀ (by linarith only [hδ] : (1 : ℝ) ≤ 1 + δ)
  have hfloor := (complementaryScale_floor_bounds δ hδ (j + 1)).1
  have hproduct := mul_le_mul_of_nonneg_left hfloor
    (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
  have harg :
      (((n * complementaryScale δ (j + 1) : ℕ) : ℝ) + 2) ≤
        ((n : ℝ) + 2) * (1 + δ) ^ (j + 1) := by
    simp only [Nat.cast_mul]
    nlinarith only [hproduct, hpow]
  have hlog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity) harg
  have hlogProduct :
      Real.logb 2 (((n : ℝ) + 2) * (1 + δ) ^ (j + 1)) =
        Real.logb 2 ((n : ℝ) + 2) +
          ((j + 1 : ℕ) : ℝ) * Real.logb 2 (1 + δ) := by
    rw [Real.logb_mul, Real.logb_pow] <;> positivity
  rw [hlogProduct] at hlog
  simp only [Nat.cast_add, Nat.cast_one] at hlog
  have hExtra := mul_nonneg hnLog
    (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))
  nlinarith only [hlog, hExtra]

end Kolmogorov.PointToSet
