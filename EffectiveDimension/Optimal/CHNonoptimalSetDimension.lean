/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSet
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical binary streams in Stull's transfinite construction

Relative randomness forces a zero digit in every sufficiently late
square-length unchanged interval. The floor-and-square schedule leaves
such intervals between consecutive copying blocks, so every spliced
stream is canonical. Exact finite-prefix identities isolate the literal
source data needed in the two regimes of Stull's lower-bound argument.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 and 19.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology Computability

universe u

/-- The right endpoint preceding the current copying block, with zero
at the initial block. Stull, Lemma 19. -/
noncomputable def stullPreviousBlockEnd (s : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => stullBlockEnd s n

/-- The preceding endpoint at the initial block is zero.
Stull, Lemma 19. -/
@[simp] theorem stullPreviousBlockEnd_zero (s : ℝ) :
    stullPreviousBlockEnd s 0 = 0 := rfl

/-- The preceding endpoint at a successor block is the preceding
right endpoint. Stull, Lemma 19. -/
@[simp] theorem stullPreviousBlockEnd_succ (s : ℝ) (n : ℕ) :
    stullPreviousBlockEnd s (n + 1) = stullBlockEnd s n := rfl

/-- The preceding copying block ends before the current block starts.
Stull, Lemma 19. -/
theorem stullPreviousBlockEnd_le_start {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    stullPreviousBlockEnd s n ≤ stullBlockStart s n := by
  cases n with
  | zero => simp
  | succ n =>
      exact (stullBlockEnd_lt_start_succ hs hsone n).le

/-- The preceding endpoint is negligible relative to the current
left endpoint. Stull, Lemma 19. -/
theorem stullPreviousBlockEnd_ratio_tendsto {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto
      (fun n => (stullPreviousBlockEnd s n : ℝ) /
        (stullBlockStart s n : ℝ)) atTop (𝓝 0) := by
  apply (stullBlockEnd_previous_ratio_tendsto hs hsone).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  cases n with
  | zero => omega
  | succ n => simp

private theorem stullBinaryPrefix_range_split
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

private theorem stullBinaryPrefix_recover_tail
    (u v : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t)
    (heq : ∀ n : ℕ, k ≤ n → n < t → u n = v n) :
    binaryPrefix u t =
      binaryPrefix u k ++ (binaryPrefix v t).drop k := by
  rw [stullBinaryPrefix_range_split u k t hkt,
    stullBinaryPrefix_range_split v k t hkt]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  apply heq (k + i)
  · omega
  · have hit : i < t - k := List.mem_range.mp hi
    omega

private theorem stullBinaryPrefix_append_drop
    (w : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t) :
    binaryPrefix w t =
      binaryPrefix w k ++ (binaryPrefix w t).drop k :=
  stullBinaryPrefix_recover_tail w w k t hkt (by intros; rfl)

private theorem stullBinaryPrefix_take
    (w : ℕ → Bool) (k t : ℕ) (hkt : k ≤ t) :
    (binaryPrefix w t).take k = binaryPrefix w k := by
  unfold binaryPrefix
  rw [← List.map_take, List.take_range, Nat.min_eq_left hkt]

/-- Relative prefix randomness gives a logarithmic-deficiency lower
bound for every finite canonical binary prefix of the source.
Stull, Lemma 19, binary coding step. -/
theorem stullRelativeRandom_binaryPrefix_lower
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (oracleComplexity A
          (binaryPrefix (signedBinaryBit (x 0)) r) : ℝ) := by
  obtain ⟨hxzero, hxone, cRandom, hcRandom, hRandom⟩ := hx
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 1
  obtain ⟨cBits, hcBits, hBits⟩ := binaryReal_gridCode_equiv A
  let w : ℕ → Bool := signedBinaryBit (x 0)
  let y : EuclideanSpace ℝ (Fin 1) := euclideanOne (binaryReal w)
  have hy : y = x := by
    apply PiLp.ext
    intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    change binaryReal (signedBinaryBit (x 0)) = x 0
    exact binaryReal_signedBinaryBit (x 0) hxzero hxone
  let C : ℝ := cRandom + cBits + 4 + |cGrid| + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r
  by_cases hrzero : r = 0
  · subst r
    have hcomplexity :
        0 ≤ (oracleComplexity A (binaryPrefix w 0) : ℝ) :=
      Nat.cast_nonneg _
    have hlog : 0 ≤ Real.logb 2 ((0 : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by norm_num)
    have hmul : 0 ≤ C * Real.logb 2 ((0 : ℝ) + 2) :=
      mul_nonneg hC hlog
    have hleft :
        (0 : ℝ) - C * Real.logb 2 ((0 : ℝ) + 2) - C ≤ 0 := by
      linarith only [hmul, hC]
    dsimp only [w] at hcomplexity ⊢
    simpa only [Nat.cast_zero] using hleft.trans hcomplexity
  · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrzero
    let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
    have hL : 0 ≤ L := by
      dsimp only [L]
      apply Real.logb_nonneg (by norm_num)
      have hn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hprec := (hGrid y r).1
    have habs :=
      (hBits w (signedBinaryBit_canonical (x 0)) r hr).2
    have hneg :
        -(cBits * L + cBits) ≤
          (oracleComplexity A (binaryPrefix w r) : ℝ) -
            (oracleComplexity A
              (rationalEuclideanVectorCode 1
                (realDyadicGrid y r)) : ℝ) := by
      simpa only [L, y] using (abs_le.mp habs).1
    have hcoeff : cRandom + cBits + 4 ≤ C := by
      dsimp only [C]
      linarith [abs_nonneg cGrid]
    have hconst : cRandom + cBits + cGrid ≤ C := by
      dsimp only [C]
      linarith [le_abs_self cGrid]
    have hscale := mul_le_mul_of_nonneg_right hcoeff hL
    have hrandomL :
        (r : ℝ) - cRandom * L - cRandom ≤
          (precisionComplexityNat (euclideanPresentation 1) A x
            (dyadicRadius r) : ℝ) := by
      simpa only [L] using hRandom r
    have hprecL :
        (precisionComplexityNat (euclideanPresentation 1) A x
            (dyadicRadius r) : ℝ) ≤
          (oracleComplexity A
            (rationalEuclideanVectorCode 1
              (realDyadicGrid y r)) : ℝ) + 4 * L + cGrid := by
      have hprec' := hprec
      rw [hy] at hprec' ⊢
      simpa only [L] using hprec'
    have hgrid :
        (r : ℝ) - (cRandom + 4) * L - (cRandom + cGrid) ≤
          (oracleComplexity A
            (rationalEuclideanVectorCode 1
              (realDyadicGrid y r)) : ℝ) := by
      calc
        (r : ℝ) - (cRandom + 4) * L - (cRandom + cGrid) =
            ((r : ℝ) - cRandom * L - cRandom) -
              (4 * L + cGrid) := by ring
        _ ≤ (precisionComplexityNat (euclideanPresentation 1) A x
              (dyadicRadius r) : ℝ) - (4 * L + cGrid) :=
          sub_le_sub_right hrandomL _
        _ ≤ (oracleComplexity A
              (rationalEuclideanVectorCode 1
                (realDyadicGrid y r)) : ℝ) := by
          linarith only [hprecL]
    have hbits :
        (r : ℝ) - (cRandom + cBits + 4) * L -
            (cRandom + cBits + cGrid) ≤
          (oracleComplexity A (binaryPrefix w r) : ℝ) := by
      calc
        (r : ℝ) - (cRandom + cBits + 4) * L -
              (cRandom + cBits + cGrid) =
            ((r : ℝ) - (cRandom + 4) * L -
              (cRandom + cGrid)) - (cBits * L + cBits) := by
          ring
        _ ≤ (oracleComplexity A
              (rationalEuclideanVectorCode 1
                (realDyadicGrid y r)) : ℝ) -
              (cBits * L + cBits) :=
          sub_le_sub_right hgrid _
        _ ≤ (oracleComplexity A (binaryPrefix w r) : ℝ) := by
          linarith only [hneg]
    have hfront :
        (r : ℝ) - C * L - C ≤
          (r : ℝ) - (cRandom + cBits + 4) * L -
            (cRandom + cBits + cGrid) := by
      linarith only [hscale, hconst]
    dsimp only [w, L] at hfront hbits ⊢
    exact hfront.trans hbits

private def stullSquareFill (w : BitString) : BitString :=
  w ++ (List.range (w.length ^ 2 - w.length)).map (fun _ => true)

private theorem stullSquareFill_computable :
    Computable stullSquareFill := by
  have hlength : Primrec (fun w : BitString => w.length) :=
    Primrec.list_length
  have hsquare : Primrec (fun w : BitString => w.length ^ 2) := by
    simpa only [pow_two] using Primrec.nat_mul.comp hlength hlength
  have hsub : Primrec (fun w : BitString => w.length ^ 2 - w.length) :=
    Primrec.nat_sub.comp hsquare hlength
  have hrange : Primrec (fun w : BitString =>
      List.range (w.length ^ 2 - w.length)) :=
    Primrec.list_range.comp hsub
  have htail : Primrec (fun w : BitString =>
      (List.range (w.length ^ 2 - w.length)).map (fun _ => true)) :=
    Primrec.list_map hrange (Primrec.const true)
  exact (Primrec.list_append.comp Primrec.id htail).to_comp

private def stullSquareFillFamily (xs : List BitString) : BitString :=
  stullSquareFill (xs.getD 0 [])

private theorem stullSquareFillFamily_computable :
    Computable stullSquareFillFamily := by
  have hget : Computable (fun xs : List BitString => xs.getD 0 []) :=
    ((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 0)).to_comp
  have h := stullSquareFill_computable.comp hget
  exact h

private theorem stullSquareFill_eq_prefix
    (w : ℕ → Bool) (p : ℕ) (hpp : p ≤ p ^ 2)
    (hones : ∀ k : ℕ, p ≤ k → k < p ^ 2 → w k = true) :
    stullSquareFill (binaryPrefix w p) = binaryPrefix w (p ^ 2) := by
  rw [stullBinaryPrefix_range_split w p (p ^ 2) hpp]
  unfold stullSquareFill
  rw [binaryPrefix_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hirange : i < p ^ 2 - p := List.mem_range.mp hi
  exact (hones (p + i) (by omega) (by omega)).symm

private theorem stullSquare_add_two_le_pow :
    ∀ p : ℕ, 8 ≤ p → p ^ 2 + 2 ≤ 2 ^ p
  | 0, hp => by omega
  | p + 1, hp => by
      by_cases hprev : 8 ≤ p
      · have ih := stullSquare_add_two_le_pow p hprev
        change (p + 1) ^ 2 + 2 ≤ 2 ^ (p + 1)
        calc
          (p + 1) ^ 2 + 2 ≤ 2 * (p ^ 2 + 2) := by nlinarith
          _ ≤ 2 * 2 ^ p := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (p + 1) := by
            simp only [pow_succ]
            exact Nat.mul_comm _ _
      · have hpseven : p = 7 := by omega
        subst p
        norm_num

private theorem stullSquare_log_bound (p : ℕ) (hp : 8 ≤ p) :
    Real.logb 2 (((p : ℝ) ^ 2) + 2) ≤ (p : ℝ) := by
  have hnat := stullSquare_add_two_le_pow p hp
  have hreal : ((p : ℝ) ^ 2) + 2 ≤ (2 : ℝ) ^ p := by
    exact_mod_cast hnat
  calc
    Real.logb 2 (((p : ℝ) ^ 2) + 2) ≤
        Real.logb 2 ((2 : ℝ) ^ p) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal
    _ = (p : ℝ) := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring

/-- A relatively random source has a zero digit in every sufficiently
late interval from p through p squared. Stull, Lemma 19,
canonicity of the transfinite splice. -/
theorem stullRelativeRandom_zero_in_square_gap
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      ∃ k : ℕ, p ≤ k ∧ k < p ^ 2 ∧
        signedBinaryBit (x 0) k = false := by
  obtain ⟨cLower, hcLower, hLower⟩ :=
    stullRelativeRandom_binaryPrefix_lower A x hx
  let F : List BitString →. BitString :=
    fun xs => Part.some (stullSquareFillFamily xs)
  have hF : PartrecIn {charOracle A} F :=
    stullSquareFillFamily_computable.partrecIn
  obtain ⟨cCompose, hCompose⟩ :=
    oracle_tuple_bounds_composition A 1 F hF
  obtain ⟨cLiteral, hLiteral⟩ :=
    oracleComplexity_le_length_add_log A
  let D : ℝ := cLower + |cLiteral| + (cCompose : ℝ) + 4
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  obtain ⟨Nzero, hNzero⟩ := exists_nat_gt (2 * D + 2)
  let N : ℕ := max 8 Nzero
  refine ⟨N, ?_⟩
  intro p hp
  have hpEight : 8 ≤ p :=
    (le_max_left 8 Nzero).trans hp
  have hNzeroP : Nzero ≤ p :=
    (le_max_right 8 Nzero).trans hp
  have hpLarge : 2 * D + 2 < (p : ℝ) :=
    hNzero.trans_le (by exact_mod_cast hNzeroP)
  by_contra hnone
  push Not at hnone
  let w : ℕ → Bool := signedBinaryBit (x 0)
  have hones : ∀ k : ℕ, p ≤ k → k < p ^ 2 → w k = true := by
    intro k hkleft hkright
    cases hk : w k with
    | false => exact False.elim (hnone k hkleft hkright hk)
    | true => rfl
  have hpp : p ≤ p ^ 2 := by
    have hpone : 1 ≤ p := by omega
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p hpone
      _ = p ^ 2 := (pow_two p).symm
  have hfill := stullSquareFill_eq_prefix w p hpp hones
  have hout : binaryPrefix w (p ^ 2) ∈ F [binaryPrefix w p] := by
    change binaryPrefix w (p ^ 2) ∈
      Part.some (stullSquareFillFamily [binaryPrefix w p])
    simpa [stullSquareFillFamily] using hfill.symm
  have hcomposeNat :=
    hCompose [binaryPrefix w p] (binaryPrefix w (p ^ 2))
      (by simp) hout
  have hcompose :
      (oracleComplexity A (binaryPrefix w (p ^ 2)) : ℝ) ≤
        (oracleComplexity A (binaryPrefix w p) : ℝ) +
          (cCompose : ℝ) := by
    exact_mod_cast hcomposeNat
  have hliteral := hLiteral (binaryPrefix w p)
  rw [binaryPrefix_length] at hliteral
  have hlower := hLower (p ^ 2)
  have hlogSquare :
      Real.logb 2 (((p : ℝ) ^ 2) + 2) ≤ (p : ℝ) :=
    stullSquare_log_bound p hpEight
  have hlogSmall :
      Real.logb 2 ((p : ℝ) + 1) ≤ (p : ℝ) := by
    have harg : (p : ℝ) + 1 ≤ ((p : ℝ) ^ 2) + 2 := by
      nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
    exact (Real.logb_le_logb_of_le
      (by norm_num) (by positivity) harg).trans hlogSquare
  have hLowerScale := mul_le_mul_of_nonneg_left hlogSquare hcLower
  have hLowerD : cLower ≤ D := by
    dsimp only [D]
    linarith [abs_nonneg cLiteral,
      (Nat.cast_nonneg cCompose : (0 : ℝ) ≤ (cCompose : ℝ))]
  have hConstD :
      cLower + cLiteral + (cCompose : ℝ) ≤ D := by
    dsimp only [D]
    linarith [le_abs_self cLiteral]
  have hpolyLe :
      (p : ℝ) ^ 2 ≤ (D + 3) * (p : ℝ) + D := by
    push_cast at hlower
    dsimp only [w] at hlower hcompose hliteral
    have hzeroP : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hlogSmallTwice :
        2 * Real.logb 2 ((p : ℝ) + 1) ≤ 2 * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hlogSmall (by norm_num)
    have hCoeffD : cLower + 3 ≤ D + 3 := by
      linarith only [hLowerD]
    have hCoeffScaled :=
      mul_le_mul_of_nonneg_right hCoeffD hzeroP
    calc
      (p : ℝ) ^ 2 ≤
          cLower * Real.logb 2 (((p : ℝ) ^ 2) + 2) + cLower +
            (oracleComplexity A (binaryPrefix w (p ^ 2)) : ℝ) := by
        linarith only [hlower]
      _ ≤ cLower * Real.logb 2 (((p : ℝ) ^ 2) + 2) + cLower +
            ((oracleComplexity A (binaryPrefix w p) : ℝ) +
              (cCompose : ℝ)) := by
        linarith only [hcompose]
      _ ≤ cLower * (p : ℝ) + cLower +
            ((oracleComplexity A (binaryPrefix w p) : ℝ) +
              (cCompose : ℝ)) := by
        linarith only [hLowerScale]
      _ ≤ cLower * (p : ℝ) + cLower +
            ((p : ℝ) + 2 * Real.logb 2 ((p : ℝ) + 1) +
              cLiteral + (cCompose : ℝ)) := by
        linarith only [hliteral]
      _ ≤ cLower * (p : ℝ) + cLower +
            ((p : ℝ) + 2 * (p : ℝ) +
              cLiteral + (cCompose : ℝ)) := by
        linarith only [hlogSmallTwice]
      _ = (cLower + 3) * (p : ℝ) +
            (cLower + cLiteral + (cCompose : ℝ)) := by
        ring
      _ ≤ (D + 3) * (p : ℝ) + D :=
        add_le_add hCoeffScaled hConstD
  have hpPos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (show 0 < p by omega)
  have hDfour : 4 ≤ D := by
    dsimp only [D]
    linarith [hcLower, abs_nonneg cLiteral,
      (Nat.cast_nonneg cCompose : (0 : ℝ) ≤ (cCompose : ℝ))]
  have hgap : D + 3 < (p : ℝ) := by
    linarith only [hpLarge, hDfour]
  have hgapOne : 1 < (p : ℝ) - (D + 3) := by
    linarith only [hpLarge, hDfour]
  have hmul : (p : ℝ) <
      (p : ℝ) * ((p : ℝ) - (D + 3)) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hgapOne hpPos
  have hDp : D < (p : ℝ) := by
    linarith only [hgap]
  have hpolyGt :
      (D + 3) * (p : ℝ) + D < (p : ℝ) ^ 2 := by
    nlinarith only [hmul, hDp]
  exact (not_lt_of_ge hpolyLe) hpolyGt

/-- Between the preceding block and the current block, every digit
of the splice is the current source digit. Stull, Lemma 19. -/
theorem stullSplicedBits_fresh_before_block {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n k : ℕ)
    (hkprev : stullPreviousBlockEnd s n ≤ k)
    (hkstart : k < stullBlockStart s n) :
    stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k =
      signedBinaryBit (X a 0) k := by
  apply stullSplicedBits_off_blocks
  rintro ⟨m, hmleft, hmright⟩
  by_cases hmn : m < n
  · cases n with
    | zero => omega
    | succ q =>
        have hmq : m ≤ q := by omega
        have hend := (stullBlockEnd_strictMono hs hsone).monotone hmq
        simp only [stullPreviousBlockEnd_succ] at hkprev
        omega
  · have hnm : n ≤ m := by omega
    have hstart := (stullBlockStart_strictMono hs hsone).monotone hnm
    omega

/-- After a copying block and before the next block, every digit
of the splice is the current source digit. Stull, Lemma 19. -/
theorem stullSplicedBits_fresh_after_block {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n k : ℕ)
    (hkend : stullBlockEnd s n ≤ k)
    (hknext : k < stullBlockStart s (n + 1)) :
    stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k =
      signedBinaryBit (X a 0) k := by
  apply stullSplicedBits_off_blocks
  rintro ⟨m, hmleft, hmright⟩
  by_cases hmn : m ≤ n
  · have hend := (stullBlockEnd_strictMono hs hsone).monotone hmn
    omega
  · have hnm : n + 1 ≤ m := by omega
    have hstart := (stullBlockStart_strictMono hs hsone).monotone hnm
    omega

/-- Every spliced stream has arbitrarily late zero digits and hence
is a canonical binary expansion. Stull, Lemmas 18 and 19. -/
theorem stullSplicedBits_canonical {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) (a : α) :
    HasCanonicalBinaryExpansion
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s)
        (stullSource O A choices) a) := by
  let X := stullSource O A choices
  let R := stullRandomnessOracle O A X a
  have hRandom : IsRelativePrefixRandom R (X a) := by
    simpa only [X, R] using stullSource_isRelativePrefixRandom O A choices a
  obtain ⟨Nzero, hzero⟩ :=
    stullRelativeRandom_zero_in_square_gap R (X a) hRandom
  intro N
  let n : ℕ := max N Nzero
  have hnStart : n + 2 ≤ stullBlockStart s n :=
    stullBlockStart_index_le hs hsone n
  have hnEnd : stullBlockStart s n ≤ stullBlockEnd s n :=
    stullBlockStart_le_end hs hsone n
  have hnBlockEnd : n ≤ stullBlockEnd s n := by
    have hindex : n ≤ n + 2 := by omega
    exact hindex.trans (hnStart.trans hnEnd)
  have hNEnd : N ≤ stullBlockEnd s n := by
    have hNn : N ≤ n := by
      dsimp only [n]
      exact le_max_left _ _
    exact hNn.trans hnBlockEnd
  have hZeroEnd : Nzero ≤ stullBlockEnd s n := by
    have hZeroN : Nzero ≤ n := by
      dsimp only [n]
      exact le_max_right _ _
    exact hZeroN.trans hnBlockEnd
  obtain ⟨k, hkleft, hkright, hkzero⟩ :=
    hzero (stullBlockEnd s n) hZeroEnd
  have hknext : k < stullBlockStart s (n + 1) := by
    rw [stullBlockStart_succ]
    exact hkright
  have hoff : ¬ ∃ m : ℕ,
      stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m := by
    rintro ⟨m, hmleft, hmright⟩
    by_cases hmn : m ≤ n
    · have hend := (stullBlockEnd_strictMono hs hsone).monotone hmn
      omega
    · have hnm : n + 1 ≤ m := by omega
      have hstart := (stullBlockStart_strictMono hs hsone).monotone hnm
      omega
  have hbit := stullSplicedBits_off_blocks O
    (stullBlockStart s) (stullBlockEnd s) X a k hoff
  refine ⟨k, hNEnd.trans hkleft, ?_⟩
  rw [hbit]
  exact hkzero

/-- Up to the current left endpoint, the source prefix is recovered
from the spliced prefix and the literal source prefix ending at the
preceding block. Stull, Lemma 19, first interval regime. -/
theorem stullSplicedBits_fresh_prefix {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n r : ℕ) (hr : stullBlockStart s n ≤ r) :
    binaryPrefix (signedBinaryBit (X a 0)) (stullBlockStart s n) =
      binaryPrefix (signedBinaryBit (X a 0))
          (stullPreviousBlockEnd s n) ++
        ((binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).take
            (stullBlockStart s n)).drop (stullPreviousBlockEnd s n) := by
  have hp := stullPreviousBlockEnd_le_start hs hsone n
  have hrecover := stullBinaryPrefix_recover_tail
    (signedBinaryBit (X a 0))
    (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
    (stullPreviousBlockEnd s n) (stullBlockStart s n) hp
    (fun k hkprev hkstart =>
      (stullSplicedBits_fresh_before_block
        hs hsone O X a n k hkprev hkstart).symm)
  have htake := stullBinaryPrefix_take
    (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
    (stullBlockStart s n) r hr
  rw [htake]
  exact hrecover

/-- Beyond a copying block, the source prefix is recovered from the
spliced prefix, the literal source block, and the preceding source
prefix. Stull, Lemma 19, second interval regime. -/
theorem stullSplicedBits_after_prefix {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n r : ℕ)
    (hrleft : stullBlockEnd s n ≤ r)
    (hrright : r ≤ stullBlockStart s (n + 1)) :
    binaryPrefix (signedBinaryBit (X a 0)) r =
      ((binaryPrefix (signedBinaryBit (X a 0))
            (stullPreviousBlockEnd s n) ++
          ((binaryPrefix
            (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).take
              (stullBlockStart s n)).drop (stullPreviousBlockEnd s n)) ++
        (binaryPrefix (signedBinaryBit (X a 0))
          (stullBlockEnd s n)).drop (stullBlockStart s n)) ++
        (binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).drop
            (stullBlockEnd s n) := by
  have hstartEnd := stullBlockStart_le_end hs hsone n
  have hstartR := hstartEnd.trans hrleft
  have hfirst := stullSplicedBits_fresh_prefix
    hs hsone O X a n r hstartR
  have hmiddle := stullBinaryPrefix_append_drop
    (signedBinaryBit (X a 0))
    (stullBlockStart s n) (stullBlockEnd s n) hstartEnd
  have htail := stullBinaryPrefix_recover_tail
    (signedBinaryBit (X a 0))
    (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
    (stullBlockEnd s n) r hrleft
    (fun k hkend hkr =>
      (stullSplicedBits_fresh_after_block hs hsone O X a n k hkend
        (lt_of_lt_of_le hkr hrright)).symm)
  have hreplace := congrArg
    (fun z : BitString =>
      (z ++ (binaryPrefix (signedBinaryBit (X a 0))
        (stullBlockEnd s n)).drop (stullBlockStart s n)) ++
        (binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).drop
            (stullBlockEnd s n)) hfirst
  calc
    binaryPrefix (signedBinaryBit (X a 0)) r =
        binaryPrefix (signedBinaryBit (X a 0)) (stullBlockEnd s n) ++
          (binaryPrefix
            (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).drop
              (stullBlockEnd s n) := htail
    _ = (binaryPrefix (signedBinaryBit (X a 0)) (stullBlockStart s n) ++
          (binaryPrefix (signedBinaryBit (X a 0))
            (stullBlockEnd s n)).drop (stullBlockStart s n)) ++
          (binaryPrefix
            (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r).drop
              (stullBlockEnd s n) := by
        rw [← hmiddle]
    _ = _ := by
      exact hreplace

/-- The first-regime decoder replaces the initial part of a spliced
prefix with a supplied source prefix. Stull, Lemma 19. -/
def stullFreshPrefixDecoder
    (z : (BitString × BitString) × ℕ) : BitString :=
  z.1.2 ++ (z.1.1.take z.2).drop z.1.2.length

/-- The first-regime finite-prefix decoder is computable.
Stull, Lemma 19. -/
theorem stullFreshPrefixDecoder_computable :
    Computable stullFreshPrefixDecoder := by
  have houter : Computable (@Prod.fst (BitString × BitString) ℕ) :=
    Computable.fst
  have hscale : Computable (@Prod.snd (BitString × BitString) ℕ) :=
    Computable.snd
  have hspliced : Computable (fun z : (BitString × BitString) × ℕ => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp houter
    exact h
  have hhead : Computable (fun z : (BitString × BitString) × ℕ => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp houter
    exact h
  have hlength : Computable (fun z : (BitString × BitString) × ℕ =>
      z.1.2.length) := by
    have h := Computable.list_length.comp hhead
    exact h
  have htake : Computable (fun z : (BitString × BitString) × ℕ =>
      z.1.1.take z.2) := by
    have h := Primrec.list_take.to_comp.comp hscale hspliced
    exact h
  have hdrop : Computable (fun z : (BitString × BitString) × ℕ =>
      (z.1.1.take z.2).drop z.1.2.length) := by
    have h := Primrec.list_drop.to_comp.comp hlength htake
    exact h
  have h := Primrec.list_append.to_comp.comp hhead hdrop
  exact h

/-- The first-regime decoder returns the current source prefix exactly.
Stull, Lemma 19. -/
theorem stullFreshPrefixDecoder_eq {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n r : ℕ) (hr : stullBlockStart s n ≤ r) :
    stullFreshPrefixDecoder
      ((binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r,
        binaryPrefix (signedBinaryBit (X a 0))
          (stullPreviousBlockEnd s n)), stullBlockStart s n) =
      binaryPrefix (signedBinaryBit (X a 0)) (stullBlockStart s n) := by
  dsimp only [stullFreshPrefixDecoder]
  rw [binaryPrefix_length]
  exact (stullSplicedBits_fresh_prefix hs hsone O X a n r hr).symm

/-- The second-regime decoder splices the initial source prefix, the
unchanged part of the splice, the overwritten source block, and the
following unchanged tail. Stull, Lemma 19. -/
def stullAfterBlockPrefixDecoder
    (z : (BitString × BitString × BitString) × (ℕ × ℕ)) : BitString :=
  let X := z.1.1
  let head := z.1.2.1
  let block := z.1.2.2
  let a := z.2.1
  let b := z.2.2
  ((head ++ (X.take a).drop head.length) ++ block) ++ X.drop b

/-- The second-regime finite-prefix decoder is computable.
Stull, Lemma 19. -/
theorem stullAfterBlockPrefixDecoder_computable :
    Computable stullAfterBlockPrefixDecoder := by
  have hleft : Computable
      (@Prod.fst (BitString × BitString × BitString) (ℕ × ℕ)) :=
    Computable.fst
  have hright : Computable
      (@Prod.snd (BitString × BitString × BitString) (ℕ × ℕ)) :=
    Computable.snd
  have hspliced : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString (BitString × BitString))).comp hleft
    exact h
  have htail : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString (BitString × BitString))).comp hleft
    exact h
  have hhead : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp htail
    exact h
  have hblock : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp htail
    exact h
  have ha : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.2.1) := by
    have h := (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hright
    exact h
  have hb : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.2.2) := by
    have h := (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hright
    exact h
  have hheadLength : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.2.1.length) := by
    have h := Computable.list_length.comp hhead
    exact h
  have htake : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.1.take z.2.1) := by
    have h := Primrec.list_take.to_comp.comp ha hspliced
    exact h
  have hmiddle : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        (z.1.1.take z.2.1).drop z.1.2.1.length) := by
    have h := Primrec.list_drop.to_comp.comp hheadLength htake
    exact h
  have hafter : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) => z.1.1.drop z.2.2) := by
    have h := Primrec.list_drop.to_comp.comp hb hspliced
    exact h
  have hjoinHead : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        z.1.2.1 ++ (z.1.1.take z.2.1).drop z.1.2.1.length) := by
    have h := Primrec.list_append.to_comp.comp hhead hmiddle
    exact h
  have hjoinBlock : Computable (fun z :
      (BitString × BitString × BitString) × (ℕ × ℕ) =>
        (z.1.2.1 ++ (z.1.1.take z.2.1).drop z.1.2.1.length) ++ z.1.2.2) := by
    have h := Primrec.list_append.to_comp.comp hjoinHead hblock
    exact h
  have h := Primrec.list_append.to_comp.comp hjoinBlock hafter
  exact h

/-- The second-regime decoder returns the current source prefix exactly.
Stull, Lemma 19. -/
theorem stullAfterBlockPrefixDecoder_eq {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n r : ℕ)
    (hrleft : stullBlockEnd s n ≤ r)
    (hrright : r ≤ stullBlockStart s (n + 1)) :
    stullAfterBlockPrefixDecoder
      ((binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r,
        binaryPrefix (signedBinaryBit (X a 0))
          (stullPreviousBlockEnd s n),
        (binaryPrefix (signedBinaryBit (X a 0))
          (stullBlockEnd s n)).drop (stullBlockStart s n)),
        (stullBlockStart s n, stullBlockEnd s n)) =
      binaryPrefix (signedBinaryBit (X a 0)) r := by
  dsimp only [stullAfterBlockPrefixDecoder]
  rw [binaryPrefix_length]
  exact (stullSplicedBits_after_prefix hs hsone O X a n r hrleft hrright).symm

end Kolmogorov.PointToSet
