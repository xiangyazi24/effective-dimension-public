/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionSelectedScales
import EffectiveDimension.Euclidean.ReconstructionCoding

/-!
# Selecting a reciprocal continuation for all extensions

Stull, *The Dimension Spectrum Conjecture for Planar Lines*, arXiv:2102.00134v3,
Lemma 15. At each positive stage of the normalized construction, a single
reciprocal word gives a lower bound across the copy block and a common witness
for the normalized crossing estimate for every extension of the chosen word.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem reciprocalSelection_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem reciprocalContinuation_prefix_distance
    (β x : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (w : BitString) (H m n : ℕ) (hn : n ≤ m) (hm : m ≤ H)
    (hw : w.length = H - m) (hx : 0 ≤ x ∧ x < 1)
    (hprefix : binaryPrefix (signedBinaryBit x) H =
      w ++ reciprocalContinuationWord β m n) :
    |x - reciprocalContinuationAbscissa β w H n| ≤ dyadicRadius H := by
  have hvalue := reciprocalContinuationAbscissa_word_value β hβ m n H hn hm w hw
  have hfloor := binaryReal_realDyadicFloor (signedBinaryBit x)
    (signedBinaryBit_canonical x) H
  rw [binaryReal_signedBinaryBit x hx.1 hx.2, hprefix] at hfloor
  have hdyadic : (realDyadicFloor x H : ℝ) =
      reciprocalContinuationAbscissa β w H n := by rw [hfloor, hvalue]
  have herror := realDyadicFloor_error x H
  rw [hdyadic] at herror
  rw [abs_of_nonneg herror.1]
  exact herror.2.le

/-- Stull, arXiv:2102.00134v3, Lemma 15 for the normalized reciprocal
construction. A stage uses its prescribed rational copy rate and tolerance.
The same word and witness precision work for all reals extending that word.
The witness is strictly after the cut, even when the finite crossing first
attains the upper bound at the cut itself. The hypothesis `a ≠ 0` of the
printed statement is not needed by the proof. -/
theorem stull2102_lemma15
    (a b d β lam s : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (_ha : a ≠ 0) (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (rate gamma tau : ℕ → ℚ) (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (freshNeed h n : ℕ → ℕ) (w : ℕ → Bool),
        IsIndexedHighDimensionScaleSchedule a b d rate copyNeed freshNeed h →
        IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w →
        ∀ j, 0 < j →
          let S := highDimensionIndexedCut rate h j
          let H := h j
          let pref := binaryPrefix w S
          ∃ (k r₀ : ℕ), k ≤ H - S ∧ S < r₀ ∧ r₀ ≤ H ∧
            ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
              binaryPrefix (signedBinaryBit x) H =
                pref ++ reciprocalContinuationWord β (H - S) k →
              (∀ r, S ≤ r → r ≤ H →
                (1 + (rate j : ℝ) - (tau j : ℝ)) * (r : ℝ) ≤
                  (precisionComplexityNat (euclideanPresentation 2) ∅
                    (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
              |(precisionComplexityNat (euclideanPresentation 2) ∅
                  (linePoint a b x) (dyadicRadius r₀) : ℝ) -
                (1 + (rate j : ℝ)) * (r₀ : ℝ)| < (tau j : ℝ) * (r₀ : ℝ) := by
  obtain ⟨localNeed, hLocal⟩ := indexedReciprocal_local_separation
    a b d β lam s hd hDim hβ hlam hDyadic rate gamma tau hProfile y hRandom
  obtain ⟨cZero, hcZero, hZero⟩ := indexedReciprocal_zero_continuation_upper a b β
  obtain ⟨cVar, hcVar, hVar⟩ :=
    indexedReciprocal_adjacent_continuation_cost a b β lam hβ hlam hDyadic
  obtain ⟨cTail, hcTail, hTail⟩ := reciprocalContinuation_tail_stability a b
  obtain ⟨cStep, hcStep, hStep⟩ := precisionComplexityNat_refine_const ∅ 2 1
  have hRate (j : ℕ) : 0 < (rate j : ℝ) := by
    exact_mod_cast (hProfile.1 j).1
  have hTau (j : ℕ) : 0 < (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1
  obtain ⟨logNeed, hLogs⟩ := indexedReciprocal_uniform_copy_log_budgets rate tau
    hRate hTau cZero cVar (cTail + cStep) hcZero hcVar (add_nonneg hcTail hcStep)
  let copyNeed : ℕ → ℕ := fun j => max (localNeed j) (logNeed j)
  refine ⟨copyNeed, ?_⟩
  intro freshNeed h n w hStage hw j hj
  have hsep := hStage.2.1
  have hCut (q : ℕ) : highDimensionIndexedCut rate h q ≤ h q := (hsep q).2.1.le
  have hLocalStage : IsIndexedHighDimensionScaleSchedule a b d rate localNeed freshNeed h := by
    refine ⟨?_, hsep, hStage.2.2⟩
    rcases hStage.1 with ⟨hzero, hmono, hgrowth, hthreshold, hparameters, hcopy⟩
    refine ⟨hzero, hmono, hgrowth, ?_, hparameters, hcopy⟩
    intro q
    exact (max_le_max (le_max_left _ _) le_rfl).trans (hthreshold q)
  have hLogNeed (q : ℕ) : logNeed q ≤ h q :=
    (le_max_right (localNeed q) (logNeed q)).trans
      ((le_max_left (copyNeed q) _).trans (hStage.1.2.2.2.1 q))
  have hBudgets := hLogs h hCut hStage.2.2 hLogNeed j
  let S : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let m : ℕ := H - S
  let pref : BitString := binaryPrefix w S
  let z : ℕ → ℝ := fun k => reciprocalContinuationAbscissa β pref H k
  let K : ℝ → ℕ → ℝ := fun x r =>
    precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x) (dyadicRadius r)
  have hS : 0 < S := (hsep j).1
  have hSH : S < H := (hsep j).2.1
  have hH : 0 < H := hS.trans hSH
  have hPref : pref.length = S := binaryPrefix_length w S
  have hZeroRaw : K (z 0) H ≤
      (H : ℝ) + (S : ℝ) + cZero * Real.logb 2 ((H : ℝ) + 2) + cZero :=
    hZero pref S H hS hSH.le hPref
  have hFloor : (S : ℝ) ≤ (rate j : ℝ) * (H : ℝ) :=
    Nat.floor_le (mul_nonneg (hRate j).le (Nat.cast_nonneg H))
  have hZeroBound : K (z 0) H ≤
      (1 + (rate j : ℝ) + (tau j : ℝ) / 4) * (H : ℝ) := by
    have hbudget := hBudgets.1
    change 1 + cZero * Real.logb 2 ((H : ℝ) + 2) + cZero ≤
      ((tau j : ℝ) / 4) * (H : ℝ) at hbudget
    nlinarith only [hZeroRaw, hFloor, hbudget]
  have hFullBound (r : ℕ) (hr₁ : S ≤ r) (hr₂ : r ≤ H) :
      (1 + (rate j : ℝ) - (tau j : ℝ) / 4) * (r : ℝ) ≤ K (z m) r :=
    hLocal freshNeed h n w hLocalStage hw j hj r hr₁ hr₂
  have hAdjacent (k : ℕ) (hk : k < m) (r : ℕ) (hr₁ : S ≤ r) (hr₂ : r ≤ H) :
      |K (z (k + 1)) r - K (z k) r| ≤ 1 + cVar * Real.logb 2 ((r : ℝ) + 2) + cVar :=
    hVar pref S H k r hPref hH hSH.le hk hr₁ hr₂
  obtain ⟨k, hk, hLower, r, hrS, hrH, hUpper⟩ :=
    indexedReciprocal_stage_crossing_of_cost_budget a b β rate tau h j pref cVar
      hS hSH.le (hTau j) hZeroBound hFullBound hAdjacent hBudgets.2.1
  let r₀ := max (S + 1) r
  have hr₀S : S < r₀ := lt_of_lt_of_le (Nat.lt_succ_self S) (le_max_left _ _)
  have hr₀H : r₀ ≤ H := max_le hSH hrH
  have hUpper₀ : K (z k) r₀ ≤
      (1 + (rate j : ℝ) + (tau j : ℝ) / 2) * (r₀ : ℝ) +
        cStep * Real.logb 2 ((H : ℝ) + 2) + cStep := by
    have hUpper' : K (z k) r ≤
        (1 + (rate j : ℝ) + (tau j : ℝ) / 2) * (r : ℝ) := hUpper
    have hLog (t : ℕ) (ht : t ≤ H) :
        Real.logb 2 ((t : ℝ) + 2) ≤ Real.logb 2 ((H : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      have hcast : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
      linarith only [hcast]
    by_cases hrs : S + 1 ≤ r
    · have hcost := mul_nonneg hcStep (reciprocalSelection_log_nonneg H)
      have hsame : r₀ = r := max_eq_right hrs
      rw [hsame]
      linarith only [hUpper', hcStep, hcost]
    · have hr : r = S := by change S ≤ r at hrS; omega
      have hmove : r₀ = r + 1 := by dsimp only [r₀]; omega
      have hstep : K (z k) (r + 1) ≤ K (z k) r +
          cStep * Real.logb 2 ((r : ℝ) + 2) + cStep := hStep (linePoint a b (z k)) r
      have hstepLog := mul_le_mul_of_nonneg_left (hLog r hrH) hcStep
      have hcoef : 0 ≤ 1 + (rate j : ℝ) + (tau j : ℝ) / 2 := by
        linarith only [hRate j, hTau j]
      have hmono := mul_le_mul_of_nonneg_left
        (show (r : ℝ) ≤ (r₀ : ℝ) by exact_mod_cast le_max_right (S + 1) r) hcoef
      rw [← hmove] at hstep
      linarith only [hUpper', hstep, hstepLog, hmono]
  refine ⟨k, r₀, hk, hr₀S, hr₀H, ?_⟩
  intro x hx hprefix
  have hnear : |x - z k| ≤ dyadicRadius H :=
    reciprocalContinuation_prefix_distance β x hβ pref H m k hk (Nat.sub_le _ _)
      (by rw [hPref]; omega) hx hprefix
  have hExt (t : ℕ) (ht : t ≤ H) : |K x t - K (z k) t| ≤
      cTail * Real.logb 2 ((H : ℝ) + 2) + cTail := hTail x (z k) H t ht hnear
  have hL := reciprocalSelection_log_nonneg H
  have hExtra := mul_nonneg hcStep hL
  have hLowerExt (t : ℕ) (htS : S ≤ t) (htH : t ≤ H) :
      (1 + (rate j : ℝ) - 3 * (tau j : ℝ) / 4) * (t : ℝ) ≤ K x t := by
    have hlo : (1 + (rate j : ℝ) - (tau j : ℝ) / 2) * (t : ℝ) ≤ K (z k) t :=
      hLower t htS htH
    have hdiff := (abs_le.mp (hExt t htH)).1
    have hbudget : (cTail + cStep) * Real.logb 2 ((H : ℝ) + 2) + (cTail + cStep) ≤
        ((tau j : ℝ) / 4) * (t : ℝ) := hBudgets.2.2 t htS htH
    linarith only [hlo, hdiff, hbudget, hExtra, hcStep]
  refine ⟨?_, ?_⟩
  · intro t htS htH
    have hNonneg := mul_nonneg (hTau j).le (Nat.cast_nonneg t)
    linarith only [hLowerExt t htS htH, hNonneg]
  · have hdiff := (abs_le.mp (hExt r₀ hr₀H)).2
    have hbudget : (cTail + cStep) * Real.logb 2 ((H : ℝ) + 2) + (cTail + cStep) ≤
        ((tau j : ℝ) / 4) * (r₀ : ℝ) := hBudgets.2.2 r₀ hr₀S.le hr₀H
    have hpos : 0 < (tau j : ℝ) * (r₀ : ℝ) :=
      mul_pos (hTau j) (Nat.cast_pos.mpr (hS.trans hr₀S))
    change |K x r₀ - (1 + (rate j : ℝ)) * (r₀ : ℝ)| < _
    exact abs_lt.mpr ⟨by linarith only [hLowerExt r₀ hr₀S.le hr₀H, hpos],
      by linarith only [hUpper₀, hdiff, hbudget, hpos]⟩

end Kolmogorov.PointToSet
