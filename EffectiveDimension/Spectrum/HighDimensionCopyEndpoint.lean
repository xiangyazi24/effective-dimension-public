/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionStreamInformation
import EffectiveDimension.Spectrum.HighDimensionIndexedScaleSchedule
import EffectiveDimension.Spectrum.HighDimensionInsertion
import EffectiveDimension.Spectrum.ReciprocalBlocks
import EffectiveDimension.Spectrum.ReciprocalRecovery
import EffectiveDimension.Spectrum.BoundedAbscissaEnumeration
import EffectiveDimension.Spectrum.LowDimensionCopyRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full reciprocal-copy endpoint

The logarithmic absorption and finite-grid consequences of the
full-copy argument in Stull (2022), Lemmas 15 and 20, and
Stull (2025), Section 5.3.

The uniform annular information estimate is recorded separately
from its numerical consequence. Its constant precedes the choice
of endpoint, copied prefix, and precision.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem indexedReciprocal_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- The copy cut exceeds the current copied fraction of every
earlier precision, up to the one-unit floor discrepancy.
Stull (2022), Lemma 20, dyadic copy-cut arithmetic. -/
theorem indexedReciprocal_cut_rate_lower
    (rate : ℕ → ℚ) (h : ℕ → ℕ) (j r : ℕ)
    (hRate : 0 ≤ (rate j : ℝ)) (hrH : r ≤ h j) :
    (rate j : ℝ) * (r : ℝ) ≤
      (highDimensionIndexedCut rate h j : ℝ) + 1 := by
  have hR : (r : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast hrH
  have hScaled :=
    mul_le_mul_of_nonneg_left hR hRate
  have hFloor :=
    Nat.lt_floor_add_one ((rate j : ℝ) * (h j : ℝ))
  change
    (rate j : ℝ) * (r : ℝ) ≤
      (Nat.floor ((rate j : ℝ) * (h j : ℝ)) : ℝ) + 1
  linarith only [hScaled, hFloor]

/-- The completed reciprocal word gives an abscissa in [0,1),
uniformly over the old stream prefix and the selected endpoint.
Stull (2022), Lemma 20, finite-prefix geometry. -/
theorem indexedReciprocal_full_copy_abscissa_bounds
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (rate : ℕ → ℚ) (h : ℕ → ℕ) (wStream : ℕ → Bool)
    (j : ℕ)
    (hCut : highDimensionIndexedCut rate h j ≤ h j) :
    0 ≤ reciprocalContinuationAbscissa β
      (binaryPrefix wStream (highDimensionIndexedCut rate h j))
      (h j) (h j - highDimensionIndexedCut rate h j) ∧
    reciprocalContinuationAbscissa β
      (binaryPrefix wStream (highDimensionIndexedCut rate h j))
      (h j) (h j - highDimensionIndexedCut rate h j) < 1 := by
  let S : ℕ := highDimensionIndexedCut rate h j
  have hLen :
      (binaryPrefix wStream S).length =
        h j - (h j - S) := by
    rw [binaryPrefix_length]
    dsimp only [S]
    omega
  have hBound :=
    reciprocalContinuationAbscissa_bounds
      β hβ (h j - S) (h j - S) (h j)
      le_rfl (Nat.sub_le _ _)
      (binaryPrefix wStream S) hLen
  simpa only [S] using hBound

/-- At every precision in a completed copy interval, the line
point uniformly reconstructs the slope-intercept pair at the
precision left after the copy cut, with logarithmic cost.
Stull (2022), Lemma 20(3); the dyadic multiplier is fixed. -/
theorem indexedReciprocal_full_copy_parameter_recovery
    (a b β lam : ℝ)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (rate : ℕ → ℚ) (h : ℕ → ℕ)
        (wStream : ℕ → Bool) (j r : ℕ),
        0 < h j →
        highDimensionIndexedCut rate h j ≤ r →
        r ≤ h j →
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          (lineParameters a b)
          (linePoint a b
            (reciprocalContinuationAbscissa β
              (binaryPrefix wStream
                (highDimensionIndexedCut rate h j))
              (h j)
              (h j - highDimensionIndexedCut rate h j)))
          (r - highDimensionIndexedCut rate h j) r : ℝ) ≤
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hRecovery⟩ :=
    reciprocalContinuation_parameter_recovery
      a b β lam hβ hlam hDyadic
  refine ⟨C, hC, ?_⟩
  intro rate h wStream j r hH hCutR hrH
  let S : ℕ := highDimensionIndexedCut rate h j
  have hSH : S ≤ h j := hCutR.trans hrH
  have hLen :
      (binaryPrefix wStream S).length =
        h j - (h j - S) := by
    rw [binaryPrefix_length]
    omega
  have hCut : h j - (h j - S) = S := by omega
  have hR : h j - (h j - S) ≤ r := by omega
  have hBound :=
    hRecovery (binaryPrefix wStream S)
      (h j) (h j - S) r
      hH (Nat.sub_le _ _) hLen hR hrH
  rw [hCut] at hBound
  simpa only [S] using hBound

/-- If an annular argument supplies a capped parameter term plus
the old-prefix length, absorption of its error yields the
required copy-endpoint rate, with additional tolerance to spare.
Stull (2025), Section 5.3, full-continuation arithmetic. -/
theorem indexedReciprocal_copy_endpoint_of_cap
    (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (j r : ℕ) (P : PlanePoint) (E : ℝ)
    (hRate : 0 ≤ (rate j : ℝ))
    (hTau : 0 ≤ (tau j : ℝ))
    (hrH : r ≤ h j)
    (hError : E + 1 ≤
      ((tau j : ℝ) / 16) * (r : ℝ))
    (hCap :
      (1 - (tau j : ℝ) / 16) * (r : ℝ) +
        (highDimensionIndexedCut rate h j : ℝ) - E ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ)) :
    (1 + (rate j : ℝ) - (tau j : ℝ) / 4) * (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ) := by
  have hCut := indexedReciprocal_cut_rate_lower
    rate h j r hRate hrH
  have hR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hTauR : 0 ≤ (tau j : ℝ) * (r : ℝ) :=
    mul_nonneg hTau hR
  linarith only [hCut, hTauR, hError, hCap]

/-- A stage-dependent nonnegative logarithmic overhead, including
the predecessor-endpoint logarithm, is absorbed uniformly at
every precision beyond the copied cut. The threshold is chosen
before the endpoint and the stream prefix.
Stull (2025), Section 5.3, lookahead cost absorption. -/
theorem indexedReciprocal_copy_logarithmic_threshold
    (rate tau : ℕ → ℚ) (C : ℕ → ℝ)
    (hRate : ∀ j, 0 < (rate j : ℝ))
    (hTau : ∀ j, 0 < (tau j : ℝ))
    (hC : ∀ j, 0 ≤ C j) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (j Hprev H r : ℕ),
        copyNeed j ≤ H →
        Hprev ≤ r →
        Nat.floor ((rate j : ℝ) * (H : ℝ)) ≤ r →
        C j *
            (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((Hprev : ℝ) + 2)) +
            C j + 1 ≤
          ((tau j : ℝ) / 16) * (r : ℝ) := by
  classical
  have hThreshold (j : ℕ) :
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (2 * C j + 1) * Real.logb 2 ((r : ℝ) + 2) +
          (2 * C j + 1) ≤
        ((tau j : ℝ) / 16) * (r : ℝ) := by
    have _hE : 0 ≤ 2 * C j + 1 := by
      have hh := hC j
      linarith only [hh]
    have hT : 0 < (tau j : ℝ) / 16 := by
      have hh := hTau j
      linarith only [hh]
    exact eventually_logarithmic_precision_bound
      (2 * C j + 1) ((tau j : ℝ) / 16) hT
  let R : ℕ → ℕ := fun j =>
    Classical.choose (hThreshold j)
  let copyNeed : ℕ → ℕ := fun j =>
    Nat.ceil (((R j : ℝ) + 1) / (rate j : ℝ))
  refine ⟨copyNeed, ?_⟩
  intro j Hprev H r hNeed hPrev hCutR
  have hCeil :
      ((R j : ℝ) + 1) / (rate j : ℝ) ≤
        (copyNeed j : ℝ) := by
    dsimp only [copyNeed]
    exact Nat.le_ceil _
  have hRatePositive : 0 < (rate j : ℝ) := hRate j
  have hCeilMul :=
    (div_le_iff₀ hRatePositive).mp hCeil
  have hNeedCast :
      (copyNeed j : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast hNeed
  have hNeedMul :=
    mul_le_mul_of_nonneg_right hNeedCast hRatePositive.le
  have hScale :
      (R j : ℝ) + 1 ≤
        (rate j : ℝ) * (H : ℝ) := by
    nlinarith only [hCeilMul, hNeedMul]
  have hFloor : R j + 1 ≤
      Nat.floor ((rate j : ℝ) * (H : ℝ)) := by
    apply Nat.le_floor
    simpa only [Nat.cast_add, Nat.cast_one] using hScale
  have hrR : R j ≤ r := by omega
  have hBound :
      (2 * C j + 1) * Real.logb 2 ((r : ℝ) + 2) +
        (2 * C j + 1) ≤
        ((tau j : ℝ) / 16) * (r : ℝ) :=
    (Classical.choose_spec (hThreshold j)) r hrR
  have hPrevCast :
      (Hprev : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hPrev
  have hLogPrev :
      Real.logb 2 ((Hprev : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith only [hPrevCast]
  have hScaled :=
    mul_le_mul_of_nonneg_left hLogPrev (hC j)
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    indexedReciprocal_log_nonneg r
  have hEstimate :
      C j *
          (Real.logb 2 ((r : ℝ) + 2) +
            Real.logb 2 ((Hprev : ℝ) + 2)) +
        C j + 1 ≤
      (2 * C j + 1) * Real.logb 2 ((r : ℝ) + 2) +
        (2 * C j + 1) := by
    nlinarith only [hScaled, hLog, hC j]
  exact hEstimate.trans hBound

/-- The indexed good-scale schedule meets its copy threshold and
places the preceding stage below every current copy precision.
Consequently the logarithmic absorption holds without knowing
any future endpoint or the eventual source prefix.
Stull (2025), Section 5.3, sparse-scale lookahead. -/
theorem indexedReciprocal_copy_error_on_schedule
    (a b d : ℝ) (rate tau : ℕ → ℚ) (C : ℕ → ℝ)
    (hRate : ∀ j, 0 < (rate j : ℝ))
    (hTau : ∀ j, 0 < (tau j : ℝ))
    (hC : ∀ j, 0 ≤ C j) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (freshNeed h : ℕ → ℕ),
        IsIndexedHighDimensionScaleSchedule
          a b d rate copyNeed freshNeed h →
        ∀ j, 0 < j →
        ∀ r, highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          C j *
            (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((h (j - 1) : ℝ) + 2)) +
            C j + 1 ≤
          ((tau j : ℝ) / 16) * (r : ℝ) := by
  obtain ⟨copyNeed, hThreshold⟩ :=
    indexedReciprocal_copy_logarithmic_threshold
      rate tau C hRate hTau hC
  refine ⟨copyNeed, ?_⟩
  intro freshNeed h hStage j hj r hCutR hrH
  have hNeed : copyNeed j ≤ h j := by
    have hT := hStage.1.2.2.2.1 j
    exact (le_max_left
      (copyNeed j)
      (max (freshNeed (j + 1)) (2 ^ (j + 10)))).trans hT
  have hPrevCut :
      h (j - 1) <
        highDimensionIndexedCut rate h j := by
    have hh := (hStage.2.1 (j - 1)).2.2
    have hSub : (j - 1) + 1 = j := by omega
    simpa only [hSub] using hh
  have hPrevR : h (j - 1) ≤ r :=
    hPrevCut.le.trans hCutR
  exact hThreshold j (h (j - 1)) (h j) r
    hNeed hPrevR hCutR

/-- A uniform annular cap for the fully copied continuation
has one stage constant before any endpoint, old-prefix word,
continuation length, or precision is chosen.
Stull (2025), Section 5.3, full-reciprocal alternative. -/
def IsIndexedReciprocalAnnularCap
    (a b β : ℝ) (rate tau : ℕ → ℚ)
    (C : ℕ → ℝ) (y : RealPoint) : Prop :=
  ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
    (∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1)) →
    (∀ j, 2 ^ h j ≤ h (j + 1)) →
    (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
    IsIndexedReciprocalBlockStream β rate h nSeq
      (signedBinaryBit (y 0)) wStream →
    ∀ j, 0 < j →
    ∀ r, highDimensionIndexedCut rate h j ≤ r →
      r ≤ h j →
      let pref := binaryPrefix wStream
        (highDimensionIndexedCut rate h j)
      let P := linePoint a b
        (reciprocalContinuationAbscissa β pref (h j)
          (h j - highDimensionIndexedCut rate h j))
      (1 - (tau j : ℝ) / 16) * (r : ℝ) +
        (highDimensionIndexedCut rate h j : ℝ) -
        (C j *
          (Real.logb 2 ((r : ℝ) + 2) +
            Real.logb 2 ((h (j - 1) : ℝ) + 2)) + C j) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ)

/-- A uniform full-reciprocal annular cap, once established
independently of the endpoint and prefix, yields the precise
signed local-copy lower bound. Its stage threshold is selected
before any scale schedule or stream.
Stull (2025), Section 5.3, endpoint consequence. -/
theorem indexedReciprocal_local_separation_of_annular_cap
    (a b d β s : ℝ)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint)
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hAnnular : IsIndexedReciprocalAnnularCap
      a b β rate tau C y) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (freshNeed h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        IsIndexedHighDimensionScaleSchedule
          a b d rate copyNeed freshNeed h →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ j, 0 < j →
        ∀ r, highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          let pref := binaryPrefix wStream
            (highDimensionIndexedCut rate h j)
          let P := linePoint a b
            (reciprocalContinuationAbscissa β pref (h j)
              (h j - highDimensionIndexedCut rate h j))
          (1 + (rate j : ℝ) - (tau j : ℝ) / 4) *
            (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            P (dyadicRadius r) : ℝ) := by
  have hRate (j : ℕ) : 0 < (rate j : ℝ) := by
    exact_mod_cast (hProfile.1 j).1
  have hTau (j : ℕ) : 0 < (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1
  obtain ⟨copyNeed, hError⟩ :=
    indexedReciprocal_copy_error_on_schedule
      a b d rate tau C hRate hTau hC
  refine ⟨copyNeed, ?_⟩
  intro freshNeed h nSeq wStream hStage hStream j hj r hCutR hrH
  let pref := binaryPrefix wStream
    (highDimensionIndexedCut rate h j)
  let P := linePoint a b
    (reciprocalContinuationAbscissa β pref (h j)
      (h j - highDimensionIndexedCut rate h j))
  have hCap :=
    hAnnular h nSeq wStream hStage.2.1
      hStage.1.2.2.1 hStage.2.2 hStream
      j hj r hCutR hrH
  have hSmall :=
    hError freshNeed h hStage j hj r hCutR hrH
  exact indexedReciprocal_copy_endpoint_of_cap
    rate tau h j r P
    (C j *
      (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((h (j - 1) : ℝ) + 2)) + C j)
    (hRate j).le (hTau j).le hrH hSmall hCap


/-- The preceding stage endpoint is at most twice the logarithm
of every precision beyond the current indexed copy cut.
Stull (2025), Section 5.3, exponential sparse-scale geometry. -/
theorem indexedReciprocal_predecessor_log_bound
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hgrowth : ∀ i, 2 ^ h i ≤ h (i + 1))
    (hsq : ∀ i, h i ≤ (highDimensionIndexedCut rate h i) ^ 2)
    (j r : ℕ) (hj : 0 < j)
    (hSr : highDimensionIndexedCut rate h j ≤ r) :
    (h (j - 1) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 2) := by
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hpower : 2 ^ h (j - 1) ≤ h j := by
    simpa only [hstep] using hgrowth (j - 1)
  have hcut : h j ≤ (highDimensionIndexedCut rate h j) ^ 2 :=
    hsq j
  have hcutR :
      (highDimensionIndexedCut rate h j) ^ 2 ≤ (r + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hbound : 2 ^ h (j - 1) ≤ (r + 2) ^ 2 :=
    hpower.trans (hcut.trans hcutR)
  have hreal :
      (2 : ℝ) ^ h (j - 1) ≤ ((r : ℝ) + 2) ^ 2 := by
    exact_mod_cast hbound
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ h (j - 1)) ≤
        Real.logb 2 (((r : ℝ) + 2) ^ 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  calc
    (h (j - 1) : ℝ) =
        Real.logb 2 ((2 : ℝ) ^ h (j - 1)) := by
          rw [Real.logb_pow,
            Real.logb_self_eq_one
              (by norm_num : (1 : ℝ) < 2)]
          ring
    _ ≤ Real.logb 2 (((r : ℝ) + 2) ^ 2) := hlog
    _ = 2 * Real.logb 2 ((r : ℝ) + 2) := by
      rw [Real.logb_pow]
      norm_num

/-- The original source prefix is obtained from the visible
indexed stream prefix by supplying its initial erased segment.
Stull (2022), Proposition 16, finite source reconstruction. -/
def indexedReciprocalSourcePrefixDecoder
    (z : (BitString × BitString) × ℕ) : BitString :=
  z.1.2 ++ z.1.1.drop z.1.2.length

/-- The source-prefix replacement decoder is computable.
Stull (2022), Proposition 16, effective finite coding. -/
theorem indexedReciprocalSourcePrefixDecoder_computable :
    Computable indexedReciprocalSourcePrefixDecoder := by
  let T := (BitString × BitString) × ℕ
  have hpair : Computable (@Prod.fst (BitString × BitString) ℕ) :=
    Computable.fst
  have hfirst : Computable (fun z : T => z.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact hh
  have hsecond : Computable (fun z : T => z.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact hh
  have hlen : Computable (fun z : T => z.1.2.length) := by
    have hh := Computable.list_length.comp hsecond
    exact hh
  have hdrop : Computable (fun z : T =>
      z.1.1.drop z.1.2.length) := by
    have hh := Primrec.list_drop.to_comp.comp hlen hfirst
    exact hh
  have hh := Primrec.list_append.to_comp.comp hsecond hdrop
  exact hh

/-- Before an indexed copy cut, at most the predecessor source
prefix must be given literally to reconstruct the original
source bits. Stull (2022), Proposition 16. -/
theorem indexedReciprocal_source_prefix_decoder
    (β : ℝ) (rate : ℕ → ℚ) (h nSeq : ℕ → ℕ)
    (u wStream : ℕ → Bool)
    (hStream : IsIndexedReciprocalBlockStream β rate h nSeq
      u wStream)
    (j t : ℕ) (hj : 0 < j)
    (hCut : t ≤ highDimensionIndexedCut rate h j) :
    indexedReciprocalSourcePrefixDecoder
      ((binaryPrefix wStream t,
        binaryPrefix u (min t (h (j - 1)))), 0) =
      binaryPrefix u t := by
  let p : ℕ := h (j - 1)
  by_cases ht : t ≤ p
  · have hmin : min t p = t := Nat.min_eq_left ht
    have hdrop :
        (binaryPrefix wStream t).drop t = ([] : BitString) :=
      List.drop_eq_nil_of_le (by
        rw [binaryPrefix_length])
    simp only [indexedReciprocalSourcePrefixDecoder,
      p, hmin, binaryPrefix_length, hdrop, List.append_nil]
  · have hpt : p ≤ t := by omega
    have hmin : min t p = p := Nat.min_eq_right hpt
    have hprefix :=
      indexedReciprocalBlockStream_fresh_prefix
        β rate h nSeq u wStream hStream j t hj hpt hCut
    simpa only [indexedReciprocalSourcePrefixDecoder,
      p, hmin, binaryPrefix_length] using hprefix.symm

/-- The indexed random-source bits below the current cut have
complexity at least their length, up to a logarithm of the
current copy precision. The constant is uniform in all
separated sparse schedules and copied words.
Stull (2025), Section 5.3, old-source information. -/
theorem indexedReciprocal_before_cut_information
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ (j r t : ℕ), 0 < j →
          highDimensionIndexedCut rate h j ≤ r →
          t ≤ highDimensionIndexedCut rate h j →
          (t : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b)
            (euclideanOne (binaryReal wStream))
            (dyadicRadius t) : ℝ) := by
  let A : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨cTransfer, hcTransfer, hTransfer⟩ :=
    precisionComplexity_le_of_prefix_decoder A
      indexedReciprocalSourcePrefixDecoder
      indexedReciprocalSourcePrefixDecoder_computable
  obtain ⟨hy0, hy1, cRandom, hcRandom, hRandomBound⟩ := hRandom
  let C : ℝ := cRandom + 3 * cTransfer + 3
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream j r t hj hSr ht
  have hmono : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact ((hsep i).2.2).trans ((hsep (i + 1)).2.1)
  have hcanonical :
      HasCanonicalBinaryExpansion wStream :=
    indexedReciprocalBlockStream_canonical
      β rate h nSeq (signedBinaryBit (y 0)) wStream
      hβ hmono
      (fun k hk => ⟨(hsep k).1, (hsep k).2.1⟩)
      hStream
  have hyReal :
      binaryReal (signedBinaryBit (y 0)) = y 0 :=
    binaryReal_signedBinaryBit (y 0) hy0 hy1
  have hY :
      euclideanOne (binaryReal (signedBinaryBit (y 0))) = y := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [hyReal, euclideanOne]
  let lit : BitString :=
    binaryPrefix (signedBinaryBit (y 0))
      (min t (h (j - 1)))
  have hdecode :
      indexedReciprocalSourcePrefixDecoder
        ((binaryPrefix wStream t, lit), 0) =
      binaryPrefix (signedBinaryBit (y 0)) t := by
    simpa only [lit] using
      indexedReciprocal_source_prefix_decoder
        β rate h nSeq (signedBinaryBit (y 0)) wStream
        hStream j t hj ht
  have hRecover :=
    hTransfer (signedBinaryBit (y 0)) wStream
      (signedBinaryBit_canonical (y 0)) hcanonical
      t lit 0 hdecode
  rw [hY] at hRecover
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lt : ℝ := Real.logb 2 ((t : ℝ) + 2)
  have hLt : Lt ≤ Lr := by
    dsimp only [Lt, Lr]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have htr : t ≤ r := ht.trans hSr
    have hh : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    linarith only [hh]
  have hLr : 0 ≤ Lr := by
    dsimp only [Lr]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hh]
  have hLit :
      (lit.length : ℝ) ≤ 2 * Lr := by
    have hlen : lit.length ≤ h (j - 1) := by
      dsimp only [lit]
      rw [binaryPrefix_length]
      exact Nat.min_le_right _ _
    have hcast : (lit.length : ℝ) ≤ (h (j - 1) : ℝ) := by
      exact_mod_cast hlen
    exact hcast.trans
      (indexedReciprocal_predecessor_log_bound
        rate h hgrowth hsq j r hj hSr)
  have hTwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hRecover' :
      (precisionComplexityNat (euclideanPresentation 1) A y
        (dyadicRadius t) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal wStream)) (dyadicRadius t) : ℝ) +
      (lit.length : ℝ) + cTransfer * Lt + 2 * cTransfer := by
    have hh := hRecover
    simp only [Nat.cast_zero, zero_add, hTwo, mul_one] at hh
    dsimp only [Lt]
    linarith only [hh]
  have hRandom' :
      (t : ℝ) - cRandom * Lt - cRandom ≤
      (precisionComplexityNat (euclideanPresentation 1) A y
        (dyadicRadius t) : ℝ) := by
    simpa only [A, Lt] using hRandomBound t
  have hcoef : cRandom + cTransfer + 2 ≤ C := by
    dsimp only [C]
    linarith only [hcTransfer]
  have hconst : cRandom + 2 * cTransfer ≤ C := by
    dsimp only [C]
    linarith only [hcTransfer]
  have hLtScaled :=
    mul_le_mul_of_nonneg_left hLt (add_nonneg hcRandom hcTransfer)
  have hCoefScaled := mul_le_mul_of_nonneg_right hcoef hLr
  change
      (t : ℝ) - C * Lr - C ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal wStream)) (dyadicRadius t) : ℝ)
  linarith only [hRecover', hRandom', hLit,
    hLtScaled, hCoefScaled, hconst]



/-- Equal length-t canonical binary prefixes give equivalent
precision-t one-dimensional complexities, with logarithmic
overhead uniform in both points and their oracle.
Stull (2022), Corollaries 4–5, binary-grid comparison. -/
theorem indexedReciprocal_equal_prefix_precision
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : ℕ → Bool),
        HasCanonicalBinaryExpansion u →
        HasCanonicalBinaryExpansion v →
        ∀ (t : ℕ), binaryPrefix u t = binaryPrefix v t →
          (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne (binaryReal u)) (dyadicRadius t) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne (binaryReal v)) (dyadicRadius t) : ℝ) +
            C * Real.logb 2 ((t : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 1
  let C : ℝ := 8 + 2 * |cGrid|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u v hu hv t heq
  let X : RealPoint := euclideanOne (binaryReal u)
  let Y : RealPoint := euclideanOne (binaryReal v)
  let L : ℝ := Real.logb 2 ((t : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith only [ht]
  have hcode :
      rationalEuclideanVectorCode 1 (realDyadicGrid X t) =
      rationalEuclideanVectorCode 1 (realDyadicGrid Y t) := by
    calc
      _ = binaryPrefixToGridCode (binaryPrefix u t) :=
        (binaryPrefixToGridCode_eq_grid u hu t).symm
      _ = binaryPrefixToGridCode (binaryPrefix v t) := by rw [heq]
      _ = _ := binaryPrefixToGridCode_eq_grid v hv t
  have hU :
      (precisionComplexityNat (euclideanPresentation 1) A X
        (dyadicRadius t) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode 1 (realDyadicGrid X t)) : ℝ) +
        4 * L + cGrid := by
    simpa only [L] using (hGrid X t).1
  have hV :
      (oracleComplexity A
        (rationalEuclideanVectorCode 1 (realDyadicGrid X t)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A Y
        (dyadicRadius t) : ℝ) + 4 * L + cGrid := by
    simpa only [L, hcode] using (hGrid Y t).2
  have hCoef : (8 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cGrid]
  have hConst : 2 * cGrid ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cGrid]
  have hScaled := mul_le_mul_of_nonneg_right hCoef hL
  change
      (precisionComplexityNat (euclideanPresentation 1) A X
        (dyadicRadius t) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A Y
        (dyadicRadius t) : ℝ) + C * L + C
  linarith only [hU, hV, hScaled, hConst]

/-- Taking the first t digits of an H-bit binary prefix gives
the original t-bit prefix, whenever t≤H.
Stull (2022), Lemma 20, finite binary prefix. -/
private theorem indexedReciprocal_take_binary_prefix
    (w : ℕ → Bool) (t H : ℕ) (ht : t ≤ H) :
    (binaryPrefix w H).take t = binaryPrefix w t := by
  unfold binaryPrefix
  rw [← List.map_take, List.take_range, Nat.min_eq_left ht]

/-- Up to and including the copied cut, the full reciprocal
abscissa has exactly the visible indexed-stream prefix.
Stull (2022), Lemma 20, exact full-continuation digits. -/
theorem indexedReciprocal_full_copy_prefix
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (wStream : ℕ → Bool) (j t : ℕ)
    (hSH : highDimensionIndexedCut rate h j ≤ h j)
    (ht : t ≤ highDimensionIndexedCut rate h j) :
    binaryPrefix
      (signedBinaryBit
        (reciprocalContinuationAbscissa β
          (binaryPrefix wStream
            (highDimensionIndexedCut rate h j))
          (h j) (h j - highDimensionIndexedCut rate h j))) t =
      binaryPrefix wStream t := by
  let S : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let m : ℕ := H - S
  let x : ℝ := reciprocalContinuationAbscissa β
    (binaryPrefix wStream S) H m
  have hmH : m ≤ H := by dsimp only [m]; omega
  have hLen :
      (binaryPrefix wStream S).length = H - m := by
    dsimp only [m, S, H]
    rw [binaryPrefix_length]
    omega
  have hFull :
      binaryPrefix (signedBinaryBit x) H =
        binaryPrefix wStream S ++ reciprocalContinuationWord β m m := by
    exact reciprocalContinuationAbscissa_signed_prefix
      β hβ m m H le_rfl hmH
      (binaryPrefix wStream S) hLen
  have htH : t ≤ H := ht.trans hSH
  have htake : (binaryPrefix wStream S).take t =
      binaryPrefix wStream t :=
    indexedReciprocal_take_binary_prefix wStream t S ht
  have htakeFull :
      (binaryPrefix (signedBinaryBit x) H).take t =
        binaryPrefix (signedBinaryBit x) t :=
    indexedReciprocal_take_binary_prefix (signedBinaryBit x) t H htH
  have htakeAppend :
      (binaryPrefix wStream S ++ reciprocalContinuationWord β m m).take t =
        binaryPrefix wStream t := by
    rw [List.take_append]
    have hzero : t - (binaryPrefix wStream S).length = 0 := by
      rw [binaryPrefix_length]
      omega
    simp only [hzero, List.take_zero, List.append_nil]
    exact htake
  change binaryPrefix (signedBinaryBit x) t = binaryPrefix wStream t
  rw [← htakeFull, hFull]
  exact htakeAppend

/-- At all precisions below the copied cut, the full
reciprocal continuation retains the near-maximal source
information, with a constant fixed before the schedule.
Stull (2025), Section 5.3, source-compatible copy prefix. -/
theorem indexedReciprocal_full_copy_prefix_information
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ (j r t : ℕ), 0 < j →
          highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          t ≤ highDimensionIndexedCut rate h j →
          (t : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b)
            (euclideanOne
              (reciprocalContinuationAbscissa β
                (binaryPrefix wStream
                  (highDimensionIndexedCut rate h j))
                (h j) (h j - highDimensionIndexedCut rate h j)))
            (dyadicRadius t) : ℝ) := by
  let A : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨cSource, hcSource, hSource⟩ :=
    indexedReciprocal_before_cut_information
      a b β hβ y hRandom rate
  obtain ⟨cPrefix, hcPrefix, hPrefix⟩ :=
    indexedReciprocal_equal_prefix_precision A
  let C : ℝ := cSource + cPrefix + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream j r t hj hSr hrH ht
  have hmono : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact ((hsep k).2.2).trans ((hsep (k + 1)).2.1)
  have hcanStream : HasCanonicalBinaryExpansion wStream :=
    indexedReciprocalBlockStream_canonical
      β rate h nSeq (signedBinaryBit (y 0)) wStream hβ hmono
      (fun k hk => ⟨(hsep k).1, (hsep k).2.1⟩) hStream
  let x : ℝ := reciprocalContinuationAbscissa β
    (binaryPrefix wStream
      (highDimensionIndexedCut rate h j))
    (h j) (h j - highDimensionIndexedCut rate h j)
  have hx : 0 ≤ x ∧ x < 1 := by
    simpa only [x] using
      indexedReciprocal_full_copy_abscissa_bounds
        β hβ rate h wStream j (hSr.trans hrH)
  have hxReal :
      binaryReal (signedBinaryBit x) = x :=
    binaryReal_signedBinaryBit x hx.1 hx.2
  have hEq :
      binaryPrefix wStream t =
        binaryPrefix (signedBinaryBit x) t := by
    have h := indexedReciprocal_full_copy_prefix
      β hβ rate h wStream j t (hSr.trans hrH) ht
    exact h.symm
  have hCompare :=
    hPrefix wStream (signedBinaryBit x) hcanStream
      (signedBinaryBit_canonical x) t hEq
  rw [hxReal] at hCompare
  have hLower :=
    hSource h nSeq wStream hsep hgrowth hsq hStream
      j r t hj hSr ht
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lt : ℝ := Real.logb 2 ((t : ℝ) + 2)
  have hLt : Lt ≤ Lr := by
    dsimp only [Lt, Lr]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have htr : t ≤ r := ht.trans hSr
    have hh : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    linarith only [hh]
  have hLr : 0 ≤ Lr := indexedReciprocal_log_nonneg r
  have hScale :=
    mul_le_mul_of_nonneg_left hLt hcPrefix
  have hCoeff : cSource + cPrefix ≤ C := by
    dsimp only [C]
    linarith
  have hConst : cSource + cPrefix ≤ C := hCoeff
  have hCoeffScaled :=
    mul_le_mul_of_nonneg_right hCoeff hLr
  change
      (t : ℝ) - C * Lr - C ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne x) (dyadicRadius t) : ℝ)
  have hSourceLower :
      (t : ℝ) - cSource * Lr - cSource ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal wStream)) (dyadicRadius t) : ℝ) := by
    simpa only [A, Lr] using hLower
  have hPrefixCost :
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal wStream)) (dyadicRadius t) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne x) (dyadicRadius t) : ℝ) +
        cPrefix * Lt + cPrefix := by
    simpa only [A, Lt] using hCompare
  linarith only [hSourceLower, hPrefixCost, hScale,
    hCoeffScaled, hConst]


/-- At every precision below the copied cut, the full
reciprocal abscissa retains near-maximal conditional
information even in the parameter cap-advice context.
Stull (2025), Section 5.3, annular conditional estimate. -/
theorem indexedReciprocal_full_copy_advised_conditional_lower
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ η : ℝ, 0 ≤ η →
        ∀ (j r t : ℕ), 0 < j →
          highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          t ≤ highDimensionIndexedCut rate h j →
          (t : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) ∅
            (euclideanOne
              (reciprocalContinuationAbscissa β
                (binaryPrefix wStream
                  (highDimensionIndexedCut rate h j))
                (h j) (h j - highDimensionIndexedCut rate h j)))
            (lineParameters a b) t r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨cSource, hcSource, hSource⟩ :=
    indexedReciprocal_full_copy_prefix_information
      a b β hβ y hRandom rate
  obtain ⟨cOracle, cOracleConst, hcOracle, hcOracleConst, hOracle⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨cPres, hcPres, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ p
  let C : ℝ :=
    cSource + cOracle + cOracleConst + cPres + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream
    η hη j r t hj hSr hrH ht
  let x : ℝ := reciprocalContinuationAbscissa β
    (binaryPrefix wStream (highDimensionIndexedCut rate h j))
    (h j) (h j - highDimensionIndexedCut rate h j)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
  have htr : t ≤ r := ht.trans hSr
  have hSourceLower :
      (t : ℝ) - cSource * L - cSource ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) := by
    simpa only [x, L] using
      hSource h nSeq wStream hsep hgrowth hsq
        hStream j r t hj hSr hrH ht
  have hOracleCost :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) +
        cOracle * L + cOracleConst := by
    simpa only [lineParameterOracle, p, L] using
      hOracle (euclideanOne x) t r htr
  have hPresCost :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r
        (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ) +
        cPres * L + cPres :=
    hPres η hη (euclideanOne x) t r
  have hCoeff : cSource + cOracle + cPres ≤ C := by
    dsimp only [C]
    linarith only [hcOracleConst]
  have hConst : cSource + cOracleConst + cPres ≤ C := by
    dsimp only [C]
    linarith only [hcOracle]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
      (t : ℝ) - C * L - C ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r
        (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ)
  linarith only [hSourceLower, hOracleCost, hPresCost,
    hScaled, hConst]

/-- Exchanging the two components of a finite cap-advice
condition is a computable rearrangement of binary words.
Lutz–Stull (2020), Lemma 2.6, conditional information. -/
private def indexedReciprocalAdvisedSwap (z : BitString) : BitString :=
  pairCode (decodeSecond z) (decodeFirst z)

/-- The finite condition swap is computable.
Lutz–Stull (2020), Lemma 2.6. -/
private theorem indexedReciprocalAdvisedSwap_computable :
    Computable indexedReciprocalAdvisedSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

/-- Swapping a coded pair exchanges its components exactly.
Lutz–Stull (2020), Lemma 2.6. -/
private theorem indexedReciprocalAdvisedSwap_pair
    (u v : BitString) :
    indexedReciprocalAdvisedSwap (pairCode u v) = pairCode v u := by
  simp [indexedReciprocalAdvisedSwap, decodeFirst_pairCode,
    decodeSecond_pairCode]


/-- The advised Euclidean point-chain inequalities have
a single constant for all output points once the condition point
is fixed. This is the uniform-in-output form of the string
chain rule and bounded-grid argument.
Lutz–Stull (2020), Lemma 2.6; Stull (2025), Section 5.3. -/
theorem indexedReciprocal_uniform_advised_chain
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (y : EuclideanSpace ℝ (Fin m))
        (σ : BitString) (r : ℕ),
      ((advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨cJoint, hJoint⟩ :=
    advisedEuclideanAppend_gridCode_equiv m n hm hn A
  obtain ⟨cPoint, hPoint⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cConditional, hConditional⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      m n hm hn A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A indexedReciprocalAdvisedSwap
      indexedReciprocalAdvisedSwap_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨M, hM, hKLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  let c : ℝ :=
    |cJoint| + |cPoint| + |cConditional| + (cSwap : ℝ) +
      |cChain| + 2 * |Real.logb 2 M| + 2
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  intro y σ r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let U := rationalEuclideanVectorCode m (realDyadicGrid y r)
  let X : ℝ := (r : ℝ) + 2
  let L : ℝ := Real.logb 2 X
  have hLnonneg : 0 ≤ L := by
    dsimp [L, X]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hJointUpper :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          cJoint * L + cJoint := by
    simpa [U, V, L] using (hJoint σ y p r).1
  have hJointLower :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          cJoint * L + cJoint := by
    simpa [U, V, L] using (hJoint σ y p r).2
  have hPointUpper :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          cPoint * L + cPoint := by
    simpa [U, V, L] using (hPoint σ p r).2
  have hPointLower :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          cPoint * L + cPoint := by
    simpa [U, V, L] using (hPoint σ p r).1
  have hConditionalUpper :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p r r σ : ℝ) +
          cConditional * L + cConditional := by
    simpa [U, V, L, max_self] using
      (hConditional σ y p r r).2
  have hConditionalLower :
      (advisedConditionalPrecisionComplexityNat
        m n hm hn A y p r r σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          cConditional * L + cConditional := by
    simpa [U, V, L, max_self] using
      (hConditional σ y p r r).1
  have hSwapUpperNat :
      oraclePrefixComplexityNat A U (pairCode σ V) ≤
        oraclePrefixComplexityNat A U (pairCode V σ) + cSwap := by
    simpa only [indexedReciprocalAdvisedSwap_pair] using
      hSwap U (pairCode σ V)
  have hSwapLowerNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [indexedReciprocalAdvisedSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapUpper :
      (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapUpperNat
  have hSwapLower :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapLowerNat
  have hString := hChain σ V U
  have hKlin := hKLinear σ r
  have hKlog :
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hKlin
    calc
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * Real.logb 2 (M * X) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * Real.logb 2 X + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show X ≠ 0 by dsimp [X]; positivity)]
        ring
      _ = 2 * L + 2 * Real.logb 2 M := by
        dsimp [L]
  have hCoeffUpper :
      cJoint + cPoint + cConditional ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ)),
      abs_nonneg cChain, abs_nonneg (Real.logb 2 M)]
  have hConstUpper :
      cJoint + cPoint + cConditional + cChain + (cSwap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain,
      abs_nonneg (Real.logb 2 M)]
  have hCoeffLower :
      cPoint + cConditional + cJoint + 2 ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ)),
      abs_nonneg cChain, abs_nonneg (Real.logb 2 M)]
  have hConstLower :
      cPoint + cConditional + cJoint + (cSwap : ℝ) +
          cChain + 2 * Real.logb 2 M ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain,
      le_abs_self (Real.logb 2 M), (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ))]
  have hUpperRaw :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          (cJoint + cPoint + cConditional) * L +
          (cJoint + cPoint + cConditional + cChain + (cSwap : ℝ)) := by
    linarith [hJointUpper, hString.1, hSwapUpper,
      hPointUpper, hConditionalUpper]
  have hLowerRaw :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          (cPoint + cConditional + cJoint + 2) * L +
          (cPoint + cConditional + cJoint + (cSwap : ℝ) +
            cChain + 2 * Real.logb 2 M) := by
    linarith [hPointLower, hConditionalLower, hSwapLower,
      hString.2, hKlog, hJointLower]
  have hUpperCoefficient :=
    mul_le_mul_of_nonneg_right hCoeffUpper hLnonneg
  have hLowerCoefficient :=
    mul_le_mul_of_nonneg_right hCoeffLower hLnonneg
  constructor
  · calc
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          (cJoint + cPoint + cConditional) * L +
          (cJoint + cPoint + cConditional + cChain + (cSwap : ℝ)) :=
        hUpperRaw
      _ ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) + c * L + c := by
        linarith [hUpperCoefficient, hConstUpper]
  · calc
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          (cPoint + cConditional + cJoint + 2) * L +
          (cPoint + cConditional + cJoint + (cSwap : ℝ) +
            cChain + 2 * Real.logb 2 M) :=
        hLowerRaw
      _ ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) + c * L + c := by
        linarith [hLowerCoefficient, hConstLower]





/-- Making the output precision finer cannot decrease
the advised maximum-over-condition precision complexity,
for arbitrary positive output and condition dimensions.
Lutz–Stull (2020), Lemma 2.6(ii), monotonicity of
conditional precision complexity. -/
theorem indexedReciprocal_advised_output_monotone
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (σ : BitString) (s t r : ℕ) (hst : s ≤ t) :
    advisedConditionalPrecisionComplexityNat
      m n hm hn A z p s r σ ≤
    advisedConditionalPrecisionComplexityNat
      m n hm hn A z p t r σ := by
  unfold advisedConditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A z p t r σ)
  have hrad : dyadicRadius t ≤ dyadicRadius s :=
    dyadicRadius_antitone hst
  unfold advisedConditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  apply le_iSup_of_le j
  apply le_iSup_of_le hj
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i
    (iInf_le_of_le (lt_of_lt_of_le hi hrad) le_rfl)


/-- The full-copy parameter–abscissa triple contains the
current capped parameter information plus every copied-cut
source bit, up to a logarithmic overhead uniform in the
schedule, stage, abscissa, precision, and advice threshold.
Stull (2025), Section 5.3, advised point-chain inequality. -/
theorem indexedReciprocal_full_copy_joint_lower
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ η : ℝ, 0 ≤ η →
        ∀ (j r : ℕ), 0 < j →
          highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters a b) r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) +
          (highDimensionIndexedCut rate h j : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (advisedPrecisionComplexityNat 3 ∅
            (lineTriplePoint a b
              (reciprocalContinuationAbscissa β
                (binaryPrefix wStream
                  (highDimensionIndexedCut rate h j))
                (h j) (h j - highDimensionIndexedCut rate h j))) r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨cCond, hcCond, hCond⟩ :=
    indexedReciprocal_full_copy_advised_conditional_lower
      a b β hβ y hRandom rate
  obtain ⟨cChain, hcChain, hChain⟩ :=
    indexedReciprocal_uniform_advised_chain
      1 2 (by decide) (by decide) ∅ p
  let C : ℝ := cCond + |cChain| + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream
    η hη j r hj hSr hrH
  let x : ℝ := reciprocalContinuationAbscissa β
    (binaryPrefix wStream (highDimensionIndexedCut rate h j))
    (h j) (h j - highDimensionIndexedCut rate h j)
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅ p η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
  have hCondAtCut :
      (highDimensionIndexedCut rate h j : ℝ) -
        cCond * L - cCond ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p
        (highDimensionIndexedCut rate h j) r σ : ℝ) := by
    simpa only [x, p, σ, L] using
      hCond h nSeq wStream hsep hgrowth hsq hStream
        η hη j r (highDimensionIndexedCut rate h j)
        hj hSr hrH le_rfl
  have hConditionalMonotone :
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p
        (highDimensionIndexedCut rate h j) r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) := by
    exact_mod_cast
      (indexedReciprocal_advised_output_monotone
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) p σ
        (highDimensionIndexedCut rate h j) r r hSr)
  have hChainAt :
      (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) +
        cChain * L + cChain := by
    simpa only [lineTriplePoint, L] using
      (hChain (euclideanOne x) σ r).2
  have hCoeff : cCond + cChain ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cChain]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
      (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
        (highDimensionIndexedCut rate h j : ℝ) -
        C * L - C ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ)
  linarith only [hCondAtCut, hConditionalMonotone,
    hChainAt, hScaled, hCoeff]


/-- The capped parameter information and the reciprocal
source prefix force every competing incident line in the
dyadic annulus to carry the required geometric information.
The constants precede the variable abscissa and stage.
Stull (2025), Section 5.3, annular alternative-line estimate. -/
theorem indexedReciprocal_full_copy_annular_separation
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ)
    (η θ d ζ D : ℝ)
    (hη : 0 ≤ η) (hθ : 0 < θ)
    (hδ : 0 ≤ 1 - η) (hmargin : 0 ≤ d - ζ - η)
    (hParameter : ∀ k : ℕ,
      (d - ζ) * (k : ℝ) - D ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ)) :
    ∃ R : ℕ,
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ (j r : ℕ), 0 < j →
          R ≤ r →
          highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
        ∀ u v : ℝ,
          let x := reciprocalContinuationAbscissa β
            (binaryPrefix wStream
              (highDimensionIndexedCut rate h j))
            (h j) (h j - highDimensionIndexedCut rate h j)
          u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius (r - highDimensionIndexedCut rate h j) →
          (η - θ) * (r : ℝ) +
            (1 - η) * ((r : ℝ) +
              Real.logb 2
                (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  obtain ⟨cCond, hcCond, hCond⟩ :=
    indexedReciprocal_full_copy_advised_conditional_lower
      a b β hβ y hRandom rate
  obtain ⟨cCap, hcCap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  obtain ⟨cAlt, hcAlt, hAlt⟩ :=
    boundedAbscissa_lineAlternative_lower ∅ a b
  let E : ℝ := 8 + cCond + cCap + cAlt + |D|
  have _hE : 0 ≤ E := by dsimp only [E]; positivity
  have hVcoeff : cCond + cCap + cAlt ≤ E := by
    dsimp only [E]
    linarith only [abs_nonneg D]
  have hVconst : cCond + cCap + cAlt + |D| ≤ E := by
    dsimp only [E]
    linarith
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound E θ hθ
  refine ⟨R, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream
    j r hj hrR hSr hrH u v x hinc hdistLow hdistHigh
  let S : ℕ := highDimensionIndexedCut rate h j
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅
      (lineParameters a b) η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let distance : ℝ :=
    dist (lineParameters u v) (lineParameters a b)
  have hx : 0 ≤ x ∧ x < 1 := by
    simpa only [x, S] using
      indexedReciprocal_full_copy_abscissa_bounds
        β hβ rate h wStream j (hSr.trans hrH)
  have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
  have hRR : E * L + E ≤ θ * (r : ℝ) := hR r hrR
  have hdpos : 0 < distance :=
    (dyadicRadius_pos r).trans_le hdistLow
  have hsmall :
      dyadicRadius (r - S) ≤ (1 : ℝ) := by
    have hh := dyadicRadius_antitone (Nat.zero_le (r - S))
    have hzero : dyadicRadius 0 = (1 : ℝ) := by
      simp [dyadicRadius]
    rw [hzero] at hh
    exact hh
  have hdlessOne : distance < 1 := hdistHigh.trans_le hsmall
  obtain ⟨k, hkr, hAnnLow, hAnnHigh⟩ :=
    exists_dyadicRadius_bracket distance r hdpos hdlessOne hdistLow
  have hAnnLow' : dyadicRadius (k + 1) < distance := by
    simpa only [distance, dist_comm] using hAnnLow
  have hAnnHigh' : distance ≤ dyadicRadius k := by
    simpa only [distance, dist_comm] using hAnnHigh
  have hSk : r - S ≤ k := by
    by_contra hbad
    have hk : k + 1 ≤ r - S := by omega
    have hrad := dyadicRadius_antitone hk
    have hchain : dyadicRadius (k + 1) <
        dyadicRadius (r - S) :=
      hAnnLow'.trans hdistHigh
    exact (not_lt_of_ge hrad) hchain
  have hRkCut : r - k ≤ S := by omega
  have hRkReal : ((r - k : ℕ) : ℝ) =
      (r : ℝ) - (k : ℝ) := by
    have hh : ((r - k : ℕ) : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hkr)
    linarith only [hh]
  have hRkMul : η * ((r - k : ℕ) : ℝ) =
      η * (r : ℝ) - η * (k : ℝ) := by
    rw [hRkReal]
    ring
  have hkreal : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hRkNonneg : 0 ≤ ((r - k : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hneq : (u, v) ≠ (a, b) := by
    intro heq
    have hu : u = a := congrArg Prod.fst heq
    have hv : v = b := congrArg Prod.snd heq
    subst u
    subst v
    simp only [dist_self] at hdistLow
    exact (not_le_of_gt (dyadicRadius_pos r)) hdistLow
  have hAltBound :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
        cAlt * L + cAlt := by
    apply hAlt x hx.1 hx.2.le σ u v r k
    · simpa only [x, S] using hinc
    · exact hneq
    · simpa only [distance, dist_comm] using hAnnLow.le
    · simpa only [distance, dist_comm] using hAnnHigh
    · exact hkr
  have hCapAt := (hCap η hη r).2 k hkr
  have hCapLower :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
        cCap * L + cCap := by
    have hlo := (abs_le.mp hCapAt).1
    dsimp only [σ, L] at hlo ⊢
    linarith only [hlo]
  have hCondLower :
      ((r - k : ℕ) : ℝ) - cCond * L - cCond ≤
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) := by
    simpa only [x, S, σ, L] using
      hCond h nSeq wStream hsep hgrowth hsq hStream
        η hη j r (r - k) hj hSr hrH hRkCut
  have hA3 :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) +
        ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
        (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) := by
    linarith only [hAltBound, hCapLower, hCondLower]
  have hV :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ E * L + E := by
    have hscaled := mul_le_mul_of_nonneg_right hVcoeff hL
    linarith only [hscaled, hVconst]
  have hVsmall :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ θ * (r : ℝ) :=
    hV.trans hRR
  have hAnnularAlgebra :
      (η - θ) * (r : ℝ) +
        (1 - η) * ((r - k : ℕ) : ℝ) =
      η * (k : ℝ) + ((r - k : ℕ) : ℝ) -
        θ * (r : ℝ) := by
    rw [hRkReal]
    ring
  have hA4 :
      (η - θ) * (r : ℝ) +
        (1 - η) * ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) := by
    rw [hAnnularAlgebra]
    by_cases hmin :
        η * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ)
    · rw [min_eq_left hmin] at hA3
      have hkrCast : (k : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hkr
      have hηk : η * (k : ℝ) ≤ η * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hkrCast hη
      have hErrorBudget :
          (cCond + cCap + cAlt) * L +
            (cCond + cCap + cAlt) ≤ θ * (r : ℝ) := by
        linarith only [hVsmall, abs_nonneg D]
      linarith only [hA3, hηk, hErrorBudget]
    · have hmin' :
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) ≤
            η * (r : ℝ) :=
        (lt_of_not_ge hmin).le
      rw [min_eq_right hmin'] at hA3
      have hP := hParameter k
      have hMarginK :
          0 ≤ (d - ζ - η) * (k : ℝ) :=
        mul_nonneg hmargin hkreal
      have hDabs : D ≤ |D| := le_abs_self D
      have hParamK :
          η * (k : ℝ) - |D| ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) := by
        linarith only [hP, hMarginK, hDabs]
      linarith only [hA3, hParamK, hVsmall]
  have hLogRadius :
      Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹) ^ k) = -(k : ℝ)
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hLogDistance :
      Real.logb 2 distance ≤ -(k : ℝ) := by
    calc
      Real.logb 2 distance ≤ Real.logb 2 (dyadicRadius k) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hdpos hAnnHigh
      _ = -(k : ℝ) := hLogRadius
  have hDeltaLog :
      (1 - η) * ((r : ℝ) + Real.logb 2 distance) ≤
        (1 - η) * ((r - k : ℕ) : ℝ) := by
    have hh :
        (r : ℝ) + Real.logb 2 distance ≤
          ((r - k : ℕ) : ℝ) := by
      linarith only [hLogDistance, hRkReal]
    exact mul_le_mul_of_nonneg_left hh hδ
  change
      (η - θ) * (r : ℝ) +
        (1 - η) * ((r : ℝ) + Real.logb 2 distance) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
  exact (add_le_add le_rfl hDeltaLog).trans hA4


/-- A fully copied reciprocal continuation satisfies a uniform
annular information cap with a stage-dependent constant fixed
before the schedule, stream, prefix and output precision.
Stull (2025), Section 5.3, full-continuation cap argument. -/
theorem indexedReciprocal_annular_cap
    (a b d β lam s : ℝ)
    (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      IsIndexedReciprocalAnnularCap a b β rate tau C y := by
  classical
  let ζ : ℝ := (d - 1) / 2
  have hζ : 0 < ζ := by
    dsimp only [ζ]
    linarith only [hd.1]
  have hd0 : 0 ≤ d := by linarith only [hd.1]
  obtain ⟨D, hParameter⟩ :=
    staticPointDimension_linear_lower 2 ∅
      (lineParameters a b) d hd0 hDim.ge ζ hζ
  obtain ⟨Cjoint, hCjoint, hJoint⟩ :=
    indexedReciprocal_full_copy_joint_lower
      a b β hβ y hRandom rate
  obtain ⟨Crec, hCrec, hRecovery⟩ :=
    indexedReciprocal_full_copy_parameter_recovery
      a b β lam hβ hlam hDyadic
  obtain ⟨Ccap, _hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  have hRate (j : ℕ) : 0 < (rate j : ℝ) := by
    exact_mod_cast (hProfile.1 j).1
  have hTau (j : ℕ) : 0 < (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1
  have hTauSmall (j : ℕ) : (tau j : ℝ) ≤ 1 := by
    have hq :=
      (hProfile.2.2.2.2.2.1 j).2
    have hg :=
      (hProfile.2.2.2.2.1 (j + 1)).2
    have hr := (hProfile.1 (j + 1)).2
    have hqR : (tau j : ℝ) ≤
        (gamma (j + 1) : ℝ) / 256 := by
      have hc :
          ((tau j : ℚ) : ℝ) ≤
          ((gamma (j + 1) / 256 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hq
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
    have hgR : (gamma (j + 1) : ℝ) ≤
        (rate (j + 1) : ℝ) / 16 := by
      have hc :
          ((gamma (j + 1) : ℚ) : ℝ) ≤
          ((rate (j + 1) / 16 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hg
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
    have hrR : (rate (j + 1) : ℝ) < 1 := by
      exact_mod_cast hr
    linarith only [hqR, hgR, hrR]
  have hStage (j : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
          (∀ i, 0 < highDimensionIndexedCut rate h i ∧
            highDimensionIndexedCut rate h i < h i ∧
            h i < highDimensionIndexedCut rate h (i + 1)) →
          (∀ i, 2 ^ h i ≤ h (i + 1)) →
          (∀ i, h i ≤ (highDimensionIndexedCut rate h i) ^ 2) →
          IsIndexedReciprocalBlockStream β rate h nSeq
            (signedBinaryBit (y 0)) wStream →
          0 < j →
          ∀ r, highDimensionIndexedCut rate h j ≤ r →
            r ≤ h j →
            let x := reciprocalContinuationAbscissa β
              (binaryPrefix wStream
                (highDimensionIndexedCut rate h j))
              (h j) (h j - highDimensionIndexedCut rate h j)
            (1 - (tau j : ℝ) / 16) * (r : ℝ) +
              (highDimensionIndexedCut rate h j : ℝ) -
              (C *
                (Real.logb 2 ((r : ℝ) + 2) +
                  Real.logb 2 ((h (j - 1) : ℝ) + 2)) + C) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r) : ℝ) := by
    let T : ℝ := (tau j : ℝ)
    let δ : ℝ := T / 32
    let η : ℝ := 1 - δ
    let θ : ℝ := T * δ / 512
    have hT : 0 < T := hTau j
    have hTle : T ≤ 1 := hTauSmall j
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hδsmall : δ ≤ 1 / 32 := by
      dsimp only [δ]
      linarith only [hTle]
    have hη : 0 ≤ η := by
      dsimp only [η]
      linarith only [hδsmall]
    have hθ : 0 < θ := by dsimp only [θ]; positivity
    have hθsmall : θ ≤ 1 := by
      dsimp only [θ]
      have hh := mul_le_mul_of_nonneg_right hTle hδ.le
      have hδnonneg : 0 ≤ δ := hδ.le
      nlinarith only [hh, hδsmall, hδnonneg]
    have hBudget : η + θ ≤ (2 : ℝ) := by
      dsimp only [η]
      linarith only [hδ.le, hθsmall]
    have hmargin : 0 ≤ d - ζ - η := by
      dsimp only [ζ, η]
      linarith only [hd.1, hδ.le]
    have hLoss : 4 * θ / δ = T / 128 := by
      dsimp only [θ]
      field_simp [ne_of_gt hδ]
      ring
    have hMargin :
        (1 - T / 16) + 3 * T / 128 =
          η - 4 * θ / δ := by
      rw [hLoss]
      dsimp only [η, δ]
      ring
    obtain ⟨Rsep, hSep⟩ :=
      indexedReciprocal_full_copy_annular_separation
        a b β hβ y hRandom rate η θ d ζ D
        hη hθ (by dsimp only [η]; linarith only [hδ.le])
        hmargin hParameter
    obtain ⟨Cloc, hCloc, hLocal⟩ :=
      boundedAbscissa_localized_enumeration
        ∅ a b δ 2 hδ (by norm_num)
    obtain ⟨Rcap, hRcap⟩ :=
      eventually_logarithmic_precision_bound
        Ccap θ hθ
    have hMarginParam : 0 < d - ζ - η := by
      dsimp only [ζ, η]
      linarith only [hd.1, hδ.le]
    obtain ⟨Rparam, hRparam⟩ :=
      eventually_logarithmic_precision_bound
        (|D| + 1) (d - ζ - η) hMarginParam
    let E : ℝ := 4 + Cjoint + Ccap + Cloc + Crec
    have _hE : 0 ≤ E := by dsimp only [E]; positivity
    have hEcoeff : Cjoint + Ccap + Cloc + Crec ≤ E := by
      dsimp only [E]
      linarith
    have hEconst : Cjoint + Ccap + Cloc + Crec ≤ E := hEcoeff
    have hMarginPositive : 0 < 3 * T / 128 := by positivity
    obtain ⟨Rerror, hRerror⟩ :=
      eventually_logarithmic_precision_bound
        E (3 * T / 128) hMarginPositive
    let R : ℕ := max Rsep (max Rcap (max Rparam Rerror))
    let C : ℝ := 2 * (R : ℝ) + 4
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨C, hC, ?_⟩
    intro h nSeq wStream hsep hgrowth hsq hStream hj r hSr hrH
    let S : ℕ := highDimensionIndexedCut rate h j
    let x : ℝ := reciprocalContinuationAbscissa β
      (binaryPrefix wStream S) (h j) (h j - S)
    let σ : BitString :=
      advisedCapAdvice 2 (by decide) ∅
        (lineParameters a b) η r
    let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
    let Lprev : ℝ := Real.logb 2 ((h (j - 1) : ℝ) + 2)
    have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
    have hLprev : 0 ≤ Lprev :=
      indexedReciprocal_log_nonneg (h (j - 1))
    have hPnonneg :
        (0 : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ) :=
      Nat.cast_nonneg _
    by_cases hrSmall : r < R
    · have hSreal : (S : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hSr
      have hRreal : (r : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast hrSmall.le
      have hδR : 0 ≤ (T / 16) * (r : ℝ) :=
        mul_nonneg (by positivity) (Nat.cast_nonneg r)
      have hCge : 2 * (R : ℝ) ≤ C := by
        dsimp only [C]
        linarith
      have hLogNonneg :
          0 ≤ C * (L + Lprev) :=
        mul_nonneg hC (by linarith only [hL, hLprev])
      change
        (1 - T / 16) * (r : ℝ) + (S : ℝ) -
          (C * (L + Lprev) + C) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ)
      nlinarith only [hSreal, hRreal, hδR, hCge,
        hLogNonneg, hPnonneg]
    · have hrR : R ≤ r := Nat.le_of_not_gt hrSmall
      have hrSep : Rsep ≤ r :=
        (le_max_left _ _).trans hrR
      have hrCap : Rcap ≤ r :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hrR)
      have hrParam : Rparam ≤ r := by
        have hRparam : Rparam ≤ R := by
          dsimp only [R]
          omega
        exact hRparam.trans hrR
      have hrError : Rerror ≤ r := by
        have hRError : Rerror ≤ R := by
          dsimp only [R]
          omega
        exact hRError.trans hrR
      have hx : 0 ≤ x ∧ x < 1 := by
        simpa only [x, S] using
          indexedReciprocal_full_copy_abscissa_bounds
            β hβ rate h wStream j (hSr.trans hrH)
      have hKparameter := hParameter r
      have hRparameter :=
        hRparam r hrParam
      have hParamMargin :
          D ≤ (d - ζ - η) * (r : ℝ) := by
        have hLogNonneg :
            0 ≤ (|D| + 1) * L :=
          mul_nonneg (by positivity) hL
        have hDabs : D ≤ |D| := le_abs_self D
        linarith only [hRparameter, hLogNonneg, hDabs]
      have hParameterCap :
          η * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius r) : ℝ) := by
        linarith only [hKparameter, hParamMargin]
      have hCapAt := (hCap η hη r).2 r le_rfl
      have hCapMin :
          min (η * (r : ℝ))
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (lineParameters a b) (dyadicRadius r) : ℝ) =
            η * (r : ℝ) :=
        min_eq_left hParameterCap
      rw [hCapMin] at hCapAt
      have hCapLower :
          η * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters a b) r σ : ℝ) +
            Ccap * L + Ccap := by
        have hh := (abs_le.mp hCapAt).1
        dsimp only [σ, L] at hh ⊢
        linarith only [hh]
      have hCapUpper :
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters a b) r σ : ℝ) ≤
          (η + θ) * (r : ℝ) := by
        have hh := (abs_le.mp hCapAt).2
        have hRcapBound := hRcap r hrCap
        dsimp only [σ, L] at hh ⊢
        linarith only [hh, hRcapBound]
      have hLocalSep :
          ∀ u v : ℝ, u * x + v = a * x + b →
            dyadicRadius r ≤
              dist (lineParameters u v) (lineParameters a b) →
            dist (lineParameters u v) (lineParameters a b) <
              dyadicRadius (r - S) →
            (η - θ) * (r : ℝ) +
              δ * ((r : ℝ) +
                Real.logb 2
                  (dist (lineParameters u v) (lineParameters a b))) ≤
            (advisedPrecisionComplexityNat 2 ∅
              (lineParameters u v) r σ : ℝ) := by
        intro u v hinc hlow hhigh
        have hSepAt :=
          hSep h nSeq wStream hsep hgrowth hsq hStream
            j r hj hrSep hSr hrH u v hinc hlow hhigh
        have hdelta : 1 - η = δ := by
          dsimp only [η]
          ring
        have hSepExact :
            (η - θ) * (r : ℝ) +
              (1 - η) * ((r : ℝ) +
                Real.logb 2
                  (dist (lineParameters u v) (lineParameters a b))) ≤
            (advisedPrecisionComplexityNat 2 ∅
              (lineParameters u v) r σ : ℝ) := by
          simpa only [x, S, σ] using hSepAt
        rw [hdelta] at hSepExact
        exact hSepExact
      have hLocalUpper :
          (advisedPrecisionComplexityNat 3 ∅
            (lineTriplePoint a b x) r σ : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat 2 2
            (by decide) (by decide) ∅
            (lineParameters a b) (linePoint a b x)
            (r - S) r : ℝ) +
            (4 * θ / δ) * (r : ℝ) +
            Cloc * L + Cloc := by
        have hmr : r - S ≤ r := Nat.sub_le r S
        simpa only [σ, S, L] using
          hLocal x hx.1 hx.2.le σ r (r - S) η θ
            hmr hθ hη hBudget hCapUpper hLocalSep
      have hJointLower :
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters a b) r σ : ℝ) +
          (S : ℝ) - Cjoint * L - Cjoint ≤
          (advisedPrecisionComplexityNat 3 ∅
            (lineTriplePoint a b x) r σ : ℝ) := by
        simpa only [S, x, σ, L] using
          hJoint h nSeq wStream hsep hgrowth hsq hStream
            η hη j r hj hSr hrH
      have hH : 0 < h j := by
        have hh := (hsep j).2.1
        omega
      have hRecoveryUpper :
          (conditionalPrecisionComplexityNat 2 2
            (by decide) (by decide) ∅
            (lineParameters a b) (linePoint a b x)
            (r - S) r : ℝ) ≤
            Crec * L + Crec := by
        simpa only [x, S, L] using
          hRecovery rate h wStream j r hH hSr hrH
      have hMain :
          η * (r : ℝ) + (S : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) +
          (4 * θ / δ) * (r : ℝ) +
          (Cjoint + Ccap + Cloc + Crec) * L +
          (Cjoint + Ccap + Cloc + Crec) := by
        linarith only [hCapLower, hJointLower,
          hLocalUpper, hRecoveryUpper]
      have hError :
          (Cjoint + Ccap + Cloc + Crec) * L +
            (Cjoint + Ccap + Cloc + Crec) ≤
            (3 * T / 128) * (r : ℝ) := by
        have hh := hRerror r hrError
        have hscaled :=
          mul_le_mul_of_nonneg_right hEcoeff hL
        linarith only [hh, hscaled, hEconst]
      have hCapStrong :
          (1 - T / 16) * (r : ℝ) + (S : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) := by
        have hIdentity :
            (1 - T / 16) * (r : ℝ) + (S : ℝ) +
              (3 * T / 128) * (r : ℝ) =
            η * (r : ℝ) + (S : ℝ) -
              (4 * θ / δ) * (r : ℝ) := by
          calc
            _ = ((1 - T / 16) + 3 * T / 128) *
                  (r : ℝ) + (S : ℝ) := by ring
            _ = (η - 4 * θ / δ) * (r : ℝ) + (S : ℝ) := by
              rw [hMargin]
            _ = _ := by ring
        linarith only [hMain, hError, hIdentity]
      have hErrorNonneg :
          0 ≤ C * (L + Lprev) + C := by
        have hsum : 0 ≤ L + Lprev := add_nonneg hL hLprev
        exact add_nonneg (mul_nonneg hC hsum) hC
      change
        (1 - T / 16) * (r : ℝ) + (S : ℝ) -
          (C * (L + Lprev) + C) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ)
      linarith only [hCapStrong, hErrorNonneg]
  let C : ℕ → ℝ := fun j => Classical.choose (hStage j)
  have hC : ∀ j, 0 ≤ C j := by
    intro j
    exact (Classical.choose_spec (hStage j)).1
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream
    j hj r hSr hrH
  exact (Classical.choose_spec (hStage j)).2
    h nSeq wStream hsep hgrowth hsq hStream hj
    r hSr hrH

/-- The uniform annular cap yields the signed copy-region
separation threshold, with no independent annular assumption.
Stull (2025), Section 5.3, full-reciprocal endpoint. -/
theorem indexedReciprocal_local_separation
    (a b d β lam s : ℝ)
    (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (freshNeed h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        IsIndexedHighDimensionScaleSchedule
          a b d rate copyNeed freshNeed h →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ j, 0 < j →
        ∀ r, highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
          let pref := binaryPrefix wStream
            (highDimensionIndexedCut rate h j)
          let P := linePoint a b
            (reciprocalContinuationAbscissa β pref (h j)
              (h j - highDimensionIndexedCut rate h j))
          (1 + (rate j : ℝ) - (tau j : ℝ) / 4) *
            (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            P (dyadicRadius r) : ℝ) := by
  obtain ⟨C, hC, hAnnular⟩ :=
    indexedReciprocal_annular_cap a b d β lam s
      hd hDim hβ hlam hDyadic
      rate gamma tau hProfile y hRandom
  exact indexedReciprocal_local_separation_of_annular_cap
    a b d β s rate gamma tau
    hProfile y C hC hAnnular

end Kolmogorov.PointToSet
