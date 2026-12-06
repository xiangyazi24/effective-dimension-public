/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionCopyEndpoint
import EffectiveDimension.Spectrum.HighDimensionCrossing
import EffectiveDimension.Spectrum.ReciprocalCostTransfer
import EffectiveDimension.Spectrum.HighDimensionStreamInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix independence and finite crossing selection

The copied digits before an indexed stage cut depend only on the
previously selected reciprocal lengths. Finite-history recursion
therefore selects a continuation without consulting later blocks.
Stull (2022), Section 5.2, Lemmas 15 and 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Agreement of the reciprocal lengths through stage j
determines every inserted bit before its endpoint.
Stull (2022), Section 5.2, stage decomposition. -/
theorem indexedReciprocal_stage_end_independent
    (β : ℝ) (rate : ℕ → ℚ) (h n n' : ℕ → ℕ)
    (u w w' : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (hw' : IsIndexedReciprocalBlockStream β rate h n' u w')
    (j : ℕ)
    (hag : ∀ k, k ≤ j → n k = n' k) :
    ∀ i, i < h j → w i = w' i := by
  revert hag
  induction j with
  | zero =>
      intro _ i hi
      exact (hw.1 i hi).trans (hw'.1 i hi).symm
  | succ j ih =>
      intro hag
      have hprior : ∀ k, k ≤ j → n k = n' k := by
        intro k hk
        exact hag k (by omega)
      intro i hi
      by_cases hold : i < h j
      · exact ih hprior i hold
      · have hleft : h (j + 1 - 1) ≤ i := by
          have heq : j + 1 - 1 = j := by omega
          rw [heq]
          omega
        by_cases hfresh : i < highDimensionIndexedCut rate h (j + 1)
        · have hu := (hw.2 (j + 1) (by omega)).2.1 i hleft hfresh
          have hv := (hw'.2 (j + 1) (by omega)).2.1 i hleft hfresh
          exact hu.trans hv.symm
        · have hcut : highDimensionIndexedCut rate h (j + 1) ≤ i := by
            omega
          have hu := (hw.2 (j + 1) (by omega)).2.2 i hcut hi
          have hv := (hw'.2 (j + 1) (by omega)).2.2 i hcut hi
          rw [hag (j + 1) (by omega)] at hu
          exact hu.trans hv.symm

/-- The observed stream prefix at the current cut is independent
of all reciprocal lengths at the current and later stages.
Stull (2022), Section 5.2, nonanticipating block selection. -/
theorem indexedReciprocal_cut_prefix_independent
    (β : ℝ) (rate : ℕ → ℚ) (h n n' : ℕ → ℕ)
    (u w w' : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (hw' : IsIndexedReciprocalBlockStream β rate h n' u w')
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ)
    (hag : ∀ k, k < j → n k = n' k) :
    binaryPrefix w (highDimensionIndexedCut rate h j) =
      binaryPrefix w' (highDimensionIndexedCut rate h j) := by
  unfold binaryPrefix
  apply List.map_congr_left
  intro i hi
  have hic : i < highDimensionIndexedCut rate h j :=
    List.mem_range.mp hi
  cases j with
  | zero =>
      have hfirst : i < h 0 := hic.trans (hsep 0).2.1
      exact (hw.1 i hfirst).trans (hw'.1 i hfirst).symm
  | succ j =>
      by_cases hold : i < h j
      · have hprior : ∀ k, k ≤ j → n k = n' k := by
          intro k hk
          exact hag k (by omega)
        exact indexedReciprocal_stage_end_independent
          β rate h n n' u w w' hw hw' j hprior i hold
      · have hleft : h (j + 1 - 1) ≤ i := by
          have heq : j + 1 - 1 = j := by omega
          rw [heq]
          omega
        have hu := (hw.2 (j + 1) (by omega)).2.1 i hleft hic
        have hv := (hw'.2 (j + 1) (by omega)).2.1 i hleft hic
        exact hu.trans hv.symm

/-- The finite history after j stages records the choice made
at every preceding stage, without querying a future choice.
Stull (2022), Section 5.2, inductive selection. -/
private noncomputable def indexedReciprocalFiniteHistory
    (choice : ℕ → (ℕ → ℕ) → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 0
  | j + 1 => fun k =>
      if k = j then
        choice j (indexedReciprocalFiniteHistory choice j)
      else indexedReciprocalFiniteHistory choice j k

private theorem indexedReciprocalFiniteHistory_prior
    (choice : ℕ → (ℕ → ℕ) → ℕ)
    (j k : ℕ) (hk : k < j) :
    indexedReciprocalFiniteHistory choice j k =
      choice k (indexedReciprocalFiniteHistory choice k) := by
  revert hk
  induction j generalizing k with
  | zero =>
      intro hk
      omega
  | succ j ih =>
      intro hk
      by_cases hkj : k = j
      · subst k
        simp [indexedReciprocalFiniteHistory]
      · have hk' : k < j := by omega
        calc
          indexedReciprocalFiniteHistory choice (j + 1) k =
              indexedReciprocalFiniteHistory choice j k := by
                simp only [indexedReciprocalFiniteHistory, ite_eq_right hkj]
          _ = choice k (indexedReciprocalFiniteHistory choice k) :=
            ih k hk'

/-- A stage choice depending only on earlier lengths has an
inductively selected, globally bounded sequence of fixed choices.
Stull (2022), Section 5.2, nonanticipating recursion. -/
theorem indexedReciprocal_causal_length_selection
    (m : ℕ → ℕ) (choice : ℕ → (ℕ → ℕ) → ℕ)
    (hcausal : ∀ j f g,
      (∀ k, k < j → f k = g k) → choice j f = choice j g)
    (hbound : ∀ j f, choice j f ≤ m j) :
    ∃ nSeq : ℕ → ℕ,
      (∀ j, nSeq j ≤ m j) ∧
      ∀ j, nSeq j = choice j nSeq := by
  classical
  let nSeq : ℕ → ℕ := fun j =>
    choice j (indexedReciprocalFiniteHistory choice j)
  have hfixed (j : ℕ) : nSeq j = choice j nSeq := by
    change choice j (indexedReciprocalFiniteHistory choice j) =
      choice j nSeq
    apply hcausal j
    intro k hk
    simpa only [nSeq] using
      indexedReciprocalFiniteHistory_prior choice j k hk
  refine ⟨nSeq, ?_, hfixed⟩
  intro j
  change choice j (indexedReciprocalFiniteHistory choice j) ≤ m j
  exact hbound j (indexedReciprocalFiniteHistory choice j)

/-- A finite reciprocal continuation crosses the prescribed
normalized information interval throughout a completed copy block,
and attains its upper side at one precision.
Stull (2022), Lemma 15 and Section 5.2. -/
def IndexedReciprocalStageCrossing
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (pref : BitString) (k : ℕ) : Prop :=
  k ≤ h j - highDimensionIndexedCut rate h j ∧
    (∀ r, highDimensionIndexedCut rate h j ≤ r →
      r ≤ h j →
      (1 + (rate j : ℝ) - (tau j : ℝ) / 2) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (reciprocalContinuationAbscissa β pref (h j) k))
          (dyadicRadius r) : ℝ)) ∧
    ∃ r, highDimensionIndexedCut rate h j ≤ r ∧ r ≤ h j ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b
          (reciprocalContinuationAbscissa β pref (h j) k))
        (dyadicRadius r) : ℝ) ≤
        (1 + (rate j : ℝ) + (tau j : ℝ) / 2) * (r : ℝ)

open Classical in
/-- The least-stage procedure chooses a crossing length if one
exists, otherwise zero; it never exceeds the copied block length.
Stull (2022), Lemma 15, finite crossing choice. -/
noncomputable def indexedReciprocalStageChoice
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (pref : BitString) : ℕ :=
  if hex : ∃ k, IndexedReciprocalStageCrossing
      a b β rate tau h j pref k then
    Classical.choose hex
  else 0

/-- The finite crossing choice is contained in the current
copy interval independently of the preceding source bits.
Stull (2022), Lemma 15. -/
theorem indexedReciprocalStageChoice_bound
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (pref : BitString) :
    indexedReciprocalStageChoice a b β rate tau h j pref ≤
      h j - highDimensionIndexedCut rate h j := by
  classical
  unfold indexedReciprocalStageChoice
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · exact Nat.zero_le _

/-- Whenever a copied block has a crossing, its selected
finite continuation satisfies the crossing inequalities.
Stull (2022), Lemma 15. -/
theorem indexedReciprocalStageChoice_spec
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (pref : BitString)
    (hex : ∃ k, IndexedReciprocalStageCrossing
      a b β rate tau h j pref k) :
    IndexedReciprocalStageCrossing a b β rate tau h j pref
      (indexedReciprocalStageChoice a b β rate tau h j pref) := by
  classical
  unfold indexedReciprocalStageChoice
  simpa only [dite_eq_left hex] using (Classical.choose_spec hex)

/-- Truncating the previously chosen lengths at the copied widths
produces an admissible length sequence independent of later stages.
Stull (2022), Section 5.2, finite-history construction. -/
private noncomputable def indexedReciprocalHistoryLengths
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if k < j then
    min (f k) (h k - highDimensionIndexedCut rate h k)
  else 0

private theorem indexedReciprocalHistoryLengths_bound
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    indexedReciprocalHistoryLengths rate h j f k ≤
      h k - highDimensionIndexedCut rate h k := by
  unfold indexedReciprocalHistoryLengths
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

private theorem indexedReciprocalHistoryLengths_prior
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (j : ℕ) (f g : ℕ → ℕ)
    (hag : ∀ k, k < j → f k = g k) :
    ∀ k, k < j →
      indexedReciprocalHistoryLengths rate h j f k =
      indexedReciprocalHistoryLengths rate h j g k := by
  intro k hk
  simp only [indexedReciprocalHistoryLengths, ite_eq_left hk, hag k hk]

private theorem indexedReciprocal_separated_intervals
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1)) :
    ∀ j, 0 < j →
      h (j - 1) < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j := by
  intro j hj
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
  constructor
  · simpa only [hstep] using (hsep (j - 1)).2.2
  · exact (hsep j).2.1

private theorem indexedReciprocalHistoryStream_exists
    (β : ℝ) (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ) (f : ℕ → ℕ) :
    ∃ w : ℕ → Bool, IsIndexedReciprocalBlockStream
      β rate h (indexedReciprocalHistoryLengths rate h j f) u w := by
  have hmono := indexedReciprocalBlockStream_strictMono rate h hsep
  have hinterval := indexedReciprocal_separated_intervals rate h hsep
  exact (exists_indexedReciprocalBlockStream β rate h
    (indexedReciprocalHistoryLengths rate h j f) u hmono hinterval
    (fun k _ => indexedReciprocalHistoryLengths_bound rate h j f k)).exists

private noncomputable def indexedReciprocalHistoryStream
    (β : ℝ) (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ) (f : ℕ → ℕ) : ℕ → Bool :=
  Classical.choose
    (indexedReciprocalHistoryStream_exists β rate h u hsep j f)

private theorem indexedReciprocalHistoryStream_spec
    (β : ℝ) (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ) (f : ℕ → ℕ) :
    IsIndexedReciprocalBlockStream
      β rate h (indexedReciprocalHistoryLengths rate h j f) u
      (indexedReciprocalHistoryStream β rate h u hsep j f) :=
  Classical.choose_spec
    (indexedReciprocalHistoryStream_exists β rate h u hsep j f)

private noncomputable def indexedReciprocalHistoryChoice
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ) (f : ℕ → ℕ) : ℕ :=
  indexedReciprocalStageChoice a b β rate tau h j
    (binaryPrefix
      (indexedReciprocalHistoryStream β rate h u hsep j f)
      (highDimensionIndexedCut rate h j))

private theorem indexedReciprocalHistoryChoice_causal
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1)) :
    ∀ j f g, (∀ k, k < j → f k = g k) →
      indexedReciprocalHistoryChoice a b β rate tau h u hsep j f =
        indexedReciprocalHistoryChoice a b β rate tau h u hsep j g := by
  intro j f g hag
  have hcut := indexedReciprocal_cut_prefix_independent
    β rate h
    (indexedReciprocalHistoryLengths rate h j f)
    (indexedReciprocalHistoryLengths rate h j g)
    u
    (indexedReciprocalHistoryStream β rate h u hsep j f)
    (indexedReciprocalHistoryStream β rate h u hsep j g)
    (indexedReciprocalHistoryStream_spec β rate h u hsep j f)
    (indexedReciprocalHistoryStream_spec β rate h u hsep j g)
    hsep j
    (indexedReciprocalHistoryLengths_prior rate h j f g hag)
  change indexedReciprocalStageChoice a b β rate tau h j
      (binaryPrefix
        (indexedReciprocalHistoryStream β rate h u hsep j f)
        (highDimensionIndexedCut rate h j)) =
    indexedReciprocalStageChoice a b β rate tau h j
      (binaryPrefix
        (indexedReciprocalHistoryStream β rate h u hsep j g)
        (highDimensionIndexedCut rate h j))
  exact congrArg (indexedReciprocalStageChoice a b β rate tau h j) hcut

/-- Inductive selection produces admissible reciprocal lengths
and an infinite stream; each stage realizes its crossing whenever
the finite family has one, even with later lengths unspecified.
Stull (2022), Section 5.2, Lemma 15. -/
theorem indexedReciprocal_crossing_length_selection
    (a b β : ℝ) (rate tau : ℕ → ℚ) (h : ℕ → ℕ)
    (u : ℕ → Bool)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1)) :
    ∃ (nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
      IsIndexedReciprocalBlockStream β rate h nSeq u wStream ∧
      ∀ j, 0 < j →
        (∃ k, IndexedReciprocalStageCrossing a b β rate tau h j
          (binaryPrefix wStream (highDimensionIndexedCut rate h j)) k) →
        IndexedReciprocalStageCrossing a b β rate tau h j
          (binaryPrefix wStream (highDimensionIndexedCut rate h j))
          (nSeq j) := by
  classical
  let choice : ℕ → (ℕ → ℕ) → ℕ :=
    indexedReciprocalHistoryChoice a b β rate tau h u hsep
  obtain ⟨nSeq, hn, hselected⟩ :=
    indexedReciprocal_causal_length_selection
      (fun j => h j - highDimensionIndexedCut rate h j) choice
      (indexedReciprocalHistoryChoice_causal a b β rate tau h u hsep)
      (fun j f => indexedReciprocalStageChoice_bound
        a b β rate tau h j
        (binaryPrefix
          (indexedReciprocalHistoryStream β rate h u hsep j f)
          (highDimensionIndexedCut rate h j)))
  have hmono := indexedReciprocalBlockStream_strictMono rate h hsep
  have hinterval := indexedReciprocal_separated_intervals rate h hsep
  obtain ⟨wStream, hw, _⟩ :=
    exists_indexedReciprocalBlockStream β rate h nSeq u
      hmono hinterval (fun k _ => hn k)
  refine ⟨nSeq, wStream, hw, ?_⟩
  intro j hj hex
  have hprior : ∀ k, k < j →
      nSeq k = indexedReciprocalHistoryLengths rate h j nSeq k := by
    intro k hk
    simp only [indexedReciprocalHistoryLengths, ite_eq_left hk]
    exact (min_eq_left (hn k)).symm
  have hcut := indexedReciprocal_cut_prefix_independent
    β rate h nSeq (indexedReciprocalHistoryLengths rate h j nSeq)
    u wStream (indexedReciprocalHistoryStream β rate h u hsep j nSeq)
    hw (indexedReciprocalHistoryStream_spec β rate h u hsep j nSeq)
    hsep j hprior
  have hchoice : nSeq j =
      indexedReciprocalStageChoice a b β rate tau h j
        (binaryPrefix wStream (highDimensionIndexedCut rate h j)) := by
    have hraw := hselected j
    change nSeq j = indexedReciprocalStageChoice a b β rate tau h j
      (binaryPrefix
        (indexedReciprocalHistoryStream β rate h u hsep j nSeq)
        (highDimensionIndexedCut rate h j)) at hraw
    rw [← hcut] at hraw
    exact hraw
  rw [hchoice]
  exact indexedReciprocalStageChoice_spec
    a b β rate tau h j
    (binaryPrefix wStream (highDimensionIndexedCut rate h j)) hex


/-- A pointwise multiplicative bound on adjacent precision costs
passes unchanged to the finite normalized precision minima.
Stull (2022), Lemmas 15 and 20(2), discrete minima. -/
private theorem indexedReciprocal_minimum_step_of_relative
    (P : ℕ → PlanePoint) (k S H : ℕ)
    (hS : 0 < S) (hSH : S ≤ H) (δ : ℝ)
    (hcost : ∀ r, S ≤ r → r ≤ H →
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (k + 1)) (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P k) (dyadicRadius r) : ℝ)| ≤
        δ * (r : ℝ)) :
    |finitePrecisionMinimum P (k + 1) S H -
      finitePrecisionMinimum P k S H| ≤ δ := by
  obtain ⟨r0, hr0S, hr0H, heq0, _⟩ :=
    finitePrecisionMinimum_attained P k S H hSH
  obtain ⟨r1, hr1S, hr1H, heq1, hAll1⟩ :=
    finitePrecisionMinimum_attained P (k + 1) S H hSH
  obtain ⟨_, _, _, _, hAll0⟩ :=
    finitePrecisionMinimum_attained P k S H hSH
  have hRatio (r : ℕ) (hrS : S ≤ r) (hrH : r ≤ H) :
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (k + 1)) (dyadicRadius r) : ℝ) / (r : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P k) (dyadicRadius r) : ℝ) / (r : ℝ)| ≤ δ := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hS hrS)
    calc
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (k + 1)) (dyadicRadius r) : ℝ) / (r : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P k) (dyadicRadius r) : ℝ) / (r : ℝ)| =
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (P (k + 1)) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P k) (dyadicRadius r) : ℝ)| / (r : ℝ) := by
              rw [← sub_div, abs_div, abs_of_pos hrpos]
      _ ≤ δ := (div_le_iff₀ hrpos).mpr (hcost r hrS hrH)
  have hUpper :
      finitePrecisionMinimum P (k + 1) S H -
        finitePrecisionMinimum P k S H ≤ δ := by
    have hAt := hAll1 r0 hr0S hr0H
    have hDiff := (abs_le.mp (hRatio r0 hr0S hr0H)).2
    linarith only [hAt, hDiff, heq0]
  have hLower :
      -δ ≤ finitePrecisionMinimum P (k + 1) S H -
        finitePrecisionMinimum P k S H := by
    have hAt := hAll0 r1 hr1S hr1H
    have hDiff := (abs_le.mp (hRatio r1 hr1S hr1H)).1
    linarith only [hAt, hDiff, heq1]
  exact abs_le.mpr ⟨hLower, hUpper⟩

/-- A single constant bounds the cost of every adjacent
reciprocal length at every visible precision, independently
of the finite prefix and the indexed schedule.
Stull (2022), Lemma 20(2), finite reciprocal variation. -/
theorem indexedReciprocal_adjacent_continuation_cost
    (a b β lam : ℝ)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (pref : BitString) (S H k r : ℕ),
        pref.length = S → 0 < H → S ≤ H →
        k < H - S → S ≤ r → r ≤ H →
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (reciprocalContinuationAbscissa β pref H (k + 1)))
            (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (reciprocalContinuationAbscissa β pref H k))
            (dyadicRadius r) : ℝ)| ≤
          1 + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hVar⟩ :=
    reciprocalContinuation_cost_variation a b β lam hβ hlam hDyadic
  refine ⟨C, hC, ?_⟩
  intro pref S H k r hpref hH hSH hk hSr hrH
  have hlen : pref.length = H - (H - S) := by omega
  have hVisible : H - (H - S) ≤ r := by omega
  have hNext : k + 1 ≤ H - S := by omega
  have hBound := hVar pref H (H - S) k (k + 1) r
    hH (Nat.le_succ k) hNext (Nat.sub_le _ _) hlen
    hVisible hrH
  have hDiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by
    push_cast
    ring
  rw [hDiff] at hBound
  exact hBound

/-- The zero-continuation upper endpoint, full-continuation lower
endpoint, and a logarithmic per-bit variation budget force a
finite stage crossing. The selected length is at most the
copied width, with all-precision lower and one upper witness.
Stull (2022), Lemmas 15 and 20(2). -/
theorem indexedReciprocal_stage_crossing_of_cost_budget
    (a b β : ℝ) (rate tau : ℕ → ℚ)
    (h : ℕ → ℕ) (j : ℕ) (pref : BitString) (C : ℝ)
    (hS : 0 < highDimensionIndexedCut rate h j)
    (hSH : highDimensionIndexedCut rate h j ≤ h j)
    (htau : 0 < (tau j : ℝ))
    (hZero :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b
          (reciprocalContinuationAbscissa β pref (h j) 0))
        (dyadicRadius (h j)) : ℝ) ≤
      (1 + (rate j : ℝ) + (tau j : ℝ) / 4) * (h j : ℝ))
    (hFull : ∀ r,
      highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
      (1 + (rate j : ℝ) - (tau j : ℝ) / 4) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (reciprocalContinuationAbscissa β pref (h j)
              (h j - highDimensionIndexedCut rate h j)))
          (dyadicRadius r) : ℝ))
    (hAdjacent : ∀ k, k < h j - highDimensionIndexedCut rate h j →
      ∀ r, highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (reciprocalContinuationAbscissa β pref (h j) (k + 1)))
          (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (reciprocalContinuationAbscissa β pref (h j) k))
          (dyadicRadius r) : ℝ)| ≤
        1 + C * Real.logb 2 ((r : ℝ) + 2) + C)
    (hBudget : ∀ r, highDimensionIndexedCut rate h j ≤ r →
      r ≤ h j →
      1 + C * Real.logb 2 ((r : ℝ) + 2) + C ≤
        ((tau j : ℝ) / 4) * (r : ℝ)) :
    ∃ k, IndexedReciprocalStageCrossing a b β rate tau h j pref k := by
  let S : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let m : ℕ := H - S
  let P : ℕ → PlanePoint := fun k =>
    linePoint a b (reciprocalContinuationAbscissa β pref H k)
  have hEndpoints :
      finitePrecisionMinimum P 0 S H ≤
        (1 + (rate j : ℝ)) + (tau j : ℝ) / 2 ∧
      (1 + (rate j : ℝ)) - (tau j : ℝ) / 2 ≤
        finitePrecisionMinimum P m S H := by
    apply indexedReciprocal_endpoint_rates P m S H j
      (1 + (rate j : ℝ)) tau
      hS hSH htau.le
    · simpa only [P, H] using hZero
    · intro r hrS hrH
      simpa only [P, m, S, H] using hFull r hrS hrH
  have hStep : ∀ k, k < m →
      |finitePrecisionMinimum P (k + 1) S H -
        finitePrecisionMinimum P k S H| <
          (tau j : ℝ) / 2 := by
    intro k hk
    have hCost (r : ℕ) (hrS : S ≤ r) (hrH : r ≤ H) :
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (P (k + 1)) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P k) (dyadicRadius r) : ℝ)| ≤
          ((tau j : ℝ) / 4) * (r : ℝ) := by
      have hraw :
          |(precisionComplexityNat (euclideanPresentation 2) ∅
              (P (k + 1)) (dyadicRadius r) : ℝ) -
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (P k) (dyadicRadius r) : ℝ)| ≤
            1 + C * Real.logb 2 ((r : ℝ) + 2) + C := by
        simpa only [P, H] using hAdjacent k hk r hrS hrH
      exact hraw.trans (hBudget r hrS hrH)
    have hminimum :=
      indexedReciprocal_minimum_step_of_relative P k S H
        hS hSH ((tau j : ℝ) / 4) hCost
    have hstrict : (tau j : ℝ) / 4 < (tau j : ℝ) / 2 := by
      linarith only [htau]
    exact hminimum.trans_lt hstrict
  obtain ⟨k, hk, hlower, r, hrS, hrH, hupper⟩ :=
    indexedReciprocal_crossing_at_stage P m S H
      (1 + (rate j : ℝ)) ((tau j : ℝ) / 2)
      hS hSH (by linarith only [htau])
      hEndpoints.1 hEndpoints.2 hStep
  refine ⟨k, hk, ?_, r, hrS, hrH, ?_⟩
  · intro t htS htH
    simpa only [P, S, H] using hlower t htS htH
  · simpa only [P, S, H] using hupper

/-- Square-large copy cuts control the logarithm of the stage
endpoint by twice the logarithm of any later copy precision.
Stull (2022), Section 5.2, sparse-stage estimates. -/
theorem indexedReciprocal_endpoint_log_from_cut
    (S H r : ℕ)
    (hSq : H ≤ S ^ 2) (hSr : S ≤ r) :
    Real.logb 2 ((H : ℝ) + 2) ≤
      2 * Real.logb 2 ((r : ℝ) + 2) := by
  have hPow : S ^ 2 ≤ r ^ 2 :=
    Nat.pow_le_pow_left hSr 2
  have hBoundNat : H + 2 ≤ (r + 2) ^ 2 := by
    nlinarith only [hSq, hPow, Nat.zero_le r]
  have hBound :
      (H : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 2 := by
    exact_mod_cast hBoundNat
  have hLog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (H : ℝ) + 2)
      hBound
  rw [Real.logb_pow, Nat.cast_ofNat] at hLog
  exact hLog

private theorem indexedReciprocal_budget_control
    (c D t : ℝ) (r : ℕ)
    (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hcd : c ≤ D)
    (hBudget :
      D * (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((r : ℝ) + 2)) + D + 1 ≤
      (t / 16) * (r : ℝ)) :
    1 + c * Real.logb 2 ((r : ℝ) + 2) + c ≤
      (t / 4) * (r : ℝ) := by
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hScaled := mul_le_mul_of_nonneg_right hcd hL
  have hExtra : 0 ≤ D * L := mul_nonneg hD hL
  have htR : 0 ≤ t * (r : ℝ) :=
    mul_nonneg ht (Nat.cast_nonneg r)
  change D * (L + L) + D + 1 ≤ (t / 16) * (r : ℝ)
    at hBudget
  change 1 + c * L + c ≤ (t / 4) * (r : ℝ)
  nlinarith only [hScaled, hExtra, hcd, hBudget, htR]

/-- The current cut threshold absorbs zero-continuation,
adjacent-copy, and final-tail logarithmic errors simultaneously.
The threshold is chosen before the schedule, copied lengths,
or source stream, and works for every admissible later schedule.
Stull (2022), Lemma 20(2), and Stull (2025), Section 5.3. -/
theorem indexedReciprocal_uniform_copy_log_budgets
    (rate tau : ℕ → ℚ)
    (hRate : ∀ j, 0 < (rate j : ℝ))
    (hTau : ∀ j, 0 < (tau j : ℝ))
    (cZero cVar cTail : ℝ)
    (hcZero : 0 ≤ cZero) (hcVar : 0 ≤ cVar)
    (hcTail : 0 ≤ cTail) :
    ∃ copyNeed : ℕ → ℕ,
      ∀ (h : ℕ → ℕ),
        (∀ j, highDimensionIndexedCut rate h j ≤ h j) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        (∀ j, copyNeed j ≤ h j) →
        ∀ j,
          (1 + cZero * Real.logb 2 ((h j : ℝ) + 2) +
            cZero ≤ ((tau j : ℝ) / 4) * (h j : ℝ)) ∧
          (∀ r, highDimensionIndexedCut rate h j ≤ r →
            r ≤ h j →
            1 + cVar * Real.logb 2 ((r : ℝ) + 2) +
              cVar ≤ ((tau j : ℝ) / 4) * (r : ℝ)) ∧
          (∀ r, highDimensionIndexedCut rate h j ≤ r →
            r ≤ h j →
            cTail * Real.logb 2 ((h j : ℝ) + 2) +
              cTail ≤ ((tau j : ℝ) / 4) * (r : ℝ)) := by
  classical
  let C : ℕ → ℝ := fun _ => cZero + cVar + cTail + 1
  have hC (j : ℕ) : 0 ≤ C j := by
    dsimp only [C]
    linarith only [hcZero, hcVar, hcTail]
  have hCZero (j : ℕ) : cZero ≤ C j := by
    dsimp only [C]
    linarith only [hcVar, hcTail]
  have hCVar (j : ℕ) : cVar ≤ C j := by
    dsimp only [C]
    linarith only [hcZero, hcTail]
  have hCTail (j : ℕ) : cTail ≤ C j := by
    dsimp only [C]
    linarith only [hcZero, hcVar]
  obtain ⟨copyNeed, hNeed⟩ :=
    indexedReciprocal_copy_logarithmic_threshold rate tau C
      hRate hTau hC
  refine ⟨copyNeed, ?_⟩
  intro h hCut hSq hLarge j
  have hBudget (r : ℕ)
      (hrS : highDimensionIndexedCut rate h j ≤ r) :
      C j * (Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((r : ℝ) + 2)) +
        C j + 1 ≤ ((tau j : ℝ) / 16) * (r : ℝ) := by
    exact hNeed j r (h j) r (hLarge j) le_rfl
      (by simpa only [highDimensionIndexedCut] using hrS)
  have hZeroBudget :
      1 + cZero * Real.logb 2 ((h j : ℝ) + 2) +
        cZero ≤ ((tau j : ℝ) / 4) * (h j : ℝ) :=
    indexedReciprocal_budget_control cZero (C j)
      (tau j : ℝ) (h j) (hC j) (hTau j).le
      (hCZero j) (hBudget (h j) (hCut j))
  refine ⟨hZeroBudget, ?_, ?_⟩
  · intro r hrS _
    exact indexedReciprocal_budget_control cVar (C j)
      (tau j : ℝ) r (hC j) (hTau j).le
      (hCVar j) (hBudget r hrS)
  · intro r hrS _
    let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
    have hL : 0 ≤ L := by
      dsimp only [L]
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hLog :
        Real.logb 2 ((h j : ℝ) + 2) ≤ 2 * L := by
      simpa only [L] using indexedReciprocal_endpoint_log_from_cut
        (highDimensionIndexedCut rate h j) (h j) r
        (hSq j) hrS
    have hScaled := mul_le_mul_of_nonneg_left hLog hcTail
    have hCoeff := mul_le_mul_of_nonneg_right (hCTail j) hL
    have hExtra : 0 ≤ C j * L := mul_nonneg (hC j) hL
    have hTauR : 0 ≤ (tau j : ℝ) * (r : ℝ) :=
      mul_nonneg (hTau j).le (Nat.cast_nonneg r)
    have hAtR := hBudget r hrS
    change C j * (L + L) + C j + 1 ≤
      ((tau j : ℝ) / 16) * (r : ℝ) at hAtR
    change cTail * Real.logb 2 ((h j : ℝ) + 2) + cTail ≤
      ((tau j : ℝ) / 4) * (r : ℝ)
    nlinarith only [hScaled, hCoeff, hExtra, hCTail j,
      hAtR, hTauR]

/-- For a fixed dyadic reciprocal multiplier and a rational
copy-rate profile, one copy threshold suffices for every later
good-scale schedule, independently of its fresh-region threshold.
A nonanticipating choice of copied lengths then attains both
full copy-region separation and a crossing precision in each
positive stage. Stull (2022), Section 5.2, Lemmas 15 and 20;
Stull (2025), Sections 5.2–5.3. -/
theorem indexedReciprocal_selected_scales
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
      ∀ (freshNeed h : ℕ → ℕ),
        IsIndexedHighDimensionScaleSchedule
          a b d rate copyNeed freshNeed h →
        ∃ (nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
          IsIndexedReciprocalBlockStream β rate h nSeq
            (signedBinaryBit (y 0)) wStream ∧
          ∀ j, 0 < j →
            (∀ r, highDimensionIndexedCut rate h j ≤ r →
              r ≤ h j →
              (1 + (rate j : ℝ) - 2 * (tau j : ℝ)) * (r : ℝ) ≤
                (precisionComplexityNat (euclideanPresentation 2) ∅
                  (linePoint a b (binaryReal wStream))
                  (dyadicRadius r) : ℝ)) ∧
            (∃ r, highDimensionIndexedCut rate h j ≤ r ∧ r ≤ h j ∧
              (precisionComplexityNat (euclideanPresentation 2) ∅
                (linePoint a b (binaryReal wStream))
                (dyadicRadius r) : ℝ) ≤
                  (1 + (rate j : ℝ) + 2 * (tau j : ℝ)) * (r : ℝ)) := by
  classical
  obtain ⟨copyNeedLocal, hLocal⟩ :=
    indexedReciprocal_local_separation
      a b d β lam s hd hDim hβ hlam hDyadic
      rate gamma tau hProfile y hRandom
  obtain ⟨cZero, hcZero, hZeroAll⟩ :=
    indexedReciprocal_zero_continuation_upper a b β
  obtain ⟨cVar, hcVar, hVarAll⟩ :=
    indexedReciprocal_adjacent_continuation_cost
      a b β lam hβ hlam hDyadic
  obtain ⟨cTail, hcTail, hTailAll⟩ :=
    reciprocalContinuation_tail_stability a b
  have hRate (j : ℕ) : 0 < (rate j : ℝ) := by
    exact_mod_cast (hProfile.1 j).1
  have hTau (j : ℕ) : 0 < (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1
  obtain ⟨copyNeedLog, hLogs⟩ :=
    indexedReciprocal_uniform_copy_log_budgets rate tau
      hRate hTau cZero cVar cTail hcZero hcVar hcTail
  let copyNeed : ℕ → ℕ := fun j =>
    max (copyNeedLocal j) (copyNeedLog j)
  refine ⟨copyNeed, ?_⟩
  intro freshNeed h hStage
  have hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1) :=
    hStage.2.1
  have hsq : ∀ j,
      h j ≤ (highDimensionIndexedCut rate h j) ^ 2 :=
    hStage.2.2
  have hNeed (j : ℕ) : copyNeed j ≤ h j := by
    have hh := hStage.1.2.2.2.1 j
    exact (le_max_left _ _).trans hh
  have hLocalStage :
      IsIndexedHighDimensionScaleSchedule a b d rate
        copyNeedLocal freshNeed h := by
    refine ⟨?_, hsep, hsq⟩
    rcases hStage.1 with ⟨hzero, hmono, hgrowth,
      hthreshold, hparameters, hcopy⟩
    refine ⟨hzero, hmono, hgrowth, ?_, hparameters, hcopy⟩
    intro j
    have hsmaller :
        max (copyNeedLocal j)
          (max (freshNeed (j + 1)) (2 ^ (j + 10))) ≤
        max (copyNeed j)
          (max (freshNeed (j + 1)) (2 ^ (j + 10))) := by
      apply max_le_max
      · exact le_max_left _ _
      · exact le_rfl
    exact hsmaller.trans (hthreshold j)
  have hNeedLog (j : ℕ) : copyNeedLog j ≤ h j :=
    (le_max_right (copyNeedLocal j) (copyNeedLog j)).trans (hNeed j)
  have hCut (j : ℕ) :
      highDimensionIndexedCut rate h j ≤ h j :=
    (hsep j).2.1.le
  have hBudgets := hLogs h hCut hsq hNeedLog
  obtain ⟨nSeq, wStream, hw, hSelected⟩ :=
    indexedReciprocal_crossing_length_selection
      a b β rate tau h (signedBinaryBit (y 0)) hsep
  refine ⟨nSeq, wStream, hw, ?_⟩
  intro j hj
  let S : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let m : ℕ := H - S
  let pref : BitString := binaryPrefix wStream S
  let P : ℕ → PlanePoint := fun k =>
    linePoint a b (reciprocalContinuationAbscissa β pref H k)
  have hS : 0 < S := (hsep j).1
  have hSH : S ≤ H := (hsep j).2.1.le
  have hHpos : 0 < H := lt_of_lt_of_le hS hSH
  have hPref : pref.length = S := binaryPrefix_length wStream S
  have hZeroRaw :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (P 0) (dyadicRadius H) : ℝ) ≤
      (H : ℝ) + (S : ℝ) +
        cZero * Real.logb 2 ((H : ℝ) + 2) + cZero := by
    simpa only [P] using
      hZeroAll pref S H hS hSH hPref
  have hFloor :
      (S : ℝ) ≤ (rate j : ℝ) * (H : ℝ) := by
    change
      (Nat.floor ((rate j : ℝ) * (H : ℝ)) : ℝ) ≤
        (rate j : ℝ) * (H : ℝ)
    exact Nat.floor_le
      (mul_nonneg (hRate j).le (Nat.cast_nonneg H))
  have hZeroBudget :
      1 + cZero * Real.logb 2 ((H : ℝ) + 2) +
        cZero ≤ ((tau j : ℝ) / 4) * (H : ℝ) :=
    (hBudgets j).1
  have hZeroBound :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (P 0) (dyadicRadius H) : ℝ) ≤
        (1 + (rate j : ℝ) + (tau j : ℝ) / 4) * (H : ℝ) := by
    nlinarith only [hZeroRaw, hFloor, hZeroBudget]
  have hFullBound :
      ∀ r, S ≤ r → r ≤ H →
        (1 + (rate j : ℝ) - (tau j : ℝ) / 4) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P m) (dyadicRadius r) : ℝ) := by
    intro r hrS hrH
    have hh := hLocal freshNeed h nSeq wStream
      hLocalStage hw j hj r hrS hrH
    simpa only [P, m, pref, S, H] using hh
  have hAdjacent :
      ∀ k, k < m → ∀ r, S ≤ r → r ≤ H →
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (k + 1)) (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P k) (dyadicRadius r) : ℝ)| ≤
      1 + cVar * Real.logb 2 ((r : ℝ) + 2) + cVar := by
    intro k hk r hrS hrH
    have hh := hVarAll pref S H k r hPref hHpos hSH hk hrS hrH
    simpa only [P] using hh
  obtain ⟨k, hk⟩ :=
    indexedReciprocal_stage_crossing_of_cost_budget
      a b β rate tau h j pref cVar
      hS hSH (hTau j)
      (by simpa only [P, H] using hZeroBound)
      (by
        intro r hrS hrH
        simpa only [P, S, H, m] using hFullBound r hrS hrH)
      (by
        intro k hk r hrS hrH
        simpa only [P, S, H, m] using
          hAdjacent k hk r hrS hrH)
      (hBudgets j).2.1
  obtain ⟨_, hLower, r0, hr0S, hr0H, hUpper⟩ :=
    hSelected j hj ⟨k, hk⟩
  have hNear :
      |binaryReal wStream -
        reciprocalContinuationAbscissa β pref H (nSeq j)| ≤
          dyadicRadius H := by
    simpa only [pref, S, H] using
      (indexedReciprocalBlockStream_stage_near β rate h nSeq
        (signedBinaryBit (y 0)) wStream
        hw j hj hβ (hsep j).2.1 (hw.2 j hj).1)
  have hPrecisionTransfer (r : ℕ)
      (hrS : S ≤ r) (hrH : r ≤ H) :
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal wStream))
          (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P (nSeq j)) (dyadicRadius r) : ℝ)| ≤
        ((tau j : ℝ) / 4) * (r : ℝ) := by
    have hh := hTailAll
      (binaryReal wStream)
      (reciprocalContinuationAbscissa β pref H (nSeq j))
      H r hrH hNear
    have hRaw :
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal wStream))
          (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P (nSeq j)) (dyadicRadius r) : ℝ)| ≤
        cTail * Real.logb 2 ((H : ℝ) + 2) + cTail := by
      simpa only [P] using hh
    exact hRaw.trans ((hBudgets j).2.2 r hrS hrH)
  refine ⟨?_, ?_⟩
  · intro r hrS hrH
    have hCopyLower := hLower r hrS hrH
    have hDiff :=
      (abs_le.mp (hPrecisionTransfer r hrS hrH)).1
    have hTauR : 0 ≤ (tau j : ℝ) * (r : ℝ) :=
      mul_nonneg (hTau j).le (Nat.cast_nonneg r)
    change
      (1 + (rate j : ℝ) - 2 * (tau j : ℝ)) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal wStream))
          (dyadicRadius r) : ℝ)
    nlinarith only [hCopyLower, hDiff, hTauR]
  · refine ⟨r0, hr0S, hr0H, ?_⟩
    have hDiff :=
      (abs_le.mp (hPrecisionTransfer r0 hr0S hr0H)).2
    have hTauR : 0 ≤ (tau j : ℝ) * (r0 : ℝ) :=
      mul_nonneg (hTau j).le (Nat.cast_nonneg r0)
    change
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal wStream))
        (dyadicRadius r0) : ℝ) ≤
          (1 + (rate j : ℝ) + 2 * (tau j : ℝ)) * (r0 : ℝ)
    nlinarith only [hUpper, hDiff, hTauR]

end Kolmogorov.PointToSet
