/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionIndexedScaleSchedule
import EffectiveDimension.Spectrum.ReciprocalBlocks
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Indexed reciprocal continuations in one binary stream

Separated rational-rate cuts determine a disjoint partition into fresh
source intervals and finite reciprocal continuations. Stage location
is determined by the first endpoint above a given bit index, so the
construction does not depend on a choice of a future stage.

Reference: D. M. Stull, The Dimension Spectrum Conjecture for Planar
Lines, Section 5, reciprocal continuation construction.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- Fresh regions contain source digits and copied regions contain
a finite canonical reciprocal continuation in every indexed stage.
Stull (2022), Section 5, binary concatenation. -/
def IsIndexedReciprocalBlockStream
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y w : ℕ → Bool) : Prop :=
  (∀ i, i < h 0 → w i = y i) ∧
  ∀ j, 0 < j →
    n j ≤ h j - highDimensionIndexedCut rate h j ∧
    (∀ i, h (j - 1) ≤ i →
      i < highDimensionIndexedCut rate h j → w i = y i) ∧
    (∀ i, highDimensionIndexedCut rate h j ≤ i →
      i < h j →
        w i = (reciprocalContinuationWord β
          (h j - highDimensionIndexedCut rate h j) (n j)).getD
            (i - highDimensionIndexedCut rate h j) false)

/-- A strictly increasing sequence of natural stage endpoints
eventually exceeds every bit position.
Stull (2022), Section 5, infinite block partition. -/
private theorem indexedReciprocalStage_unbounded
    (h : ℕ → ℕ) (hmono : StrictMono h) (i : ℕ) :
    ∃ j : ℕ, i < h j := by
  have hindex : ∀ j : ℕ, j ≤ h j := by
    intro j
    induction j with
    | zero =>
        exact Nat.zero_le _
    | succ j ih =>
        exact Nat.succ_le_iff.mpr
          (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self j)))
  refine ⟨i + 1, ?_⟩
  have hh := hindex (i + 1)
  omega

/-- The stage containing index i is the least endpoint strictly
larger than i. Stull (2022), Section 5, block indexing. -/
private noncomputable def indexedReciprocalStage
    (h : ℕ → ℕ) (hmono : StrictMono h) (i : ℕ) : ℕ :=
  Nat.find (indexedReciprocalStage_unbounded h hmono i)

/-- The selected stage always contains the queried bit position.
Stull (2022), Section 5, stage indexing. -/
private theorem indexedReciprocalStage_mem
    (h : ℕ → ℕ) (hmono : StrictMono h) (i : ℕ) :
    i < h (indexedReciprocalStage h hmono i) := by
  exact Nat.find_spec (indexedReciprocalStage_unbounded h hmono i)

/-- A bit preceding the first stage endpoint has stage index zero.
Stull (2022), Section 5, initial interval. -/
private theorem indexedReciprocalStage_initial
    (h : ℕ → ℕ) (hmono : StrictMono h) (i : ℕ)
    (hi : i < h 0) :
    indexedReciprocalStage h hmono i = 0 := by
  have hh :=
    Nat.find_min'
      (indexedReciprocalStage_unbounded h hmono i) hi
  exact Nat.eq_zero_of_le_zero hh

/-- A bit between consecutive endpoints belongs to the
corresponding later stage, with no overlap.
Stull (2022), Section 5, unique interval. -/
private theorem indexedReciprocalStage_interval
    (h : ℕ → ℕ) (hmono : StrictMono h)
    (j i : ℕ) (hj : 0 < j)
    (hleft : h (j - 1) ≤ i) (hright : i < h j) :
    indexedReciprocalStage h hmono i = j := by
  have hle : indexedReciprocalStage h hmono i ≤ j :=
    Nat.find_min'
      (indexedReciprocalStage_unbounded h hmono i) hright
  have hfound :
      i < h (indexedReciprocalStage h hmono i) :=
    indexedReciprocalStage_mem h hmono i
  have hge : j ≤ indexedReciprocalStage h hmono i := by
    by_contra hh
    have hp :
        indexedReciprocalStage h hmono i ≤ j - 1 := by
      omega
    have hlevel :
        h (indexedReciprocalStage h hmono i) ≤ h (j - 1) :=
      hmono.monotone hp
    omega
  exact le_antisymm hle hge

/-- The indexed stream is the source bit or the corresponding
finite reciprocal bit, according to the unique stage containing
its position. Stull (2022), Section 5, binary construction. -/
private noncomputable def indexedReciprocalBits
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y : ℕ → Bool) (hmono : StrictMono h) (i : ℕ) : Bool :=
  let j := indexedReciprocalStage h hmono i
  if j = 0 then y i
  else if i < highDimensionIndexedCut rate h j then y i
  else
    (reciprocalContinuationWord β
      (h j - highDimensionIndexedCut rate h j) (n j)).getD
        (i - highDimensionIndexedCut rate h j) false

/-- The stream constructed from the least stage index satisfies
the initial, fresh, and copied interval equations.
Stull (2022), Section 5, binary concatenation. -/
private theorem indexedReciprocalBits_spec
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (y : ℕ → Bool)
    (hmono : StrictMono h)
    (hsep : ∀ j, 0 < j →
      h (j - 1) < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j)
    (hn : ∀ j, 0 < j →
      n j ≤ h j - highDimensionIndexedCut rate h j) :
    IsIndexedReciprocalBlockStream β rate h n y
      (indexedReciprocalBits β rate h n y hmono) := by
  constructor
  · intro i hi
    have hs := indexedReciprocalStage_initial h hmono i hi
    simp only [indexedReciprocalBits, hs, ↓reduceIte]
  · intro j hj
    refine ⟨hn j hj, ?_, ?_⟩
    · intro i hleft hcut
      have hright : i < h j := by
        have hh := (hsep j hj).2
        omega
      have hs :=
        indexedReciprocalStage_interval h hmono
          j i hj hleft hright
      have hjne : j ≠ 0 := Nat.ne_of_gt hj
      simp only [indexedReciprocalBits, hs,
        ite_eq_right hjne, ite_eq_left hcut]
    · intro i hcut hright
      have hleft : h (j - 1) ≤ i := by
        have hh := (hsep j hj).1
        omega
      have hs :=
        indexedReciprocalStage_interval h hmono
          j i hj hleft hright
      have hjne : j ≠ 0 := Nat.ne_of_gt hj
      have hnot : ¬ i < highDimensionIndexedCut rate h j := by
        omega
      simp only [indexedReciprocalBits, hs,
        ite_eq_right hjne, ite_eq_right hnot]

/-- A separated indexed schedule and admissible continuation lengths
produce a unique infinite stream.
Stull (2022), Section 5.2. -/
theorem exists_indexedReciprocalBlockStream
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (y : ℕ → Bool)
    (hmono : StrictMono h)
    (hsep : ∀ j, 0 < j →
      h (j - 1) < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j)
    (hn : ∀ j, 0 < j →
      n j ≤ h j - highDimensionIndexedCut rate h j) :
    ∃! w : ℕ → Bool,
      IsIndexedReciprocalBlockStream β rate h n y w := by
  classical
  let w := indexedReciprocalBits β rate h n y hmono
  have hw := indexedReciprocalBits_spec
    β rate h n y hmono hsep hn
  refine ⟨w, hw, ?_⟩
  intro v hv
  funext i
  let j := indexedReciprocalStage h hmono i
  have hmem : i < h j := indexedReciprocalStage_mem h hmono i
  by_cases hjzero : j = 0
  · have hi : i < h 0 := by simpa only [hjzero] using hmem
    have hwi : w i = y i := hw.1 i hi
    have hvi : v i = y i := hv.1 i hi
    exact hvi.trans hwi.symm
  · have hj : 0 < j := Nat.pos_of_ne_zero hjzero
    have hleft : h (j - 1) ≤ i := by
      by_contra hnot
      have hprev : i < h (j - 1) := Nat.lt_of_not_ge hnot
      have hminimal : j ≤ j - 1 := by
        simpa only [j, indexedReciprocalStage] using
          (Nat.find_min'
            (indexedReciprocalStage_unbounded h hmono i) hprev)
      omega
    by_cases hcut : i < highDimensionIndexedCut rate h j
    · have hwi := (hw.2 j hj).2.1 i hleft hcut
      have hvi := (hv.2 j hj).2.1 i hleft hcut
      exact hvi.trans hwi.symm
    · have hq : highDimensionIndexedCut rate h j ≤ i := by
        omega
      have hwi := (hw.2 j hj).2.2 i hq hmem
      have hvi := (hv.2 j hj).2.2 i hq hmem
      exact hvi.trans hwi.symm

/-- Recover a finite Boolean word by reading its entries at
every index strictly below its length.
Stull (2022), Section 5, finite binary words. -/
private theorem indexedReciprocal_range_getD (v : BitString) :
    (List.range v.length).map (fun k => v.getD k false) = v := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    have hk : k < v.length := by
      simpa only [List.length_map, List.length_range] using hk₁
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem v false hk

/-- A completed indexed stage has exactly the selected boundary
prefix followed by its finite reciprocal continuation.
Stull (2022), Section 5.2, exact finite concatenation. -/
theorem indexedReciprocalBlockStream_stage_prefix
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n y w)
    (j : ℕ) (hj : 0 < j)
    (hsep : highDimensionIndexedCut rate h j < h j)
    (hn : n j ≤ h j - highDimensionIndexedCut rate h j) :
    binaryPrefix w (h j) =
      binaryPrefix w (highDimensionIndexedCut rate h j) ++
        reciprocalContinuationWord β
          (h j - highDimensionIndexedCut rate h j) (n j) := by
  let q : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let v : BitString := reciprocalContinuationWord β (H - q) (n j)
  have hqH : q ≤ H := hsep.le
  have hsum : q + (H - q) = H := Nat.add_sub_of_le hqH
  have hvlen : v.length = H - q :=
    reciprocalContinuationWord_length β (H - q) (n j) hn
  have hsuf :
      (List.range (H - q)).map (fun k => w (q + k)) = v := by
    calc
      (List.range (H - q)).map (fun k => w (q + k)) =
          (List.range (H - q)).map (fun k => v.getD k false) := by
            apply List.map_congr_left
            intro k hk
            have hki : k < H - q := List.mem_range.mp hk
            have hh := (hw.2 j hj).2.2 (q + k)
              (by omega) (by omega)
            simpa only [q, H, v, Nat.add_sub_cancel_left] using hh
      _ = v := by
          rw [← hvlen]
          exact indexedReciprocal_range_getD v
  unfold binaryPrefix
  change (List.range H).map w = (List.range q).map w ++ v
  conv_lhs => rw [← hsum]
  rw [List.range_add, List.map_append, List.map_map,
    show (w ∘ fun x => q + x) = (fun k => w (q + k)) from rfl, hsuf]

/-- An indexed copied block with at least one position starts
with zero whenever the reciprocal belongs to the first octant.
Stull (2022), Lemma 20, leading reciprocal digits. -/
private theorem indexedReciprocal_first_bit_zero
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8) :
    signedBinaryBit β 0 = false := by
  have hfloor0 : ⌊β⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa only [Int.cast_zero] using hβ.1.le
    · have hlt : β < (1 : ℝ) := by
        linarith only [hβ.2]
      simpa only [Int.cast_zero, zero_add] using hlt
  have hfloor1 : ⌊(2 : ℝ) * β⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hh : (0 : ℝ) ≤ 2 * β :=
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ.1.le
      simpa only [Int.cast_zero] using hh
    · have hh : (2 : ℝ) * β < 1 := by
        linarith only [hβ.2]
      simpa only [Int.cast_zero, zero_add] using hh
  simp [signedBinaryBit, hfloor0, hfloor1]

/-- Every zero-padding position of a reciprocal continuation
contains the Boolean value false.
Stull (2022), Lemma 20, zero prefix. -/
private theorem indexedReciprocal_word_zero_padding
    (β : ℝ) (m n k : ℕ) (hk : k < m - n) :
    (reciprocalContinuationWord β m n).getD k false = false := by
  unfold reciprocalContinuationWord
  rw [List.getD_append
    (List.replicate (m - n) false)
    (binaryPrefix (signedBinaryBit β) n) false k
    (by simpa only [List.length_replicate] using hk)]
  exact List.getD_replicate (x := false)
    (y := false) hk

/-- In the copied suffix, a continuation digit is exactly
the corresponding canonical reciprocal bit.
Stull (2022), Lemma 20, suffix indices. -/
private theorem indexedReciprocal_word_reciprocal
    (β : ℝ) (m n k : ℕ) (hk : k < n) :
    (reciprocalContinuationWord β m n).getD (m - n + k) false =
      signedBinaryBit β k := by
  unfold reciprocalContinuationWord
  rw [List.getD_append_right
    (List.replicate (m - n) false)
    (binaryPrefix (signedBinaryBit β) n) false
    (m - n + k)
    (by simp)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem
    (binaryPrefix (signedBinaryBit β) n) false
    (by simpa only [binaryPrefix_length] using hk)]
  simp [binaryPrefix]

/-- Every nonempty reciprocal continuation starts with zero,
whether the zero comes from padding or from the first
canonical reciprocal digit.
Stull (2022), Lemma 20, first-octant normalization. -/
private theorem indexedReciprocal_word_head_zero
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n : ℕ) (hm : 0 < m) (hn : n ≤ m) :
    (reciprocalContinuationWord β m n).getD 0 false = false := by
  by_cases hpad : 0 < m - n
  · exact indexedReciprocal_word_zero_padding β m n 0 hpad
  · have hnm : n = m := by omega
    subst n
    have hh := indexedReciprocal_word_reciprocal β m m 0 hm
    simp only [Nat.sub_self, zero_add] at hh
    exact hh.trans (indexedReciprocal_first_bit_zero β hβ)

/-- The stage endpoints eventually exceed any requested
number of indices and a chosen reciprocal zero position.
Stull (2022), Section 5, diverging block lengths. -/
private theorem indexedReciprocal_long_stage
    (h : ℕ → ℕ) (hmono : StrictMono h) (N z : ℕ) :
    ∃ j : ℕ, 0 < j ∧ 2 * N + z + 5 ≤ h j := by
  have hindex : ∀ j : ℕ, j ≤ h j := by
    intro j
    induction j with
    | zero =>
        exact Nat.zero_le _
    | succ j ih =>
        exact Nat.succ_le_iff.mpr
          (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self j)))
  refine ⟨2 * N + z + 6, by omega, ?_⟩
  have hh := hindex (2 * N + z + 6)
  omega

/-- Every indexed stream with nonempty copied regions and
first-octant reciprocal bits has arbitrarily late zero digits.
Stull (2022), Lemmas 3 and 20. -/
theorem indexedReciprocalBlockStream_canonical
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y w : ℕ → Bool)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hmono : StrictMono h)
    (hsep : ∀ j, 0 < j →
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j)
    (hw : IsIndexedReciprocalBlockStream β rate h n y w) :
    HasCanonicalBinaryExpansion w := by
  intro N
  obtain ⟨z, hz, hzero⟩ :=
    signedBinaryBit_canonical β N
  obtain ⟨j, hj, hH⟩ :=
    indexedReciprocal_long_stage h hmono N z
  let q : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let m : ℕ := H - q
  have hqH : q < H := (hsep j hj).2
  have hm : 0 < m := by dsimp only [m]; omega
  have hn : n j ≤ m := by
    simpa only [m, q, H] using (hw.2 j hj).1
  have hcopy (k : ℕ) (hk : k < m) :
      w (q + k) =
        (reciprocalContinuationWord β m (n j)).getD k false := by
    have hright : q + k < h j := by
      have hmdef : m = H - q := rfl
      have hHdef : H = h j := rfl
      omega
    have hh := (hw.2 j hj).2.2 (q + k) (by omega) hright
    simpa only [q, H, m, Nat.add_sub_cancel_left] using hh
  by_cases hqN : N ≤ q
  · refine ⟨q, hqN, ?_⟩
    have hh := hcopy 0 hm
    simpa only [add_zero] using
      hh.trans (indexedReciprocal_word_head_zero β hβ m (n j) hm hn)
  · have hqSmall : q < N := by omega
    by_cases hpad : N < m - n j
    · refine ⟨q + N, by omega, ?_⟩
      have hk : N < m := by omega
      exact (hcopy N hk).trans
        (indexedReciprocal_word_zero_padding β m (n j) N hpad)
    · have hpadSmall : m - n j ≤ N := by omega
      have hmsize : N + z + 5 ≤ m := by
        dsimp only [m, q, H]
        omega
      have hbig : z < n j := by
        have hsum : n j + (m - n j) = m :=
          Nat.add_sub_of_le hn
        omega
      let k : ℕ := m - n j + z
      have hk : k < m := by
        dsimp only [k]
        omega
      have hlate : N ≤ q + k := by
        dsimp only [k]
        omega
      refine ⟨q + k, hlate, ?_⟩
      exact (hcopy k hk).trans
        (by
          simpa only [k] using
            (indexedReciprocal_word_reciprocal β m (n j) z hbig).trans hzero)

end Kolmogorov.PointToSet
