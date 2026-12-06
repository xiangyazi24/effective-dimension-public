/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionInsertion
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.RelativeRandomReal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite-word reconstruction in indexed reciprocal streams

The missing source bits in a copied reciprocal interval can be restored
from a literal word and its two integer endpoints. The same decoder
restores all predecessor intervals without looking at the next stage.
The overwritten source bits are charged as information; the interval
endpoints are finite stage metadata.

Reference: D. M. Stull, The Dimension Spectrum Conjecture for Planar
Lines, ICALP 2022, Section 5, Proposition 16 and Lemma 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private theorem indexedReciprocalPrefix_split
    (u : ℕ → Bool) (q t : ℕ) (hqt : q ≤ t) :
    binaryPrefix u t =
      binaryPrefix u q ++
        (List.range (t - q)).map (fun k => u (q + k)) := by
  unfold binaryPrefix
  calc
    (List.range t).map u =
        (List.range (q + (t - q))).map u := by
          rw [Nat.add_sub_of_le hqt]
    _ = (List.range q).map u ++
          (List.range (t - q)).map (fun k => u (q + k)) := by
          rw [List.range_add, List.map_append, List.map_map]
          rfl

private theorem indexedReciprocalPrefix_recover_tail
    (u v : ℕ → Bool) (q t : ℕ) (hqt : q ≤ t)
    (heq : ∀ i, q ≤ i → i < t → u i = v i) :
    binaryPrefix u t =
      binaryPrefix u q ++ (binaryPrefix v t).drop q := by
  rw [indexedReciprocalPrefix_split u q t hqt,
    indexedReciprocalPrefix_split v q t hqt]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact heq (q + i) (by omega)
    (by have hh := List.mem_range.mp hi; omega)

private theorem indexedReciprocalPrefix_append_drop
    (u : ℕ → Bool) (q t : ℕ) (hqt : q ≤ t) :
    binaryPrefix u t =
      binaryPrefix u q ++ (binaryPrefix u t).drop q :=
  indexedReciprocalPrefix_recover_tail u u q t hqt
    (by intros; rfl)

private theorem indexedReciprocalPrefix_congr
    (u v : ℕ → Bool) (q : ℕ)
    (heq : ∀ i, i < q → u i = v i) :
    binaryPrefix u q = binaryPrefix v q := by
  unfold binaryPrefix
  apply List.map_congr_left
  intro i hi
  exact heq i (List.mem_range.mp hi)

private theorem indexedReciprocalPrefix_drop_split
    (u : ℕ → Bool) (p q t : ℕ)
    (hpq : p ≤ q) (hqt : q ≤ t) :
    (binaryPrefix u t).drop p =
      (binaryPrefix u q).drop p ++
        (binaryPrefix u t).drop q := by
  conv_lhs => rw [indexedReciprocalPrefix_append_drop u q t hqt]
  rw [List.drop_append]
  simp only [binaryPrefix_length, Nat.sub_eq_zero_of_le hpq,
    List.drop_zero]

/-- Replacing a copied interval by its literal source word
leaves the prefix and suffix outside the interval unchanged.
Stull (2022), Proposition 16, finite-word reconstruction. -/
def indexedReciprocalRestoreCopy
    (z : BitString × ((ℕ × ℕ) × BitString)) : BitString :=
  z.1.take z.2.1.1 ++ z.2.2 ++ z.1.drop z.2.1.2

/-- A finite copied-interval restoration is computable.
Stull (2022), Proposition 16, finite coding. -/
theorem indexedReciprocalRestoreCopy_computable :
    Computable indexedReciprocalRestoreCopy := by
  let T := BitString × ((ℕ × ℕ) × BitString)
  have hu : Computable (fun z : T => z.1) := Computable.fst
  have hmeta : Computable (fun z : T => z.2) := Computable.snd
  have hb : Computable (fun z : T => z.2.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (ℕ × ℕ) BitString)).comp hmeta
    exact h
  have hq : Computable (fun z : T => z.2.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hb
    exact h
  have hH : Computable (fun z : T => z.2.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hb
    exact h
  have hword : Computable (fun z : T => z.2.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (ℕ × ℕ) BitString)).comp hmeta
    exact h
  have ht : Computable (fun z : T => z.1.take z.2.1.1) := by
    have h := Primrec.list_take.to_comp.comp hq hu
    exact h
  have hd : Computable (fun z : T => z.1.drop z.2.1.2) := by
    have h := Primrec.list_drop.to_comp.comp hH hu
    exact h
  have hleft :
      Computable (fun z : T => z.1.take z.2.1.1 ++ z.2.2) := by
    have h := Primrec.list_append.to_comp.comp ht hword
    exact h
  have h := Primrec.list_append.to_comp.comp hleft hd
  exact h.of_eq (fun _ => rfl)

/-- Iterating finite copied-interval restoration reads only
the supplied list of predecessor blocks.
Stull (2022), Proposition 16, finite decoder. -/
def indexedReciprocalRestorePredecessors
    (z : BitString × List ((ℕ × ℕ) × BitString)) : BitString :=
  z.2.foldl
    (fun v block => indexedReciprocalRestoreCopy (v, block)) z.1

/-- The finite predecessor-interval decoder is computable,
without a built-in sequence of stage endpoints.
Stull (2022), Proposition 16, coding operation. -/
theorem indexedReciprocalRestorePredecessors_computable :
    Computable indexedReciprocalRestorePredecessors := by
  let T := BitString × List ((ℕ × ℕ) × BitString)
  let Block := (ℕ × ℕ) × BitString
  have hl : Computable (fun z : T => z.2) := Computable.snd
  have hg : Computable (fun z : T => z.1) := Computable.fst
  have hh : Computable₂
      (fun (_ : T) (p : BitString × Block) =>
        indexedReciprocalRestoreCopy p) := by
    have hproj : Computable
        (@Prod.snd T (BitString × Block)) := Computable.snd
    have h := indexedReciprocalRestoreCopy_computable.comp hproj
    exact h.to₂
  have h := Computable.list_foldl hl hg hh
  exact h.of_eq (fun _ => rfl)

/-- The literal source bits erased by each predecessor copy
interval, accompanied by the two actual integer boundaries.
Stull (2022), Proposition 16, source reconstruction data. -/
noncomputable def indexedReciprocalPredecessorSourceBlocks
    (u : ℕ → Bool) (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (k : ℕ) : List ((ℕ × ℕ) × BitString) :=
  (List.range k).map (fun i =>
    ((highDimensionIndexedCut rate h (i + 1), h (i + 1)),
      (binaryPrefix u (h (i + 1))).drop
        (highDimensionIndexedCut rate h (i + 1))))

private theorem indexedReciprocalRestoreCopy_step
    (u v : ℕ → Bool)
    (p q H t : ℕ)
    (hpq : p ≤ q) (hqH : q ≤ H) (hHt : H ≤ t)
    (hfresh : ∀ i, p ≤ i → i < q → v i = u i) :
    indexedReciprocalRestoreCopy
      (binaryPrefix u p ++ (binaryPrefix v t).drop p,
        ((q, H), (binaryPrefix u H).drop q)) =
      binaryPrefix u H ++ (binaryPrefix v t).drop H := by
  have hqt : q ≤ t := hqH.trans hHt
  have hqprefix :
      binaryPrefix u q =
        binaryPrefix u p ++ (binaryPrefix v q).drop p :=
    indexedReciprocalPrefix_recover_tail u v p q hpq
      (by intro i hip hiq; exact (hfresh i hip hiq).symm)
  have hdropsplit :=
    indexedReciprocalPrefix_drop_split v p q t hpq hqt
  have hfill :
      binaryPrefix u p ++ (binaryPrefix v t).drop p =
        binaryPrefix u q ++ (binaryPrefix v t).drop q := by
    calc
      _ = binaryPrefix u p ++
            ((binaryPrefix v q).drop p ++
              (binaryPrefix v t).drop q) := by
              rw [hdropsplit]
      _ = (binaryPrefix u p ++ (binaryPrefix v q).drop p) ++
            (binaryPrefix v t).drop q := by rw [List.append_assoc]
      _ = _ := by rw [← hqprefix]
  have htake :
      (binaryPrefix u p ++ (binaryPrefix v t).drop p).take q =
        binaryPrefix u q := by
    rw [hfill]
    exact List.take_left' (binaryPrefix_length u q)
  have hdrop :
      (binaryPrefix u p ++ (binaryPrefix v t).drop p).drop H =
        (binaryPrefix v t).drop H := by
    rw [hfill]
    rw [List.drop_append]
    have hnil :
        (binaryPrefix u q).drop H = ([] : BitString) :=
      List.drop_eq_nil_of_le (by
        rw [binaryPrefix_length]
        exact hqH)
    rw [hnil, List.nil_append, binaryPrefix_length,
      List.drop_drop]
    congr 1
    omega
  unfold indexedReciprocalRestoreCopy
  rw [htake, hdrop]
  rw [← indexedReciprocalPrefix_append_drop u q H hqH]

private theorem indexedReciprocalRestorePredecessors_succ
    (u v : ℕ → Bool) (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (k t : ℕ) :
    indexedReciprocalRestorePredecessors
      (binaryPrefix v t,
        indexedReciprocalPredecessorSourceBlocks u rate h (k + 1)) =
      indexedReciprocalRestoreCopy
        (indexedReciprocalRestorePredecessors
          (binaryPrefix v t,
            indexedReciprocalPredecessorSourceBlocks u rate h k),
          ((highDimensionIndexedCut rate h (k + 1), h (k + 1)),
            (binaryPrefix u (h (k + 1))).drop
              (highDimensionIndexedCut rate h (k + 1)))) := by
  simp only [indexedReciprocalRestorePredecessors,
    indexedReciprocalPredecessorSourceBlocks,
    List.range_succ, List.map_append,
    List.map_singleton, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Before a copy cut, the source prefix is recovered by
restoring only earlier copied intervals. The decoder receives
their literal erased source bits and integer endpoints, but
neither the next stage endpoint nor its reciprocal length.
Stull (2022), Proposition 16, preceding-block reconstruction. -/
theorem indexedReciprocal_predecessor_word_reconstruction
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (u w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (hmono : StrictMono h)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j r : ℕ) (hj : 0 < j)
    (hbefore : h (j - 1) ≤ r)
    (hcut : r ≤ highDimensionIndexedCut rate h j) :
    indexedReciprocalRestorePredecessors
      (binaryPrefix w r,
        indexedReciprocalPredecessorSourceBlocks u rate h (j - 1)) =
      binaryPrefix u r := by
  have hprevIndex : ∀ k, k ≤ j - 1 → h k ≤ r := by
    intro k hk
    exact (hmono.monotone hk).trans hbefore
  have hrec (k : ℕ) (hk : k ≤ j - 1) :
      indexedReciprocalRestorePredecessors
        (binaryPrefix w r,
          indexedReciprocalPredecessorSourceBlocks u rate h k) =
        binaryPrefix u (h k) ++ (binaryPrefix w r).drop (h k) := by
    induction k with
    | zero =>
        have hpre :
            binaryPrefix w (h 0) = binaryPrefix u (h 0) :=
          indexedReciprocalPrefix_congr w u (h 0) hw.1
        have hsplit :=
          indexedReciprocalPrefix_append_drop w (h 0) r
            (hprevIndex 0 (by omega))
        simpa only [indexedReciprocalRestorePredecessors,
          indexedReciprocalPredecessorSourceBlocks,
          List.range_zero, List.map_nil, List.foldl_nil,
          hpre] using hsplit
    | succ k ih =>
        have hk0 : k ≤ j - 1 := by omega
        have hk1 : k + 1 ≤ j - 1 := hk
        have hq : h k ≤ highDimensionIndexedCut rate h (k + 1) :=
          (hsep k).2.2.le
        have hHq : highDimensionIndexedCut rate h (k + 1) ≤
            h (k + 1) := (hsep (k + 1)).2.1.le
        have hHt : h (k + 1) ≤ r :=
          hprevIndex (k + 1) hk1
        have hfresh : ∀ i, h k ≤ i →
            i < highDimensionIndexedCut rate h (k + 1) →
            w i = u i := by
          intro i hi ht
          have hh := (hw.2 (k + 1) (by omega)).2.1 i
            (by rw [Nat.add_sub_cancel]; exact hi) ht
          exact hh
        rw [indexedReciprocalRestorePredecessors_succ,
          ih hk0]
        exact indexedReciprocalRestoreCopy_step u w
          (h k) (highDimensionIndexedCut rate h (k + 1))
          (h (k + 1)) r hq hHq hHt hfresh
  have hfresh : ∀ i, h (j - 1) ≤ i → i < r → u i = w i := by
    intro i hi hir
    have hh := (hw.2 j hj).2.1 i hi (by omega)
    exact hh.symm
  have hlast :=
    indexedReciprocalPrefix_recover_tail
      u w (h (j - 1)) r hbefore hfresh
  exact (hrec (j - 1) le_rfl).trans hlast.symm

/-- The number of erased source bits in one indexed block is
exactly its interval length.
Stull (2022), Proposition 16, literal information charge. -/
theorem indexedReciprocal_source_block_length
    (u : ℕ → Bool) (q H : ℕ) :
    ((binaryPrefix u H).drop q).length = H - q := by
  simp only [List.length_drop, binaryPrefix_length]

/-- A completed indexed stage determines the first H bits, so
the selected infinite real lies within its H-grid cell.
Stull (2022), Lemma 15, finite tail bound. -/
theorem indexedReciprocalBlockStream_stage_near
    (β : ℝ) (rate : ℕ → ℚ) (h n : ℕ → ℕ)
    (y w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n y w)
    (j : ℕ) (hj : 0 < j)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hsep : highDimensionIndexedCut rate h j < h j)
    (hn : n j ≤ h j - highDimensionIndexedCut rate h j) :
    |binaryReal w -
      reciprocalContinuationAbscissa β
        (binaryPrefix w (highDimensionIndexedCut rate h j))
        (h j) (n j)| ≤ dyadicRadius (h j) := by
  let q := highDimensionIndexedCut rate h j
  let H := h j
  have hqH : q ≤ H := hsep.le
  have hword :=
    indexedReciprocalBlockStream_stage_prefix
      β rate h n y w hw j hj hsep hn
  have hvalue :=
    reciprocalContinuationAbscissa_word_value
      β hβ (H - q) (n j) H hn (Nat.sub_le H q)
      (binaryPrefix w q) (by rw [binaryPrefix_length]; omega)
  have hcenter :
      reciprocalContinuationAbscissa β
        (binaryPrefix w q) H (n j) =
      ((Kolmogorov.bitsValue (binaryPrefix w H) : ℚ) : ℝ) := by
    calc
      _ = ((Kolmogorov.bitsValue
              (binaryPrefix w q ++
                reciprocalContinuationWord β (H - q) (n j)) : ℚ) : ℝ) :=
        hvalue
      _ = ((Kolmogorov.bitsValue (binaryPrefix w H) : ℚ) : ℝ) := by
        rw [show binaryPrefix w H =
          binaryPrefix w q ++
            reciprocalContinuationWord β (H - q) (n j) from
          by simpa only [H, q] using hword]
  obtain ⟨hlow, hhigh⟩ := slopeRecovery_binary_prefix_bounds w H
  rw [← hcenter] at hlow hhigh
  have hnonneg :
      0 ≤ binaryReal w -
        reciprocalContinuationAbscissa β (binaryPrefix w q) H (n j) := by
    linarith only [hlow]
  change |binaryReal w -
    reciprocalContinuationAbscissa β (binaryPrefix w q) H (n j)| ≤
      dyadicRadius H
  rw [abs_of_nonneg hnonneg]
  linarith only [hhigh]

end Kolmogorov.PointToSet
