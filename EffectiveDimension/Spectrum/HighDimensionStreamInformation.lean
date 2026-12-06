/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionInsertionRates
import EffectiveDimension.Spectrum.BinaryPrefixTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite information transfer in indexed reciprocal streams

The random-source prefix through a fresh interval is obtained by
restoring its preceding source prefix. Across a completed copied
interval, the erased source word is supplied literally. The previous
stage's length costs only logarithmic information at an exponentially
larger stage.

Reference: D. M. Stull, The Dimension Spectrum Conjecture for
Planar Lines, ICALP 2022, Section 5, Proposition 16;
Journal of the London Mathematical Society 2025, Section 5.2.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private theorem indexedStreamPrefix_split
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

private theorem indexedStreamPrefix_recover_tail
    (u v : ℕ → Bool) (q t : ℕ) (hqt : q ≤ t)
    (heq : ∀ i, q ≤ i → i < t → u i = v i) :
    binaryPrefix u t =
      binaryPrefix u q ++ (binaryPrefix v t).drop q := by
  rw [indexedStreamPrefix_split u q t hqt,
    indexedStreamPrefix_split v q t hqt]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact heq (q + i) (by omega)
    (by have hh := List.mem_range.mp hi; omega)

private theorem indexedStreamPrefix_append_drop
    (u : ℕ → Bool) (q t : ℕ) (hqt : q ≤ t) :
    binaryPrefix u t =
      binaryPrefix u q ++ (binaryPrefix u t).drop q :=
  indexedStreamPrefix_recover_tail u u q t hqt
    (by intros; rfl)

/-- The separated indexed cut geometry makes the stage endpoints
strictly increasing. Stull (2022), Section 5.2, stage partition. -/
theorem indexedReciprocalBlockStream_strictMono
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1)) :
    StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact ((hsep j).2.2).trans ((hsep (j + 1)).2.1)

/-- The digits between a completed stage endpoint and the next
copy cut coincide with the source stream.
Stull (2022), Proposition 16, fresh-region identity. -/
theorem indexedReciprocalBlockStream_fresh_after
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (u w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (j i : ℕ)
    (hleft : h j ≤ i)
    (hright : i < highDimensionIndexedCut rate h (j + 1)) :
    w i = u i := by
  have hstep : j + 1 - 1 = j := by omega
  exact (hw.2 (j + 1) (by omega)).2.1 i
    (by simpa only [hstep] using hleft) hright

/-- A source prefix ending before the present copy cut is
reconstructed by restoring its preceding source prefix and
retaining the visible fresh suffix.
Stull (2022), Proposition 16, finite-word reconstruction. -/
theorem indexedReciprocalBlockStream_fresh_prefix
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (u w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (j r : ℕ) (hj : 0 < j)
    (hleft : h (j - 1) ≤ r)
    (hright : r ≤ highDimensionIndexedCut rate h j) :
    binaryPrefix u r =
      binaryPrefix u (h (j - 1)) ++
        (binaryPrefix w r).drop (h (j - 1)) := by
  apply indexedStreamPrefix_recover_tail u w
    (h (j - 1)) r hleft
  intro i hi hir
  exact ((hw.2 j hj).2.1 i hi (by omega)).symm

/-- The source bits through the next fresh cut consist of the
preceding source prefix, the visible fresh segment, the
erased source bits of the current copy, and the final visible
fresh segment. Stull (2022), Proposition 16. -/
theorem indexedReciprocalBlockStream_after_source_prefix
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (u w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j r : ℕ) (hj : 0 < j)
    (hHr : h j ≤ r)
    (hrNext : r ≤ highDimensionIndexedCut rate h (j + 1)) :
    binaryPrefix u r =
      ((binaryPrefix u (h (j - 1)) ++
          (binaryPrefix w (highDimensionIndexedCut rate h j)).drop
            (h (j - 1))) ++
        (binaryPrefix u (h j)).drop
          (highDimensionIndexedCut rate h j)) ++
      (binaryPrefix w r).drop (h j) := by
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hpq : h (j - 1) ≤ highDimensionIndexedCut rate h j := by
    have hh := (hsep (j - 1)).2.2
    rw [hstep] at hh
    exact hh.le
  have hqH : highDimensionIndexedCut rate h j ≤ h j :=
    (hsep j).2.1.le
  have hfresh : ∀ i, h j ≤ i → i < r → u i = w i := by
    intro i hi hir
    exact (indexedReciprocalBlockStream_fresh_after
      β rate h n u w hw j i hi (by omega)).symm
  calc
    binaryPrefix u r =
        binaryPrefix u (h j) ++ (binaryPrefix w r).drop (h j) :=
      indexedStreamPrefix_recover_tail u w (h j) r hHr hfresh
    _ = (binaryPrefix u (highDimensionIndexedCut rate h j) ++
          (binaryPrefix u (h j)).drop
            (highDimensionIndexedCut rate h j)) ++
          (binaryPrefix w r).drop (h j) := by
          conv_lhs =>
            rw [indexedStreamPrefix_append_drop u
              (highDimensionIndexedCut rate h j) (h j) hqH]
    _ = ((binaryPrefix u (h (j - 1)) ++
            (binaryPrefix w (highDimensionIndexedCut rate h j)).drop
              (h (j - 1))) ++
          (binaryPrefix u (h j)).drop
            (highDimensionIndexedCut rate h j)) ++
          (binaryPrefix w r).drop (h j) := by
          rw [indexedReciprocalBlockStream_fresh_prefix
            β rate h n u w hw j
              (highDimensionIndexedCut rate h j) hj hpq le_rfl]

/-- The literal preceding source prefix plus the current
erased source word costs at most the current copied length
and one logarithm of the current stage scale.
Stull (2022), Proposition 16, information bookkeeping. -/
theorem indexedReciprocalBlockStream_literal_budget
    (rate : ℕ → ℚ) (h : ℕ → ℕ) (u : ℕ → Bool)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1))
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j : ℕ) (hj : 0 < j) :
    (( (binaryPrefix u (h (j - 1))).length +
      ((binaryPrefix u (h j)).drop
        (highDimensionIndexedCut rate h j)).length : ℕ) : ℝ) ≤
      (h j : ℝ) -
        (highDimensionIndexedCut rate h j : ℝ) +
          Real.logb 2 ((h j : ℝ) + 2) := by
  have hqH : highDimensionIndexedCut rate h j ≤ h j :=
    (hsep j).2.1.le
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hp := sparse_dimension_scales_log_previous h hgrowth (j - 1)
  rw [hstep] at hp
  have hHpos : (0 : ℝ) < (h j : ℝ) := by
    have hh : 0 < h j :=
      lt_of_le_of_lt (Nat.zero_le _) (hsep j).2.1
    exact_mod_cast hh
  have hlog :
      Real.logb 2 (h j : ℝ) ≤
        Real.logb 2 ((h j : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) hHpos
    have hh : (0 : ℝ) ≤ (h j : ℝ) := Nat.cast_nonneg _
    linarith only [hh]
  have hlen :
      (((binaryPrefix u (h (j - 1))).length +
        ((binaryPrefix u (h j)).drop
          (highDimensionIndexedCut rate h j)).length : ℕ) : ℝ) =
        (h (j - 1) : ℝ) + (h j : ℝ) -
          (highDimensionIndexedCut rate h j : ℝ) := by
    simp only [List.length_drop, binaryPrefix_length, Nat.cast_add,
      Nat.cast_sub hqH]
    ring
  linarith only [hlen, hp, hlog]

/-- A finite decoder restores one completed copied source block
from a literal predecessor source prefix, the erased current
source interval, and three integer boundaries.
Stull (2022), Proposition 16, fresh-segment reconstruction. -/
def indexedReciprocalAfterDecoder
    (z : (BitString × BitString) × ℕ) : BitString :=
  let stages := Nat.unpair z.2
  let prev := stages.1
  let q := (Nat.unpair stages.2).1
  let H := (Nat.unpair stages.2).2
  ((z.1.2.take prev ++ (z.1.1.take q).drop prev) ++
    z.1.2.drop prev) ++ z.1.1.drop H

/-- The decoder of a fresh interval after one copied block is
uniformly computable in the rational-prefix bits, literal
source bits, and packed stage boundaries.
Stull (2022), Proposition 16. -/
theorem indexedReciprocalAfterDecoder_computable :
    Computable indexedReciprocalAfterDecoder := by
  let T := (BitString × BitString) × ℕ
  have hpair : Computable (fun z : T => z.1) :=
    Computable.fst
  have hword : Computable (fun z : T => z.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact hh
  have hlit : Computable (fun z : T => z.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact hh
  have hpacked : Computable (fun z : T => Nat.unpair z.2) := by
    have hh := Primrec.unpair.to_comp.comp
      (Computable.snd : Computable (@Prod.snd (BitString × BitString) ℕ))
    exact hh
  have hprev : Computable (fun z : T => (Nat.unpair z.2).1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hpacked
    exact hh
  have hsecond : Computable (fun z : T => (Nat.unpair z.2).2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hpacked
    exact hh
  have hp : Computable (fun z : T =>
      Nat.unpair (Nat.unpair z.2).2) := by
    have hh := Primrec.unpair.to_comp.comp hsecond
    exact hh
  have hq : Computable (fun z : T =>
      (Nat.unpair (Nat.unpair z.2).2).1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hp
    exact hh
  have hH : Computable (fun z : T =>
      (Nat.unpair (Nat.unpair z.2).2).2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hp
    exact hh
  have hhead : Computable (fun z : T =>
      z.1.2.take (Nat.unpair z.2).1) := by
    have hh := Primrec.list_take.to_comp.comp hprev hlit
    exact hh
  have hcut : Computable (fun z : T =>
      z.1.1.take (Nat.unpair (Nat.unpair z.2).2).1) := by
    have hh := Primrec.list_take.to_comp.comp hq hword
    exact hh
  have hvisible : Computable (fun z : T =>
      (z.1.1.take (Nat.unpair (Nat.unpair z.2).2).1).drop
        (Nat.unpair z.2).1) := by
    have hh := Primrec.list_drop.to_comp.comp hprev hcut
    exact hh
  have hsource : Computable (fun z : T =>
      z.1.2.drop (Nat.unpair z.2).1) := by
    have hh := Primrec.list_drop.to_comp.comp hprev hlit
    exact hh
  have htail : Computable (fun z : T =>
      z.1.1.drop (Nat.unpair (Nat.unpair z.2).2).2) := by
    have hh := Primrec.list_drop.to_comp.comp hH hword
    exact hh
  have hleft : Computable (fun z : T =>
      z.1.2.take (Nat.unpair z.2).1 ++
        (z.1.1.take (Nat.unpair (Nat.unpair z.2).2).1).drop
          (Nat.unpair z.2).1) := by
    have hh := Primrec.list_append.to_comp.comp hhead hvisible
    exact hh
  have hmid : Computable (fun z : T =>
      (z.1.2.take (Nat.unpair z.2).1 ++
        (z.1.1.take (Nat.unpair (Nat.unpair z.2).2).1).drop
          (Nat.unpair z.2).1) ++
        z.1.2.drop (Nat.unpair z.2).1) := by
    have hh := Primrec.list_append.to_comp.comp hleft hsource
    exact hh
  have hh := Primrec.list_append.to_comp.comp hmid htail
  exact hh.of_eq (fun _ => rfl)

/-- Two nested natural pairs encode a predecessor endpoint,
a current cut and a current block endpoint within four
logarithms of the output precision.
Lutz–Lutz (2018), Appendix A; Stull (2022), Proposition 16. -/
theorem indexedReciprocalAfter_metadata_bound
    (prev q H r : ℕ)
    (hprev : prev ≤ r) (hq : q ≤ r) (hH : H ≤ r) :
    Real.logb 2
      ((Nat.pair prev (Nat.pair q H) : ℝ) + 2) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) := by
  let M : ℕ := r + 2
  have hMsq : M ≤ M ^ 2 := by
    dsimp only [M]
    nlinarith only [Nat.zero_le r]
  have hinner : Nat.pair q H + 2 ≤ M ^ 2 := by
    have hpair := Nat.pair_lt_max_add_one_sq q H
    have hmax : max q H + 2 ≤ M := by
      dsimp only [M]
      omega
    have hgap :
        (max q H + 1) ^ 2 < (max q H + 2) ^ 2 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hh := Nat.pow_le_pow_left hmax 2
    calc
      Nat.pair q H + 2 ≤ (max q H + 2) ^ 2 := by omega
      _ ≤ M ^ 2 := hh
  have houter :
      Nat.pair prev (Nat.pair q H) + 2 ≤ M ^ 4 := by
    have hp : prev + 2 ≤ M := by
      dsimp only [M]
      omega
    have hmax :
        max prev (Nat.pair q H) + 2 ≤ M ^ 2 := by
      rcases le_total prev (Nat.pair q H) with hle | hle
      · rw [max_eq_right hle]
        exact hinner
      · rw [max_eq_left hle]
        exact hp.trans hMsq
    have hpair := Nat.pair_lt_max_add_one_sq prev (Nat.pair q H)
    have hgap :
        (max prev (Nat.pair q H) + 1) ^ 2 <
          (max prev (Nat.pair q H) + 2) ^ 2 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hh := Nat.pow_le_pow_left hmax 2
    calc
      Nat.pair prev (Nat.pair q H) + 2 ≤
          (max prev (Nat.pair q H) + 2) ^ 2 := by omega
      _ ≤ (M ^ 2) ^ 2 := hh
      _ = M ^ 4 := by ring
  have hreal :
      (Nat.pair prev (Nat.pair q H) : ℝ) + 2 ≤
        ((r : ℝ) + 2) ^ 4 := by
    exact_mod_cast houter
  calc
    Real.logb 2 ((Nat.pair prev (Nat.pair q H) : ℝ) + 2) ≤
        Real.logb 2 (((r : ℝ) + 2) ^ 4) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hreal
    _ = 4 * Real.logb 2 ((r : ℝ) + 2) := by
      rw [Real.logb_pow]
      ring

/-- The fresh interval after stage j transmits the source prefix
by a computable decoder whose literal input is the previous
source prefix together with the erased current source block.
Stull (2022), Proposition 16, exact prefix recovery. -/
theorem indexedReciprocalAfterDecoder_stage
    (β : ℝ) (rate : ℕ → ℚ)
    (h n : ℕ → ℕ) (u w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream β rate h n u w)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j r : ℕ) (hj : 0 < j)
    (hr : h j ≤ r)
    (hnext : r ≤ highDimensionIndexedCut rate h (j + 1)) :
    indexedReciprocalAfterDecoder
      ((binaryPrefix w r,
          binaryPrefix u (h (j - 1)) ++
            (binaryPrefix u (h j)).drop
              (highDimensionIndexedCut rate h j)),
        Nat.pair (h (j - 1))
          (Nat.pair (highDimensionIndexedCut rate h j) (h j))) =
      binaryPrefix u r := by
  let p : ℕ := h (j - 1)
  let q : ℕ := highDimensionIndexedCut rate h j
  let H : ℕ := h j
  let head : BitString := binaryPrefix u p
  let block : BitString := (binaryPrefix u H).drop q
  have hpq : p ≤ q := by
    have hs := (hsep (j - 1)).2.2
    have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
    rw [hstep] at hs
    exact hs.le
  have hqr : q ≤ r := (hsep j).2.1.le.trans hr
  have hheadlen : head.length = p := binaryPrefix_length u p
  have hHead :
      (head ++ block).take p = head :=
    List.take_left' hheadlen
  have hBlock :
      (head ++ block).drop p = block :=
    List.drop_left' hheadlen
  have hprefix :
      (binaryPrefix w r).take q = binaryPrefix w q := by
    have hsplit :=
      indexedStreamPrefix_append_drop w q r hqr
    rw [hsplit]
    exact List.take_left' (binaryPrefix_length w q)
  have hform :=
    indexedReciprocalBlockStream_after_source_prefix
      β rate h n u w hw hsep j r hj hr hnext
  simp only [indexedReciprocalAfterDecoder, Nat.unpair_pair]
  change
    ((head ++ block).take p ++
      ((binaryPrefix w r).take q).drop p) ++
      (head ++ block).drop p ++ (binaryPrefix w r).drop H =
      binaryPrefix u r
  rw [hHead, hBlock, hprefix]
  simpa only [head, block, p, q, H] using hform.symm

end Kolmogorov.PointToSet
