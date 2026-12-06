/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationEffectiveBlocks
import EffectiveDimension.Line.LineEnumerationEffectiveCoding
import EffectiveDimension.Line.LineEnumerationHittingBlocks
import EffectiveDimension.Line.LineEnumerationHittingSets

/-!
# Effective hitting over all completed aligned blocks

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. Each block emits its computed hitting sublist. The stabilized prefix is
used to prove coverage and the cardinality bound.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The minimum local frequency needed for a hit. -/
def lineEffectiveHittingThreshold (K ell : ℕ) : ℕ := (2 ^ ell - 1) / (K + 1) + 1

/-- The finite search budget at one level. Small blocks need no outputs. -/
def lineEffectiveHittingBudget (d L level : ℕ) : ℕ :=
  if d ≤ 2 ^ level then (2 ^ level / d + 1) * L else 0

/-- Run the finite selector on each aligned block complete at a finite stage. -/
def lineEffectiveHittingEmit (T : BitString → BitString → Bool)
    (source : BitString × ℕ → List BitString) (queries : BitString → List BitString)
    (K ell L : BitString → ℕ) (z : BitString × ℕ) : List BitString :=
  lineFiniteHitSelect T (lineFiniteHitStageInput source queries
    (fun a => lineEffectiveHittingThreshold (K a) (ell a))
    (fun a => lineEffectiveHittingBudget (lineEffectiveHittingThreshold (K a.1) (ell a.1)) (L a.1) a.2) z)

/-- The list emitted by any finite stage is computable uniformly in the header. -/
theorem lineEffectiveHittingEmit_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (source : BitString × ℕ → List BitString) (queries : BitString → List BitString)
    (K ell L : BitString → ℕ) (hSource : Computable source) (hQueries : Computable queries)
    (hK : Computable K) (hell : Computable ell) (hL : Computable L) :
    Computable (lineEffectiveHittingEmit T source queries K ell L) := by
  have hpow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hpowell := hpow.to_comp.comp (Computable.const 2) hell
  have hnum := Primrec.nat_sub.to_comp.comp hpowell (Computable.const 1)
  have hth : Computable (fun a => lineEffectiveHittingThreshold (K a) (ell a)) :=
    Computable.succ.comp (Primrec.nat_div.to_comp.comp hnum (Computable.succ.comp hK))
  have hfst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hd := hth.comp hfst
  have hsize := hpow.to_comp.comp (Computable.const 2) (Computable.snd : Computable (@Prod.snd BitString ℕ))
  have hquot := Primrec.nat_div.to_comp.comp hsize hd
  have hcap := Primrec.nat_mul.to_comp.comp (Computable.succ.comp hquot) (hL.comp hfst)
  have hb : Computable (fun a : BitString × ℕ =>
      lineEffectiveHittingBudget (lineEffectiveHittingThreshold (K a.1) (ell a.1)) (L a.1) a.2) := by
    have htest := Primrec.nat_le.decide.to_comp.comp hd hsize
    exact (Computable.cond htest hcap (Computable.const (0 : ℕ))).of_eq fun a => by
      simp only [lineEffectiveHittingBudget, cond_eq_ite, decide_eq_true_eq]
  exact (lineFiniteHitSelect_computable T hT).comp
    (lineFiniteHitStageInput_computable source queries _ _ hSource hQueries hth hb)

private theorem lineEffectiveHittingBlock_spec (T : BitString → BitString → Bool)
    (queries block : List BitString) (d L level : ℕ) (hd : 0 < d)
    (hqueries : queries.length < 2 ^ L) (hsize : block.length = 2 ^ level) :
    let chosen := lineFiniteHitSelect T ((queries, block), (d, lineEffectiveHittingBudget d L level))
    d * chosen.toFinset.card ≤ 2 * L * 2 ^ level ∧ chosen.Sublist block ∧
      ∀ q ∈ queries, d ≤ (block.filter (T q)).length → ∃ w ∈ chosen, T q w = true := by
  let budget := lineEffectiveHittingBudget d L level
  let z := ((queries, block), (d, budget))
  let chosen := lineFiniteHitSelect T z
  have hex : ∃ ys : List BitString, ys.Sublist block ∧ lineFiniteHitValid T z ys = true := by
    by_cases hm : d ≤ 2 ^ level
    · have hn := (lineHitting_round_budget (2 ^ level) d hd hm).1
      obtain ⟨ys, hys, hlen, hhit⟩ := lineHitting_exists_sublist T queries block d (2 ^ level / d + 1) L hd
        (hsize.trans_le hn) hqueries
      refine ⟨ys, hys, (lineFiniteHitValid_iff T queries block d budget ys).2 ⟨?_, hhit⟩⟩
      simpa only [budget, lineEffectiveHittingBudget, ite_eq_left hm] using hlen
    · refine ⟨[], List.nil_sublist _, (lineFiniteHitValid_iff T queries block d budget []).2 ⟨by simp, ?_⟩⟩
      intro q _ hq
      have hlen := List.length_filter_le (T q) block
      exact (hm (hq.trans (hlen.trans_eq hsize))).elim
  obtain ⟨hsub, hp⟩ := lineFiniteHitSelect_spec T z hex
  obtain ⟨hlen, hhit⟩ := (lineFiniteHitValid_iff T queries block d budget chosen).mp hp
  refine ⟨?_, hsub, hhit⟩
  have hcard := (List.toFinset_card_le chosen).trans hlen
  by_cases hm : d ≤ 2 ^ level
  · have hb := (lineHitting_round_budget (2 ^ level) d hd hm).2
    have hcard' : chosen.toFinset.card ≤ (2 ^ level / d + 1) * L := by
      simpa only [budget, lineEffectiveHittingBudget, ite_eq_left hm] using hcard
    calc
      _ ≤ d * ((2 ^ level / d + 1) * L) := Nat.mul_le_mul_left d hcard'
      _ = (d * (2 ^ level / d + 1)) * L := by rw [Nat.mul_assoc]
      _ ≤ (2 * 2 ^ level) * L := Nat.mul_le_mul_right L hb
      _ = _ := by ring
  · have hcard' : chosen.toFinset.card ≤ 0 := by
      simpa only [budget, lineEffectiveHittingBudget, ite_eq_right hm] using hcard
    have hzero : d * 0 ≤ 2 * L * 2 ^ level := by simp
    exact (Nat.mul_le_mul_left d hcard').trans hzero

/-- The computable completed-block procedure covers every frequent query.
Its distinct emissions have the same cardinality bound as the union of the
finite selectors on the stabilized source prefix. The time at which the
source stabilizes is used only in the proof. -/
theorem lineEffectiveHitting_covering_set (T : BitString → BitString → Bool)
    (source : BitString × ℕ → List BitString) (queries : BitString → List BitString)
    (K ell L : BitString → ℕ) (a : BitString) (stableTime : ℕ)
    (hprefix : ∀ t, List.IsPrefix (source (a, t)) (source (a, stableTime)))
    (hN : (source (a, stableTime)).length ≤ 2 ^ (K a)) (hell : ell a ≤ K a)
    (hQueries : (queries a).length < 2 ^ (L a)) :
    ∃ S : Finset BitString,
      (∀ w, w ∈ S ↔ lineEffectiveEmits (lineEffectiveHittingEmit T source queries K ell L) a w) ∧
      S.card ≤ 2 * L a * (K a + 1) ^ 2 * 2 ^ (K a - ell a) ∧
      (∀ w ∈ S, w ∈ source (a, stableTime)) ∧
      ∀ q ∈ queries a, 2 ^ (ell a) ≤ ((source (a, stableTime)).filter (T q)).length →
        ∃ w ∈ S, T q w = true := by
  let buf := source (a, stableTime)
  let d := lineEffectiveHittingThreshold (K a) (ell a)
  let selected (h j : ℕ) := lineFiniteHitSelect T ((queries a, lineCompletedDyadicBlock buf h j),
    (d, lineEffectiveHittingBudget d (L a) h))
  let chosen (h j : ℕ) := (selected h j).toFinset
  let S := (Finset.range (K a + 1)).biUnion (fun h => (Finset.range (buf.length / 2 ^ h)).biUnion (chosen h))
  have hd : 0 < d := Nat.succ_pos _
  have hthreshold : (K a + 1) * (d - 1) < 2 ^ (ell a) ∧ 2 ^ (ell a) ≤ (K a + 1) * d :=
    lineHitting_threshold_bounds _ _ (pow_pos (by decide) _)
  have hIndex (h j : ℕ) : j < buf.length / 2 ^ h ↔ (j + 1) * 2 ^ h ≤ buf.length :=
    (Nat.succ_le_iff).symm.trans (Nat.le_div_iff_mul_le (pow_pos (by decide) _))
  have hStage (t h j : ℕ) :
      lineEffectiveHittingEmit T source queries K ell L (a, Nat.pair t (Nat.pair h j)) =
        lineFiniteHitSelect T ((queries a, lineCompletedDyadicBlock (source (a, t)) h j),
          (d, lineEffectiveHittingBudget d (L a) h)) := by
    rw [lineEffectiveHittingEmit, lineFiniteHitStageInput_spec]
  have hInS (w : BitString) : w ∈ S ↔ ∃ h ≤ K a, ∃ j < buf.length / 2 ^ h, w ∈ selected h j := by
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, chosen, List.mem_toFinset]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨h, _, j, _, hw⟩ := (hInS w).mp hw
      exact ⟨Nat.pair stableTime (Nat.pair h j), by rw [hStage]; exact hw⟩
    · rintro ⟨stage, hw⟩
      let t := stage.unpair.1
      let h := stage.unpair.2.unpair.1
      let j := stage.unpair.2.unpair.2
      have hcode : Nat.pair t (Nat.pair h j) = stage := by
        dsimp only [t, h, j]
        rw [Nat.pair_unpair, Nat.pair_unpair]
      rw [← hcode, hStage] at hw
      have hComplete : (j + 1) * 2 ^ h ≤ (source (a, t)).length := by
        by_contra hmiss
        rw [lineCompletedDyadicBlock, ite_eq_right hmiss, lineFiniteHitSelect_nil_block] at hw
        exact List.not_mem_nil hw
      have hLength : (source (a, t)).length ≤ buf.length := by
        obtain ⟨tail, ht⟩ := hprefix t
        change (source (a, t)).length ≤ (source (a, stableTime)).length
        rw [← ht, List.length_append]
        exact Nat.le_add_right _ _
      have hComplete' := hComplete.trans hLength
      have hPow : 2 ^ h ≤ 2 ^ (K a) := by
        calc
          2 ^ h = 1 * 2 ^ h := (one_mul _).symm
          _ ≤ (j + 1) * 2 ^ h := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
          _ ≤ buf.length := hComplete'
          _ ≤ _ := hN
      have hLevel := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).le_iff_le.mp hPow
      rw [lineCompletedDyadicBlock_prefix (hprefix t) h j hComplete] at hw
      exact (hInS w).mpr ⟨h, hLevel, j, (hIndex h j).mpr hComplete', hw⟩
  · apply lineHitting_unweight_card_bound (K a) (ell a) buf.length d (L a) S.card hell hN hthreshold.2
    apply lineHitting_completed_blocks_card buf.length (K a) d (L a) chosen
    intro h _ j hj
    exact (lineEffectiveHittingBlock_spec T (queries a) (lineCompletedDyadicBlock buf h j) d (L a) h hd
      hQueries (lineCompletedDyadicBlock_length buf h j ((hIndex h j).mp hj))).1
  · intro w hw
    obtain ⟨h, _, j, hj, hw⟩ := (hInS w).mp hw
    have hj' := (hIndex h j).mp hj
    have hsub := (lineEffectiveHittingBlock_spec T (queries a) (lineCompletedDyadicBlock buf h j)
      d (L a) h hd hQueries (lineCompletedDyadicBlock_length buf h j hj')).2.1
    have hmem := hsub.subset hw
    rw [lineCompletedDyadicBlock, ite_eq_left hj'] at hmem
    change w ∈ buf
    rw [← List.take_append_drop (j * 2 ^ h) buf]
    apply List.mem_append_right
    rw [← List.take_append_drop (2 ^ h) (buf.drop (j * 2 ^ h))]
    exact List.mem_append_left _ hmem
  · intro q hq hfreq
    obtain ⟨h, hh, j, hj, hlocal⟩ := lineHitting_dense_completed_block (T q) (K a) d buf hN
      (hthreshold.1.trans_le hfreq)
    have hlocal' : d ≤ ((lineCompletedDyadicBlock buf h j).filter (T q)).length := by
      simpa only [lineCompletedDyadicBlock, ite_eq_left hj] using hlocal
    obtain ⟨w, hw, hhit⟩ := (lineEffectiveHittingBlock_spec T (queries a)
      (lineCompletedDyadicBlock buf h j) d (L a) h hd hQueries
      (lineCompletedDyadicBlock_length buf h j hj)).2.2 q hq hlocal'
    exact ⟨w, (hInS w).mpr ⟨h, hh, j, (hIndex h j).mpr hj, hw⟩, hhit⟩

end Kolmogorov.PointToSet
