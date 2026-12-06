/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverScheduledLower
import EffectiveDimension.Optimal.CHNonoptimalSetDimension
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering binary donors from splice prefixes

A schedule oracle computes the block endpoints, permitting finite decoding
of donors with one literal bit per copied coordinate. The extraction
comparison is made relative to the same joined oracle on both sides.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 and 19.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability BigOperators

private noncomputable def coverBlockTest (s : ℝ) (k n : ℕ) : Bool := by
  classical
  exact decide
    (stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n)

private noncomputable def coverBlockWithin (s : ℝ) (k n : ℕ) : Bool :=
  Nat.rec false (fun i b => b || coverBlockTest s k i) n

private noncomputable def coverBlockBit (s : ℝ) (k : ℕ) : Bool :=
  coverBlockWithin s k (k + 1)

private theorem coverBlockWithin_iff (s : ℝ) (k n : ℕ) :
    coverBlockWithin s k n = true ↔
      ∃ i : ℕ, i < n ∧
        stullBlockStart s i ≤ k ∧ k < stullBlockEnd s i := by
  induction n with
  | zero =>
      simp [coverBlockWithin]
  | succ n ih =>
      constructor
      · intro h
        change
          (coverBlockWithin s k n || coverBlockTest s k n) = true at h
        rw [Bool.or_eq_true] at h
        rcases h with hprev | hcurr
        · obtain ⟨i, hi, hleft, hright⟩ := ih.mp hprev
          exact ⟨i, by omega, hleft, hright⟩
        · have hnow :
              stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n := by
            simpa only [coverBlockTest, decide_eq_true_eq] using hcurr
          exact ⟨n, by omega, hnow.1, hnow.2⟩
      · rintro ⟨i, hi, hleft, hright⟩
        change (coverBlockWithin s k n || coverBlockTest s k n) = true
        rw [Bool.or_eq_true]
        by_cases hin : i < n
        · exact Or.inl (ih.mpr ⟨i, hin, hleft, hright⟩)
        · have heq : i = n := by omega
          subst i
          right
          simp [coverBlockTest, hleft, hright]

private theorem coverBlockBit_iff
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) (k : ℕ) :
    coverBlockBit s k = true ↔
      ∃ n : ℕ, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n := by
  rw [coverBlockBit, coverBlockWithin_iff]
  constructor
  · rintro ⟨n, _, hleft, hright⟩
    exact ⟨n, hleft, hright⟩
  · rintro ⟨n, hleft, hright⟩
    have hn : n < k + 1 := by
      have hindex := stullBlockStart_index_le hs hsone n
      omega
    exact ⟨n, hn, hleft, hright⟩

private theorem coverBlockCount_succ
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) (r : ℕ) :
    coverBlockCount s (r + 1) =
      coverBlockCount s r +
        if coverBlockBit s r = true then 1 else 0 := by
  classical
  by_cases h :
      ∃ n : ℕ, stullBlockStart s n ≤ r ∧ r < stullBlockEnd s n
  · have hb : coverBlockBit s r = true :=
      (coverBlockBit_iff hs hsone r).2 h
    unfold coverBlockCount
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [ite_eq_left h, ite_eq_left hb]
    have hnot : r ∉ (Finset.range r).filter
        (fun k => ∃ n : ℕ, stullBlockStart s n ≤ k ∧
          k < stullBlockEnd s n) := by
      simp
    simp [hnot]
  · have hb : coverBlockBit s r ≠ true := by
      intro ht
      exact h ((coverBlockBit_iff hs hsone r).1 ht)
    unfold coverBlockCount
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [ite_eq_right h, ite_eq_right hb]
    simp

private theorem coverBlockCount_mono
    (s : ℝ) {a b : ℕ} (hab : a ≤ b) :
    coverBlockCount s a ≤ coverBlockCount s b := by
  classical
  unfold coverBlockCount
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨hka, hblk⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hka).trans_le hab), hblk⟩

private theorem coverBlockTest_computableIn
    (s : ℝ) (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S}
      (fun z : ℕ × ℕ => coverBlockTest s z.1 z.2) := by
  have hindex : Computable (fun z : ℕ × ℕ => z.2) := Primrec.snd.to_comp
  have hposition : Computable (fun z : ℕ × ℕ => z.1) := Primrec.fst.to_comp
  have hends := hS.comp hindex.computableIn
  have hstart := (Primrec.fst.to_comp.computableIn).comp hends
  have hend := (Primrec.snd.to_comp.computableIn).comp hends
  have hleft := (Primrec.nat_le.decide.to_comp.computableIn₂ (O := {charOracle S})).comp
      hstart hposition.computableIn
  have hright := (Primrec.nat_lt.decide.to_comp.computableIn₂ (O := {charOracle S})).comp
      hposition.computableIn hend
  have h := (Primrec.and.to_comp.computableIn₂).comp hleft hright
  exact h.of_eq fun z => by
    simp [coverBlockTest]

private theorem coverBlockWithin_computableIn
    (s : ℝ) (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S}
      (fun z : ℕ × ℕ => coverBlockWithin s z.1 z.2) := by
  have htest := coverBlockTest_computableIn s S hS
  have harg : Computable
      (fun z : (ℕ × ℕ) × (ℕ × Bool) => (z.1.1, z.2.1)) :=
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).to_comp
  have ht := htest.comp (harg.computableIn (O := {charOracle S}))
  have hprior : Computable
      (fun z : (ℕ × ℕ) × (ℕ × Bool) => z.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hstep :=
    (Primrec.or.to_comp.computableIn₂ (O := {charOracle S})).comp
      (hprior.computableIn (O := {charOracle S})) ht
  have hlenFn :=
    (Primrec.snd.to_comp : Computable (@Prod.snd ℕ ℕ))
  have hbaseFn :=
    (Computable.const false :
      Computable (fun _ : ℕ × ℕ => false))
  have h := ComputableIn.nat_rec (O := {charOracle S})
    (hlenFn.computableIn (O := {charOracle S}))
    (hbaseFn.computableIn (O := {charOracle S})) hstep.to₂
  exact h.of_eq fun z => rfl

private theorem coverBlockBit_computableIn
    (s : ℝ) (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S} (coverBlockBit s) := by
  have hin : Computable (fun k : ℕ => (k, k + 1)) := (Primrec.pair Primrec.id Primrec.succ).to_comp
  have h := (coverBlockWithin_computableIn s S hS).comp hin.computableIn
  exact h.of_eq fun k => rfl

private theorem coverBlockCount_computableIn
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S} (coverBlockCount s) := by
  have hbit := coverBlockBit_computableIn s S hS
  have hindex : Computable
      (fun z : ℕ × (ℕ × ℕ) => z.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hprior : Computable
      (fun z : ℕ × (ℕ × ℕ) => z.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hinc : Computable (fun b : Bool =>
      if b then (1 : ℕ) else 0) :=
    (Primrec.dom_bool _).to_comp
  have hbit' := hbit.comp hindex.computableIn
  have hdelta := hinc.computableIn.comp hbit'
  have hstep := (Primrec.nat_add.to_comp.computableIn₂).comp
      hprior.computableIn hdelta
  have h := ComputableIn.nat_rec
    (Primrec.id.to_comp : Computable (@id ℕ)).computableIn
    (Computable.const (0 : ℕ)).computableIn hstep.to₂
  exact h.of_eq fun r => by
    change Nat.rec (0 : ℕ)
      (fun i m => m + (if coverBlockBit s i = true then 1 else 0)) r = coverBlockCount s r
    induction r with
    | zero => rfl
    | succ r ih =>
        change Nat.rec (0 : ℕ)
          (fun i m => m + (if coverBlockBit s i = true then 1 else 0)) r +
          (if coverBlockBit s r = true then 1 else 0) =
          coverBlockCount s (r + 1)
        rw [ih, coverBlockCount_succ hs hsone]

private noncomputable def coverLiteral
    (s : ℝ) (own : ℕ → Bool) : ℕ → BitString
  | 0 => []
  | r + 1 =>
      if coverBlockBit s r = true then
        coverLiteral s own r ++ [own r]
      else coverLiteral s own r

private theorem coverLiteral_length
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own : ℕ → Bool) (r : ℕ) :
    (coverLiteral s own r).length = coverBlockCount s r := by
  induction r with
  | zero => simp [coverLiteral, coverBlockCount]
  | succ r ih =>
      rw [coverBlockCount_succ hs hsone, coverLiteral]
      split_ifs <;> simp [*]

private theorem coverLiteral_getD
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own : ℕ → Bool) (r k : ℕ)
    (hk : k < r) (hb : coverBlockBit s k = true) :
    (coverLiteral s own r).getD (coverBlockCount s k) false = own k := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases heq : k = r
      · subst k
        have hlen := coverLiteral_length hs hsone own r
        simp [coverLiteral, hb, ← hlen, List.getD_eq_getElem?_getD]
      · have hkr : k < r := by omega
        have hindex :
            coverBlockCount s k < (coverLiteral s own r).length := by
          rw [coverLiteral_length hs hsone]
          have hstep : coverBlockCount s (k + 1) =
              coverBlockCount s k + 1 := by
            simpa [hb] using coverBlockCount_succ hs hsone k
          have hmono :=
            coverBlockCount_mono s (by omega : k + 1 ≤ r)
          omega
        have hrec := ih hkr
        by_cases hr : coverBlockBit s r = true
        · rw [coverLiteral, ite_eq_left hr,
            List.getD_append _ _ _ _ hindex]
          exact hrec
        · simpa [coverLiteral, hr] using hrec

private theorem coverBinaryPrefix_getD
    (w : ℕ → Bool) (r k : ℕ) (hk : k < r) :
    (binaryPrefix w r).getD k false = w k := by
  simp [binaryPrefix, List.getD_eq_getElem?_getD, hk]

private noncomputable def coverDecodeDigit
    (s : ℝ) (p u : BitString) (k : ℕ) : Bool :=
  if coverBlockBit s k = true then
    u.getD (coverBlockCount s k) false
  else p.getD k false

private noncomputable def coverDecodePrefix
    (s : ℝ) (p u : BitString) : ℕ → BitString
  | 0 => []
  | k + 1 =>
      coverDecodePrefix s p u k ++ [coverDecodeDigit s p u k]

private noncomputable def coverDecodeWords
    (s : ℝ) (xs : List BitString) : BitString :=
  coverDecodePrefix s (xs.getD 0 []) (xs.getD 1 [])
    (xs.getD 0 []).length

private theorem coverDecodePrefix_eq_map
    (s : ℝ) (p u : BitString) (r : ℕ) :
    coverDecodePrefix s p u r = (List.range r).map (coverDecodeDigit s p u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [coverDecodePrefix, ih, List.range_succ, List.map_append]
      rfl

private theorem coverDecodeWords_correct
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool) (r : ℕ) :
    coverDecodeWords s
      [binaryPrefix (coverSplice s own T) r, coverLiteral s own r] =
      binaryPrefix own r := by
  change coverDecodePrefix s
    (binaryPrefix (coverSplice s own T) r) (coverLiteral s own r)
    (binaryPrefix (coverSplice s own T) r).length = binaryPrefix own r
  rw [binaryPrefix_length, coverDecodePrefix_eq_map]
  unfold binaryPrefix
  apply List.map_congr_left
  intro k hk
  have hkr : k < r := List.mem_range.mp hk
  by_cases hb : coverBlockBit s k = true
  · simp only [coverDecodeDigit, ite_eq_left hb]
    exact coverLiteral_getD hs hsone own r k hkr hb
  · have houtside : ¬ ∃ n : ℕ, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n := by
      intro h
      exact hb ((coverBlockBit_iff hs hsone k).2 h)
    have hoff := coverSplice_off_block s own T k houtside
    simp only [coverDecodeDigit, ite_eq_right hb]
    exact (coverBinaryPrefix_getD (coverSplice s own T) r k hkr).trans hoff

private theorem coverDecodeDigit_computableIn
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S}
      (fun z : (BitString × BitString) × ℕ =>
        coverDecodeDigit s z.1.1 z.1.2 z.2) := by
  have hbit := coverBlockBit_computableIn s S hS
  have hcount := coverBlockCount_computableIn hs hsone S hS
  have hindex : Computable
      (fun z : (BitString × BitString) × ℕ => z.2) :=
    Primrec.snd.to_comp
  have hleft : Computable
      (fun z : (BitString × BitString) × ℕ => z.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have hright : Computable
      (fun z : (BitString × BitString) × ℕ => z.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have hflag :=
    hbit.comp (hindex.computableIn (O := {charOracle S}))
  have hslot :=
    hcount.comp (hindex.computableIn (O := {charOracle S}))
  have hfromOwn :=
    ((Primrec.list_getD false).to_comp.computableIn₂
      (O := {charOracle S})).comp
        (hright.computableIn (O := {charOracle S})) hslot
  have hfromSplice :=
    ((Primrec.list_getD false).to_comp.computableIn₂
      (O := {charOracle S})).comp
        (hleft.computableIn (O := {charOracle S}))
        (hindex.computableIn (O := {charOracle S}))
  have hpart : PartrecIn {charOracle S}
      (fun z : (BitString × BitString) × ℕ =>
        cond (coverBlockBit s z.2)
          (Part.some (z.1.2.getD (coverBlockCount s z.2) false))
          (Part.some (z.1.1.getD z.2 false))) :=
    PartrecIn.cond hflag hfromOwn.partrecIn hfromSplice.partrecIn
  apply PartrecIn.of_eq_tot hpart
  intro z
  cases h : coverBlockBit s z.2 <;> simp [coverDecodeDigit, h]

private theorem coverDecodeWords_computableIn
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (S : Set ℕ) (hS : ScheduleComputes s S) :
    ComputableIn {charOracle S} (coverDecodeWords s) := by
  have hdigit := coverDecodeDigit_computableIn hs hsone S hS
  have harg : Computable
      (fun z : ((BitString × BitString) × ℕ) × (ℕ × BitString) =>
        (z.1.1, z.2.1)) :=
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).to_comp
  have hread := hdigit.comp
    (harg.computableIn (O := {charOracle S}))
  have hvalue : Computable
      (fun z : ((BitString × BitString) × ℕ) × (ℕ × BitString) =>
        z.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hsingleton : Computable (fun b : Bool => [b]) :=
    (Primrec.list_cons.comp Primrec.id
      (Primrec.const ([] : BitString))).to_comp
  have htail :=
    (hsingleton.computableIn (O := {charOracle S})).comp hread
  have hstep :=
    (Primrec.list_append.to_comp.computableIn₂
      (O := {charOracle S})).comp
        (hvalue.computableIn (O := {charOracle S})) htail
  have hlenFn :=
    (Primrec.snd.to_comp :
      Computable (@Prod.snd (BitString × BitString) ℕ))
  have hbaseFn :=
    (Computable.const ([] : BitString) :
      Computable (fun _ : (BitString × BitString) × ℕ =>
        ([] : BitString)))
  have hrec := ComputableIn.nat_rec (O := {charOracle S})
    (hlenFn.computableIn (O := {charOracle S}))
    (hbaseFn.computableIn (O := {charOracle S})) hstep.to₂
  have hfirst : Computable
      (fun xs : List BitString => xs.getD 0 []) :=
    ((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 0)).to_comp
  have hsecond : Computable
      (fun xs : List BitString => xs.getD 1 []) :=
    ((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 1)).to_comp
  have hlen := Primrec.list_length.to_comp.comp hfirst
  have hin := (hfirst.pair hsecond).pair hlen
  have h := hrec.comp (hin.computableIn (O := {charOracle S}))
  exact h.of_eq fun xs => by
    have hrec_eq : ∀ n : ℕ,
        Nat.rec ([] : BitString)
          (fun k out => out ++
            [coverDecodeDigit s (xs.getD 0 []) (xs.getD 1 []) k]) n =
          coverDecodePrefix s (xs.getD 0 []) (xs.getD 1 []) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          show (Nat.rec ([] : BitString)
            (fun k out => out ++
              [coverDecodeDigit s (xs.getD 0 []) (xs.getD 1 []) k]) n) ++
              [coverDecodeDigit s (xs.getD 0 []) (xs.getD 1 []) n] =
            coverDecodePrefix s (xs.getD 0 []) (xs.getD 1 []) (n + 1)
          rw [ih]
          rfl
    simpa [coverDecodeWords] using hrec_eq (xs.getD 0 []).length

/-- A splice can be decoded relative to the schedule oracle from its visible prefix and the literal overwritten bits, with one cost constant independent of precision. Stull, Lemma 19. The oracle on both sides is the joined oracle. -/
def ScheduledSpliceExtraction (s : ℝ) (S : Set ℕ) : Prop := ∀ (A : Set ℕ) (own T : ℕ → Bool), ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, (oracleComplexity (oracleJoin A S) (binaryPrefix own r) : ℝ) ≤ (oracleComplexity (oracleJoin A S)
          (binaryPrefix (coverSplice s own T) r) : ℝ) +
        (coverBlockCount s r : ℝ) +
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C

/-- Relative to an oracle computing the block schedule, the donor prefix is describable by the splice prefix and one literal bit per overwritten coordinate, with logarithmic overhead. Stull, Lemma 19, binary prefix reconstruction. -/
theorem coverSpliceExtraction_scheduled {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (S : Set ℕ) (hS : ScheduleComputes s S) :
    ScheduledSpliceExtraction s S := by
  intro A own T
  let J : Set ℕ := oracleJoin A S
  have hSJ : charOracle S ≤ᵀ charOracle J := by
    exact oracle_joins_right A S
  have hdecode : ComputableIn {charOracle J} (coverDecodeWords s) := by
    exact RecursiveIn.subst
      (coverDecodeWords_computableIn hs hsone S hS)
      (by simpa only [Set.mem_singleton_iff, forall_eq] using hSJ)
  obtain ⟨cCompose, hCompose⟩ := oracle_tuple_bounds_composition J 2
      (fun xs => Part.some (coverDecodeWords s xs))
      hdecode.partrecIn
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log J
  let C : ℝ := 3 + |cLiteral| + (cCompose : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro r
  have hcorrect := coverDecodeWords_correct hs hsone own T r
  have hcomp := hCompose
    [binaryPrefix (coverSplice s own T) r, coverLiteral s own r]
    (coverDecodeWords s
      [binaryPrefix (coverSplice s own T) r, coverLiteral s own r])
    (by simp) (Part.mem_some _)
  rw [hcorrect] at hcomp
  have hnat : oracleComplexity J (binaryPrefix own r) ≤ oracleComplexity J (binaryPrefix (coverSplice s own T) r) + oracleComplexity J (coverLiteral s own r) + cCompose := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using hcomp
  have hreal : (oracleComplexity J (binaryPrefix own r) : ℝ) ≤ (oracleComplexity J (binaryPrefix (coverSplice s own T) r) : ℝ) + (oracleComplexity J (coverLiteral s own r) : ℝ) + (cCompose : ℝ) := by exact_mod_cast hnat
  have hliteral := hLiteral (coverLiteral s own r)
  rw [coverLiteral_length hs hsone] at hliteral
  have hlen := coverBlockCount_le s r
  have hlog : Real.logb 2 ((coverBlockCount s r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (by omega : coverBlockCount s r + 1 ≤ r + 2)
  have hnonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have h2log :
      2 * Real.logb 2 ((coverBlockCount s r : ℝ) + 1) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlog (by norm_num)
  have hcap :
      (oracleComplexity J (binaryPrefix own r) : ℝ) ≤
        (oracleComplexity J
          (binaryPrefix (coverSplice s own T) r) : ℝ) +
        (coverBlockCount s r : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) +
        cLiteral + (cCompose : ℝ) := by
    linarith only [hreal, hliteral, h2log]
  have hcNat : (0 : ℝ) ≤ (cCompose : ℝ) := Nat.cast_nonneg _
  have hbudget :
      0 ≤ (|cLiteral| + (cCompose : ℝ)) *
        Real.logb 2 ((r : ℝ) + 2) :=
    mul_nonneg (by positivity) hnonneg
  have htail :
      2 * Real.logb 2 ((r : ℝ) + 2) +
          cLiteral + (cCompose : ℝ) ≤
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C := by
    dsimp only [C]
    nlinarith only [hbudget, hnonneg, hcNat,
      abs_nonneg cLiteral, le_abs_self cLiteral]
  linarith only [hcap, htail]

end Kolmogorov.PointToSet
