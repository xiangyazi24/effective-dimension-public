/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.EqualRatioDecoder
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.TakeDrop
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Relative computation of rational nearby-word decoding

The finite rational candidate family for an equal-ratio affine
system is computable relative to a computable rational hub.
Its rank selection is a partial oracle computation on three
self-delimiting natural-number strings.

Lutz–Mayordomo (2008), Theorem 4.6, effective self-similar
coding and the information bound.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability BigOperators

/-- Boolean selection preserves relative computability.
Lutz–Mayordomo (2008), Section 3, finite effective operations. -/
private theorem equalRatioRelativeCond
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β}
    (hc : ComputableIn O c)
    (hf : ComputableIn O f)
    (hg : ComputableIn O g) :
    ComputableIn O (fun a => cond (c a) (f a) (g a)) := by
  have hpart : PartrecIn O
      (fun a : α =>
        cond (c a) (Part.some (f a)) (Part.some (g a))) :=
    PartrecIn.cond hc hf.partrecIn hg.partrecIn
  refine PartrecIn.of_eq_tot hpart ?_
  intro a
  cases h : c a <;> simp

/-- Filtering a relatively computable finite list by a relatively
computable Boolean test is relatively computable.
Lutz–Mayordomo (2008), Section 3, effective finite search. -/
private theorem equalRatioRelativeFilter
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    (l : α → List β) (hl : ComputableIn O l)
    (test : α → β → Bool) (htest : ComputableIn₂ O test) :
    ComputableIn O (fun a : α => (l a).filter (test a)) := by
  let P := α × (ℕ × List β)
  let letter : P → β :=
    fun z => (l z.1).getD z.2.1 default
  have hletter : ComputableIn O letter := by
    have hlist : ComputableIn O (fun z : P => l z.1) :=
      hl.comp ComputableIn.fst
    have hindex : ComputableIn O (fun z : P => z.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    exact (Primrec.list_getD (default : β)).to_comp.computableIn₂.comp
      hlist hindex
  let accept : P → Bool := fun z => test z.1 (letter z)
  have haccept : ComputableIn O accept :=
    htest.comp ComputableIn.fst hletter
  let accumulator : P → List β := fun z => z.2.2
  have haccumulator : ComputableIn O accumulator :=
    ComputableIn.snd.comp ComputableIn.snd
  let appended : P → List β :=
    fun z => accumulator z ++ [letter z]
  have happended : ComputableIn O appended :=
    Computable.list_concat.computableIn₂.comp haccumulator hletter
  let step : α → (ℕ × List β) → List β :=
    fun a z =>
      cond (test a ((l a).getD z.1 default))
        (z.2 ++ [(l a).getD z.1 default]) z.2
  have hstep : ComputableIn₂ O step := by
    have hselect : ComputableIn O
        (fun z : P => cond (accept z) (appended z) (accumulator z)) :=
      equalRatioRelativeCond haccept happended haccumulator
    exact (hselect.of_eq (fun _ => rfl)).to₂
  have hlength : ComputableIn O (fun a : α => (l a).length) :=
    Computable.list_length.computableIn.comp hl
  let evaluate : α → List β := fun a =>
    Nat.rec (motive := fun _ => List β) []
      (fun j v => step a (j, v)) (l a).length
  have hevaluate : ComputableIn O evaluate :=
    ComputableIn.nat_rec hlength (ComputableIn.const ([] : List β)) hstep
  have htake (a : α) (t : ℕ) (ht : t ≤ (l a).length) :
      Nat.rec (motive := fun _ => List β) []
        (fun j v => step a (j, v)) t =
      ((l a).take t).filter (test a) := by
    induction t with
    | zero => rfl
    | succ t ih =>
        have hlt : t < (l a).length := by omega
        have hcat := List.take_concat_get' (l a) t hlt
        change
          step a (t,
            Nat.rec (motive := fun _ => List β) []
              (fun j v => step a (j, v)) t) =
          ((l a).take (t + 1)).filter (test a)
        rw [← hcat, List.filter_append, ← ih hlt.le]
        dsimp only [step]
        rw [List.getD_eq_getElem (l a) (default : β) hlt]
        cases h : test a (l a)[t] <;> simp [h]
  refine hevaluate.of_eq ?_
  intro a
  have hh := htake a (l a).length le_rfl
  simpa only [evaluate, List.take_length] using hh

/-- A fixed finite rational sum of uniformly computable terms is
computable. Lutz–Mayordomo (2008), Section 3, rational arithmetic. -/
private theorem equalRatioFiniteRationalSum_computable
    {α : Type*} [Primcodable α] (n : ℕ)
    (f : Fin n → α → ℚ) (hf : ∀ j, Computable (f j)) :
    Computable (fun a : α => ∑ j : Fin n, f j a) := by
  have hlist (l : List (Fin n)) :
      Computable (fun a : α => (l.map (fun j => f j a)).sum) := by
    induction l with
    | nil =>
        simpa only [List.map_nil, List.sum_nil] using
          (Computable.const (0 : ℚ) :
            Computable (fun _ : α => (0 : ℚ)))
    | cons j l ih =>
        have hadd : Computable (fun a : α =>
            f j a + (l.map (fun i => f i a)).sum) :=
          computable₂_ratAdd.comp (hf j) ih
        simpa only [List.map_cons, List.sum_cons] using hadd
  have hsum := hlist (List.finRange n)
  exact hsum.of_eq
    (fun a => (Fin.sum_univ_def (fun j : Fin n => f j a)).symm)

/-- Rational squared Euclidean distance on two finite rational
vectors is computable. Lutz–Mayordomo (2008), Theorem 4.6,
rational candidate testing. -/
private theorem equalRatioSquaredDistance_computable (n : ℕ) :
    Computable (fun z : (Fin n → ℚ) × (Fin n → ℚ) =>
      equalRatioSquaredDistance z.1 z.2) := by
  let P := (Fin n → ℚ) × (Fin n → ℚ)
  have happly : Computable₂
      (fun (v : Fin n → ℚ) (j : Fin n) => v j) :=
    Computable.fin_app
  have hfirst (j : Fin n) :
      Computable (fun z : P => z.1 j) := by
    have h := happly.comp (Computable.fst (α := Fin n → ℚ) (β := Fin n → ℚ))
      (Computable.const j)
    exact h.of_eq fun _ => rfl
  have hsecond (j : Fin n) :
      Computable (fun z : P => z.2 j) := by
    have h := happly.comp (Computable.snd (α := Fin n → ℚ) (β := Fin n → ℚ))
      (Computable.const j)
    exact h.of_eq fun _ => rfl
  have hterm (j : Fin n) :
      Computable (fun z : P => (z.1 j - z.2 j) ^ 2) := by
    have hsub := computable₂_ratSub.comp (hfirst j) (hsecond j)
    have hmul := computable₂_ratMul.comp hsub hsub
    exact hmul.of_eq (fun _ => by ring)
  have hsum := equalRatioFiniteRationalSum_computable n
      (fun j (z : P) => (z.1 j - z.2 j) ^ 2) hterm
  exact hsum.of_eq (fun _ => by simp [equalRatioSquaredDistance])

/-- Natural powers of rational numbers are computable with a
variable rational base and exponent.
Lutz–Mayordomo (2008), Section 3, effective rational arithmetic. -/
private theorem equalRatioRationalPow_computable :
    Computable (fun z : ℚ × ℕ => z.1 ^ z.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ :=
    fun z q => q.2 * z.1
  have hstep : Computable
      (fun z : (ℚ × ℕ) × (ℕ × ℚ) => step z.1 z.2) :=
    computable₂_ratMul.comp
      (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec := Computable.nat_rec (h := step)
    Computable.snd (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun z => by
    induction z.2 with
    | zero => simp
    | succ m ih => simp only [step, ih, pow_succ, mul_comm]

/-- The rational squared-distance decision for a candidate word
is computable relative to a computable rational hub.
Lutz–Mayordomo (2008), Theorem 4.6, nearby cylinders. -/
private theorem equalRatioNearbyRationalTest_computable
    {n k : ℕ} (A : Set ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle A} hub) :
    ComputableIn₂ {charOracle A}
      (fun (z : ℕ × (Fin n → ℚ)) (w : List (Fin k)) =>
        decide (equalRatioSquaredDistance z.2 (hub w) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
  let Q := Fin n → ℚ
  let Z := (ℕ × Q) × List (Fin k)
  let powerArguments : Z → ℚ × ℕ :=
    fun z => (((2 : ℚ)⁻¹), z.1.1)
  have hprecision : Computable (fun z : Z => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hpowerArguments : Computable powerArguments :=
    (Computable.const ((2 : ℚ)⁻¹)).pair hprecision
  have hpower : Computable
      (fun z : Z => ((2 : ℚ)⁻¹) ^ z.1.1) :=
    (equalRatioRationalPow_computable.comp hpowerArguments).of_eq
      (fun _ => rfl)
  have hdouble : Computable
      (fun z : Z => (2 : ℚ) * ((2 : ℚ)⁻¹ ^ z.1.1)) :=
    computable₂_ratMul.comp (Computable.const (2 : ℚ)) hpower
  have hbound : Computable
      (fun z : Z => (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2) := by
    have hmul := computable₂_ratMul.comp hdouble hdouble
    exact hmul.of_eq (fun _ => by ring)
  have hcentre : ComputableIn {charOracle A}
      (fun z : Z => z.1.2) :=
    ComputableIn.snd.comp ComputableIn.fst
  have hhubValue : ComputableIn {charOracle A}
      (fun z : Z => hub z.2) :=
    hhub.comp ComputableIn.snd
  let distanceArguments : Z → Q × Q :=
    fun z => (z.1.2, hub z.2)
  have hdistanceArguments : ComputableIn {charOracle A}
      distanceArguments :=
    hcentre.pair hhubValue
  have hdistance : ComputableIn {charOracle A}
      (fun z : Z => equalRatioSquaredDistance z.1.2 (hub z.2)) :=
    ((equalRatioSquaredDistance_computable n).computableIn.comp
      hdistanceArguments).of_eq (fun _ => rfl)
  have hdecision : ComputableIn {charOracle A}
      (fun z : Z =>
        decide (equalRatioSquaredDistance z.1.2 (hub z.2) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2)) :=
    (ComputableReals.primrec_ratLe.decide.to_comp.computableIn₂.comp
      hdistance hbound.computableIn).of_eq (fun _ => rfl)
  exact hdecision.to₂

/-- The canonical finite enumeration of length-m words has no
repeated entries. Lutz–Mayordomo (2008), Section 3,
finite symbolic word enumeration. -/
private theorem equalRatioFiniteWordsList_nodup (k m : ℕ) :
    (equalRatioFiniteWordsList k m).Nodup := by
  induction m with
  | zero =>
      simp [equalRatioFiniteWordsList]
  | succ m ih =>
      change ((List.finRange k).flatMap
        (fun i => (equalRatioFiniteWordsList k m).map (List.cons i))).Nodup
      rw [List.nodup_flatMap]
      constructor
      · intro i _
        exact ih.map (fun a b h => (List.cons.inj h).2)
      · refine (List.nodup_finRange k).imp ?_
        intro i j hij w hw hv
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hw
        obtain ⟨v, _, hv'⟩ := List.mem_map.mp hv
        exact hij (List.cons.inj (hu.trans hv'.symm)).1

/-- The canonical nearby-word rational list is computable
relative to the rational hub, without evaluating the real
translation or orthogonal components of a similarity.
Lutz–Mayordomo (2008), Theorem 4.6, rational enumeration. -/
private theorem equalRatioNearbyRationalList_computable
    {n k : ℕ} (A : Set ℕ)
    (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle A} hub) :
    ComputableIn {charOracle A}
      (fun z : ℕ × (Fin n → ℚ) =>
        equalRatioNearbyRationalList S g hub z.1 z.2) := by
  let P := ℕ × (Fin n → ℚ)
  let words : P → List (List (Fin k)) :=
    fun z => equalRatioFiniteWordsList k
      (equalRatioScale S g.D g.D_ge_one z.1)
  have hscale : ComputableIn {charOracle A}
      (fun z : P => equalRatioScale S g.D g.D_ge_one z.1) :=
    (equalRatioScale_computable S g.D g.D_ge_one).computableIn.comp
      ComputableIn.fst
  have hwords : ComputableIn {charOracle A} words :=
    ((equalRatioFiniteWordsList_computable k).computableIn.comp
      hscale).of_eq (fun _ => rfl)
  let test : P → List (Fin k) → Bool :=
    fun z w => decide (equalRatioSquaredDistance z.2 (hub w) ≤
      (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)
  have htest : ComputableIn₂ {charOracle A} test :=
    equalRatioNearbyRationalTest_computable A hub hhub
  have hfilter : ComputableIn {charOracle A}
      (fun z : P => (words z).filter (test z)) :=
    equalRatioRelativeFilter words hwords test htest
  refine hfilter.of_eq ?_
  intro z
  have hnodup : (words z).Nodup :=
    equalRatioFiniteWordsList_nodup k
      (equalRatioScale S g.D g.D_ge_one z.1)
  have hfiltered : ((words z).filter (test z)).Nodup :=
    hnodup.filter _
  change (words z).filter (test z) =
    ((words z).filter (test z)).dedup
  exact hfiltered.dedup.symm

/-- The fixed-width word encoding on a finite alphabet is
computable. Lutz–Mayordomo (2008), Section 3, symbolic coding. -/
private theorem equalRatioWordBits_computable (k : ℕ) :
    Computable (wordBits (Fin k)) := by
  let table : List BitString :=
    List.ofFn (fun a : Fin k => alphabetCode (Fin k) a)
  have hlookup : Primrec
      (fun a : Fin k => table.getD a.val ([] : BitString)) :=
    (Primrec.list_getD ([] : BitString)).comp
      (Primrec.const table) Primrec.fin_val
  have hletter : Primrec (alphabetCode (Fin k)) := by
    apply hlookup.of_eq
    intro a
    have ha : a.val < table.length := by
      simpa only [table, List.length_ofFn] using a.isLt
    rw [List.getD_eq_getElem table ([] : BitString) ha]
    simp [table]
  have hmap : Primrec
      (fun w : List (Fin k) => w.map (alphabetCode (Fin k))) :=
    Primrec.list_map Primrec.id (hletter.comp Primrec.snd).to₂
  have hflatten : Primrec
      (fun w : List (Fin k) =>
        (w.map (alphabetCode (Fin k))).flatten) :=
    Primrec.list_flatten.comp hmap
  exact hflatten.to_comp.of_eq (fun _ => rfl)

/-- A computable rational hub produces an oracle partial
three-string rank decoder for the nearby-word family.
Lutz–Mayordomo (2008), Theorem 4.6, effective word recovery. -/
theorem equalRatioRankDecoderIn_of_computable_hub
    {n k : ℕ} (A : Set ℕ)
    (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle A} hub) :
    EqualRatioRankDecoderIn A S g hub := by
  let Q := Fin n → ℚ
  let Input := (ℕ × ℕ) × ℕ
  let decode : ℕ → Q := fun i =>
    (@Encodable.decode Q (@Primcodable.toEncodable _ _) i).getD 0
  have hdecode : Computable decode :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have hnearby : ComputableIn {charOracle A}
      (fun z : ℕ × Q =>
        equalRatioNearbyRationalList S g hub z.1 z.2) :=
    equalRatioNearbyRationalList_computable A S g hub hhub
  let arguments : Input → ℕ × Q :=
    fun z => (z.1.2, decode z.1.1)
  have harguments : Computable arguments := by
    have hr : Computable (fun z : Input => z.1.2) :=
      Computable.snd.comp Computable.fst
    have hi : Computable (fun z : Input => z.1.1) :=
      Computable.fst.comp Computable.fst
    exact hr.pair (hdecode.comp hi)
  let run : Input → Option (List (Fin k)) :=
    fun z =>
      (equalRatioNearbyRationalList S g hub
        (arguments z).1 (arguments z).2)[z.2]?
  have hrun : ComputableIn {charOracle A} run := by
    have hlist : ComputableIn {charOracle A}
        (fun z : Input =>
          equalRatioNearbyRationalList S g hub
            (arguments z).1 (arguments z).2) :=
      hnearby.comp harguments.computableIn
    have hindex : ComputableIn {charOracle A}
        (fun z : Input => z.2) :=
      ComputableIn.snd
    exact (Computable.list_getElem?.computableIn₂.comp
      hlist hindex).of_eq (fun _ => rfl)
  let parse : List BitString → Input :=
    fun xs =>
      ((decodeBits (xs.getD 0 []), decodeBits (xs.getD 1 [])),
        decodeBits (xs.getD 2 []))
  have hparse : Computable parse := by
    have hget (j : ℕ) : Computable
        (fun xs : List BitString =>
          decodeBits (xs.getD j ([] : BitString))) := by
      have hlookup : Computable
          (fun xs : List BitString => xs.getD j ([] : BitString)) :=
        (Primrec.list_getD ([] : BitString)).to_comp.comp
          (Computable.id : Computable (@id (List BitString)))
          (Computable.const j)
      exact decodeBits_computable.comp hlookup
    exact ((hget 0).pair (hget 1)).pair (hget 2)
  have hwordOption : Computable
      (fun u : Option (List (Fin k)) =>
        u.map (wordBits (Fin k))) := by
    have harg : Computable
        (fun z : Option (List (Fin k)) × List (Fin k) => z.2) :=
      Computable.snd
    have hword : Computable₂
        (fun (_ : Option (List (Fin k))) (w : List (Fin k)) =>
          wordBits (Fin k) w) :=
      ((equalRatioWordBits_computable k).comp harg).to₂
    exact Computable.option_map Computable.id hword
  let program : List BitString → Option BitString :=
    fun xs => (run (parse xs)).map (wordBits (Fin k))
  have hprogram : ComputableIn {charOracle A} program := by
    have hrunParsed : ComputableIn {charOracle A}
        (fun xs : List BitString => run (parse xs)) :=
      hrun.comp hparse.computableIn
    exact (hwordOption.computableIn.comp hrunParsed).of_eq
      (fun _ => rfl)
  let F : List BitString →. BitString :=
    fun xs => (program xs : Part BitString)
  have hF : PartrecIn {charOracle A} F := by
    have hoption : Partrec
        (fun x : Option BitString => (x : Part BitString)) :=
      Computable.ofOption
        (Computable.id : Computable (@id (Option BitString)))
    exact (hoption.partrecIn.comp hprogram).of_eq (fun _ => rfl)
  refine ⟨F, hF, ?_⟩
  intro i r e w hw
  have hparsed :
      parse [natBits i, natBits r, natBits e] = ((i, r), e) := by
    simp only [parse, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, natBits, decodeBits_natBits]
  have hrunWord : run ((i, r), e) = some w := by
    change (equalRatioNearbyRationalList S g hub r (decode i))[e]? =
      some w
    exact hw
  have hprogramWord :
      program [natBits i, natBits r, natBits e] =
        some (wordBits (Fin k) w) := by
    simp only [program, hparsed, hrunWord, Option.map_some]
  change wordBits (Fin k) w ∈
    (program [natBits i, natBits r, natBits e] : Part BitString)
  rw [hprogramWord]
  exact Part.mem_some _

/-- Every represented equal-ratio affine system satisfying the
open set condition has one rational oracle-computable hub and
a uniform lower information bound for its address prefixes.
Lutz–Mayordomo (2008), Theorem 4.6. The hypothesis `0 < n` of the printed
statement is not needed by the proof. -/
theorem equalRatio_exists_hub_prefix_bound
    {n k : ℕ} (_hn : 0 < n)
    (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hS : EqualRatioRepresentedIFSIn A S) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle A} hub ∧
      EqualRatioHubAccurate S W g hub ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (T : ℕ → Fin k) (r : ℕ),
          (oracleComplexity A
            (wordBits (Fin k)
              (kAryPrefix T
                (equalRatioScale S g.D g.D_ge_one r))) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n)
            A (equalRatioCodePoint S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  refine equalRatio_exists_hub_prefix_bound_of_decoder
    A S W g hS ?_
  intro hub hcomp _
  exact equalRatioRankDecoderIn_of_computable_hub A S W g
    hub hcomp

end Kolmogorov.PointToSet
