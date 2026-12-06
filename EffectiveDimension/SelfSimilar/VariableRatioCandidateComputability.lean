/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioCoding
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Effective rational stopping calculations

A rational approximation product can be computed by a finite fold,
and the least rational stopping bound can be found by effective
unbounded search with a proved termination bound.
Lutz–Mayordomo (2008), Appendix C and Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped Computability Topology BigOperators

noncomputable section

private theorem variableRatioWordApprox_foldl
    {k : ℕ} (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) (c : ℚ) :
    (w.foldl
      (fun state i =>
        (state.1 + 1, state.2 * A.approx i state.1))
      (t, c)).2 = c * variableWordProductApprox S A w t := by
  induction w generalizing t c with
  | nil =>
      simp [variableWordProductApprox]
  | cons i w ih =>
      change
        (w.foldl
          (fun state j =>
            (state.1 + 1, state.2 * A.approx j state.1))
          (t + 1, c * A.approx i t)).2 =
        c * (A.approx i t *
          variableWordProductApprox S A w (t + 1))
      rw [ih]
      ring

/-- The rational approximate contraction product is a total
computable function of a finite word and its starting precision.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioWordApprox_computable {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputable S A) :
    Computable (fun z : List (Fin k) × ℕ =>
      variableWordProductApprox S A z.1 z.2) := by
  let : Inhabited (Fin k) :=
    ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) S.card_ge_two⟩⟩
  let Z := List (Fin k) × ℕ
  let State := ℕ × ℚ
  have hSnd : Computable
      (fun z : Z × (State × Fin k) => z.2) := Computable.snd
  have hState : Computable
      (fun z : Z × (State × Fin k) => z.2.1) := by
    exact (Computable.fst.comp hSnd).of_eq (fun _ => rfl)
  have hTime : Computable
      (fun z : Z × (State × Fin k) => z.2.1.1) := by
    exact (Computable.fst.comp hState).of_eq (fun _ => rfl)
  have hAcc : Computable
      (fun z : Z × (State × Fin k) => z.2.1.2) := by
    exact (Computable.snd.comp hState).of_eq (fun _ => rfl)
  have hLetter : Computable
      (fun z : Z × (State × Fin k) => z.2.2) := by
    exact (Computable.snd.comp hSnd).of_eq (fun _ => rfl)
  have hArgs : Computable
      (fun z : Z × (State × Fin k) => (z.2.2, z.2.1.1)) :=
    hLetter.pair hTime
  have hApprox : Computable
      (fun z : Z × (State × Fin k) =>
        A.approx z.2.2 z.2.1.1) := by
    exact (hA.comp hArgs).of_eq (fun _ => rfl)
  have hSucc : Computable
      (fun z : Z × (State × Fin k) => z.2.1.1 + 1) := by
    exact (Computable.succ.comp hTime).of_eq (fun _ => rfl)
  have hMult : Computable
      (fun z : Z × (State × Fin k) =>
        z.2.1.2 * A.approx z.2.2 z.2.1.1) := by
    exact (computable₂_ratMul.comp hAcc hApprox).of_eq (fun _ => rfl)
  have hStep := (hSucc.pair hMult).to₂
  have hWords : Computable (fun z : Z => z.1) :=
    Computable.fst
  have hInit : Computable (fun z : Z => (z.2, (1 : ℚ))) :=
    (Computable.snd : Computable (fun z : Z => z.2)).pair
      (Computable.const 1)
  have hFold := computable_list_foldl hWords hInit hStep
  have hResult := Computable.snd.comp hFold
  exact hResult.of_eq (fun z => by
    simpa only [one_mul] using
      variableRatioWordApprox_foldl S A z.1 z.2 1)

/-- Variable-base rational natural exponentiation is computable.
Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioRatPow_computable :
    Computable (fun z : ℚ × ℕ => z.1 ^ z.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ :=
    fun z q => q.2 * z.1
  have hstep : Computable
      (fun z : (ℚ × ℕ) × (ℕ × ℚ) => step z.1 z.2) := by
    exact (computable₂_ratMul.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.fst)).of_eq (fun _ => rfl)
  have hrec := Computable.nat_rec (h := step)
    Computable.snd (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun z => by
    induction z.2 with
    | zero => simp
    | succ m ih => simp only [step, ih, pow_succ, mul_comm]

/-- A rational dyadic safety threshold is a computable function
of the precision when its safety exponent is fixed.
Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioThreshold_computable (m₀ : ℕ) :
    Computable (fun r : ℕ => variableStoppingThreshold r m₀) := by
  have hHalfPow : Computable
      (fun r : ℕ => ((2 : ℚ)⁻¹) ^ r) := by
    have hargs :=
      (Computable.const ((2 : ℚ)⁻¹)).pair
        (Computable.id : Computable (fun r : ℕ => r))
    exact (variableRatioRatPow_computable.comp hargs).of_eq (fun _ => rfl)
  have hShift : Computable (fun r : ℕ => r + m₀) := by
    exact (Primrec.nat_add.to_comp.comp (Computable.id : Computable (fun r : ℕ => r)) (Computable.const m₀)).of_eq (fun _ => rfl)
  have hTerm := hHalfPow.comp hShift
  have hSub := computable₂_ratSub.comp hHalfPow hTerm
  exact hSub.of_eq (fun r => by
    simp only [variableStoppingThreshold])

/-- The least rational power bound for crossing-word length is
uniformly computable from precision.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioStoppingWordBound_computable {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    Computable (variableRatioStoppingWordBound S A m₀ hm₀) := by
  let u : ℚ := 1 - A.δ
  have hPow : Computable (fun m : ℕ => u ^ m) := by
    have hargs :=
      (Computable.const u).pair
        (Computable.id : Computable (fun m : ℕ => m))
    exact (variableRatioRatPow_computable.comp hargs).of_eq (fun _ => rfl)
  have hLeft : Computable
      (fun z : ℕ × ℕ => u ^ z.2) := by
    exact (hPow.comp Computable.snd).of_eq (fun _ => rfl)
  have hRight : Computable
      (fun z : ℕ × ℕ => variableStoppingThreshold z.1 m₀) := by
    exact ((variableRatioThreshold_computable m₀).comp Computable.fst).of_eq (fun _ => rfl)
  have hTest : Computable
      (fun z : ℕ × ℕ =>
        decide (u ^ z.2 ≤ variableStoppingThreshold z.1 m₀)) := by
    exact (ComputableReals.primrec_ratLe.decide.to_comp.comp hLeft hRight).of_eq (fun _ => rfl)
  have hSearch := Computable.natFind
    (P := fun r m : ℕ =>
      (1 - A.δ) ^ m ≤ variableStoppingThreshold r m₀)
    hTest
    (variableRatioStopping_upperPow_exists S A m₀ hm₀)
  exact hSearch.of_eq (fun r => by
    unfold variableRatioStoppingWordBound
    rfl)

/-- The complete list of finite words up to a prescribed length
is uniformly computable in that length.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioFiniteWordsUpTo_computable (k : ℕ) :
    Computable (variableRatioFiniteWordsUpTo k) := by
  let W := List (Fin k)
  have hRange : Computable (fun N : ℕ => List.range (N + 1)) :=
    (Primrec.list_range.comp Primrec.succ).to_comp
  have hAcc : Computable
      (fun z : ℕ × (List W × ℕ) => z.2.1) := by
    exact (Computable.fst.comp Computable.snd).of_eq (fun _ => rfl)
  have hWords : Computable
      (fun z : ℕ × (List W × ℕ) =>
        equalRatioFiniteWordsList k z.2.2) := by
    exact ((equalRatioFiniteWordsList_computable k).comp (Computable.snd.comp Computable.snd)).of_eq (fun _ => rfl)
  have hStep := (Computable.list_append.comp hAcc hWords).to₂
  have hFold := computable_list_foldl hRange
    (Computable.const ([] : List W)) hStep
  have hFoldEq (l : List ℕ) (acc : List W) :
      l.foldl (fun acc j => acc ++ equalRatioFiniteWordsList k j) acc =
        acc ++ l.flatMap (equalRatioFiniteWordsList k) := by
    induction l generalizing acc with
    | nil => simp
    | cons j l ih =>
        simp only [List.foldl_cons, List.flatMap_cons]
        rw [ih]
        simp only [List.append_assoc]
  exact hFold.of_eq (fun N => by
    simpa only [variableRatioFiniteWordsUpTo, List.nil_append] using
      hFoldEq (List.range (N + 1)) [])


/-- A purely rational Boolean test for crossing a stopping
threshold at one precision.
Lutz–Mayordomo (2008), Lemma 4.5(i), Appendix C. -/
def variableRatioCrossingTest {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (w : List (Fin k)) : Bool :=
  decide (variableWordProductApprox S A w (r + m₀ + 1) ≤
    variableStoppingThreshold r m₀) &&
    !(List.range w.length).any (fun j =>
      decide (variableWordProductApprox S A (w.take j)
        (r + m₀ + 1) ≤ variableStoppingThreshold r m₀))

/-- The finite rational Boolean test is equivalent to the minimal
crossing predicate at the same stopping precision.
Lutz–Mayordomo (2008), Lemma 4.5(i). -/
theorem variableRatioCrossingTest_iff {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (w : List (Fin k)) :
    variableRatioCrossingTest S A m₀ r w = true ↔
      VariableStoppingCrossing S A m₀ r w := by
  classical
  simp [variableRatioCrossingTest, VariableStoppingCrossing,
    List.mem_range, not_le]

/-- Crossing the rational threshold is decidable uniformly
from its word and precision when the rational approximation
table is computable.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioCrossingTest_computable {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputable S A)
    (m₀ : ℕ) :
    Computable (fun z : ℕ × List (Fin k) =>
      variableRatioCrossingTest S A m₀ z.1 z.2) := by
  let Z := ℕ × List (Fin k)
  let W := List (Fin k)
  have hR : Computable (fun z : Z => z.1) := Computable.fst
  have hW : Computable (fun z : Z => z.2) := Computable.snd
  have hTime : Computable (fun z : Z => z.1 + m₀ + 1) := by
    have h := Primrec.nat_add.to_comp.comp hR (Computable.const m₀)
    exact Computable.succ.comp h
  have hMass : Computable
      (fun z : Z =>
        variableWordProductApprox S A z.2 (z.1 + m₀ + 1)) := by
    have hArgs := hW.pair hTime
    exact ((variableRatioWordApprox_computable S A hA).comp hArgs).of_eq (fun _ => rfl)
  have hThreshold : Computable
      (fun z : Z => variableStoppingThreshold z.1 m₀) := by
    exact ((variableRatioThreshold_computable m₀).comp hR).of_eq (fun _ => rfl)
  have hFirst : Computable
      (fun z : Z => decide
        (variableWordProductApprox S A z.2 (z.1 + m₀ + 1) ≤
          variableStoppingThreshold z.1 m₀)) := by
    exact (ComputableReals.primrec_ratLe.decide.to_comp.comp hMass hThreshold).of_eq (fun _ => rfl)
  have hLength : Computable (fun z : Z => z.2.length) :=
    Computable.list_length.comp hW
  have hRange : Computable (fun z : Z => List.range z.2.length) :=
    Primrec.list_range.to_comp.comp hLength
  let P := Z × ℕ
  have hOuter : Computable (fun z : P => z.1) := Computable.fst
  have hIndex : Computable (fun z : P => z.2) := Computable.snd
  have hList : Computable (fun z : P => z.1.2) := by
    exact (hW.comp hOuter).of_eq (fun _ => rfl)
  have hTake : Computable (fun z : P => z.1.2.take z.2) := by
    exact (Primrec.list_take.to_comp.comp hIndex hList).of_eq (fun _ => rfl)
  have hTimeP : Computable
      (fun z : P => z.1.1 + m₀ + 1) := by
    exact (hTime.comp hOuter).of_eq (fun _ => rfl)
  have hPArgs := hTake.pair hTimeP
  have hPMass : Computable
      (fun z : P => variableWordProductApprox
        S A (z.1.2.take z.2) (z.1.1 + m₀ + 1)) := by
    exact ((variableRatioWordApprox_computable S A hA).comp hPArgs).of_eq (fun _ => rfl)
  have hPThreshold : Computable
      (fun z : P => variableStoppingThreshold z.1.1 m₀) := by
    exact (hThreshold.comp hOuter).of_eq (fun _ => rfl)
  have hPDec : Computable
      (fun z : P => decide
        (variableWordProductApprox S A (z.1.2.take z.2)
          (z.1.1 + m₀ + 1) ≤ variableStoppingThreshold z.1.1 m₀)) := by
    exact (ComputableReals.primrec_ratLe.decide.to_comp.comp hPMass hPThreshold).of_eq (fun _ => rfl)
  have hP := hPDec.to₂
  have hAny : Computable
      (fun z : Z => (List.range z.2.length).any
        (fun j => decide
          (variableWordProductApprox S A (z.2.take j)
            (z.1 + m₀ + 1) ≤ variableStoppingThreshold z.1 m₀))) := by
    exact (computable_list_any hRange hP).of_eq (fun _ => rfl)
  have hNot : Computable
      (fun z : Z => !((List.range z.2.length).any
        (fun j => decide
          (variableWordProductApprox S A (z.2.take j)
            (z.1 + m₀ + 1) ≤ variableStoppingThreshold z.1 m₀)))) := by
    have h := Computable.cond hAny
      (Computable.const false) (Computable.const true)
    exact h.of_eq (fun z => by
      cases h' : (List.range z.2.length).any
        (fun j => decide
          (variableWordProductApprox S A (z.2.take j)
            (z.1 + m₀ + 1) ≤ variableStoppingThreshold z.1 m₀)) with
      | false => simp
      | true => simp)
  have hAnd : Computable₂
      (fun b c : Bool => b && c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp
  have hCombined := hAnd.comp hFirst hNot
  exact hCombined.of_eq (fun _ => rfl)

private theorem variableRatioRelativeCond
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

private theorem variableRatioRelativeFilter
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    (l : α → List β) (hl : ComputableIn O l)
    (test : α → β → Bool) (htest : ComputableIn₂ O test) :
    ComputableIn O (fun a : α => (l a).filter (test a)) := by
  let P := α × (ℕ × List β)
  let letter : P → β :=
    fun z => (l z.1).getD z.2.1 default
  have hletter : ComputableIn O letter := by
    have hlist : ComputableIn O (fun z : P => l z.1) := by
      exact (hl.comp ComputableIn.fst).of_eq (fun _ => rfl)
    have hindex : ComputableIn O (fun z : P => z.2.1) := by
      exact (ComputableIn.fst.comp ComputableIn.snd).of_eq (fun _ => rfl)
    exact ((Primrec.list_getD (default : β)).to_comp.computableIn₂.comp hlist hindex).of_eq (fun _ => rfl)
  let accept : P → Bool := fun z => test z.1 (letter z)
  have haccept : ComputableIn O accept := by
    exact (htest.comp ComputableIn.fst hletter).of_eq (fun _ => rfl)
  let accumulator : P → List β := fun z => z.2.2
  have haccumulator : ComputableIn O accumulator := by
    exact (ComputableIn.snd.comp ComputableIn.snd).of_eq (fun _ => rfl)
  let appended : P → List β :=
    fun z => accumulator z ++ [letter z]
  have happended : ComputableIn O appended := by
    exact (Computable.list_concat.computableIn₂.comp haccumulator hletter).of_eq (fun _ => rfl)
  let step : α → (ℕ × List β) → List β :=
    fun a z =>
      cond (test a ((l a).getD z.1 default))
        (z.2 ++ [(l a).getD z.1 default]) z.2
  have hstep : ComputableIn₂ O step := by
    have hselect : ComputableIn O
        (fun z : P => cond (accept z) (appended z) (accumulator z)) :=
      variableRatioRelativeCond haccept happended haccumulator
    exact (hselect.of_eq (fun _ => rfl)).to₂
  have hlength : ComputableIn O (fun a : α => (l a).length) := by
    exact (Computable.list_length.computableIn.comp hl).of_eq (fun _ => rfl)
  let evaluate : α → List β := fun a =>
    Nat.rec (motive := fun _ => List β) []
      (fun j v => step a (j, v)) (l a).length
  have hevaluate : ComputableIn O evaluate := by
    exact (ComputableIn.nat_rec hlength (ComputableIn.const ([] : List β)) hstep).of_eq (fun _ => rfl)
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


private theorem variableRatioFiniteRationalSum_computable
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


private theorem variableRatioSquaredDistance_computable (n : ℕ) :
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
  have hsum := variableRatioFiniteRationalSum_computable n
      (fun j (z : P) => (z.1 j - z.2 j) ^ 2) hterm
  exact hsum.of_eq (fun _ => by simp [equalRatioSquaredDistance])


private theorem variableRatioExactWords_nodup (k m : ℕ) :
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



/-- Enumerating all finite words of lengths at most N does not
repeat any word because distinct lengths are disjoint.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioFiniteWordsUpTo_nodup
    (k N : ℕ) :
    (variableRatioFiniteWordsUpTo k N).Nodup := by
  unfold variableRatioFiniteWordsUpTo
  rw [List.nodup_flatMap]
  constructor
  · intro m hm
    exact variableRatioExactWords_nodup k m
  · refine (List.nodup_range).imp ?_
    intro m j hmj w hwm hwj
    have hlenM := (equalRatioFiniteWordsList_mem k m w).mp hwm
    have hlenJ := (equalRatioFiniteWordsList_mem k j w).mp hwj
    exact hmj (hlenM.symm.trans hlenJ)



/-- The combined rational crossing and squared-distance candidate
test is relatively computable from a rational hub.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyTest_computable {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (m₀ l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn₂ {charOracle O}
      (fun (z : ℕ × (Fin n → ℚ)) (w : List (Fin k)) =>
        variableRatioCrossingTest S.ratios A m₀ (z.1 + l) w &&
          decide (equalRatioSquaredDistance z.2 (hub w) ≤
            (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
  let Q := Fin n → ℚ
  let Z := (ℕ × Q) × List (Fin k)
  have hOuter : Computable (fun z : Z => z.1) := Computable.fst
  have hWord : Computable (fun z : Z => z.2) := Computable.snd
  have hPrecision : Computable (fun z : Z => z.1.1) :=
    Computable.fst.comp hOuter
  have hShift : Computable
      (fun z : Z => z.1.1 + l) := by
    exact (Primrec.nat_add.to_comp.comp hPrecision (Computable.const l)).of_eq (fun _ => rfl)
  have hCross : Computable
      (fun z : Z =>
        variableRatioCrossingTest S.ratios A m₀ (z.1.1 + l) z.2) := by
    have hArgs := hShift.pair hWord
    exact ((variableRatioCrossingTest_computable S.ratios A hA m₀).comp hArgs).of_eq (fun _ => rfl)
  have hRationalPower : Computable
      (fun z : Z => ((2 : ℚ)⁻¹) ^ z.1.1) := by
    have hArgs := (Computable.const ((2 : ℚ)⁻¹)).pair hPrecision
    exact (variableRatioRatPow_computable.comp hArgs).of_eq (fun _ => rfl)
  have hTwice : Computable
      (fun z : Z => (2 : ℚ) * ((2 : ℚ)⁻¹ ^ z.1.1)) := by
    exact (computable₂_ratMul.comp (Computable.const (2 : ℚ)) hRationalPower).of_eq (fun _ => rfl)
  have hBound : Computable
      (fun z : Z => (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2) := by
    have h := computable₂_ratMul.comp hTwice hTwice
    exact h.of_eq (fun _ => by ring)
  have hRationalCenter : ComputableIn {charOracle O}
      (fun z : Z => z.1.2) := by
    have h := Computable.snd.comp hOuter
    exact h.computableIn
  have hHubValue : ComputableIn {charOracle O}
      (fun z : Z => hub z.2) := by
    exact (hhub.comp (ComputableIn.snd : ComputableIn {charOracle O} (fun z : Z => z.2))).of_eq (fun _ => rfl)
  have hDistArgs := hRationalCenter.pair hHubValue
  have hDist : ComputableIn {charOracle O}
      (fun z : Z => equalRatioSquaredDistance z.1.2 (hub z.2)) := by
    exact ((variableRatioSquaredDistance_computable n).computableIn.comp hDistArgs).of_eq (fun _ => rfl)
  have hDistDec : ComputableIn {charOracle O}
      (fun z : Z => decide
        (equalRatioSquaredDistance z.1.2 (hub z.2) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2)) := by
    exact (ComputableReals.primrec_ratLe.decide.to_comp.computableIn₂.comp hDist hBound.computableIn).of_eq (fun _ => rfl)
  have hAnd : ComputableIn₂ {charOracle O} (fun b c : Bool => b && c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp.computableIn₂
  have h : ComputableIn {charOracle O} (fun z : Z =>
      variableRatioCrossingTest S.ratios A m₀ (z.1.1 + l) z.2 &&
        decide (equalRatioSquaredDistance z.1.2 (hub z.2) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2)) :=
    hAnd.comp (hCross.computableIn (O := {charOracle O})) hDistDec
  exact h.to₂

/-- The rational stopping-word candidate list is a total
relative computation, with no duplicates or real-valued branch
tests. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingList_computable {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn {charOracle O}
      (fun z : ℕ × (Fin n → ℚ) =>
        variableRatioNearbyStoppingList S A m₀ hm₀ l z.1 hub z.2) := by
  let P := ℕ × (Fin n → ℚ)
  let W := List (Fin k)
  let bound : P → ℕ :=
    fun z => variableRatioStoppingWordBound S.ratios A
      m₀ hm₀ (z.1 + l)
  have hR : Computable (fun z : P => z.1) := Computable.fst
  have hShift : Computable (fun z : P => z.1 + l) := by
    exact (Primrec.nat_add.to_comp.comp hR (Computable.const l)).of_eq (fun _ => rfl)
  have hBound : Computable bound := by
    exact ((variableRatioStoppingWordBound_computable S.ratios A m₀ hm₀).comp hShift).of_eq (fun _ => rfl)
  let words : P → List W :=
    fun z => variableRatioFiniteWordsUpTo k (bound z)
  have hWords : ComputableIn {charOracle O} words := by
    have h := (variableRatioFiniteWordsUpTo_computable k).comp hBound
    exact h.computableIn
  let test : P → W → Bool := fun z w =>
    variableRatioCrossingTest S.ratios A m₀ (z.1 + l) w &&
      decide (equalRatioSquaredDistance z.2 (hub w) ≤
        (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)
  have hTest : ComputableIn₂ {charOracle O} test :=
    variableRatioNearbyTest_computable O S A hA m₀ l hub hhub
  have hFilter : ComputableIn {charOracle O}
      (fun z : P => (words z).filter (test z)) :=
    variableRatioRelativeFilter words hWords test hTest
  refine hFilter.of_eq ?_
  intro z
  classical
  have hBool (w : W) :
      variableRatioCrossingTest S.ratios A m₀ (z.1 + l) w =
        decide (VariableStoppingCrossing S.ratios A m₀
          (z.1 + l) w) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      (variableRatioCrossingTest_iff
        S.ratios A m₀ (z.1 + l) w)
  have hPred (w : W) :
      test z w =
        decide
          (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2) := by
    simp only [test, hBool, Bool.decide_and]
  have hFilterEq :
      (words z).filter (test z) =
        (words z).filter (fun w =>
          decide (VariableStoppingCrossing S.ratios A m₀
            (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
    apply List.filter_congr
    intro w hw
    exact hPred w
  have hNoDup : (words z).Nodup :=
    variableRatioFiniteWordsUpTo_nodup k (bound z)
  change (words z).filter (test z) =
    ((words z).filter (fun w =>
      decide (VariableStoppingCrossing S.ratios A m₀
        (z.1 + l) w ∧
        equalRatioSquaredDistance z.2 (hub w) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2))).dedup
  rw [hFilterEq]
  exact (hNoDup.filter _).dedup.symm

end

end Kolmogorov.PointToSet
