/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.SelfSimilar.VariableRatioApproximationRelative
import EffectiveDimension.SelfSimilar.VariableRatioCandidateComputability
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring
/-!
# Relative computability of the stopping-candidate procedures

The candidate computation behind the point-dimension identities of Lutz–Mayordomo (2008), Theorem 4.6, run relative to an oracle:
the rational word product from an oracle-computable approximation table, the stopping-word bound, the crossing test, the
combined crossing and squared-distance test, and the finite list of nearby stopping words. The finite folds are built from small
named relative-computability lemmas with top-level step functions. The corresponding absolute computability lemmas are in `VariableRatioCandidateComputability`.
-/

namespace Kolmogorov.PointToSet
open Kolmogorov Filter
open scoped Computability Topology BigOperators
noncomputable section

private abbrev variableRatioFoldDomain (α β σ : Type*) :=
  α × (ℕ × (List β × σ))
private abbrev variableRatioWordDomain (k : ℕ) := List (Fin k) × ℕ
private abbrev variableRatioWordState := ℕ × ℚ
private abbrev variableRatioWordStepDomain (k : ℕ) :=
  variableRatioWordDomain k × (variableRatioWordState × Fin k)
private def variableRatioWordStepFn {k : ℕ}
    (S : VariableRatioSystem k) (A : VariableRatioApproximation S)
    (z : variableRatioWordStepDomain k) : variableRatioWordState :=
  (z.2.1.1 + 1, z.2.1.2 * A.approx z.2.2 z.2.1.1)
private abbrev variableRatioCrossingDomain (k : ℕ) := ℕ × List (Fin k)
private abbrev variableRatioCrossingPrefixDomain (k : ℕ) :=
  variableRatioCrossingDomain k × ℕ
private def variableRatioCrossingBoundFn {k : ℕ}
    (S : VariableRatioSystem k) (A : VariableRatioApproximation S)
    (m₀ : ℕ) (z : variableRatioCrossingDomain k) : Bool :=
  decide (variableWordProductApprox S A z.2 (z.1 + m₀ + 1) ≤
    variableStoppingThreshold z.1 m₀)
private abbrev variableRatioRatPowDomain := (ℚ × ℕ) × (ℕ × ℚ)
private def variableRatioRatPowStep (z : ℚ × ℕ) (q : ℕ × ℚ) : ℚ :=
  q.2 * z.1
private abbrev variableRatioSquaredDistanceDomain (n : ℕ) :=
  (Fin n → ℚ) × (Fin n → ℚ)
private abbrev variableRatioNearbyPoint (n : ℕ) := ℕ × (Fin n → ℚ)
private abbrev variableRatioNearbyDomain (n k : ℕ) :=
  variableRatioNearbyPoint n × List (Fin k)
private def variableRatioNearbyTestFn {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ l : ℕ) (hub : List (Fin k) → Fin n → ℚ)
    (z : variableRatioNearbyDomain n k) : Bool :=
  variableRatioCrossingTest S.ratios A m₀ (z.1.1 + l) z.2 &&
    decide (equalRatioSquaredDistance z.1.2 (hub z.2) ≤
      (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2)
private def variableRatioNearbyBoundFn {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (z : variableRatioNearbyPoint n) : ℕ :=
  variableRatioStoppingWordBound S.ratios A m₀ hm₀ (z.1 + l)
private def variableRatioNearbyWordsFn {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (z : variableRatioNearbyPoint n) : List (List (Fin k)) :=
  variableRatioFiniteWordsUpTo k (variableRatioNearbyBoundFn S A m₀ hm₀ l z)
private def variableRatioFoldStep
    {β σ : Type*} [Inhabited β]
    (H : σ × β → σ) : List β × σ → List β × σ :=
  fun p => (p.1.tail, H (p.2, p.1.headD default))
private theorem variableRatioFoldStep_iterate
    {β σ : Type*} [Inhabited β]
    (H : σ × β → σ) :
    ∀ (l : List β) (acc : σ),
      (variableRatioFoldStep H)^[l.length] (l, acc) =
        ([], l.foldl (fun s b => H (s, b)) acc) := by
  intro l
  induction l with
  | nil =>
      intro acc
      rfl
  | cons b t ih =>
      intro acc
      rw [List.length_cons, Function.iterate_succ_apply]
      simpa [variableRatioFoldStep] using ih (H (acc, b))
private theorem variableRatioFoldListProjection
    {O : Set (ℕ →. ℕ)}
    {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ] :
    ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) => z.2.2.1) := by
  have hOuter : ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) => z.2) :=
    ComputableIn.snd (α := α) (β := ℕ × (List β × σ))
  have hMiddle : ComputableIn O
      (fun z : ℕ × (List β × σ) => z.2) :=
    ComputableIn.snd (α := ℕ) (β := List β × σ)
  have hInner : ComputableIn O
      (fun z : List β × σ => z.1) :=
    ComputableIn.fst (α := List β) (β := σ)
  have hMiddle' := hMiddle.comp hOuter
  have hInner' := hInner.comp hMiddle'
  exact hInner'
private theorem variableRatioFoldAccumulatorProjection
    {O : Set (ℕ →. ℕ)}
    {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ] :
    ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) => z.2.2.2) := by
  have hOuter : ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) => z.2) :=
    ComputableIn.snd (α := α) (β := ℕ × (List β × σ))
  have hMiddle : ComputableIn O
      (fun z : ℕ × (List β × σ) => z.2) :=
    ComputableIn.snd (α := ℕ) (β := List β × σ)
  have hInner : ComputableIn O
      (fun z : List β × σ => z.2) :=
    ComputableIn.snd (α := List β) (β := σ)
  have hMiddle' := hMiddle.comp hOuter
  have hInner' := hInner.comp hMiddle'
  exact hInner'
private theorem variableRatioFoldTailProjection
    {O : Set (ℕ →. ℕ)}
    {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ] :
    ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) => z.2.2.1.tail) := by
  have hList := variableRatioFoldListProjection
    (O := O) (α := α) (β := β) (σ := σ)
  have hTail : ComputableIn O (fun l : List β => l.tail) :=
    (Primrec.list_tail.to_comp).computableIn
  exact hTail.comp hList
private theorem variableRatioFoldHeadProjection
    {O : Set (ℕ →. ℕ)}
    {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Inhabited β] [Primcodable σ] :
    ComputableIn O
      (fun z : α × (ℕ × (List β × σ)) =>
        z.2.2.1.headD default) := by
  have hList := variableRatioFoldListProjection
    (O := O) (α := α) (β := β) (σ := σ)
  have hHead : ComputableIn O
      (fun l : List β => l.headD default) :=
    (headD_primrec
      (Primrec.id : Primrec (fun l : List β => l))
      default).to_comp.computableIn
  exact hHead.comp hList
/-- A finite left fold of a function computable in an oracle is computable in that same oracle. The fold is implemented by primitive recursion on the length of the input list. Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioRelativeFoldl
    {O : Set (ℕ →. ℕ)}
    {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Inhabited β] [Primcodable σ]
    (l : α → List β) (hl : ComputableIn O l)
    (init : α → σ) (hinit : ComputableIn O init)
    (step : α → σ × β → σ) (hstep : ComputableIn₂ O step) :
    ComputableIn O
      (fun a => (l a).foldl (fun s b => step a (s, b)) (init a)) := by
  have hTail := variableRatioFoldTailProjection
    (O := O) (α := α) (β := β) (σ := σ)
  have hLetter := variableRatioFoldHeadProjection
    (O := O) (α := α) (β := β) (σ := σ)
  have hAcc := variableRatioFoldAccumulatorProjection
    (O := O) (α := α) (β := β) (σ := σ)
  have hAlpha : ComputableIn O (fun z : variableRatioFoldDomain α β σ => z.1) :=
    ComputableIn.fst (α := α) (β := ℕ × (List β × σ))
  have hArgs := hAcc.pair hLetter
  have hValue := hstep.comp hAlpha hArgs
  have hStepState : ComputableIn O
      (fun z : variableRatioFoldDomain α β σ =>
        (z.2.2.1.tail,
          step z.1 (z.2.2.2, z.2.2.1.headD default))) :=
    hTail.pair hValue
  have hIterateStep : ComputableIn₂ O
      (fun a : α => fun q : ℕ × (List β × σ) =>
        (q.2.1.tail, step a (q.2.2, q.2.1.headD default))) :=
    hStepState.to₂
  have hListLength : Computable (fun xs : List β => xs.length) :=
    Computable.list_length
  have hLength : ComputableIn O (fun a : α => (l a).length) := by
    have h := hListLength.computableIn.comp hl
    exact h.of_eq (fun _ => rfl)
  have hStart : ComputableIn O
      (fun a : α => (l a, init a)) :=
    hl.pair hinit
  have hRec := ComputableIn.nat_rec hLength hStart hIterateStep
  have hSecond : ComputableIn O (fun q : List β × σ => q.2) :=
    ComputableIn.snd (α := List β) (β := σ)
  have hResult := hSecond.comp hRec
  exact hResult.of_eq (fun a => by
    change
      (Nat.rec (motive := fun _ => List β × σ)
        (l a, init a)
        (fun j state =>
          variableRatioFoldStep (fun q => step a q) state)
        (l a).length).2 =
      (l a).foldl (fun s b => step a (s, b)) (init a)
    rw [natRec_eq_iterate, variableRatioFoldStep_iterate])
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

private theorem variableRatioWordStep_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A) :
    ComputableIn {charOracle O} (variableRatioWordStepFn S A) := by
  have hOuter := (ComputableIn.snd (O := {charOracle O})
    (α := variableRatioWordDomain k) (β := variableRatioWordState × Fin k))
  have hState := (ComputableIn.fst (O := {charOracle O})
    (α := variableRatioWordState) (β := Fin k)).comp hOuter
  have hTime := (ComputableIn.fst (O := {charOracle O})
    (α := ℕ) (β := ℚ)).comp hState
  have hAcc := (ComputableIn.snd (O := {charOracle O})
    (α := ℕ) (β := ℚ)).comp hState
  have hLetter := (ComputableIn.snd (O := {charOracle O})
    (α := variableRatioWordState) (β := Fin k)).comp hOuter
  have hApprox := hA.comp (hLetter.pair hTime)
  have hSucc := ((Primrec.nat_add.to_comp).computableIn₂).comp
    hTime (ComputableIn.const 1)
  have hMult := computable₂_ratMul.computableIn₂.comp hAcc hApprox
  have h := hSucc.pair hMult
  exact h.of_eq (fun _ => rfl)
private theorem variableRatioWordFold_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A) :
    ComputableIn {charOracle O}
      (fun z : List (Fin k) × ℕ =>
        (z.1.foldl
          (fun state i => (state.1 + 1, state.2 * A.approx i state.1))
          (z.2, (1 : ℚ))).2) := by
  let : Inhabited (Fin k) :=
    ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) S.card_ge_two⟩⟩
  have hWords : ComputableIn {charOracle O}
      (fun z : variableRatioWordDomain k => z.1) :=
    ComputableIn.fst (O := {charOracle O})
      (α := List (Fin k)) (β := ℕ)
  have hTime : ComputableIn {charOracle O}
      (fun z : variableRatioWordDomain k => z.2) :=
    ComputableIn.snd (O := {charOracle O})
      (α := List (Fin k)) (β := ℕ)
  have hInit : ComputableIn {charOracle O}
      (fun z : variableRatioWordDomain k => (z.2, (1 : ℚ))) :=
    hTime.pair (ComputableIn.const (1 : ℚ))
  have hStep := (variableRatioWordStep_computableIn O S A hA).to₂
  have hFold := variableRatioRelativeFoldl
    (fun z : variableRatioWordDomain k => z.1) hWords
    (fun z : variableRatioWordDomain k => (z.2, (1 : ℚ))) hInit
    (fun z : variableRatioWordDomain k =>
      fun p : variableRatioWordState × Fin k =>
        variableRatioWordStepFn S A (z, p)) hStep
  have hOutput : ComputableIn {charOracle O}
      (fun p : variableRatioWordState => p.2) :=
    ComputableIn.snd (O := {charOracle O}) (α := ℕ) (β := ℚ)
  exact (hOutput.comp hFold).of_eq (fun _ => rfl)
/-- The rational approximate contraction product along a finite word is computable relative to the oracle computing the approximation table. Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioWordApprox_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A) :
    ComputableIn {charOracle O}
      (fun z : List (Fin k) × ℕ =>
        variableWordProductApprox S A z.1 z.2) := by
  exact (variableRatioWordFold_computableIn O S A hA).of_eq
    (fun z => by
      simpa only [one_mul] using
        (variableRatioWordApprox_foldl S A z.1 z.2 1))
/-- The rational stopping-word bound is computable relative to every oracle. It depends on the fixed rational margin, not on the values of the approximation table. Lutz–Mayordomo (2008), Lemma 4.5 and Appendix C. -/
theorem variableRatioStoppingWordBound_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    ComputableIn {charOracle O}
      (variableRatioStoppingWordBound S A m₀ hm₀) :=
  (variableRatioStoppingWordBound_computable S A m₀ hm₀).computableIn
private theorem variableRatioRatPow_computable :
    Computable (fun z : ℚ × ℕ => z.1 ^ z.2) := by
  have hLeft : Computable (fun z : variableRatioRatPowDomain => z.1) :=
    Computable.fst (α := ℚ × ℕ) (β := ℕ × ℚ)
  have hBase : Computable (fun z : variableRatioRatPowDomain => z.1.1) := by
    have h := Computable.fst (α := ℚ) (β := ℕ)
    exact h.comp hLeft
  have hRight : Computable (fun z : variableRatioRatPowDomain => z.2) :=
    Computable.snd (α := ℚ × ℕ) (β := ℕ × ℚ)
  have hFactor : Computable (fun z : variableRatioRatPowDomain => z.2.2) := by
    have h := Computable.snd (α := ℕ) (β := ℚ)
    exact h.comp hRight
  have hMult := computable₂_ratMul.comp hFactor hBase
  have hstep : Computable (fun z : variableRatioRatPowDomain => variableRatioRatPowStep z.1 z.2) :=
    hMult.of_eq (fun _ => rfl)
  have hExponent : Computable (fun z : ℚ × ℕ => z.2) :=
    Computable.snd (α := ℚ) (β := ℕ)
  have hrec := Computable.nat_rec (h := variableRatioRatPowStep)
    hExponent (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun z => by
    induction z.2 with
    | zero =>
        simp
    | succ m ih =>
        simp only [variableRatioRatPowStep, pow_succ] at ih ⊢
        rw [ih]
private theorem variableRatioThreshold_computable (m₀ : ℕ) :
    Computable (fun r : ℕ => variableStoppingThreshold r m₀) := by
  have hHalfPow : Computable
      (fun r : ℕ => ((2 : ℚ)⁻¹) ^ r) := by
    have hargs :=
      (Computable.const ((2 : ℚ)⁻¹)).pair
        (Computable.id : Computable (fun r : ℕ => r))
    exact (variableRatioRatPow_computable.comp hargs).of_eq
      (fun _ => rfl)
  have hShift : Computable (fun r : ℕ => r + m₀) := by
    exact
      (Primrec.nat_add.to_comp.comp
        (Computable.id : Computable (fun r : ℕ => r))
        (Computable.const m₀)).of_eq
          (fun _ => rfl)
  have hTerm := hHalfPow.comp hShift
  have hSub := computable₂_ratSub.comp hHalfPow hTerm
  exact hSub.of_eq (fun r => by
    simp only [variableStoppingThreshold])
private theorem variableRatioFoldl_or_eq
    {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (acc : Bool),
      l.foldl (fun s b => s || p b) acc =
        (acc || l.any p) := by
  intro l
  induction l with
  | nil =>
      intro acc
      simp
  | cons b t ih =>
      intro acc
      simp [ih, Bool.or_assoc]
private theorem variableRatioRelativeListAny
    {O : Set (ℕ →. ℕ)}
    {α β : Type*}
    [Primcodable α] [Primcodable β] [Inhabited β]
    (l : α → List β) (hl : ComputableIn O l)
    (p : α → β → Bool) (hp : ComputableIn₂ O p) :
    ComputableIn O (fun a => (l a).any (p a)) := by
  have hAlpha : ComputableIn O
      (fun z : α × (Bool × β) => z.1) :=
    ComputableIn.fst (α := α) (β := Bool × β)
  have hOuter : ComputableIn O
      (fun z : α × (Bool × β) => z.2) :=
    ComputableIn.snd (α := α) (β := Bool × β)
  have hAcc : ComputableIn O
      (fun z : α × (Bool × β) => z.2.1) :=
    ((ComputableIn.fst (O := O) (α := Bool) (β := β)).comp
      hOuter).of_eq (fun _ => rfl)
  have hLetter : ComputableIn O
      (fun z : α × (Bool × β) => z.2.2) :=
    ((ComputableIn.snd (O := O) (α := Bool) (β := β)).comp
      hOuter).of_eq (fun _ => rfl)
  have hPred := hp.comp hAlpha hLetter
  have hOr : ComputableIn₂ O (fun b c : Bool => b || c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b || c)).to_comp.computableIn₂
  have hStepValue := hOr.comp hAcc hPred
  have hStep : ComputableIn₂ O
      (fun a : α => fun z : Bool × β => z.1 || p a z.2) :=
    hStepValue.to₂
  have hFold := variableRatioRelativeFoldl
    l hl (fun _ => false) (ComputableIn.const false)
    (fun a z => z.1 || p a z.2) hStep
  exact hFold.of_eq (fun a => by
    simpa only [Bool.false_or] using
      variableRatioFoldl_or_eq (p a) (l a) false)
private theorem variableRatioRelativeCond
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β}
    (hc : ComputableIn O c)
    (hf : ComputableIn O f)
    (hg : ComputableIn O g) :
    ComputableIn O (fun a => cond (c a) (f a) (g a)) := by
  have hpart : PartrecIn O
      (fun a : α => cond (c a) (Part.some (f a)) (Part.some (g a))) :=
    PartrecIn.cond_some hc hf.partrecIn hg
  refine PartrecIn.of_eq_tot hpart ?_
  intro a
  cases h : c a <;> simp
private theorem variableRatioFoldl_filter_eq
    {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (acc : List β),
      l.foldl (fun s b => bif p b then s ++ [b] else s) acc =
        acc ++ l.filter p := by
  intro l
  induction l with
  | nil =>
      intro acc
      simp
  | cons b t ih =>
      intro acc
      cases hb : p b
      · simp only [List.foldl_cons, hb, Bool.cond_false, ih, List.filter_cons,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [List.foldl_cons, hb, Bool.cond_true, ih, List.filter_cons,
          ↓reduceIte, List.append_assoc, List.singleton_append]
private theorem variableRatioRelativeFilter
    {O : Set (ℕ →. ℕ)}
    {α β : Type*}
    [Primcodable α] [Primcodable β] [Inhabited β]
    (l : α → List β) (hl : ComputableIn O l)
    (test : α → β → Bool) (htest : ComputableIn₂ O test) :
    ComputableIn O (fun a : α => (l a).filter (test a)) := by
  have hAlpha : ComputableIn O
      (fun z : α × (List β × β) => z.1) :=
    ComputableIn.fst (α := α) (β := List β × β)
  have hOuter : ComputableIn O
      (fun z : α × (List β × β) => z.2) :=
    ComputableIn.snd (α := α) (β := List β × β)
  have hAcc : ComputableIn O
      (fun z : α × (List β × β) => z.2.1) :=
    ((ComputableIn.fst (O := O) (α := List β) (β := β)).comp
      hOuter).of_eq (fun _ => rfl)
  have hLetter : ComputableIn O
      (fun z : α × (List β × β) => z.2.2) :=
    ((ComputableIn.snd (O := O) (α := List β) (β := β)).comp
      hOuter).of_eq (fun _ => rfl)
  have hTest := htest.comp hAlpha hLetter
  have hAppendFunction : ComputableIn₂ O
      (fun xs : List β => fun b : β => xs ++ [b]) :=
    Computable.list_concat.computableIn₂
  have hAppend := hAppendFunction.comp hAcc hLetter
  have hSelected := variableRatioRelativeCond hTest hAppend hAcc
  have hStep : ComputableIn₂ O
      (fun a : α => fun z : List β × β =>
        bif test a z.2 then z.1 ++ [z.2] else z.1) :=
    hSelected.to₂
  have hFold := variableRatioRelativeFoldl
    l hl (fun _ => ([] : List β))
    (ComputableIn.const ([] : List β))
    (fun a z => bif test a z.2 then z.1 ++ [z.2] else z.1)
    hStep
  exact hFold.of_eq (fun a => by
    change
      (l a).foldl
        (fun s b => bif test a b then s ++ [b] else s) [] =
        (l a).filter (test a)
    rw [variableRatioFoldl_filter_eq]
    simp)
private theorem variableRatioRelativeBoolNot
    {O : Set (ℕ →. ℕ)}
    {α : Type*} [Primcodable α]
    {f : α → Bool}
    (hf : ComputableIn O f) :
    ComputableIn O (fun a => !f a) := by
  have hNot : ComputableIn O (fun b : Bool => !b) :=
    (Primrec.not.to_comp).computableIn
  exact hNot.comp hf

private theorem variableRatioCrossingBound_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A)
    (m₀ : ℕ) :
    ComputableIn {charOracle O} (variableRatioCrossingBoundFn S A m₀) := by
  have hR := (ComputableIn.fst (O := {charOracle O})
    (α := ℕ) (β := List (Fin k)))
  have hW := (ComputableIn.snd (O := {charOracle O})
    (α := ℕ) (β := List (Fin k)))
  have hAdd := (Primrec.nat_add.to_comp).computableIn₂ (O := {charOracle O})
  have hShift := hAdd.comp hR (ComputableIn.const (O := {charOracle O}) m₀)
  have hTime := hAdd.comp hShift (ComputableIn.const (O := {charOracle O}) 1)
  have hMass := (variableRatioWordApprox_computableIn O S A hA).comp
    (hW.pair hTime)
  have hThreshold := ((variableRatioThreshold_computable m₀).computableIn
    (O := {charOracle O})).comp hR
  have h := ComputableReals.primrec_ratLe.decide.to_comp.computableIn₂.comp
    hMass hThreshold
  exact h.of_eq (fun _ => rfl)
private theorem variableRatioCrossingPrefixTest_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A)
    (m₀ : ℕ) :
    ComputableIn₂ {charOracle O}
      (fun (z : ℕ × List (Fin k)) (j : ℕ) =>
        decide (variableWordProductApprox S A
          (z.2.take j) (z.1 + m₀ + 1) ≤
          variableStoppingThreshold z.1 m₀)) := by
  have hOuter : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingPrefixDomain k => z.1) :=
    ComputableIn.fst (O := {charOracle O}) (α := variableRatioCrossingDomain k) (β := ℕ)
  have hIndex : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingPrefixDomain k => z.2) :=
    ComputableIn.snd (O := {charOracle O}) (α := variableRatioCrossingDomain k) (β := ℕ)
  have hR : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingPrefixDomain k => z.1.1) :=
    ((ComputableIn.fst (O := {charOracle O})
      (α := ℕ) (β := List (Fin k))).comp hOuter).of_eq (fun _ => rfl)
  have hList : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingPrefixDomain k => z.1.2) :=
    ((ComputableIn.snd (O := {charOracle O})
      (α := ℕ) (β := List (Fin k))).comp hOuter).of_eq (fun _ => rfl)
  have hTake : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingPrefixDomain k => z.1.2.take z.2) :=
    ((Primrec.list_take.to_comp).computableIn₂.comp
      hIndex hList).of_eq (fun _ => rfl)
  have h := (variableRatioCrossingBound_computableIn O S A hA m₀).comp
    (hR.pair hTake)
  exact (h.of_eq (fun _ => rfl)).to₂
private theorem variableRatioCrossingPrefixAny_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A)
    (m₀ : ℕ) :
    ComputableIn {charOracle O}
      (fun z : ℕ × List (Fin k) =>
        (List.range z.2.length).any (fun j =>
          decide (variableWordProductApprox S A
            (z.2.take j) (z.1 + m₀ + 1) ≤
            variableStoppingThreshold z.1 m₀))) := by
  have hW : ComputableIn {charOracle O} (fun z : variableRatioCrossingDomain k => z.2) :=
    ComputableIn.snd (O := {charOracle O}) (α := ℕ) (β := List (Fin k))
  have hLength : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingDomain k => z.2.length) :=
    (Computable.list_length.computableIn.comp hW).of_eq (fun _ => rfl)
  have hRange : ComputableIn {charOracle O}
      (fun z : variableRatioCrossingDomain k => List.range z.2.length) :=
    ((Primrec.list_range.to_comp).computableIn.comp hLength).of_eq (fun _ => rfl)
  exact variableRatioRelativeListAny
    (fun z : variableRatioCrossingDomain k => List.range z.2.length) hRange
    (fun z j =>
      decide (variableWordProductApprox S A
        (z.2.take j) (z.1 + m₀ + 1) ≤
        variableStoppingThreshold z.1 m₀))
    (variableRatioCrossingPrefixTest_computableIn O S A hA m₀)
/-- The rational Boolean crossing test is computable relative to the oracle computing the approximation table. Lutz–Mayordomo (2008), Lemma 4.5(i) and Appendix C. -/
theorem variableRatioCrossingTest_computableIn {k : ℕ}
    (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputableIn O S A)
    (m₀ : ℕ) :
    ComputableIn {charOracle O}
      (fun z : ℕ × List (Fin k) =>
        variableRatioCrossingTest S A m₀ z.1 z.2) := by
  have hFirst := variableRatioCrossingBound_computableIn O S A hA m₀
  have hAny := variableRatioCrossingPrefixAny_computableIn O S A hA m₀
  have hNot := variableRatioRelativeBoolNot hAny
  have hAnd : ComputableIn₂ {charOracle O}
      (fun b c : Bool => b && c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp.computableIn₂ (O := {charOracle O})
  exact (hAnd.comp hFirst hNot).of_eq (fun _ => rfl)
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
  have happly : Computable₂
      (fun (v : Fin n → ℚ) (j : Fin n) => v j) :=
    Computable.fin_app
  have hfirst (j : Fin n) :
      Computable (fun z : variableRatioSquaredDistanceDomain n => z.1 j) := by
    have hProjection : Computable (fun z : variableRatioSquaredDistanceDomain n => z.1) :=
      Computable.fst (α := Fin n → ℚ) (β := Fin n → ℚ)
    have h := happly.comp hProjection (Computable.const j)
    exact h.of_eq fun _ => rfl
  have hsecond (j : Fin n) :
      Computable (fun z : variableRatioSquaredDistanceDomain n => z.2 j) := by
    have hProjection : Computable (fun z : variableRatioSquaredDistanceDomain n => z.2) :=
      Computable.snd (α := Fin n → ℚ) (β := Fin n → ℚ)
    have h := happly.comp hProjection (Computable.const j)
    exact h.of_eq fun _ => rfl
  have hterm (j : Fin n) :
      Computable (fun z : variableRatioSquaredDistanceDomain n => (z.1 j - z.2 j) ^ 2) := by
    have hsub := computable₂_ratSub.comp (hfirst j) (hsecond j)
    have hmul := computable₂_ratMul.comp hsub hsub
    exact hmul.of_eq (fun _ => by ring)
  have hsum := variableRatioFiniteRationalSum_computable n
      (fun j (z : variableRatioSquaredDistanceDomain n) => (z.1 j - z.2 j) ^ 2) hterm
  exact hsum.of_eq (fun _ => by simp [equalRatioSquaredDistance])
private theorem variableRatioNearbyRadius_computable :
    Computable (fun r : ℕ => (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2) := by
  have hPow : Computable (fun r : ℕ => ((2 : ℚ)⁻¹) ^ r) :=
    (variableRatioRatPow_computable.comp
      ((Computable.const ((2 : ℚ)⁻¹)).pair
        (Computable.id : Computable (fun r : ℕ => r)))).of_eq
        (fun _ => rfl)
  have hTwice : Computable
      (fun r : ℕ => (2 : ℚ) * ((2 : ℚ)⁻¹ ^ r)) :=
    (computable₂_ratMul.comp (Computable.const (2 : ℚ)) hPow).of_eq
      (fun _ => rfl)
  exact (computable₂_ratMul.comp hTwice hTwice).of_eq
    (fun _ => by ring)
private theorem variableRatioNearbySquaredDistance_computableIn {n k : ℕ}
    (O : Set ℕ) (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn₂ {charOracle O}
      (fun (z : ℕ × (Fin n → ℚ)) (w : List (Fin k)) =>
        equalRatioSquaredDistance z.2 (hub w)) := by
  have hOuter : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => z.1) :=
    ComputableIn.fst (O := {charOracle O})
      (α := variableRatioNearbyPoint n) (β := List (Fin k))
  have hWord : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => z.2) :=
    ComputableIn.snd (O := {charOracle O})
      (α := variableRatioNearbyPoint n) (β := List (Fin k))
  have hCenter : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => z.1.2) :=
    ((ComputableIn.snd (O := {charOracle O})
      (α := ℕ) (β := Fin n → ℚ)).comp hOuter).of_eq (fun _ => rfl)
  have hHub : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => hub z.2) := hhub.comp hWord
  exact (((variableRatioSquaredDistance_computable n).computableIn
    (O := {charOracle O})).comp (hCenter.pair hHub)).to₂
private theorem variableRatioNearbyDistanceTest_computableIn {n k : ℕ}
    (O : Set ℕ) (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn₂ {charOracle O}
      (fun (z : ℕ × (Fin n → ℚ)) (w : List (Fin k)) =>
        decide (equalRatioSquaredDistance z.2 (hub w) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
  have hOuter : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => z.1) :=
    ComputableIn.fst (O := {charOracle O})
      (α := variableRatioNearbyPoint n) (β := List (Fin k))
  have hPrecision : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => z.1.1) :=
    ((ComputableIn.fst (O := {charOracle O})
      (α := ℕ) (β := Fin n → ℚ)).comp hOuter).of_eq (fun _ => rfl)
  have hBound : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => (2 * ((2 : ℚ)⁻¹ ^ z.1.1)) ^ 2) :=
    ((variableRatioNearbyRadius_computable).computableIn
      (O := {charOracle O})).comp hPrecision
  have hDist : ComputableIn {charOracle O}
      (fun z : variableRatioNearbyDomain n k => equalRatioSquaredDistance z.1.2 (hub z.2)) :=
    variableRatioNearbySquaredDistance_computableIn O hub hhub
  exact ((ComputableReals.primrec_ratLe.decide.to_comp.computableIn₂.comp
    hDist hBound).of_eq (fun _ => rfl)).to₂
/-- The combined rational crossing and squared-distance test is computable relative to the oracle computing the approximation table and the rational hub. Lutz–Mayordomo (2008), Theorem 4.6. -/
private theorem variableRatioNearbyTestFn_computableIn {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (m₀ l : ℕ) (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn {charOracle O}
      (variableRatioNearbyTestFn S A m₀ l hub) := by
  have hOuter := (ComputableIn.fst (O := {charOracle O})
    (α := variableRatioNearbyPoint n) (β := List (Fin k)))
  have hWord := (ComputableIn.snd (O := {charOracle O})
    (α := variableRatioNearbyPoint n) (β := List (Fin k)))
  have hPrecision := (ComputableIn.fst (O := {charOracle O})
    (α := ℕ) (β := Fin n → ℚ)).comp hOuter
  have hShift := ((Primrec.nat_add.to_comp).computableIn₂).comp
    hPrecision (ComputableIn.const (O := {charOracle O}) l)
  have hCross := (variableRatioCrossingTest_computableIn
    O S.ratios A hA m₀).comp (hShift.pair hWord)
  have hDist := variableRatioNearbyDistanceTest_computableIn O hub hhub
  have hAnd :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp.computableIn₂ (O := {charOracle O})
  have h := hAnd.comp hCross hDist
  exact h.of_eq (fun _ => rfl)
/-- The combined rational crossing and squared-distance test is computable
relative to its approximation-table and hub oracle.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyTest_computableIn {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (m₀ l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn₂ {charOracle O}
      (fun (z : ℕ × (Fin n → ℚ)) (w : List (Fin k)) =>
        variableRatioCrossingTest S.ratios A m₀ (z.1 + l) w &&
          decide (equalRatioSquaredDistance z.2 (hub w) ≤
            (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
  have h := variableRatioNearbyTestFn_computableIn
    O S A hA m₀ l hub hhub
  exact (h.of_eq (fun _ => rfl)).to₂
/-- The rational nearby stopping-word list is computable relative to the oracle computing the approximation table and rational hub. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingList_computableIn {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ComputableIn {charOracle O}
      (fun z : ℕ × (Fin n → ℚ) =>
        variableRatioNearbyStoppingList S A m₀ hm₀ l z.1 hub z.2) := by
  have hR : Computable
      (fun z : variableRatioNearbyPoint n => z.1) :=
    Computable.fst (α := ℕ) (β := Fin n → ℚ)
  have hShift := Primrec.nat_add.to_comp.comp hR (Computable.const l)
  have hBound := (variableRatioStoppingWordBound_computable
    S.ratios A m₀ hm₀).comp hShift
  have hWords :=
    ((variableRatioFiniteWordsUpTo_computable k).comp hBound).computableIn
      (O := {charOracle O})
  have hTest := variableRatioNearbyTest_computableIn
    O S A hA m₀ l hub hhub
  have hFilter := variableRatioRelativeFilter
    (variableRatioNearbyWordsFn S A m₀ hm₀ l) hWords
    (fun z w => variableRatioNearbyTestFn S A m₀ l hub (z, w)) hTest
  refine hFilter.of_eq ?_
  intro z
  classical
  have hBool (w : List (Fin k)) :
      variableRatioCrossingTest S.ratios A m₀ (z.1 + l) w =
        decide (VariableStoppingCrossing S.ratios A m₀
          (z.1 + l) w) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      (variableRatioCrossingTest_iff S.ratios A m₀ (z.1 + l) w)
  have hPred (w : List (Fin k)) :
      variableRatioNearbyTestFn S A m₀ l hub (z, w) =
        decide
          (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2) := by
    simp only [variableRatioNearbyTestFn, hBool, Bool.decide_and]
  have hFilterEq :
      (variableRatioNearbyWordsFn S A m₀ hm₀ l z).filter
        (fun w => variableRatioNearbyTestFn S A m₀ l hub (z, w)) =
      (variableRatioNearbyWordsFn S A m₀ hm₀ l z).filter
        (fun w => decide
          (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2)) := by
    apply List.filter_congr
    intro w hw
    exact hPred w
  have hNoDup : (variableRatioNearbyWordsFn S A m₀ hm₀ l z).Nodup :=
    variableRatioFiniteWordsUpTo_nodup k
      (variableRatioNearbyBoundFn S A m₀ hm₀ l z)
  have hNoDupFiltered :
      ((variableRatioNearbyWordsFn S A m₀ hm₀ l z).filter
        (fun w : List (Fin k) => decide
          (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2))).Nodup :=
    hNoDup.filter (fun w : List (Fin k) => decide
      (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
        equalRatioSquaredDistance z.2 (hub w) ≤
          (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2))
  have hDedup :
      (variableRatioNearbyWordsFn S A m₀ hm₀ l z).filter
        (fun w => variableRatioNearbyTestFn S A m₀ l hub (z, w)) =
      ((variableRatioNearbyWordsFn S A m₀ hm₀ l z).filter
        (fun w : List (Fin k) => decide
          (VariableStoppingCrossing S.ratios A m₀ (z.1 + l) w ∧
            equalRatioSquaredDistance z.2 (hub w) ≤
              (2 * ((2 : ℚ)⁻¹ ^ z.1)) ^ 2))).dedup := by
    rw [hFilterEq]
    exact hNoDupFiltered.dedup.symm
  simpa only [variableRatioNearbyStoppingList,
    variableRatioNearbyWordsFn, variableRatioNearbyBoundFn,
    variableRatioNearbyTestFn] using hDedup
end
end Kolmogorov.PointToSet
