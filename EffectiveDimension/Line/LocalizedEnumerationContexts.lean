/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedLineEnumerationTheorem

/-!
# Finite contexts for localized line enumeration

The point-grid word, integer search budget, and rational midpoint are
encoded as finite conditional strings without changing the ambient oracle.
See Stull (2022), Lemma 6.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Original advice, point-grid precision word, and integer
search budget. Stull (2022), Lemma 6. -/
def linePointBudgetContext
    (σ X : BitString) (r budget : ℕ) : BitString :=
  pairCode σ (pairCode (pairCode X (natBits r)) (natBits budget))

/-- The point-grid word and a dyadic midpoint-center/scale word.
Stull (2022), Lemma 6. -/
def lineMidpointTestWord
    (X center : BitString) (r m : ℕ) : BitString :=
  pairCode (pairCode X (natBits r))
    (pairCode center (natBits m))

/-- The original advice followed by the enriched point/center word
and the same integer search budget. Stull (2022), Lemma 6. -/
def lineMidpointBudgetContext
    (σ X center : BitString) (r m budget : ℕ) : BitString :=
  pairCode σ
    (pairCode (lineMidpointTestWord X center r m) (natBits budget))

/-- The outer advice of a point-budget context is unchanged.
Stull (2022), Lemma 6. -/
@[simp] theorem linePointBudgetContext_advice
    (σ X : BitString) (r budget : ℕ) :
    decodeFirst (linePointBudgetContext σ X r budget) = σ := by
  simp only [linePointBudgetContext, decodeFirst_pairCode]

/-- The rational point-grid code is recovered without reading
the integer budget. Stull (2022), Lemma 6. -/
@[simp] theorem linePointBudgetContext_grid
    (σ X : BitString) (r budget : ℕ) :
    decodeFirst
      (decodeFirst (decodeSecond
        (linePointBudgetContext σ X r budget))) = X := by
  simp only [linePointBudgetContext, decodeSecond_pairCode,
    decodeFirst_pairCode]

/-- The midpoint-enriched context exposes its center code.
Stull (2022), Lemma 6. -/
@[simp] theorem lineMidpointBudgetContext_center
    (σ X center : BitString) (r m budget : ℕ) :
    decodeFirst
      (decodeSecond
        (decodeFirst
          (decodeSecond
            (lineMidpointBudgetContext σ X center r m budget)))) =
      center := by
  simp only [lineMidpointBudgetContext, lineMidpointTestWord,
    decodeSecond_pairCode, decodeFirst_pairCode]

/-- The midpoint-enriched context exposes its point word.
Stull (2022), Lemma 6. -/
@[simp] theorem lineMidpointBudgetContext_pointWord
    (σ X center : BitString) (r m budget : ℕ) :
    decodeFirst (decodeFirst
      (decodeSecond
        (lineMidpointBudgetContext σ X center r m budget))) =
      pairCode X (natBits r) := by
  simp only [lineMidpointBudgetContext, lineMidpointTestWord,
    decodeSecond_pairCode, decodeFirst_pairCode]

/-- Recover the point-grid code and the original finite advice
from a point-budget condition. Stull (2022), Lemma 6. -/
def linePointGridCondition (z : BitString) : BitString :=
  pairCode
    (decodeFirst (decodeFirst (decodeSecond z)))
    (decodeFirst z)

/-- The point-grid condition is a computable transformation
of finite strings. Stull (2022), Lemma 6. -/
theorem linePointGridCondition_computable :
    Computable linePointGridCondition := by
  have htail : Computable (fun z : BitString => decodeSecond z) :=
    decodeSecond_computable
  have hword : Computable (fun z : BitString =>
      decodeFirst (decodeSecond z)) := by
    have h := decodeFirst_computable.comp htail
    exact h
  have hpoint : Computable (fun z : BitString =>
      decodeFirst (decodeFirst (decodeSecond z))) := by
    have h := decodeFirst_computable.comp hword
    exact h
  have hargs : Computable (fun z : BitString =>
      (decodeFirst (decodeFirst (decodeSecond z)), decodeFirst z)) := by
    have h := hpoint.pair decodeFirst_computable
    exact h
  have h := pairCode_computable.comp hargs
  exact h

/-- A point-budget context determines the point grid and original
advice in that order. Stull (2022), Lemma 6. -/
@[simp] theorem linePointGridCondition_spec
    (σ X : BitString) (r budget : ℕ) :
    linePointGridCondition
      (linePointBudgetContext σ X r budget) = pairCode X σ := by
  simp only [linePointGridCondition, linePointBudgetContext_grid,
    linePointBudgetContext_advice]

/-- Adjoin a center/scale word to the existing point-budget
word while retaining its advice and budget. Stull (2022), Lemma 6. -/
def lineAdjoinMidpoint (z : BitString) : BitString :=
  let base := decodeFirst z
  let centerScale := decodeSecond z
  pairCode (decodeFirst base)
    (pairCode
      (pairCode (decodeFirst (decodeSecond base)) centerScale)
      (decodeSecond (decodeSecond base)))

/-- Adjoining finite center/scale information is computable.
Stull (2022), Lemma 6. -/
theorem lineAdjoinMidpoint_computable : Computable lineAdjoinMidpoint := by
  have hbase : Computable (fun z : BitString => decodeFirst z) :=
    decodeFirst_computable
  have hcenterScale : Computable (fun z : BitString => decodeSecond z) :=
    decodeSecond_computable
  have hadvice : Computable (fun z : BitString =>
      decodeFirst (decodeFirst z)) := by
    have h := decodeFirst_computable.comp hbase
    exact h
  have hbaseTail : Computable (fun z : BitString =>
      decodeSecond (decodeFirst z)) := by
    have h := decodeSecond_computable.comp hbase
    exact h
  have hpointWord : Computable (fun z : BitString =>
      decodeFirst (decodeSecond (decodeFirst z))) := by
    have h := decodeFirst_computable.comp hbaseTail
    exact h
  have hbudgetWord : Computable (fun z : BitString =>
      decodeSecond (decodeSecond (decodeFirst z))) := by
    have h := decodeSecond_computable.comp hbaseTail
    exact h
  have hpointCenter : Computable (fun z : BitString =>
      pairCode (decodeFirst (decodeSecond (decodeFirst z)))
        (decodeSecond z)) := by
    have h := pairCode_computable.comp (hpointWord.pair hcenterScale)
    exact h
  have hwordBudget : Computable (fun z : BitString =>
      pairCode
        (pairCode (decodeFirst (decodeSecond (decodeFirst z)))
          (decodeSecond z))
        (decodeSecond (decodeSecond (decodeFirst z)))) := by
    have h := pairCode_computable.comp (hpointCenter.pair hbudgetWord)
    exact h
  have h := pairCode_computable.comp (hadvice.pair hwordBudget)
  exact h

/-- Adjoining a midpoint code produces exactly the enriched
search context. Stull (2022), Lemma 6. -/
@[simp] theorem lineAdjoinMidpoint_spec
    (σ X center : BitString) (r m budget : ℕ) :
    lineAdjoinMidpoint
      (pairCode (linePointBudgetContext σ X r budget)
        (pairCode center (natBits m))) =
    lineMidpointBudgetContext σ X center r m budget := by
  simp only [lineAdjoinMidpoint, linePointBudgetContext,
    lineMidpointBudgetContext, lineMidpointTestWord,
    decodeFirst_pairCode, decodeSecond_pairCode]

/-- Extract the midpoint code from the enriched finite
condition. Stull (2022), Lemma 6. -/
def lineMidpointConditionCenter (z : BitString) : BitString :=
  decodeFirst
    (decodeSecond (decodeFirst (decodeSecond z)))

/-- Extracting the midpoint center is computable.
Stull (2022), Lemma 6. -/
theorem lineMidpointConditionCenter_computable :
    Computable lineMidpointConditionCenter := by
  have htail : Computable (fun z : BitString => decodeSecond z) :=
    decodeSecond_computable
  have hword : Computable (fun z : BitString =>
      decodeFirst (decodeSecond z)) := by
    have h := decodeFirst_computable.comp htail
    exact h
  have hcenterScale : Computable (fun z : BitString =>
      decodeSecond (decodeFirst (decodeSecond z))) := by
    have h := decodeSecond_computable.comp hword
    exact h
  have h := decodeFirst_computable.comp hcenterScale
  exact h

/-- The center of an enriched context is precisely the code
used for the search test. Stull (2022), Lemma 6. -/
@[simp] theorem lineMidpointConditionCenter_spec
    (σ X center : BitString) (r m budget : ℕ) :
    lineMidpointConditionCenter
      (lineMidpointBudgetContext σ X center r m budget) = center := by
  simp only [lineMidpointConditionCenter,
    lineMidpointBudgetContext_center]

/-- Self-delimiting code of a midpoint center and its scale.
Stull (2022), Lemma 6. -/
def lineCenterScaleCode (z : BitString × ℕ) : BitString :=
  pairCode z.1 (natBits z.2)

/-- The center/scale code is computable.
Stull (2022), Lemma 6. -/
theorem lineCenterScaleCode_computable : Computable lineCenterScaleCode := by
  have hfst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hbits : Computable (fun z : BitString × ℕ => natBits z.2) := by
    have h := natBits_computable.comp hsnd
    exact h
  have hargs : Computable (fun z : BitString × ℕ =>
      (z.1, natBits z.2)) := by
    have h := hfst.pair hbits
    exact h
  have h := pairCode_computable.comp hargs
  exact h

end Kolmogorov.PointToSet
