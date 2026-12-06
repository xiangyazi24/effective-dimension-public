/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.ComputableFiniteSearch
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools

/-!
# Computable hitting selections on completed finite blocks

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. A completed block and a finite query list permit exhaustive search
for a cardinality-bounded hitting sublist. The test counts block positions,
so repeated entries count separately before selecting the hits.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The query list and block, followed by the threshold and output budget. -/
abbrev LineHittingSelectionInput := (List BitString × List BitString) × (ℕ × ℕ)

/-- The finite test for a candidate output list. Every query with at least
`threshold` compatible block positions must have a selected witness. -/
def lineFiniteHitValid (T : BitString → BitString → Bool)
    (z : LineHittingSelectionInput) (chosen : List BitString) : Bool :=
  decide (chosen.length ≤ z.2.2) &&
    z.1.1.all (fun q => decide ((z.1.2.filter (T q)).length < z.2.1) || chosen.any (T q))

/-- The executable test is exactly the bounded hitting predicate. -/
theorem lineFiniteHitValid_iff (T : BitString → BitString → Bool)
    (queries block : List BitString) (threshold budget : ℕ) (chosen : List BitString) :
    lineFiniteHitValid T ((queries, block), (threshold, budget)) chosen = true ↔
      chosen.length ≤ budget ∧
        ∀ q ∈ queries, threshold ≤ (block.filter (T q)).length →
          ∃ w ∈ chosen, T q w = true := by
  simp only [lineFiniteHitValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hlen, hcover⟩
    refine ⟨hlen, fun q hq hmore => ?_⟩
    exact (hcover q hq).resolve_left (not_lt_of_ge hmore)
  · rintro ⟨hlen, hcover⟩
    refine ⟨hlen, fun q hq => ?_⟩
    rcases lt_or_ge (block.filter (T q)).length threshold with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (hcover q hq hge)

/-- Filtering a finite list by a uniformly computable Boolean test is computable. -/
theorem lineFiniteFilter_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    Computable (fun p : BitString × List BitString => p.2.filter (T p.1)) :=
  Kolmogorov.computable_list_filter Computable.snd
    (hT.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂

private theorem lineFiniteAny_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    Computable (fun p : BitString × List BitString => p.2.any (T p.1)) :=
  Kolmogorov.computable_list_any Computable.snd
    (hT.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂

/-- Uniform decidability of the finite hitting test. -/
theorem lineFiniteHitValid_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    Computable (fun p : LineHittingSelectionInput × List BitString => lineFiniteHitValid T p.1 p.2) := by
  let Input := LineHittingSelectionInput × List BitString
  let Local := Input × BitString
  have hsel : Computable (fun p : Input => p.2) := Computable.snd
  have hfirst : Computable (fun p : Input => p.1) := Computable.fst
  have hlists : Computable (fun p : Input => p.1.1) := Computable.fst.comp hfirst
  have hparams : Computable (fun p : Input => p.1.2) := Computable.snd.comp hfirst
  have hqueries : Computable (fun p : Input => p.1.1.1) := Computable.fst.comp hlists
  have hblock : Computable (fun p : Input => p.1.1.2) := Computable.snd.comp hlists
  have hd : Computable (fun p : Input => p.1.2.1) := Computable.fst.comp hparams
  have hCap : Computable (fun p : Input => p.1.2.2) := Computable.snd.comp hparams
  have hsmall := Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hsel) hCap
  have hcount := Computable.list_length.comp ((lineFiniteFilter_computable T hT).comp
    (Computable.snd.pair (hblock.comp Computable.fst) : Computable (fun p : Local => (p.2, p.1.1.1.2))))
  have hmiss := Primrec.nat_lt.decide.to_comp.comp hcount (hd.comp Computable.fst)
  have hhit := (lineFiniteAny_computable T hT).comp
    (Computable.snd.pair (hsel.comp Computable.fst) : Computable (fun p : Local => (p.2, p.1.2)))
  have hlocal := Primrec.or.to_comp.comp hmiss hhit
  let Step := Input × (BitString × Bool)
  have harg : Computable (fun p : Step => (p.1, p.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hbase : Computable (fun p : Step => p.2.2) := Computable.snd.comp Computable.snd
  have hstep := (Primrec.and.to_comp.comp (hlocal.comp harg) hbase).to₂
  have hallFold := Computable.list_foldr hqueries (Computable.const true) hstep
  have hall : Computable (fun p : Input => p.1.1.1.all (fun q =>
      decide ((p.1.1.2.filter (T q)).length < p.1.2.1) || p.2.any (T q))) := by
    refine hallFold.of_eq fun p => ?_
    let test (q : BitString) := decide ((p.1.1.2.filter (T q)).length < p.1.2.1) || p.2.any (T q)
    change p.1.1.1.foldr (fun q rest => test q && rest) true = p.1.1.1.all test
    generalize p.1.1.1 = qs
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.foldr_cons, List.all_cons, ih]
  exact (Primrec.and.to_comp.comp hsmall hall).of_eq fun _ => rfl

/-- Exhaustive finite search for a passing value sublist of the block.
The search defaults to the empty list. -/
def lineFiniteHitSelect (T : BitString → BitString → Bool)
    (z : LineHittingSelectionInput) : List BitString :=
  z.1.2.sublists'.foldr (fun candidate rest =>
    bif lineFiniteHitValid T z candidate then candidate else rest) []

/-- The finite search is computable uniformly in the block and parameters. -/
theorem lineFiniteHitSelect_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    Computable (lineFiniteHitSelect T) := by
  let Z := LineHittingSelectionInput
  let Step := Z × (List BitString × List BitString)
  have hblock : Computable (fun z : Z => z.1.2) := Computable.snd.comp Computable.fst
  have hsub := primrec_listSublists.to_comp.comp hblock
  have hc : Computable (fun p : Step => p.2.1) := Computable.fst.comp Computable.snd
  have hr : Computable (fun p : Step => p.2.2) := Computable.snd.comp Computable.snd
  have hv := (lineFiniteHitValid_computable T hT).comp
    ((Computable.fst : Computable (@Prod.fst Z (List BitString × List BitString))).pair hc)
  exact (Computable.list_foldr hsub (Computable.const ([] : List BitString))
    (Computable.cond hv hc hr).to₂).of_eq fun _ => rfl

private theorem lineFiniteHitSelect_fold_valid (test : List BitString → Bool)
    (rows : List (List BitString))
    (hex : ∃ candidate ∈ rows, test candidate = true) :
    let out := rows.foldr (fun candidate rest => bif test candidate then candidate else rest) []
    out ∈ rows ∧ test out = true := by
  induction rows with
  | nil =>
      obtain ⟨candidate, hmem, _⟩ := hex
      simp at hmem
  | cons row rows ih =>
      simp only [List.foldr_cons]
      cases ht : test row with
      | true => exact ⟨by simp, ht⟩
      | false =>
        obtain ⟨candidate, hc, hvalid⟩ := hex
        have hrest : candidate ∈ rows := by
          rcases List.mem_cons.mp hc with rfl | hm
          · simp [ht] at hvalid
          · exact hm
        obtain ⟨hm, hv⟩ := ih ⟨candidate, hrest, hvalid⟩
        exact ⟨List.mem_cons_of_mem _ hm, hv⟩

/-- Any finite witness to the budget suffices for the computable search to
return a hitting sublist within that budget. -/
theorem lineFiniteHitSelect_spec (T : BitString → BitString → Bool) (z : LineHittingSelectionInput)
    (hex : ∃ chosen : List BitString, chosen.Sublist z.1.2 ∧ lineFiniteHitValid T z chosen = true) :
    (lineFiniteHitSelect T z).Sublist z.1.2 ∧ lineFiniteHitValid T z (lineFiniteHitSelect T z) = true := by
  obtain ⟨chosen, hsub, hvalid⟩ := hex
  have hex' : ∃ ys ∈ z.1.2.sublists', lineFiniteHitValid T z ys = true :=
    ⟨chosen, List.mem_sublists'.mpr hsub, hvalid⟩
  obtain ⟨hmem, hhit⟩ := lineFiniteHitSelect_fold_valid (lineFiniteHitValid T z) z.1.2.sublists' hex'
  exact ⟨List.mem_sublists'.mp hmem, hhit⟩

/-- An empty completed-block input emits no word. -/
theorem lineFiniteHitSelect_nil_block (T : BitString → BitString → Bool)
    (queries : List BitString) (d budget : ℕ) :
    lineFiniteHitSelect T ((queries, []), (d, budget)) = [] := by
  simp [lineFiniteHitSelect]

end Kolmogorov.PointToSet
