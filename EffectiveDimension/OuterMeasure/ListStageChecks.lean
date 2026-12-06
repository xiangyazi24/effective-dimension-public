/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CanonicalRationalReport
/-! # Effective finite list checks

Rational folds and Boolean quantifiers on computably generated finite lists
provide the executable checks of a finite report prefix.
-/

namespace Kolmogorov.PointToSet

/-- A finite conjunction over a computably generated list and computable
predicate is computable. -/
theorem computable_listAll {A B : Type*} [Primcodable A] [Primcodable B]
    {xs : A → List B} {test : A → B → Bool}
    (hxs : Computable xs) (htest : Computable₂ test) :
    Computable (fun a => (xs a).all (test a)) := by
  have hbase : Primrec (fun l : List Bool => l.all id) :=
    Kolmogorov.list_all_primrec Primrec.id (Primrec.snd : Primrec (Prod.snd : List Bool × Bool → Bool)).to₂
  have hmap := @Computable.list_map A B Bool _ _ _ xs test hxs htest
  apply (hbase.to_comp.comp hmap).of_eq
  intro a
  simp [List.all_map]

private def ratListAdd (_ : List ℚ) (p : ℚ × ℚ) : ℚ := p.1+p.2

private theorem computable_ratListAdd : Computable₂ ratListAdd := by
  have h : Computable (fun p : ℚ × ℚ => p.1+p.2) := Kolmogorov.computable₂_ratAdd
  have hs : Computable (Prod.snd : List ℚ × (ℚ × ℚ) → ℚ × ℚ) := Computable.snd
  exact h.comp hs

/-- Summing a finite list of rationals is computable. -/
theorem computable_ratListSum : Computable (List.sum : List ℚ → ℚ) := by
  have hi : Computable (id : List ℚ → List ℚ) := Computable.id
  have hz : Computable (fun _ : List ℚ => (0 : ℚ)) := Computable.const 0
  have hc := @Computable.list_foldl (List ℚ) ℚ ℚ _ _ _ id (fun _ => 0)
    ratListAdd hi hz computable_ratListAdd
  exact hc.of_eq fun L => by
    change L.foldl (·+·) 0 = L.sum
    rw [List.foldl_eq_foldr_reverse]
    simpa [add_comm, List.sum_reverse] using (List.sum_eq_foldr (l := L.reverse)).symm

private def ratListMinStep (_ : ℚ × List ℚ) (p : ℚ × ℚ) : ℚ := min p.1 p.2

private theorem computable_ratListMinStep : Computable₂ ratListMinStep := by
  have h : Computable (fun p : ℚ × ℚ => min p.1 p.2) := computable_ratMin
  have hs : Computable (Prod.snd : (ℚ × List ℚ) × (ℚ × ℚ) → ℚ × ℚ) := Computable.snd
  exact h.comp hs

/-- A rational minimum with an explicit finite fallback is computable.
The fallback need not be a member of the proposed list. -/
theorem computable_ratListMin :
    Computable (fun p : ℚ × List ℚ => p.2.foldl min p.1) := by
  have hl : Computable (Prod.snd : ℚ × List ℚ → List ℚ) := Computable.snd
  have hi : Computable (Prod.fst : ℚ × List ℚ → ℚ) := Computable.fst
  exact @Computable.list_foldl (ℚ × List ℚ) ℚ ℚ _ _ _ Prod.snd Prod.fst ratListMinStep
    hl hi computable_ratListMinStep

variable {Q : Type*} [Primcodable Q]

private def stageCheckName (q : Q) : ℕ :=
  @Encodable.encode Q (@Primcodable.toEncodable Q _) q

private theorem stageCheckName_injective : Function.Injective (stageCheckName : Q → ℕ) :=
  Encodable.encode_injective

/-- List inclusion is checked by finite membership on natural codes. -/
def reportListSubset (A B : List Q) : Bool :=
  (A.map stageCheckName).all (fun q => decide (q ∈ B.map stageCheckName))

/-- The Boolean inclusion test is exactly membership-based list inclusion. -/
theorem reportListSubset_eq_true {A B : List Q} :
    reportListSubset A B = true ↔ A ⊆ B := by
  rw [reportListSubset, List.all_eq_true]
  constructor
  · intro h q hq
    have hq' : stageCheckName q ∈ A.map stageCheckName :=
      List.mem_map.2 ⟨q,hq,rfl⟩
    obtain ⟨q', hq', hqq'⟩ := List.mem_map.1 (of_decide_eq_true (h _ hq'))
    exact (stageCheckName_injective hqq') ▸ hq'
  · intro h n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
    exact decide_eq_true (List.mem_map.2 ⟨q,h hq,rfl⟩)

/-- The list inclusion checker is primitive recursive on typed lists. -/
theorem primrec_reportListSubset : Primrec₂ (reportListSubset : List Q → List Q → Bool) := by
  have hmap : Primrec (fun L : List Q => L.map stageCheckName) :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  exact (Kolmogorov.list_all_primrec
    (hmap.comp (Primrec.fst : Primrec (Prod.fst : List Q × List Q → List Q)))
    ((Kolmogorov.listMemDecide_primrec (β := ℕ)).comp Primrec.snd
      (hmap.comp (Primrec.snd.comp Primrec.fst))).to₂).to₂

/-- A completed row has every list entry halted and in the unit interval. -/
def reportRowAdmissible (entry : List Q → Option ℚ) (subsets : List (List Q)) : Bool :=
  subsets.all (fun L => (entry L).isSome &&
    decide ((0 : ℚ) ≤ (entry L).getD 0) && decide ((entry L).getD 0 ≤ (1 : ℚ)))

omit [Primcodable Q] in
/-- The Boolean completed-row test captures exactly the halted unit-interval
condition on every listed subset. -/
theorem reportRowAdmissible_eq_true {entry : List Q → Option ℚ}
    {subsets : List (List Q)} :
    reportRowAdmissible entry subsets = true ↔
      ∀ L ∈ subsets, ∃ a : ℚ, entry L = some a ∧ 0 ≤ a ∧ a ≤ 1 := by
  simp only [reportRowAdmissible, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h L hL
    specialize h L hL
    cases he : entry L with
    | none => simp [he] at h
    | some a => exact ⟨a, rfl, by simpa [he] using h.1.2, by simpa [he] using h.2⟩
  · intro h L hL
    obtain ⟨a, ha, h0, h1⟩ := h L hL
    simp [ha, h0, h1]

/-- Effective checks of a completed row with typed bounded output. -/
theorem computable_reportRowAdmissible {A : Type*} [Primcodable A]
    {entry : A → List Q → Option ℚ} {subsets : A → List (List Q)}
    (he : Computable₂ entry) (hs : Computable subsets) :
    Computable (fun a => reportRowAdmissible (entry a) (subsets a)) := by
  have hv := Computable.option_getD he (Computable.const (0 : ℚ))
  have hsome : Computable (Option.isSome : Option ℚ → Bool) := Primrec.option_isSome.to_comp
  have h0 := computable_ratLe.comp (Computable.const 0) hv
  have h1 := computable_ratLe.comp hv (Computable.const 1)
  have ha := (Primrec.and.to_comp.comp (hsome.comp he) h0)
  have ht := (Primrec.and.to_comp.comp ha h1).to₂
  exact computable_listAll hs ht

/-- Check the set-monotonic comparison between every comparable pair
of listed pieces in an earlier and a later report row. -/
def reportRowsOrdered (earlier later : List Q → ℚ) (pieces : List (List Q)) : Bool :=
  pieces.all (fun L => pieces.all (fun K =>
    !reportListSubset L K || decide (earlier L ≤ later K)))

/-- The pair checker asserts all and only the list-inclusion comparisons. -/
theorem reportRowsOrdered_eq_true {earlier later : List Q → ℚ} {pieces : List (List Q)} :
    reportRowsOrdered earlier later pieces = true ↔
      ∀ L ∈ pieces, ∀ K ∈ pieces, L ⊆ K → earlier L ≤ later K := by
  simp only [reportRowsOrdered, List.all_eq_true]
  constructor
  · intro h L hL K hK hLK
    have ht := reportListSubset_eq_true.2 hLK
    simpa [ht] using h L hL K hK
  · intro h L hL K hK
    by_cases hLK : L ⊆ K
    · simp [reportListSubset_eq_true.2 hLK, h L hL K hK hLK]
    · have hf : reportListSubset L K = false := by
        cases hb : reportListSubset L K
        · rfl
        · exact (hLK (reportListSubset_eq_true.1 hb)).elim
      simp [hf]

/-- The finite pair checker is computable when its two rational rows are
computable and the list of candidate pieces is computed. -/
theorem computable_reportRowsOrdered {A : Type*} [Primcodable A]
    {earlier later : A → List Q → ℚ} {pieces : A → List (List Q)}
    (he : Computable₂ earlier) (hl : Computable₂ later) (hp : Computable pieces) :
    Computable (fun a => reportRowsOrdered (earlier a) (later a) (pieces a)) := by
  let U := A × List Q
  have hout : Computable (Prod.fst : U → A) := Computable.fst
  have hb : Computable (fun a : U => pieces a.1) := hp.comp hout
  have hleft : Computable (Prod.fst : U × List Q → U) := Computable.fst
  have hright : Computable (Prod.snd : U × List Q → List Q) := Computable.snd
  have hA : Computable (fun z : U × List Q => z.1.1) := hout.comp hleft
  have hL : Computable (fun z : U × List Q => z.1.2) :=
    (Computable.snd : Computable (Prod.snd : U → List Q)).comp hleft
  have hs : Computable (fun z : U × List Q => reportListSubset z.1.2 z.2) :=
    primrec_reportListSubset.to_comp.comp hL hright
  have he' : Computable (fun z : U × List Q => earlier z.1.1 z.1.2) := he.comp hA hL
  have hl' : Computable (fun z : U × List Q => later z.1.1 z.2) := hl.comp hA hright
  have ht : Computable₂ (fun z : U => fun K : List Q =>
      !reportListSubset z.2 K || decide (earlier z.1 z.2 ≤ later z.1 K)) :=
    (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hs)
      (computable_ratLe.comp he' hl')).to₂
  have hc := @computable_listAll U (List Q) _ _ _ _ hb ht
  exact @computable_listAll A (List Q) _ _ _ _ hp hc

/-- Check a singleton budget on a supplied finite list of point names. -/
def reportListBudget (bound : ℕ) (value : List Q → ℚ) (L : List Q) : Bool :=
  decide ((L.map (fun q => value [q])).sum ≤ (bound : ℚ))

omit [Primcodable Q] in
/-- The budget checker compares the sum of listed singleton values with the budget. -/
theorem reportListBudget_eq_true {bound : ℕ} {value : List Q → ℚ} {L : List Q} :
    reportListBudget bound value L = true ↔
      (L.map (fun q => value [q])).sum ≤ (bound : ℚ) := by
  simp [reportListBudget]

/-- The list-indexed singleton budget check is computable. -/
theorem computable_reportListBudget {A : Type*} [Primcodable A]
    {bound : A → ℕ} {value : A → List Q → ℚ} {L : A → List Q}
    (hb : Computable bound) (hv : Computable₂ value) (hL : Computable L) :
    Computable (fun a => reportListBudget (bound a) (value a) (L a)) := by
  have hsingleton : Computable (fun q : Q => [q]) :=
    Computable.list_cons.comp Computable.id (Computable.const [])
  have he : Computable₂ (fun a q => value a [q]) :=
    (hv.comp Computable.fst (hsingleton.comp Computable.snd)).to₂
  have hm := @Computable.list_map A Q ℚ _ _ _ L _ hL he
  exact computable_ratLe.comp (computable_ratListSum.comp hm)
    (Kolmogorov.computable_nat_to_rat.comp hb)

/-- Check a rectangular report prefix on the finite subsets of the canonical
window list, including both stage and represented-set order. -/
def reportPrefixAdmissible (budget u : ℕ) (entry : ℕ → List Q → Option ℚ)
    (window : List Q) : Bool :=
  let names := canonicalReportNames window
  let pieces := names.sublists'
  let rows := List.range (u + 1)
  let value (s : ℕ) (L : List Q) := (entry s L).getD 0
  (rows.all (fun s =>
    reportRowAdmissible (entry s) pieces &&
      decide (value s [] ≤ 0) && decide (0 ≤ value s []))) &&
  (rows.all (fun s => rows.all (fun t =>
    !decide (s ≤ t) || reportRowsOrdered (value s) (value t) pieces))) &&
  reportListBudget budget (value u) names

/-- The executable prefix check enforces every halted unit-interval row,
all comparable stage/set entries, zero empty input and the common budget. -/
theorem reportPrefixAdmissible_eq_true (budget u : ℕ) (entry : ℕ → List Q → Option ℚ)
    (window : List Q) :
    reportPrefixAdmissible budget u entry window = true ↔
      let names := canonicalReportNames window
      let pieces := names.sublists'
      let value (s : ℕ) (L : List Q) := (entry s L).getD 0
      (∀ s ≤ u, (∀ L ∈ pieces, ∃ a : ℚ, entry s L = some a ∧ 0 ≤ a ∧ a ≤ 1) ∧
        value s [] = 0) ∧
      (∀ s ≤ u, ∀ t ≤ u, s ≤ t → ∀ L ∈ pieces, ∀ K ∈ pieces,
        L ⊆ K → value s L ≤ value t K) ∧
      (names.map (fun q => value u [q])).sum ≤ (budget : ℚ) := by
  simp only [reportPrefixAdmissible, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, reportRowAdmissible_eq_true, reportListBudget_eq_true,
    ← Nat.le_iff_lt_add_one]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨?_, ?_, h3⟩
    · intro s hs
      obtain ⟨⟨hc,hz₁⟩,hz₂⟩ := h1 s hs
      exact ⟨hc, le_antisymm hz₁ hz₂⟩
    · intro s hs t ht hst
      exact reportRowsOrdered_eq_true.1 (by simpa [hst] using h2 s hs t ht)
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨?_,?_⟩,h3⟩
    · intro s hs
      obtain ⟨hc,hz⟩ := h1 s hs
      exact ⟨⟨hc,hz.le⟩,hz.ge⟩
    · intro s hs t ht
      by_cases hst : s ≤ t
      · simp [hst, reportRowsOrdered_eq_true.2 (h2 s hs t ht hst)]
      · simp [hst]

/-- All parts of the rectangular check operate on computably generated data.
The candidate family is the canonical window and its finite sublists. -/
theorem computable_reportPrefixAdmissible {A : Type*} [Primcodable A]
    {budget upper : A → ℕ} {entry : A → ℕ × List Q → Option ℚ}
    {window : A → List Q} (hb : Computable budget) (hu : Computable upper)
    (he : Computable₂ entry) (hw : Computable window) :
    Computable (fun a =>
      reportPrefixAdmissible (budget a) (upper a) (fun s L => entry a (s,L)) (window a)) := by
  let names (a : A) := canonicalReportNames (window a)
  let pieces (a : A) := (names a).sublists'
  let rows (a : A) := List.range (upper a + 1)
  let value (a : A) (s : ℕ) (L : List Q) := (entry a (s,L)).getD 0
  have hn : Computable names := primrec_canonicalReportNames.to_comp.comp hw
  have hp : Computable pieces := primrec_listSublists.to_comp.comp hn
  have hr : Computable rows :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hu)
  have hv : Computable₂ (fun (a : A) (p : ℕ × List Q) => value a p.1 p.2) :=
    (Computable.option_getD he (Computable.const (0 : ℚ))).to₂
  let S := A × ℕ
  let T := S × ℕ
  have haS : Computable (Prod.fst : S → A) := Computable.fst
  have hsS : Computable (Prod.snd : S → ℕ) := Computable.snd
  have haT : Computable (fun x : T => x.1.1) := haS.comp Computable.fst
  have hsT : Computable (fun x : T => x.1.2) := hsS.comp Computable.fst
  have htT : Computable (Prod.snd : T → ℕ) := Computable.snd
  have heS : Computable₂ (fun z : S => fun L : List Q => entry z.1 (z.2,L)) :=
    (he.comp (haS.comp Computable.fst) ((hsS.comp Computable.fst).pair Computable.snd)).to₂
  have hcS : Computable (fun z : S => reportRowAdmissible (fun L => entry z.1 (z.2,L)) (pieces z.1)) :=
    computable_reportRowAdmissible heS (hp.comp haS)
  have hnilS : Computable (fun _ : S => ([] : List Q)) := Computable.const []
  have hargS : Computable (fun z : S => (z.2, ([] : List Q))) := hsS.pair hnilS
  have heNil : Computable (fun z : S => entry z.1 (z.2, ([] : List Q))) :=
    he.comp haS hargS
  have hzS : Computable (fun z : S => value z.1 z.2 []) :=
    Computable.option_getD heNil (Computable.const (0 : ℚ))
  have hfirst : Computable (fun a => (rows a).all (fun s =>
      reportRowAdmissible (fun L => entry a (s,L)) (pieces a) &&
        decide (value a s [] ≤ 0) && decide (0 ≤ value a s []))) :=
    @computable_listAll A ℕ _ _ _ _ hr <|
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp hcS (computable_ratLe.comp hzS (Computable.const 0)))
        (computable_ratLe.comp (Computable.const 0) hzS)).to₂
  have hrowsT : Computable (fun z : T =>
      reportRowsOrdered (value z.1.1 z.1.2) (value z.1.1 z.2) (pieces z.1.1)) :=
    computable_reportRowsOrdered
      (hv.comp (haT.comp Computable.fst) ((hsT.comp Computable.fst).pair Computable.snd)).to₂
      (hv.comp (haT.comp Computable.fst) ((htT.comp Computable.fst).pair Computable.snd)).to₂
      (hp.comp haT)
  have hguard : Computable (fun z : T => decide (z.1.2 ≤ z.2)) :=
    (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.to_comp
  have hmid : Computable (fun z : S => (rows z.1).all (fun t =>
      !decide (z.2 ≤ t) || reportRowsOrdered (value z.1 z.2) (value z.1 t) (pieces z.1))) :=
    @computable_listAll S ℕ _ _ _ _ (hr.comp haS)
      (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hguard) hrowsT).to₂
  have hsecond : Computable (fun a => (rows a).all (fun s => (rows a).all (fun t =>
      !decide (s ≤ t) || reportRowsOrdered (value a s) (value a t) (pieces a)))) :=
    @computable_listAll A ℕ _ _ _ _ hr hmid
  have hlast : Computable (fun a => reportListBudget (budget a) (value a (upper a)) (names a)) :=
    computable_reportListBudget hb
      (hv.comp Computable.fst ((hu.comp Computable.fst).pair Computable.snd)).to₂ hn
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hfirst hsecond) hlast

/-- Run the bounded report program on the canonical encoding of a list. -/
def boundedListReportEntry (code : Nat.Partrec.Code) (wait s : ℕ) (L : List Q) : Option ℚ :=
  primRationalCodeEval code wait (Encodable.encode (s, canonicalReportNames L))

/-- For each program index the typed bounded list evaluator is primitive recursive. -/
theorem primrec_boundedListReportEntry (code : Nat.Partrec.Code) :
    Primrec (fun z : ℕ × (ℕ × List Q) => boundedListReportEntry code z.1 z.2.1 z.2.2) := by
  let D := ℕ × (ℕ × List Q)
  have hw : Primrec (Prod.fst : D → ℕ) := Primrec.fst
  have hrow : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun z : D => z.2.2) := Primrec.snd.comp Primrec.snd
  have hargs : Primrec (fun z : D => (z.2.1, canonicalReportNames z.2.2)) :=
    hrow.pair (primrec_canonicalReportNames.comp hl)
  have he : Primrec (fun z : D => Encodable.encode (z.2.1, canonicalReportNames z.2.2)) :=
    Primrec.encode.comp hargs
  exact primrec_rationalCodeEval.comp ((hw.pair (Primrec.const code)).pair he)

/-- Test one internal stage using the external waiting bound and its
computably supplied finite window. -/
def boundedListReportAdmits (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait u : ℕ) : Bool :=
  decide (u ≤ wait) && reportPrefixAdmissible budget u (boundedListReportEntry code wait) (window u)

/-- The stage-admission Boolean is computable uniformly in the external
waiting bound and candidate stage, with the program and budget fixed. -/
theorem computable_boundedListReportAdmits (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (boundedListReportAdmits code budget window) := by
  let A := ℕ × ℕ
  let B := ℕ × List Q
  have hfst : Primrec (Prod.fst : A → ℕ) := Primrec.fst
  have hsnd : Primrec (Prod.snd : A → ℕ) := Primrec.snd
  have he : Computable₂ (fun (z : A) (p : B) => boundedListReportEntry code z.1 p.1 p.2) :=
    ((primrec_boundedListReportEntry code).comp
      ((hfst.comp (Primrec.fst : Primrec (Prod.fst : A × B → A))).pair Primrec.snd)).to_comp.to₂
  have hp := computable_reportPrefixAdmissible (Computable.const budget)
    hsnd.to_comp he (hw.comp hsnd.to_comp)
  have hn : Computable (fun z : A => decide (z.2 ≤ z.1)) :=
    (Primrec.nat_le.comp hsnd hfst).decide.to_comp
  exact Primrec.and.to_comp.comp hn hp

/-- List all internal stages accepted at a given external wait. -/
def boundedListReportAccepted (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait : ℕ) : List ℕ :=
  (List.range (wait + 1)).filter (boundedListReportAdmits code budget window wait)

/-- The list of accepted stages can be computed from the waiting bound. -/
theorem computable_boundedListReportAccepted (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Computable window) :
    Computable (boundedListReportAccepted code budget window) := by
  let rows (k : ℕ) := List.range (k + 1)
  let test (k u : ℕ) := (u, boundedListReportAdmits code budget window k u)
  have hr : Computable rows := Primrec.list_range.to_comp.comp Primrec.succ.to_comp
  have hc : Computable₂ test :=
    (Computable.snd.pair (computable_boundedListReportAdmits code budget window hw)).to₂
  have hm := @Computable.list_map ℕ ℕ (ℕ × Bool) _ _ _ rows test hr hc
  let pick (_ : List (ℕ × Bool)) (v : ℕ × Bool) := bif v.2 then some v.1 else none
  have hcond : Primrec₂ pick :=
    (Primrec.cond (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂
  have hfilter := Primrec.listFilterMap
    (Primrec.id : Primrec (id : List (ℕ × Bool) → List (ℕ × Bool))) hcond
  have hp := hfilter.to_comp.comp hm
  apply hp.of_eq
  intro k
  change ((rows k).map (test k)).filterMap (pick []) = _
  unfold boundedListReportAccepted
  unfold rows
  induction List.range (k + 1) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
    unfold test pick at *
    cases hb : boundedListReportAdmits code budget window k i <;> simp_all

end Kolmogorov.PointToSet
