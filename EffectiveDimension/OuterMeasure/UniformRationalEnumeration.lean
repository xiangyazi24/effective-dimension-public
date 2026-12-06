/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalStageSemantics
/-! # Uniform effectiveness of the indexed rational witnesses

The finite wait computation is computable jointly in the program index, the
singleton budget, the waiting stage, and the finite point names.
-/

namespace Kolmogorov.PointToSet

variable {Q : Type*} [Primcodable Q]

private abbrev ReportArgs := (Nat.Partrec.Code × ℕ) × ℕ

private theorem primrec_uniformListEntry :
    Primrec (fun z : (ℕ × Nat.Partrec.Code) × (ℕ × List Q) =>
      boundedListReportEntry z.1.2 z.1.1 z.2.1 z.2.2) := by
  let D := (ℕ × Nat.Partrec.Code) × (ℕ × List Q)
  have hi : Primrec (Prod.fst : D → ℕ × Nat.Partrec.Code) := Primrec.fst
  have hs : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have hL : Primrec (fun z : D => z.2.2) := Primrec.snd.comp Primrec.snd
  have hinput : Primrec (fun z : D => Encodable.encode (z.2.1, canonicalReportNames z.2.2)) :=
    Primrec.encode.comp (hs.pair (primrec_canonicalReportNames.comp hL))
  exact primrec_rationalCodeEval.comp (hi.pair hinput)

/-- Reporting the admission of a stage is computable uniformly in the program
code, the common budget and the waiting and candidate stages. -/
theorem computable_reportAdmits_uniform (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (fun (a : (Nat.Partrec.Code × ℕ) × ℕ) (u : ℕ) =>
      boundedListReportAdmits a.1.1 a.1.2 window a.2 u) := by
  let V := ReportArgs × ℕ
  let B := ℕ × List Q
  have hp : Primrec (Prod.fst : V → ReportArgs) := Primrec.fst
  have hu : Primrec (Prod.snd : V → ℕ) := Primrec.snd
  have hcode : Primrec (fun z : V => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp hp)
  have hb : Primrec (fun z : V => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp hp)
  have ht : Primrec (fun z : V => z.1.2) := Primrec.snd.comp hp
  have hz : Primrec (fun z : V => (z.1.2,z.1.1.1)) := ht.pair hcode
  have hentry : Computable₂ (fun (z : V) (p : B) =>
        boundedListReportEntry z.1.1.1 z.1.2 p.1 p.2) :=
    (primrec_uniformListEntry.comp ((hz.comp Primrec.fst).pair Primrec.snd)).to_comp.to₂
  have hc := computable_reportPrefixAdmissible hb.to_comp hu.to_comp hentry (hw.comp hu.to_comp)
  have hle := (Primrec.nat_le.comp hu ht).decide.to_comp
  exact Primrec.and.to_comp.comp hle hc

/-- Listing all accepted stages is computable uniformly in the whole indexed
bounded-run input. -/
theorem computable_reportAccepted_uniform (window : ℕ → List Q) (hw : Computable window) :
    Computable (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      boundedListReportAccepted a.1.1 a.1.2 window a.2) := by
  let rows (a : ReportArgs) := List.range (a.2 + 1)
  let test (a : ReportArgs) (u : ℕ) :=
    (u, boundedListReportAdmits a.1.1 a.1.2 window a.2 u)
  have hr : Computable rows :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd)
  have ht : Computable₂ test :=
    (Computable.snd.pair (computable_reportAdmits_uniform window hw)).to₂
  have hm := @Computable.list_map ReportArgs ℕ (ℕ × Bool) _ _ _ rows test hr ht
  let pick (_ : List (ℕ × Bool)) (v : ℕ × Bool) := bif v.2 then some v.1 else none
  have hcond : Primrec₂ pick :=
    (Primrec.cond (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂
  have hf := Primrec.listFilterMap
    (Primrec.id : Primrec (id : List (ℕ × Bool) → List (ℕ × Bool))) hcond
  apply (hf.to_comp.comp hm).of_eq
  intro a
  change ((rows a).map (test a)).filterMap (pick []) = _
  unfold boundedListReportAccepted rows
  induction List.range (a.2 + 1) with
  | nil => rfl
  | cons u l ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
    unfold test pick at *
    cases hb : boundedListReportAdmits a.1.1 a.1.2 window a.2 u <;> simp_all

private def foldTop (_ : List ℚ) (p : ℚ × ℚ) : ℚ := max p.1 p.2

private theorem computable_foldTop : Computable₂ foldTop := by
  have hv : Computable (fun p : ℚ × ℚ => max p.1 p.2) := computable_ratMax
  exact (hv.comp Computable.snd).to₂

private theorem computable_reportCost_uniform (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (fun (a : ReportArgs) (L : List Q) =>
      boundedListReportCost a.1.1 a.1.2 window a.2 L) := by
  let A := ReportArgs × List Q
  let B := A × ℕ
  have hz : Computable (fun z : B => (z.1.1.2,z.1.1.1.1)) :=
    ((Computable.snd.comp Computable.fst).comp Computable.fst).pair
      (((Computable.fst.comp Computable.fst).comp Computable.fst).comp Computable.fst)
  have hL : Computable (fun z : B => z.1.2) := Computable.snd.comp Computable.fst
  have hs : Computable (Prod.snd : B → ℕ) := Computable.snd
  have hi : Computable (fun z : B => rationalReportIntersection z.1.2 (window z.2)) :=
    primrec_rationalReportIntersection.to_comp.comp hL (hw.comp hs)
  have he := primrec_uniformListEntry.to_comp.comp (hz.pair (hs.pair hi))
  have hv := (Computable.option_getD he (Computable.const (0 : ℚ))).to₂
  have ha : Computable (fun z : A =>
      boundedListReportAccepted z.1.1.1 z.1.1.2 window z.1.2) :=
    (computable_reportAccepted_uniform window hw).comp Computable.fst
  have hmax : Computable (fun L : List ℚ => L.foldl max 0) :=
    @Computable.list_foldl (List ℚ) ℚ ℚ _ _ _ id (fun _ => 0)
      foldTop Computable.id (Computable.const 0) computable_foldTop
  exact (hmax.comp (@Computable.list_map A ℕ ℚ _ _ _ _ _ ha hv)).to₂

/-- The rational cover witness is computable jointly in partial-recursive
program code, singleton budget, external wait and finite input. -/
theorem computable_reportStage_uniform (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (fun (a : (Nat.Partrec.Code × ℕ) × ℕ) (L : List Q) =>
      boundedListReportStage a.1.1 a.1.2 window a.2 L) :=
  computable_rationalListCoverMinimum _ (computable_reportCost_uniform window hw)

/-- The natural-index rational cover witness is uniformly computable in the
index, budget, stage, and finite list of points. -/
theorem computable_rationalIndexedReportStage :
    Computable₂ (fun (a : (ℕ × ℕ) × ℕ) (L : List Q) =>
      boundedListReportStage ((Encodable.decode a.1.1).getD Nat.Partrec.Code.zero)
        a.1.2 rationalReportWindow a.2 L) := by
  have hdec : Primrec (Encodable.decode (α := Nat.Partrec.Code)) := Primrec.decode
  let program (k : ℕ) : Nat.Partrec.Code := (Encodable.decode k).getD Nat.Partrec.Code.zero
  have hprog : Computable program :=
    Computable.option_getD hdec.to_comp (Computable.const Nat.Partrec.Code.zero)
  let B := (ℕ × ℕ) × ℕ
  let U := B × List Q
  have hfst : Computable (Prod.fst : U → B) := Computable.fst
  have hs : Computable (fun z : U => z.1.2) := Computable.snd.comp hfst
  have hp : Computable (fun z : U => program z.1.1.1) :=
    hprog.comp (Computable.fst.comp (Computable.fst.comp hfst))
  have hb : Computable (fun z : U => z.1.1.2) := Computable.snd.comp (Computable.fst.comp hfst)
  have hargs : Computable (fun z : U => ((program z.1.1.1,z.1.1.2),z.1.2)) :=
    (hp.pair hb).pair hs
  exact ((computable_reportStage_uniform rationalReportWindow
    primrec_rationalReportWindow.to_comp).comp hargs Computable.snd).to₂

end Kolmogorov.PointToSet
