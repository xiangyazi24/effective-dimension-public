/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalCoverSearch
/-! # Rational stage semantics

The list-based evaluator and the finite-set validator read the same canonical
codes. Their accepted rows and finite-cover values agree on every input.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped Topology
open scoped ENNReal BigOperators

variable {Q : Type*} [Primcodable Q] [DecidableEq Q]

private theorem canonicalNames_finset (L : List Q) :
    (canonicalReportNames L).toFinset = L.toFinset := by
  ext q
  simp [mem_canonicalReportNames]

omit [Primcodable Q] in
private theorem list_subset_iff {L M : List Q} :
    L ⊆ M ↔ L.toFinset ⊆ M.toFinset := by
  simp [Finset.subset_iff, List.subset_def]

/-- The list and finite-set inputs to bounded evaluation encode the same
canonical set of points. -/
theorem boundedListReportEntry_eq_eval (code : Nat.Partrec.Code) (wait s : ℕ)
    (L : List Q) :
    boundedListReportEntry code wait s L =
      (boundedPrimRationalTableOfCode code canonicalReportInput).eval wait s L.toFinset := by
  change primRationalCodeEval code wait (Encodable.encode (s, canonicalReportNames L)) =
    primRationalCodeEval code wait (Encodable.encode (s, canonicalReportNames L.toFinset.toList))
  rw [canonicalReportNames_ext (M := L.toFinset.toList)
    (by intro q; simp)]

private theorem window_budget (W : List Q) (v : Finset Q → ℚ) :
    ((canonicalReportNames W).map (fun q => v {q})).sum =
      ∑ q ∈ W.toFinset, v {q} := by
  rw [← canonicalNames_finset W]
  simp only [Finset.sum, List.toFinset_val,
    List.dedup_eq_self.2 (canonicalReportNames_nodup W), Multiset.map_coe]
  rfl

/-- The accepted-list evaluator implements exactly the finset validator's
bounded rectangular-prefix gate. -/
theorem mem_boundedListReportAccepted_iff (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait u : ℕ) :
    u ∈ boundedListReportAccepted code budget window wait ↔
      u ∈ (boundedPrimRationalTableOfCode code canonicalReportInput).accepted
        (fun s => (window s).toFinset) budget wait := by
  classical
  let W := window u
  let N := canonicalReportNames W
  let e (s : ℕ) (A : Finset Q) :=
    (boundedPrimRationalTableOfCode code canonicalReportInput).eval wait s A
  let v (s : ℕ) (A : Finset Q) := (e s A).getD 0
  have hnames : N.toFinset = W.toFinset := canonicalNames_finset W
  have he (s : ℕ) (L : List Q) :
      boundedListReportEntry code wait s L = e s L.toFinset :=
    boundedListReportEntry_eq_eval code wait s L
  have hp (L : List Q) (hL : L ∈ N.sublists') : L.toFinset ⊆ W.toFinset := by
    rw [← hnames]
    exact list_subset_iff.1 (List.mem_sublists'.1 hL).subset
  have hname (A : Finset Q) (hA : A ⊆ W.toFinset) :
      canonicalReportNames A.toList ∈ N.sublists' :=
    List.mem_sublists'.2 (canonicalReportNames_sublist
      (fun _ hq => List.mem_toFinset.1 (hA (Finset.mem_toList.1 hq))))
  have hto (A : Finset Q) : (canonicalReportNames A.toList).toFinset = A := by
    simp [canonicalNames_finset]
  have hbudget :
      (N.map (fun q => (boundedListReportEntry code wait u [q]).getD 0)).sum =
      ∑ q ∈ W.toFinset, v u {q} := by
    simp only [he, List.toFinset_cons, List.toFinset_nil]
    exact window_budget W (v u)
  have hfin :
      u ∈ (boundedPrimRationalTableOfCode code canonicalReportInput).accepted
        (fun s => (window s).toFinset) budget wait ↔
      u ≤ wait ∧
      ((∀ s ≤ u, ∀ A ⊆ W.toFinset, (e s A).isSome = true) ∧
       (∀ s ≤ u, v s ∅ = 0) ∧
       (∀ s ≤ u, ∀ A ⊆ W.toFinset, 0 ≤ v s A ∧ v s A ≤ 1) ∧
       (∀ s ≤ u, ∀ t ≤ u, s ≤ t → ∀ A ⊆ W.toFinset, ∀ B ⊆ W.toFinset,
          A ⊆ B → v s A ≤ v t B) ∧
       (∑ q ∈ W.toFinset, v u {q}) ≤ (budget : ℚ)) := by
    rw [BoundedRationalTable.accepted, Finset.mem_filter]
    change (u ∈ Finset.range (wait + 1) ∧
      ((∀ s ∈ Finset.range (u + 1), ∀ A ∈ (W.toFinset).powerset, (e s A).isSome = true) ∧
      (∀ s ∈ Finset.range (u + 1), v s ∅ = 0) ∧
      (∀ s ∈ Finset.range (u + 1), ∀ A ∈ (W.toFinset).powerset, 0 ≤ v s A ∧ v s A ≤ 1) ∧
      (∀ s ∈ Finset.range (u + 1), ∀ t ∈ Finset.range (u + 1), s ≤ t →
        ∀ A ∈ (W.toFinset).powerset, ∀ B ∈ (W.toFinset).powerset,
          A ⊆ B → v s A ≤ v t B) ∧
      (∑ q ∈ W.toFinset, v u {q}) ≤ (budget : ℚ))) ↔ _
    simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powerset]
  rw [hfin]
  simp only [boundedListReportAccepted, List.mem_filter, List.mem_range,
    Nat.lt_succ_iff, boundedListReportAdmits, Bool.and_eq_true, decide_eq_true_eq,
    reportPrefixAdmissible_eq_true]
  constructor
  · rintro ⟨hu,_,hRow,hOrder,hBud⟩
    refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs A hA
      obtain ⟨a, ha, _, _⟩ := (hRow s hs).1 _ (hname A hA)
      rw [he, hto] at ha
      simp [ha]
    · intro s hs
      simpa [he, v] using (hRow s hs).2
    · intro s hs A hA
      obtain ⟨a,ha,ha₀,ha₁⟩ := (hRow s hs).1 _ (hname A hA)
      rw [he,hto] at ha
      simpa [v,ha] using And.intro ha₀ ha₁
    · intro s hs t ht hst A hA B hB hAB
      have hi : canonicalReportNames A.toList ⊆ canonicalReportNames B.toList := by
        apply list_subset_iff.2
        rwa [hto,hto]
      have hle := hOrder s hs t ht hst _ (hname A hA) _ (hname B hB) hi
      simpa only [he, hto, v] using hle
    · exact hbudget ▸ hBud
  · rintro ⟨hu,hHalt,hZero,hRange,hOrder,hBud⟩
    refine ⟨hu,hu,?_,?_,?_⟩
    · intro s hs
      refine ⟨?_, ?_⟩
      · intro L hL
        obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 (hHalt s hs _ (hp L hL))
        have hR := hRange s hs _ (hp L hL)
        exact ⟨a, (he s L).trans ha, by simpa [v,ha] using hR.1,
          by simpa [v,ha] using hR.2⟩
      · simpa only [he, List.toFinset_nil, v] using hZero s hs
    · intro s hs t ht hst L hL K hK hLK
      simpa only [he, v] using hOrder s hs t ht hst _ (hp L hL) _ (hp K hK)
        (list_subset_iff.1 hLK)
    · exact hbudget.symm ▸ hBud


private theorem named_inter_eq (L K : List Q) :
    (rationalReportIntersection L K).toFinset = L.toFinset ∩ K.toFinset := by
  ext q
  simp [mem_rationalReportIntersection]

private theorem reportEntry_at_accepted (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) {wait s : ℕ} {L : List Q}
    (hs : s ∈ boundedListReportAccepted code budget window wait)
    (hL : L ⊆ window s) :
    boundedListReportEntry code wait s L =
      (boundedPrimRationalTableOfCode code canonicalReportInput).output s L.toFinset := by
  let N := canonicalReportNames L
  have hn : N ∈ (canonicalReportNames (window s)).sublists' :=
    List.mem_sublists'.2 (canonicalReportNames_sublist hL)
  have ha := (List.mem_filter.1 hs).2
  have hprefix : reportPrefixAdmissible budget s (boundedListReportEntry code wait) (window s) = true :=
    by
      simp only [boundedListReportAdmits, Bool.and_eq_true] at ha
      exact ha.2
  obtain ⟨r,hr,_,_⟩ := ((reportPrefixAdmissible_eq_true budget s
    (boundedListReportEntry code wait) (window s)).1 hprefix).1 s le_rfl |>.1 N hn
  have hev : (boundedPrimRationalTableOfCode code canonicalReportInput).eval wait s L.toFinset = some r := by
    simpa only [boundedListReportEntry_eq_eval, N, canonicalNames_finset] using hr
  rw [boundedListReportEntry_eq_eval, hev,
    (boundedPrimRationalTableOfCode code canonicalReportInput).sound _ _ _ _ hev]

private theorem fold_max_above (values : List ℚ) (a : ℚ) :
    a ≤ values.foldl max a := by
  induction values generalizing a with
  | nil => rfl
  | cons v values ih => exact (le_max_left a v).trans (ih (max a v))

private theorem fold_max_above_mem {values : List ℚ} (a : ℚ) {v : ℚ}
    (hv : v ∈ values) : v ≤ values.foldl max a := by
  induction values generalizing a with
  | nil => contradiction
  | cons b values ih =>
    rcases List.mem_cons.1 hv with he | hm
    · subst b
      exact (le_max_right a v).trans (fold_max_above _ _)
    · exact ih (max a b) hm

private theorem fold_max_below (values : List ℚ) (a : ℚ) (b : ℝ≥0∞)
    (ha : ENNReal.ofReal (a : ℝ) ≤ b)
    (h : ∀ v ∈ values, ENNReal.ofReal (v : ℝ) ≤ b) :
    ENNReal.ofReal ((values.foldl max a : ℚ) : ℝ) ≤ b := by
  induction values generalizing a with
  | nil => exact ha
  | cons v values ih =>
    have hm : ENNReal.ofReal ((max a v : ℚ) : ℝ) ≤ b := by
      rcases le_total a v with hle | hle
      · simpa only [max_eq_right hle] using h v List.mem_cons_self
      · simpa only [max_eq_left hle] using ha
    exact ih (max a v) hm (fun z hz => h z (List.mem_cons_of_mem _ hz))

omit [DecidableEq Q] in
/-- The list-stage raw cost is always nonnegative, even at a wait that has
no accepted internal stage. -/
theorem boundedListReportCost_nonneg (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait : ℕ) (L : List Q) :
    0 ≤ boundedListReportCost code budget window wait L :=
  fold_max_above _ 0

/-- Intersecting with the finite window and maximizing the list stages
evaluates the very same raw envelope as the semantic validator. -/
theorem ofReal_boundedListReportCost (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Monotone (fun s => (window s).toFinset))
    (wait : ℕ) (L : List Q) :
    ENNReal.ofReal (boundedListReportCost code budget window wait L : ℝ) =
      ((boundedPrimRationalTableOfCode code canonicalReportInput).validated
        (fun s => (window s).toFinset) hw budget).envelope wait L.toFinset := by
  let m : BoundedRationalTable Q := boundedPrimRationalTableOfCode code canonicalReportInput
  let S := boundedListReportAccepted code budget window wait
  let c (s : ℕ) := (boundedListReportEntry code wait s
    (rationalReportIntersection L (window s))).getD 0
  let G := m.accepted (fun s => (window s).toFinset) budget wait
  let z (s : ℕ) := ENNReal.ofReal
    ((m.output s (L.toFinset ∩ (window s).toFinset)).getD 0 : ℚ)
  have hmem (s : ℕ) : s ∈ S ↔ s ∈ G :=
    mem_boundedListReportAccepted_iff code budget window wait s
  have hc (s : ℕ) (hs : s ∈ S) : ENNReal.ofReal (c s : ℝ) = z s := by
    unfold c z
    rw [reportEntry_at_accepted code budget window hs
      (fun q hq => (mem_rationalReportIntersection.1 hq).2), named_inter_eq]
  change ENNReal.ofReal (((S.map c).foldl max 0 : ℚ) : ℝ) =
    ⨆ s : {s // s ∈ G}, z s.1
  apply le_antisymm
  · refine fold_max_below _ _ _ (by simp) ?_
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hr
    rw [hc s hs]
    exact le_iSup (fun s : {s // s ∈ G} => z s.1) ⟨s,(hmem s).1 hs⟩
  · refine iSup_le fun s => ?_
    have hs := (hmem s.1).2 s.2
    rw [← hc s.1 hs]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast fold_max_above_mem 0 (List.mem_map.2 ⟨s.1,hs,rfl⟩)

/-- The effective finite-stage witness computes exactly the semantic cover
content of the repaired enumeration. -/
theorem ofReal_boundedListReportStage (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Monotone (fun s => (window s).toFinset))
    (wait : ℕ) (L : List Q) :
    ENNReal.ofReal (boundedListReportStage code budget window wait L : ℝ) =
      ((boundedPrimRationalTableOfCode code canonicalReportInput).validated
        (fun s => (window s).toFinset) hw budget).content.value wait L.toFinset := by
  let m := (boundedPrimRationalTableOfCode code canonicalReportInput).validated
    (fun s => (window s).toFinset) hw budget
  change ENNReal.ofReal (rationalListCoverMinimum
    (boundedListReportCost code budget window wait) L : ℝ) =
    finiteCoverEnvelope (m.envelope wait) L.toFinset
  apply ofReal_rationalListCoverMinimum
  · exact boundedListReportCost_nonneg code budget window wait
  · exact acceptedStageEnvelope_le_one _ (m.consistent wait)
  · exact ofReal_boundedListReportCost code budget window hw wait


private theorem fold_min_nonneg (values : List ℚ) (a : ℚ) (ha : 0 ≤ a)
    (h : ∀ r ∈ values, 0 ≤ r) : 0 ≤ values.foldl min a := by
  induction values generalizing a with
  | nil => exact ha
  | cons r values ih =>
    exact ih (min a r) (le_min ha (h r (by simp)))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [DecidableEq Q] in
/-- Every executable finite-cover stage gives a nonnegative rational. -/
theorem boundedListReportStage_nonneg (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (s : ℕ) (L : List Q) :
    0 ≤ boundedListReportStage code budget window s L := by
  unfold boundedListReportStage rationalListCoverMinimum
  refine fold_min_nonneg _ _ (by norm_num) ?_
  intro a ha
  obtain ⟨C, _, rfl⟩ := List.mem_map.1 ha
  unfold rationalListCoverCost
  cases reportListSubset (canonicalReportNames L) C.flatten
  · simp
  · simp only [Bool.cond_true]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨B,_,rfl⟩ := List.mem_map.1 hx
      exact boundedListReportCost_nonneg code budget window s B

section OuterMeasure

variable {X : Type*}

/-- The enumerated outer measure for a program and common natural budget,
using the given computable presentation of finite windows. -/
noncomputable def boundedReportOuterMeasure (point : Q → X)
    (window : ℕ → List Q) (hmono : Monotone (fun s => (window s).toFinset))
    (code : Nat.Partrec.Code) (b : ℕ) : OuterMeasure X :=
  ((boundedPrimRationalTableOfCode code canonicalReportInput).validated
    (fun s => (window s).toFinset) hmono b).toOuterMeasure point

/-- The normalized, strongly finite class with a computable rational
lower approximation on the finite sets of presented points. -/
def RationalReportOuterMeasureClass (point : Q → X) (μ : OuterMeasure X) : Prop :=
  μ Set.univ ≤ 1 ∧ μ (Set.range point)ᶜ = 0 ∧ (∑' q, μ {point q}) ≠ ⊤ ∧
  ∃ a : ℕ → List Q → ℚ, Computable₂ a ∧
    (∀ s L, 0 ≤ a s L) ∧
    (∀ s L, a s L ≤ a (s + 1) L) ∧
    (∀ s L, ENNReal.ofReal (a s L : ℝ) ≤ μ (point '' (L.toFinset : Set Q))) ∧
    (∀ L, (⨆ s, ENNReal.ofReal (a s L : ℝ)) = μ (point '' (L.toFinset : Set Q)))

/-- Every accepted-program construction is in the normalized, strongly
finite class, with its explicit rational stage as the computable witness. -/
theorem boundedReportOuterMeasure_mem (point : Q → X) (hp : Function.Injective point)
    (window : ℕ → List Q) (hwin : Computable window)
    (hmono : Monotone (fun s => (window s).toFinset))
    (code : Nat.Partrec.Code) (b : ℕ) :
    RationalReportOuterMeasureClass point
      (boundedReportOuterMeasure point window hmono code b) := by
  let m := (boundedPrimRationalTableOfCode code canonicalReportInput).validated
    (fun s => (window s).toFinset) hmono b
  let a := boundedListReportStage code b window
  have hS : ∀ s L, ENNReal.ofReal (a s L : ℝ) = m.content.value s L.toFinset :=
    ofReal_boundedListReportStage code b window hmono
  have hsum : (∑' q, m.toOuterMeasure point {point q}) ≤ (b : ℝ≥0∞) :=
    m.toOuterMeasure_singleton_budget point hp
  have hsup (L : List Q) :
      (⨆ t, ENNReal.ofReal (a t L : ℝ)) =
      m.toOuterMeasure point (point '' (L.toFinset : Set Q)) := by
    simp only [hS]
    exact (m.content.toOuterMeasure_image point hp L.toFinset).symm
  refine ⟨m.content.toOuterMeasure_le_one _ _, m.content.toOuterMeasure_range_compl _,
    ne_of_lt (hsum.trans_lt (by simp)), a, computable_boundedListReportStage _ _ _ hwin,
    boundedListReportStage_nonneg _ _ _, ?_, ?_, hsup⟩
  · intro s L
    have hn : (0 : ℝ) ≤ (a (s + 1) L : ℝ) := by
      exact_mod_cast boundedListReportStage_nonneg code b window (s+1) L
    have ht : ENNReal.ofReal (a s L : ℝ) ≤ ENNReal.ofReal (a (s+1) L : ℝ) := by
      rw [hS,hS]
      exact m.content.mono_stage L.toFinset (Nat.le_succ s)
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff hn).1 ht
  · intro s L
    change ENNReal.ofReal (a s L : ℝ) ≤ m.toOuterMeasure point (point '' (L.toFinset : Set Q))
    rw [← hsup L]
    exact le_iSup (fun t => ENNReal.ofReal (a t L : ℝ)) s

/-- The checked enumeration has exactly the normalized strongly finite
rationally lower semicomputable class as its range, on arbitrary ambient sets. -/
theorem range_boundedReportOuterMeasure (point : Q → X) (hp : Function.Injective point)
    (window : ℕ → List Q) (hwin : Computable window)
    (hmono : Monotone (fun s => (window s).toFinset))
    (hexhaust : ∀ A : Finset Q, ∃ s, A ⊆ (window s).toFinset) :
    Set.range (fun kb : Nat.Partrec.Code × ℕ =>
      boundedReportOuterMeasure point window hmono kb.1 kb.2) =
      {μ | RationalReportOuterMeasureClass point μ} := by
  ext μ
  constructor
  · rintro ⟨⟨code,b⟩,rfl⟩
    exact boundedReportOuterMeasure_mem point hp window hwin hmono code b
  · intro h
    obtain ⟨hu,hs,hf,a,hc,_,hm,_,hl⟩ := h
    have hfmono (L : List Q) : Monotone (fun s => a s L) :=
      monotone_nat_of_le_succ (fun s => hm s L)
    obtain ⟨b,code,he⟩ := exists_normalizedReport_recovery a hc hfmono
      (fun s => (window s).toFinset) hmono hexhaust point hp μ hu hs hf hl
    exact ⟨⟨code,b⟩,he⟩

end OuterMeasure


section Windows

omit [DecidableEq Q] in
/-- A stage window consists of the names whose canonical natural codes are
bounded by the stage. -/
def rationalReportWindow (s : ℕ) : List Q :=
  (List.range (s + 1)).filterMap (Encodable.decode₂ Q)

omit [DecidableEq Q] in
/-- The canonical finite windows are primitive recursive. -/
theorem primrec_rationalReportWindow : Primrec (rationalReportWindow : ℕ → List Q) :=
  Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ)
    ((Primrec.decode₂ (α := Q)).comp Primrec.snd).to₂

omit [DecidableEq Q] in
/-- A point appears in the canonical window precisely at and after the
stage given by its natural code. -/
theorem mem_rationalReportWindow {s : ℕ} {q : Q} :
    q ∈ rationalReportWindow s ↔ Encodable.encode q ≤ s := by
  simp only [rationalReportWindow, List.mem_filterMap, List.mem_range,
    Nat.lt_succ_iff, Encodable.decode₂_eq_some]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact hk
  · intro hq
    exact ⟨_,hq,rfl⟩

/-- Taking represented sets of canonical windows preserves their order. -/
theorem rationalReportWindow_mono :
    Monotone (fun s => ((rationalReportWindow s : List Q)).toFinset) := by
  intro s t h q hq
  exact List.mem_toFinset.2
    (mem_rationalReportWindow.2 ((mem_rationalReportWindow.1 (List.mem_toFinset.1 hq)).trans h))

/-- Every finite input is reached by the canonical stage windows. -/
theorem rationalReportWindow_exhausts (A : Finset Q) :
    ∃ s, A ⊆ ((rationalReportWindow s : List Q)).toFinset := by
  refine ⟨A.sup Encodable.encode, ?_⟩
  intro q hq
  exact List.mem_toFinset.2 (mem_rationalReportWindow.2 (Finset.le_sup hq))

variable {X : Type*}

/-- The computably indexed family of outer measures from canonical windows. -/
noncomputable def rationalIndexedOuterMeasure
    (point : Q → X) (code : Nat.Partrec.Code) (b : ℕ) : OuterMeasure X :=
  boundedReportOuterMeasure point rationalReportWindow rationalReportWindow_mono code b

/-- The rationally presented, normalized version of the enumeration
soundness lemma. -/
theorem rationalIndexedOuterMeasure_mem
    (point : Q → X) (hp : Function.Injective point) (code : Nat.Partrec.Code) (b : ℕ) :
    RationalReportOuterMeasureClass point (rationalIndexedOuterMeasure point code b) :=
  boundedReportOuterMeasure_mem point hp _ primrec_rationalReportWindow.to_comp
    rationalReportWindow_mono code b

/-- The normalized class equals the range of the rationally indexed
enumeration, with preservation on all subsets of the ambient space. -/
theorem range_rationalIndexedOuterMeasure (point : Q → X) (hp : Function.Injective point) :
    Set.range (fun kb : Nat.Partrec.Code × ℕ =>
      rationalIndexedOuterMeasure point kb.1 kb.2) =
      {μ | RationalReportOuterMeasureClass point μ} :=
  range_boundedReportOuterMeasure point hp _ primrec_rationalReportWindow.to_comp
    rationalReportWindow_mono rationalReportWindow_exhausts

/-- Strong finiteness and support give the paper's finite rational-tail
condition at every positive tolerance. -/
theorem RationalReportOuterMeasureClass.exists_finite_tail
    {point : Q → X} {μ : OuterMeasure X} (hμ : RationalReportOuterMeasureClass point μ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ F : Finset Q, μ (point '' (F : Set Q))ᶜ < ε := by
  classical
  let : Countable Q := Encodable.countable
  let tail (J : Finset Q) := ∑' q : {q : Q // q ∉ J}, μ {point q.1}
  have hlim : Tendsto tail atTop (𝓝 0) := ENNReal.tendsto_tsum_compl_atTop_zero hμ.2.2.1
  obtain ⟨J,hJ⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  let Xtail := ⋃ q : {q : Q // q ∉ J}, ({point q.1} : Set X)
  have hcov : (point '' (J : Set Q))ᶜ ⊆ (Set.range point)ᶜ ∪ Xtail := by
    intro x hx
    by_cases hr : x ∈ Set.range point
    · obtain ⟨q,rfl⟩ := hr
      have hq : q ∉ J := fun hq => hx ⟨q,hq,rfl⟩
      exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨⟨q,hq⟩,rfl⟩)
    · exact Set.mem_union_left _ hr
  refine ⟨J, ((measure_mono hcov).trans (measure_union_le _ _)).trans_lt ?_⟩
  rw [hμ.2.1, zero_add]
  exact (measure_iUnion_le (fun q : {q : Q // q ∉ J} => {point q.1})).trans_lt hJ

end Windows

end Kolmogorov.PointToSet
