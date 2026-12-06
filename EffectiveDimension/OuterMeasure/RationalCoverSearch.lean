/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.ListStageChecks
/-! # Effective finite-cover search

The operations below use typed lists and only bounded computations. They make
the remaining rational-stage witness executable without querying an arbitrary
real or testing whether a program is globally total.
-/

namespace Kolmogorov.PointToSet

variable {Q : Type*} [Primcodable Q]

private def pointCode (q : Q) : ℕ := Encodable.encode q

private theorem pointCode_injective : Function.Injective (pointCode : Q → ℕ) :=
  Encodable.encode_injective

/-- Intersect the represented finite sets by retaining the names in the first
list whose code occurs in the second. -/
def rationalReportIntersection (L M : List Q) : List Q :=
  L.filter (fun q => decide (pointCode q ∈ M.map pointCode))

/-- List intersection represents set intersection. -/
theorem mem_rationalReportIntersection {L M : List Q} {q : Q} :
    q ∈ rationalReportIntersection L M ↔ q ∈ L ∧ q ∈ M := by
  simp only [rationalReportIntersection, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hL, hM⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hM
    exact ⟨hL, pointCode_injective he ▸ hp⟩
  · rintro ⟨hL, hM⟩
    exact ⟨hL, List.mem_map.2 ⟨q, hM, rfl⟩⟩

/-- Filtering by computable point codes makes intersection primitive recursive. -/
theorem primrec_rationalReportIntersection :
    Primrec₂ (rationalReportIntersection : List Q → List Q → List Q) := by
  let A := List Q × List Q
  have hfst : Primrec (Prod.fst : A → List Q) := Primrec.fst
  have hsnd : Primrec (Prod.snd : A → List Q) := Primrec.snd
  have hm : Primrec (fun a : A => a.2.map pointCode) :=
    Primrec.list_map hsnd (Primrec.encode.comp Primrec.snd).to₂
  exact (Kolmogorov.list_filter_primrec hfst
    ((Kolmogorov.listMemDecide_primrec (β := ℕ)).comp
      (Primrec.encode.comp Primrec.snd) (hm.comp Primrec.fst)).to₂).to₂

private def maxStep (_ : List ℚ) (p : ℚ × ℚ) : ℚ := max p.1 p.2

private theorem computable_maxStep : Computable₂ maxStep := by
  have hm : Computable (fun p : ℚ × ℚ => max p.1 p.2) := computable_ratMax
  exact (hm.comp Computable.snd).to₂

private theorem computable_maximum :
    Computable (fun L : List ℚ => L.foldl max 0) :=
  @Computable.list_foldl (List ℚ) ℚ ℚ _ _ _ id (fun _ => 0)
    maxStep Computable.id (Computable.const 0) computable_maxStep

/-- The rational report cost is the largest accepted cost of the intersection
with the candidate's own window, or zero when no stage is accepted. -/
def boundedListReportCost (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait : ℕ) (L : List Q) : ℚ :=
  ((boundedListReportAccepted code budget window wait).map (fun s =>
    (boundedListReportEntry code wait s (rationalReportIntersection L (window s))).getD 0)).foldl max 0

/-- The rational stage maximum is a computable function of time and input. -/
theorem computable_boundedListReportCost (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (boundedListReportCost code budget window) := by
  let U := ℕ × List Q
  let V := U × ℕ
  have ht : Computable (fun z : V => z.1.1) := Computable.fst.comp Computable.fst
  have hL : Computable (fun z : V => z.1.2) := Computable.snd.comp Computable.fst
  have hs : Computable (Prod.snd : V → ℕ) := Computable.snd
  have hI : Computable (fun z : V => rationalReportIntersection z.1.2 (window z.2)) :=
    primrec_rationalReportIntersection.to_comp.comp hL (hw.comp hs)
  have he : Computable (fun z : V =>
      boundedListReportEntry code z.1.1 z.2 (rationalReportIntersection z.1.2 (window z.2))) :=
    (primrec_boundedListReportEntry code).to_comp.comp (ht.pair (hs.pair hI))
  have hv : Computable₂ (fun (z : U) (s : ℕ) =>
      (boundedListReportEntry code z.1 s (rationalReportIntersection z.2 (window s))).getD 0) :=
    (Computable.option_getD he (Computable.const 0)).to₂
  have ha : Computable (fun z : U => boundedListReportAccepted code budget window z.1) :=
    (computable_boundedListReportAccepted code budget window hw).comp Computable.fst
  exact (computable_maximum.comp (@Computable.list_map U ℕ ℚ _ _ _ _ _ ha hv)).to₂

private theorem primrec_reportFlatten {A : Type*} [Primcodable A] :
    Primrec (List.flatten : List (List A) → List A) := by
  let step (_ : List (List A)) (p : List A × List A) := p.1 ++ p.2
  have hc : Primrec₂ step :=
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const ([] : List A)) hc).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons x L ih =>
    simp [step] at ih
    simp [step, ih]

/-- A candidate cover has its declared cost when its flattened pieces cover
the input; the fallback bound is used for a noncover. -/
def rationalListCoverCost (cost : List Q → ℚ) (L : List Q) (cover : List (List Q)) : ℚ :=
  bif reportListSubset L cover.flatten then (cover.map cost).sum else 1

/-- The checked cost of a candidate cover is computable for a computable
family of piece costs. -/
theorem computable_rationalListCoverCost {A : Type*} [Primcodable A]
    (cost : A → List Q → ℚ) (hc : Computable₂ cost)
    (input : A → List Q) (hi : Computable input) :
    Computable₂ (fun (a : A) (S : List (List Q)) => rationalListCoverCost (cost a) (input a) S) := by
  let U := A × List (List Q)
  have ha : Computable (Prod.fst : U → A) := Computable.fst
  have hS : Computable (Prod.snd : U → List (List Q)) := Computable.snd
  have hnames : Computable (fun z : U => input z.1) := hi.comp ha
  have hflat : Computable (fun z : U => z.2.flatten) :=
    primrec_reportFlatten.to_comp.comp hS
  have htest : Computable (fun z : U => reportListSubset (input z.1) z.2.flatten) :=
    primrec_reportListSubset.to_comp.comp hnames hflat
  have hmapInput : Computable₂ (fun (z : U) (B : List Q) => cost z.1 B) :=
    (hc.comp (ha.comp Computable.fst) Computable.snd).to₂
  have hm := @Computable.list_map U (List Q) ℚ _ _ _ _ _ hS hmapInput
  have hs := computable_ratListSum.comp hm
  exact (Computable.cond htest hs (Computable.const 1)).to₂

/-- Search all sublists of the list of canonical input subpieces and take the
least checked cover cost, with fallback one. -/
def rationalListCoverMinimum (cost : List Q → ℚ) (L : List Q) : ℚ :=
  (((canonicalReportNames L).sublists').sublists'.map
    (rationalListCoverCost cost (canonicalReportNames L))).foldl min 1

/-- Exhaustive finite rational cover minimization is a computable operation
on the input and any parameter of its computable cost family. -/
theorem computable_rationalListCoverMinimum {A : Type*} [Primcodable A]
    (cost : A → List Q → ℚ) (hc : Computable₂ cost) :
    Computable₂ (fun (a : A) (L : List Q) => rationalListCoverMinimum (cost a) L) := by
  let U := A × List Q
  have ha : Computable (Prod.fst : U → A) := Computable.fst
  have hn : Computable (fun z : U => canonicalReportNames z.2) :=
    primrec_canonicalReportNames.to_comp.comp Computable.snd
  have hp : Computable (fun z : U => (canonicalReportNames z.2).sublists') :=
    primrec_listSublists.to_comp.comp hn
  have hs : Computable (fun z : U => ((canonicalReportNames z.2).sublists').sublists') :=
    primrec_listSublists.to_comp.comp hp
  have hcost : Computable₂ (fun (z : U) (B : List Q) => cost z.1 B) :=
    (hc.comp (ha.comp Computable.fst) Computable.snd).to₂
  have hCover : Computable₂ (fun (z : U) (S : List (List Q)) =>
      rationalListCoverCost (cost z.1) (canonicalReportNames z.2) S) :=
    computable_rationalListCoverCost _ hcost _ hn
  have hm := @Computable.list_map U (List (List Q)) ℚ _ _ _ _ _ hs hCover
  exact (computable_ratListMin.comp ((Computable.const (1 : ℚ)).pair hm)).to₂

/-- A typed executable stage approximation for each program and budget. -/
def boundedListReportStage (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (wait : ℕ) (L : List Q) : ℚ :=
  rationalListCoverMinimum (boundedListReportCost code budget window wait) L

/-- The rational stage approximation is computable for a computable window. -/
theorem computable_boundedListReportStage (code : Nat.Partrec.Code) (budget : ℕ)
    (window : ℕ → List Q) (hw : Computable window) :
    Computable₂ (boundedListReportStage code budget window) :=
  computable_rationalListCoverMinimum _ (computable_boundedListReportCost code budget window hw)


section CoverSemantics

open scoped ENNReal BigOperators

variable [DecidableEq Q]

omit [DecidableEq Q] in
private theorem encode_filterMap_decode (N : List ℕ)
    (hN : ∀ n ∈ N, ∃ q : Q, pointCode q = n) :
    (N.filterMap (Encodable.decode (α := Q))).map pointCode = N := by
  induction N with
  | nil => rfl
  | cons n N ih =>
    obtain ⟨q,hq⟩ := hN n (by simp)
    subst n
    simp only [List.filterMap_cons, pointCode, Encodable.encodek, List.map_cons]
    exact congrArg (List.cons (Encodable.encode q))
      (ih (fun k hk => hN k (List.mem_cons_of_mem _ hk)))

omit [DecidableEq Q] in
/-- The canonical point list has no repeated elements. -/
theorem canonicalReportNames_nodup (L : List Q) :
    (canonicalReportNames L).Nodup := by
  have hs : (canonicalNatNames (L.map pointCode)).Nodup :=
    (List.pairwise_lt_range.filter _).nodup
  have he : (canonicalReportNames L).map pointCode = canonicalNatNames (L.map pointCode) := by
    change ((canonicalNatNames (L.map pointCode)).filterMap
      (Encodable.decode (α := Q))).map pointCode = _
    apply encode_filterMap_decode
    intro n hn
    obtain ⟨q, _, he⟩ := List.mem_map.1 (mem_canonicalNatNames.1 hn)
    exact ⟨q,he⟩
  exact List.Nodup.of_map pointCode (he.symm ▸ hs)

private theorem canonical_toFinset (L : List Q) :
    (canonicalReportNames L).toFinset = L.toFinset := by
  ext q
  simp [mem_canonicalReportNames]

omit [Primcodable Q] in
private theorem piece_toFinset_inj {N B C : List Q}
    (hn : N.Nodup) (hB : B.Sublist N) (hC : C.Sublist N)
    (he : B.toFinset = C.toFinset) : B = C := by
  have hval : (B : Multiset Q) = (C : Multiset Q) := by
    have he' := congrArg Finset.val he
    simpa only [List.toFinset_val, List.dedup_eq_self.2 (hB.nodup hn),
      List.dedup_eq_self.2 (hC.nodup hn)] using he'
  exact (hn.perm_iff_eq_of_sublist hB hC).1 (Quotient.exact hval)

private theorem sum_toFinset_of_nodup {A B : Type*} [DecidableEq A]
    [AddCommMonoid B] (L : List A) (hn : L.Nodup) (f : A → B) :
    (∑ a ∈ L.toFinset, f a) = (L.map f).sum := by
  simp only [Finset.sum, List.toFinset_val, List.dedup_eq_self.2 hn,
    Multiset.map_coe]
  rfl

omit [Primcodable Q] [DecidableEq Q] in
private theorem ofReal_sum_map (L : List Q) (f : Q → ℚ) (hn : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal ((L.map f).sum : ℝ) =
      (L.map (fun a => ENNReal.ofReal (f a : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    rw [ENNReal.ofReal_add, ih]
    · exact_mod_cast hn a
    · exact_mod_cast List.sum_nonneg (fun x hx => by
        obtain ⟨b,_,rfl⟩ := List.mem_map.1 hx
        exact hn b)

private theorem minimum_lower (L : List ℚ) (a : ℚ) (v : ℝ≥0∞)
    (h₀ : v ≤ ENNReal.ofReal (a : ℝ))
    (h : ∀ z ∈ L, v ≤ ENNReal.ofReal (z : ℝ)) :
    v ≤ ENNReal.ofReal ((L.foldl min a : ℚ) : ℝ) := by
  induction L generalizing a with
  | nil => exact h₀
  | cons b L ih =>
    have hm : v ≤ ENNReal.ofReal ((min a b : ℚ) : ℝ) := by
      rcases le_total a b with hab | hba
      · simpa only [min_eq_left hab] using h₀
      · simpa only [min_eq_right hba] using h b (List.mem_cons_self)
    exact ih (min a b) hm (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem minimum_upper_init (L : List ℚ) (a : ℚ) :
    L.foldl min a ≤ a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons b L ih => exact (ih (min a b)).trans (min_le_left _ _)

private theorem minimum_upper_mem {L : List ℚ} (a : ℚ) {b : ℚ} (hb : b ∈ L) :
    L.foldl min a ≤ b := by
  induction L generalizing a with
  | nil => contradiction
  | cons z L ih =>
    rcases List.mem_cons.1 hb with h | h
    · subst z
      exact (minimum_upper_init L (min a b)).trans (min_le_right _ _)
    · exact ih (min a z) h

/-- Exhaustive rational list-cover search gives the same cost as the semantic
finite-set cover envelope. The fallback one is harmless whenever the
single-piece report is at most one. -/
theorem ofReal_rationalListCoverMinimum
    (cost : List Q → ℚ) (v : Finset Q → ℝ≥0∞)
    (hn : ∀ L, 0 ≤ cost L) (hunit : ∀ A, v A ≤ 1)
    (hcost : ∀ L, ENNReal.ofReal (cost L : ℝ) = v L.toFinset)
    (L : List Q) :
    ENNReal.ofReal (rationalListCoverMinimum cost L : ℝ) =
      finiteCoverEnvelope v L.toFinset := by
  classical
  let N := canonicalReportNames L
  let pieces := N.sublists'
  have hN : N.toFinset = L.toFinset := canonical_toFinset L
  have hnodup : N.Nodup := canonicalReportNames_nodup L
  have hpiece (B : List Q) (hB : B ∈ pieces) : B.toFinset ⊆ L.toFinset := by
    intro q hq
    rw [← hN]
    exact List.mem_toFinset.2 ((List.mem_sublists'.1 hB).subset (List.mem_toFinset.1 hq))
  have hcover (C : List (List Q)) (hC : C.Sublist pieces) (hLC : N ⊆ C.flatten) :
      (C.map List.toFinset).toFinset ∈ finiteCovers L.toFinset := by
    rw [mem_finiteCovers]
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨F,hF,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
      exact hpiece F (hC.subset hF)
    · intro q hq
      have hqN : q ∈ N := List.mem_toFinset.1 (hN.symm ▸ hq)
      obtain ⟨B,hB,hqB⟩ := List.mem_flatten.1 (hLC hqN)
      exact Finset.mem_biUnion.2 ⟨B.toFinset,
        List.mem_toFinset.2 (List.mem_map.2 ⟨B,hB,rfl⟩), List.mem_toFinset.2 hqB⟩
  have hsum (C : List (List Q)) (hC : C.Sublist pieces) :
      ENNReal.ofReal ((C.map cost).sum : ℝ) =
      ∑ B ∈ (C.map List.toFinset).toFinset, v B := by
    have hnC : C.Nodup := hC.nodup (List.nodup_sublists'.2 hnodup)
    have hmC : (C.map List.toFinset).Nodup := hnC.map_on
      (fun B hB F hF he => piece_toFinset_inj hnodup
        (List.mem_sublists'.1 (hC.subset hB))
        (List.mem_sublists'.1 (hC.subset hF)) he)
    rw [sum_toFinset_of_nodup _ hmC, List.map_map, ofReal_sum_map C cost hn]
    simp only [hcost]
    rfl
  change ENNReal.ofReal (((pieces.sublists'.map (rationalListCoverCost cost N)).foldl min 1 : ℚ) : ℝ) =
    finiteCoverEnvelope v L.toFinset
  apply le_antisymm
  · obtain ⟨S,hS,hmin⟩ := finiteCoverEnvelope_attained v L.toFinset
    let C := pieces.filter (fun B => decide (B.toFinset ∈ S))
    have hC : C.Sublist pieces := List.filter_sublist
    have hCS : (C.map List.toFinset).toFinset = S := by
      ext A
      constructor
      · intro hA
        obtain ⟨B,hB,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA)
        exact of_decide_eq_true (List.mem_filter.1 hB).2
      · intro hA
        have hA' : A ⊆ L.toFinset := (mem_finiteCovers.1 hS).1 A hA
        let B := canonicalReportNames A.toList
        have hB : B ∈ pieces := List.mem_sublists'.2 (canonicalReportNames_sublist
          (fun q hq => List.mem_toFinset.1 (hA' (Finset.mem_toList.1 hq))))
        have hBA : B.toFinset = A := by simp [B, canonical_toFinset]
        have hBC : B ∈ C := List.mem_filter.2 ⟨hB, by simp [hBA, hA]⟩
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨B,hBC,hBA⟩)
    have hLC : N ⊆ C.flatten := by
      intro q hq
      have hqs : q ∈ L.toFinset := hN ▸ List.mem_toFinset.2 hq
      obtain ⟨A,hA,hqA⟩ := Finset.mem_biUnion.1 ((mem_finiteCovers.1 hS).2 hqs)
      rw [← hCS] at hA
      obtain ⟨B,hB,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA)
      exact List.mem_flatten.2 ⟨B,hB,List.mem_toFinset.1 hqA⟩
    have hmem : rationalListCoverCost cost N C ∈
        (pieces.sublists'.map (rationalListCoverCost cost N)) :=
      List.mem_map.2 ⟨C,List.mem_sublists'.2 hC,rfl⟩
    calc
      _ ≤ ENNReal.ofReal (rationalListCoverCost cost N C : ℝ) :=
        ENNReal.ofReal_le_ofReal (by exact_mod_cast minimum_upper_mem 1 hmem)
      _ = finiteCoverEnvelope v L.toFinset := by
        simp only [rationalListCoverCost, reportListSubset_eq_true.2 hLC, Bool.cond_true]
        rw [hsum C hC, hCS, hmin]
  · apply minimum_lower
    · simpa using (finiteCoverEnvelope_le_report v L.toFinset).trans (hunit _)
    · intro x hx
      obtain ⟨C,hC,rfl⟩ := List.mem_map.1 hx
      have hs := List.mem_sublists'.1 hC
      cases hb : reportListSubset N C.flatten
      · simpa [rationalListCoverCost,hb] using
          (finiteCoverEnvelope_le_report v L.toFinset).trans (hunit _)
      · simpa only [rationalListCoverCost,hb,Bool.cond_true,hsum C hs] using
          finiteCoverEnvelope_le_cost v (hcover C hs (reportListSubset_eq_true.1 hb))

end CoverSemantics

end Kolmogorov.PointToSet
