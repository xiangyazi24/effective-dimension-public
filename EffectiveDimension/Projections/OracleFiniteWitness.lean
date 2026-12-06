/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicGreedyAcceptance

/-! # Relative semidecision by finite witnesses in a budget enumeration -/

namespace Kolmogorov.PointToSet
open scoped Computability

private theorem computable_word_in_list :
    Computable₂ (fun (xs : List BitString) (w : BitString) => decide (w ∈ xs)) := by
  have he : Computable₂ (fun q w : BitString => decide (w = q)) :=
    ((Primrec.eq : PrimrecRel (@Eq BitString)).decide.to_comp.comp
      (Computable.snd : Computable (@Prod.snd BitString BitString))
      (Computable.fst : Computable (@Prod.fst BitString BitString))).to₂
  have hc := computable_list_countP (fun q w : BitString => decide (w = q)) he
  have hz : Computable (fun n : ℕ => decide (0 < n)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp.comp ((Computable.const (0 : ℕ)).pair Computable.id)
  have hs : Computable (fun z : List BitString × BitString => (z.2,z.1)) :=
    Computable.snd.pair Computable.fst
  have hh : Computable (fun z : List BitString × BitString => decide (z.2 ∈ z.1)) := by
    refine (hz.comp (hc.comp hs)).of_eq ?_
    rintro ⟨xs,w⟩
    simp only [decide_eq_decide]
    exact List.countP_pos_iff.trans (by simp)
  exact hh.to₂

private theorem eq_true_and_all_mem_iff (a : BitString) (xs ys : List BitString)
    (check : BitString → List BitString → Bool) :
    (check a xs && xs.all (fun w => decide (w ∈ ys))) = true ↔
      check a xs = true ∧ (∀ w ∈ xs, w ∈ ys) := by
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]

/-- A finite witness is entirely present at some stage of the shared oracle
enumeration exactly when all its words belong to the enumerable section. -/
theorem exists_prefix_contains_iff (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (a : BitString) (xs : List BitString) :
    (∃ t, ∀ w ∈ xs, w ∈ enumerationPrefix (enumSection A P hP a) t) ↔
      ∀ w ∈ xs, P a w := by
  constructor
  · rintro ⟨t,ht⟩ w hw
    obtain ⟨s,_,hs⟩ := (enumerationPrefix_mem _ _ _).mp (ht w hw)
    exact (enumSection_range A P hP a w).mpr ⟨s,hs⟩
  · intro h
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons w xs ih =>
      obtain ⟨s,hs⟩ := (enumSection_range A P hP a w).mp (h w (by simp))
      obtain ⟨t,ht⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      refine ⟨max (s+1) t,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (enumerationPrefix_mem _ _ _).mpr
          ⟨s,(Nat.lt_succ_self _).trans_le (le_max_left _ _),hs⟩
      · obtain ⟨i,hi,he⟩ := (enumerationPrefix_mem _ _ _).mp (ht z hz)
        exact (enumerationPrefix_mem _ _ _).mpr ⟨i,hi.trans_le (le_max_right _ _),he⟩

/-- Successful computably checked finite witnesses over an oracle-enumerable
section form an oracle-enumerable set of keys. The checker may enforce
length, distinctness, geometric incidence, and rational concentration. -/
theorem isREIn_exists_finite_witness
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (check : BitString → List BitString → Bool) (hc : Computable₂ check) :
    IsREIn A (fun a : BitString => ∃ xs : List BitString,
      check a xs = true ∧ ∀ w ∈ xs, P a w) := by
  let Z := BitString × (List BitString × ℕ)
  let test : Z → Bool := fun z =>
    check z.1 z.2.1 && z.2.1.all (fun w =>
      decide (w ∈ enumerationPrefix (enumSection A P hP z.1) z.2.2))
  have hk : Computable (@Prod.fst BitString (List BitString × ℕ)) := Computable.fst
  have hxs : Computable (fun z : Z => z.2.1) := Computable.fst.comp Computable.snd
  have ht : Computable (fun z : Z => z.2.2) := Computable.snd.comp Computable.snd
  have hp := (enumerationPrefix_computableIn A (enumSection A P hP)
    (enumSection_computableIn A P hP)).comp (hk.pair ht).computableIn
  have hall := (computable_list_all_param
    (fun (ys : List BitString) (w : BitString) => decide (w ∈ ys))
    computable_word_in_list).computableIn.comp (hp.pair hxs.computableIn)
  have htest : ComputableIn {charOracle A} test :=
    Primrec.and.to_comp.computableIn.comp ((hc.comp hk hxs).computableIn.pair hall)
  have he : IsREIn A (fun z : Z => test z = true) := by
    apply isREIn_of_computableIn_decide
    exact htest.of_eq (fun z => by cases test z <;> rfl)
  obtain ⟨f,hf,hDom⟩ := IsREIn.exists he
  refine ⟨f,hf,fun a => ?_⟩
  rw [← hDom a]
  constructor
  · rintro ⟨xs,hc',hmem⟩
    obtain ⟨t,ht'⟩ := (exists_prefix_contains_iff A P hP a xs).mpr hmem
    exact ⟨(xs,t),(eq_true_and_all_mem_iff a xs _ check).mpr ⟨hc',ht'⟩⟩
  · rintro ⟨⟨xs,t⟩,h⟩
    have h' := (eq_true_and_all_mem_iff a xs _ check).mp h
    exact ⟨xs,h'.1,(exists_prefix_contains_iff A P hP a xs).mp ⟨t,h'.2⟩⟩

end Kolmogorov.PointToSet
