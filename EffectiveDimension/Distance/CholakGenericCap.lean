/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionCentres

/-!
# The per-parent cap for an arbitrary nomination relation

The kept relation of Cholak et al. Theorems 3 and 4, for any uniformly
enumerable nomination relation `Nom`: a nomination is kept when fewer than
`capOf a` earlier nominations share its precision-`q` parent. A dropped
nomination makes its parent overloaded, and each parent keeps at most
`capOf a` cells.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-- A nomination is kept when fewer than `2^b` earlier nominations share its
parent. -/
def GKept (A : Set ℕ) (Nom : BitString → BitString → Prop) (hNom : UniformlyREIn A Nom)
    (a z : BitString) : Prop :=
  ∃ t, enumSection A Nom hNom a t = some z ∧
    (enumerationPrefix (enumSection A Nom hNom a) t).countP
      (fun y => decide (parentOf a y = parentOf a z)) < capOf a

theorem uniformlyREIn_GKept (A : Set ℕ) (Nom : BitString → BitString → Prop)
    (hNom : UniformlyREIn A Nom) : UniformlyREIn A (GKept A Nom hNom) := by
  have hN : ComputableIn {charOracle A}
      (fun z : BitString × ℕ => enumSection A Nom hNom z.1 z.2) :=
    enumSection_computableIn A _ _
  have hkey : Computable (fun y : (BitString × BitString) × ℕ => y.1.1) :=
    Computable.fst.comp Computable.fst
  have hz : Computable (fun y : (BitString × BitString) × ℕ => y.1.2) :=
    Computable.snd.comp Computable.fst
  have hks : Computable (fun y : (BitString × BitString) × ℕ => (y.1.1, y.2)) :=
    hkey.pair Computable.snd
  have hstage : ComputableIn {charOracle A}
      (fun y : (BitString × BitString) × ℕ => enumSection A Nom hNom y.1.1 y.2) :=
    ComputableIn.comp (f := fun z : BitString × ℕ => enumSection A Nom hNom z.1 z.2)
      (g := fun y : (BitString × BitString) × ℕ => (y.1.1, y.2)) hN hks.computableIn
  have heq1 : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      decide (enumSection A Nom hNom y.1.1 y.2 = some y.1.2)) :=
    ComputableIn.comp
      (f := fun p : Option BitString × Option BitString => decide (p.1 = p.2))
      (g := fun y : (BitString × BitString) × ℕ =>
        (enumSection A Nom hNom y.1.1 y.2, some y.1.2))
      ((Primrec.eq : PrimrecRel (@Eq (Option BitString))).decide.to_comp.computableIn)
      (hstage.pair (Computable.option_some.comp hz).computableIn)
  have htest : Computable₂ (fun (y : BitString × BitString) (w : BitString) =>
      decide (parentOf y.1 w = parentOf y.1 y.2)) :=
    (computable_decide_eq (parentOf_computable.comp (Computable.fst.comp Computable.fst)
      Computable.snd) (parentOf_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))).to₂
  have hcount := computable_list_countP _ htest
  have hpre : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      enumerationPrefix (enumSection A Nom hNom y.1.1) y.2) :=
    ComputableIn.comp
      (f := fun z : BitString × ℕ => enumerationPrefix (enumSection A Nom hNom z.1) z.2)
      (g := fun y : (BitString × BitString) × ℕ => (y.1.1, y.2))
      (enumerationPrefix_computableIn A (enumSection A Nom hNom) hN) hks.computableIn
  have hcount' : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      (enumerationPrefix (enumSection A Nom hNom y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2))) :=
    ComputableIn.comp
      (f := fun z : (BitString × BitString) × List BitString =>
        z.2.countP (fun w => decide (parentOf z.1.1 w = parentOf z.1.1 z.1.2)))
      (g := fun y : (BitString × BitString) × ℕ =>
        (y.1, enumerationPrefix (enumSection A Nom hNom y.1.1) y.2))
      hcount.computableIn (ComputableIn.fst.pair hpre)
  have hlt : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp
  have hcmp : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      decide ((enumerationPrefix (enumSection A Nom hNom y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)) < capOf y.1.1)) :=
    ComputableIn.comp (f := fun p : ℕ × ℕ => decide (p.1 < p.2))
      (g := fun y : (BitString × BitString) × ℕ =>
        ((enumerationPrefix (enumSection A Nom hNom y.1.1) y.2).countP
          (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)), capOf y.1.1))
      hlt.computableIn (hcount'.pair (capOf_computable.comp hkey).computableIn)
  have hE1 := isREIn_of_computableIn_decide A (fun y : (BitString × BitString) × ℕ =>
    enumSection A Nom hNom y.1.1 y.2 = some y.1.2) heq1
  have hE2 := isREIn_of_computableIn_decide A (fun y : (BitString × BitString) × ℕ =>
    (enumerationPrefix (enumSection A Nom hNom y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)) < capOf y.1.1) hcmp
  exact (hE1.and hE2).exists

section Caps

variable (A : Set ℕ) (Nom : BitString → BitString → Prop) (hNom : UniformlyREIn A Nom)

theorem GKept.nom {a z : BitString} (h : GKept A Nom hNom a z) :
    Nom a z := by
  obtain ⟨t, ht, -⟩ := h
  exact (enumSection_range A _ _ a z).mpr ⟨t, ht⟩

/-- A dropped nomination makes its parent overloaded. -/
theorem overloaded_of_not_gkept {a z : BitString} (hn : Nom a z)
    (hk : ¬ GKept A Nom hNom a z) :
    OverloadedParent A (Nom) (hNom)
      parentOf capOf a (parentOf a z) := by
  obtain ⟨t, ht⟩ := (enumSection_range A _ _ a z).mp hn
  refine ⟨t, ?_⟩
  unfold OverloadedParentAt
  by_contra hlt
  exact hk ⟨t, ht, Nat.lt_of_not_le hlt⟩

/-- Each parent keeps at most `2^b` cells. -/
theorem gkept_parent_card_le (a : BitString) (V : Finset BitString)
    (hV : ∀ z ∈ V, GKept A Nom hNom a z) (c : BitString) :
    (V.filter (fun z => parentOf a z = c)).card ≤ capOf a := by
  classical
  set F := V.filter (fun z => parentOf a z = c)
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF]; exact Nat.zero_le _
  have hst : ∀ z ∈ F, ∃ t, enumSection A Nom hNom a t = some z ∧
      (enumerationPrefix (enumSection A Nom hNom a) t).countP
        (fun y => decide (parentOf a y = parentOf a z)) < capOf a :=
    fun z hz => hV z (Finset.mem_filter.mp hz).1
  choose! st hst hcount using hst
  obtain ⟨z₁, hz₁, hmax⟩ := F.exists_max_image st hF
  have hpar₁ : parentOf a z₁ = c := (Finset.mem_filter.mp hz₁).2
  set L := enumerationPrefix (enumSection A Nom hNom a) (st z₁)
  have hnodup : L.Nodup := enumerationPrefix_nodup_section A _ _ a _
  have hsub : F.erase z₁ ⊆ (L.filter (fun y => decide (parentOf a y = c))).toFinset := by
    intro z hz
    obtain ⟨hne, hzF⟩ := Finset.mem_erase.mp hz
    have hlt : st z < st z₁ := by
      rcases (hmax z hzF).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        have h1 := hst z hzF
        have h2 := hst z₁ hz₁
        rw [h] at h1
        rw [h1] at h2
        exact Option.some_injective _ h2
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact (enumerationPrefix_mem _ _ z).mpr ⟨st z, hlt, hst z hzF⟩
    · simpa using (Finset.mem_filter.mp hzF).2
  have hcard : (F.erase z₁).card ≤ L.countP (fun y => decide (parentOf a y = c)) := by
    calc
      (F.erase z₁).card ≤ (L.filter (fun y => decide (parentOf a y = c))).toFinset.card :=
        Finset.card_le_card hsub
      _ ≤ (L.filter (fun y => decide (parentOf a y = c))).length := List.toFinset_card_le _
      _ = _ := (List.countP_eq_length_filter).symm
  have hc : L.countP (fun y => decide (parentOf a y = c)) < capOf a := by
    have h := hcount z₁ hz₁
    rw [hpar₁] at h
    exact h
  have := Finset.card_erase_of_mem hz₁
  omega

end Caps

end

end Kolmogorov.PointToSet.Cholak
