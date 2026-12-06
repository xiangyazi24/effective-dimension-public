/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakNominationCap
import EffectiveDimension.Projections.OracleRankLength
import EffectiveDimension.Projections.DyadicGreedyAcceptance
import Mathlib.Data.List.Count

/-!
# Relative enumeration of overloaded parent cells

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3,
with a positive pin-information budget. A parent is nominated
as overloaded as soon as its distinct child count reaches
the cap. Its rank is paid out of the total nomination budget;
the enumeration does not test its eventual cardinality.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability BigOperators

noncomputable section

/-- The finite-stage overload test uses a duplicate-free prefix
of the relative enumeration. -/
def OverloadedParentAt
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (parent : BitString → BitString → BitString)
    (cap : BitString → ℕ) (a c : BitString) (t : ℕ) : Prop :=
  cap a ≤ (enumerationPrefix (enumSection A P hP a) t).countP
    (fun w => decide (parent a w = c))

/-- Overload is witnessed at a finite stage, uniformly in the
finite parameters and the parent address. -/
def OverloadedParent
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (parent : BitString → BitString → BitString)
    (cap : BitString → ℕ) (a c : BitString) : Prop :=
  ∃ t, OverloadedParentAt A P hP parent cap a c t

/-- An overloaded-parent relation is uniformly enumerable relative
to the oracle of the child nominations. No complexity test on
the eventual parent is part of its membership test. -/
theorem uniformlyREIn_overloadedParent
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (parent : BitString → BitString → BitString)
    (hp : Computable₂ parent)
    (cap : BitString → ℕ) (hc : Computable cap) :
    UniformlyREIn A (OverloadedParent A P hP parent cap) := by
  let Q := BitString × BitString
  let Z := Q × ℕ
  let test : Z → Prop := fun z =>
    OverloadedParentAt A P hP parent cap z.1.1 z.1.2 z.2
  change IsREIn A (fun z : Q => ∃ t : ℕ, test (z,t))
  apply IsREIn.exists (F := test)
  let _ : DecidablePred test := fun z => inferInstanceAs
    (Decidable (cap z.1.1 ≤ (enumerationPrefix (enumSection A P hP z.1.1) z.2).countP
      (fun w => decide (parent z.1.1 w = z.1.2))))
  apply isREIn_of_computableIn_decide
  have hfst : Computable (fun z : Q × BitString => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hsnd : Computable (fun z : Q × BitString => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hval := hp.comp hfst (Computable.snd : Computable (@Prod.snd Q BitString))
  have htest : Computable₂ (fun (z : Q) (w : BitString) =>
      decide (parent z.1 w = z.2)) :=
    ((Primrec.eq : PrimrecRel (@Eq BitString)).decide.to_comp.comp hval hsnd).to₂
  have hcount := computable_list_countP _ htest
  have hkey : Computable (fun z : Z => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hargs : Computable (fun z : Z => (z.1.1,z.2)) :=
    hkey.pair Computable.snd
  have hprefix := (enumerationPrefix_computableIn A (enumSection A P hP)
    (enumSection_computableIn A P hP)).comp hargs.computableIn
  have hcount' := hcount.computableIn.comp
    (ComputableIn.fst.pair hprefix)
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    (PrimrecPred.decide Primrec.nat_le).to_comp
  have hout := hle.computableIn.comp
    (((hc.comp hkey).computableIn).pair hcount')
  exact hout.of_eq (fun _ => rfl)

/-- Each witnessed overload contributes at least its cap many
distinct elements of any finite superset of the child section. -/
theorem overloadedParent_cap_le_fibre
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (parent : BitString → BitString → BitString)
    (cap : BitString → ℕ) (S : BitString → Finset BitString)
    (hS : ∀ a w, P a w → w ∈ S a)
    {a c : BitString} (ho : OverloadedParent A P hP parent cap a c) :
    cap a ≤ ((S a).filter (fun w => parent a w = c)).card := by
  classical
  obtain ⟨t,ht⟩ := ho
  let L := enumerationPrefix (enumSection A P hP a) t
  let F := L.filter (fun w => decide (parent a w = c))
  have hn : L.Nodup :=
    enumerationPrefix_nodup _ (enumSection_injective A P hP a) t
  have hFn : F.Nodup := hn.filter _
  have hbound : cap a ≤ F.length := by
    unfold OverloadedParentAt at ht
    rw [List.countP_eq_length_filter] at ht
    exact ht
  have hsub : F.toFinset ⊆ (S a).filter (fun w => parent a w = c) := by
    intro w hw
    have hw' : w ∈ F := List.mem_toFinset.mp hw
    have hmem := List.mem_filter.mp hw'
    obtain ⟨i,_,hi⟩ := (enumerationPrefix_mem _ _ _).mp hmem.1
    exact Finset.mem_filter.mpr
      ⟨hS a w ((enumSection_range A P hP a w).mpr ⟨i,hi⟩),
        of_decide_eq_true hmem.2⟩
  rw [← List.toFinset_card_of_nodup hFn] at hbound
  exact hbound.trans (Finset.card_le_card hsub)

/-- Finite overapproximation of the enumerated overloaded parents.
The cap is positive, so each parent has a child in the given set. -/
def overloadedParentCandidates
    (parent : BitString → BitString → BitString)
    (cap : BitString → ℕ) (S : BitString → Finset BitString)
    (a : BitString) : Finset BitString :=
  ((S a).image (parent a)).filter
    (fun c => cap a ≤ ((S a).filter (fun w => parent a w = c)).card)

/-- The candidate count times the cap does not exceed the fine
nomination budget. -/
theorem overloadedParentCandidates_mul_card_le
    (parent : BitString → BitString → BitString)
    (cap : BitString → ℕ) (S : BitString → Finset BitString)
    (a : BitString) :
    cap a * (overloadedParentCandidates parent cap S a).card ≤ (S a).card := by
  apply mul_card_overloaded_le_card_nominated (parent a) (cap a) (S a)
  intro c hc
  exact (Finset.mem_filter.mp hc).2

/-- The complexity of an overloaded parent is bounded by the
logarithmic quotient of the total nomination budget and the cap,
plus the framed parameter cost. This is the rank contradiction
needed when a high-information pin's cell would be discarded. -/
theorem overloadedParent_complexity_le_rank_budget
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (parent : BitString → BitString → BitString)
    (hp : Computable₂ parent)
    (cap : BitString → ℕ) (hc : Computable cap)
    (hpos : ∀ a, 0 < cap a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : BitString → Finset BitString),
        (∀ a w, P a w → w ∈ S a) → ∀ (a c : BitString) (J : ℕ),
        OverloadedParent A P hP parent cap a c →
        (S a).card < cap a * 2^J →
        (oracleComplexity A c : ℝ) ≤ (J:ℝ)+2*(a.length:ℝ)+1+
          2*Real.logb 2 ((J:ℝ)+2*(a.length:ℝ)+2)+C := by
  obtain ⟨C,hC,hrank⟩ := exists_oracleComplexity_le_short_rank A
    (OverloadedParent A P hP parent cap)
    (uniformlyREIn_overloadedParent A P hP parent hp cap hc)
  refine ⟨C,hC,?_⟩
  intro S hS a c J ho hbudget
  have hcontain : ∀ b z, OverloadedParent A P hP parent cap b z →
      z ∈ overloadedParentCandidates parent cap S b := by
    intro b z hz
    have h := overloadedParent_cap_le_fibre A P hP parent cap S hS hz
    have hne : ((S b).filter (fun w => parent b w = z)).Nonempty :=
      Finset.card_pos.mp ((hpos b).trans_le h)
    obtain ⟨w,hw⟩ := hne
    obtain ⟨hwS,hwz⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w,hwS,hwz⟩,h⟩
  have hsize := overloadedParentCandidates_mul_card_le parent cap S a
  have hlt : (overloadedParentCandidates parent cap S a).card < 2^J := by
    by_contra! h
    exact (not_le_of_gt hbudget) ((Nat.mul_le_mul_left (cap a) h).trans hsize)
  exact hrank a c ho J (overloadedParentCandidates parent cap S) hcontain hlt

end

end Kolmogorov.PointToSet.Cholak
