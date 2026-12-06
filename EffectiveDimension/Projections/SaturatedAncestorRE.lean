/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.RankCoding

/-!
# Uniform relative enumerability of saturation

For a uniformly enumerable family of words, the statement "at least `cap q` of the words in the finite section up to some stage match the query"
is uniformly recursively enumerable relative to the oracle: a stage search with a primitive recursive match, a computable query-dependent cap and the
relative computability of the duplicate-free prefix. The finite-section version is equivalent to the cardinality bound on the whole finite set, even when
that set is not itself computable as a finset. This is the oracle-enumeration step of the saturated-ancestor proof of Csörnyei–Stull, Proposition 3.4.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem primrec_count_matches
    {Q : Type*} [Primcodable Q] (hit : Q → BitString → Bool)
    (hm : Primrec₂ hit) :
    Primrec (fun z : Q × List BitString => z.2.countP (hit z.1)) := by
  have htest : Primrec (fun z : (Q × List BitString) × (BitString × ℕ) =>
      hit z.1.1 z.2.1) :=
    hm.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hrest : Primrec (fun z : (Q × List BitString) × (BitString × ℕ) => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  have h := Primrec.list_foldr (Primrec.snd : Primrec (@Prod.snd Q (List BitString)))
    (Primrec.const (0 : ℕ))
    (Primrec.cond htest (Primrec.succ.comp hrest) hrest).to₂
  refine h.of_eq ?_
  rintro ⟨q, xs⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : hit q x <;> simp [hx, ← ih, Bool.cond_eq_ite]

variable (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
variable (hit : (BitString × BitString) → BitString → Bool)
variable (cap : BitString × BitString → ℕ)

/-- A finite stage saturates when its duplicate-free prefix contains enough matching outputs. -/
def prefixSaturationTest (q : BitString × BitString) (stage : ℕ) : Prop :=
  cap q ≤ (enumerationPrefix (enumSection A P hP q.1) stage).countP (hit q)

/-- A stage witness suffices to semidecide saturation, uniformly in both codes. -/
theorem uniformlyREIn_prefixSaturation (hm : Primrec₂ hit) (hc : Computable cap) :
    UniformlyREIn A (fun a w => ∃ t, prefixSaturationTest A P hP hit cap (a, w) t) := by
  let Q := BitString × BitString
  change IsREIn A (fun q : Q => ∃ t : ℕ, prefixSaturationTest A P hP hit cap q t)
  let test := fun z : Q × ℕ => prefixSaturationTest A P hP hit cap z.1 z.2
  apply IsREIn.exists (F := test)
  let _ : DecidablePred test := fun _ => Nat.decLe _ _
  apply isREIn_of_computableIn_decide
  have hargs : Computable (fun z : Q × ℕ => (z.1.1, z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hprefix :=
    (enumerationPrefix_computableIn A (enumSection A P hP)
      (enumSection_computableIn A P hP)).comp (hargs.computableIn)
  have hcount := (primrec_count_matches hit hm).to_comp.computableIn.comp
    (ComputableIn.fst.pair hprefix)
  have hcap := hc.computableIn.comp (ComputableIn.fst :
    ComputableIn {charOracle A} (@Prod.fst Q ℕ))
  exact (PrimrecPred.decide Primrec.nat_le).to_comp.computableIn.comp (hcap.pair hcount)

private theorem finite_subset_prefix (e : ℕ → Option BitString) (U : Finset BitString)
    (h : ∀ x ∈ U, ∃ t, e t = some x) :
    ∃ t, U ⊆ (enumerationPrefix e t).toFinset := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert x U hx ih =>
    obtain ⟨tx, htx⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨tU, htU⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    refine ⟨max (tx + 1) tU, ?_⟩
    intro z hz
    apply List.mem_toFinset.mpr
    apply (enumerationPrefix_mem e _ z).mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨tx, (Nat.lt_succ_self _).trans_le (le_max_left _ _), htx⟩
    · obtain ⟨s, hs, hs'⟩ := (enumerationPrefix_mem e _ z).mp
          (List.mem_toFinset.mp (htU hz))
      exact ⟨s, hs.trans_le (le_max_right _ _), hs'⟩

/-- A stage test succeeds exactly when the matching fibre of the finite section
is large enough. The finite section is used only to prove completeness. -/
theorem exists_prefixSaturation_iff_fibreCard
    (q : BitString × BitString) (U : Finset BitString)
    (hU : ∀ w, w ∈ U ↔ P q.1 w) :
    (∃ t, prefixSaturationTest A P hP hit cap q t) ↔
      cap q ≤ (U.filter fun w => hit q w = true).card := by
  let e := enumSection A P hP q.1
  have hpref (t : ℕ) : (enumerationPrefix e t).toFinset ⊆ U := by
    intro w hw
    obtain ⟨s, _, hs⟩ := (enumerationPrefix_mem e t w).mp (List.mem_toFinset.mp hw)
    exact (hU w).mpr ((enumSection_range A P hP q.1 w).mpr ⟨s, hs⟩)
  have hcount (t : ℕ) :
      (((enumerationPrefix e t).toFinset).filter fun w => hit q w = true).card =
        (enumerationPrefix e t).countP (hit q) := by
    have hn := enumerationPrefix_nodup e
      (fun s t w hs ht => enumSection_injective A P hP q.1 s t w hs ht) t
    simpa using (List.Nodup.card_eq_countP (P := fun w => hit q w = true) hn)
  constructor
  · rintro ⟨t, ht⟩
    change cap q ≤ (enumerationPrefix e t).countP (hit q) at ht
    rw [← hcount] at ht
    exact ht.trans (Finset.card_le_card (Finset.filter_subset_filter _ (hpref t)))
  · intro h
    obtain ⟨t, ht⟩ := finite_subset_prefix e U
      (fun w hw => (enumSection_range A P hP q.1 w).mp ((hU w).mp hw))
    refine ⟨t, ?_⟩
    change cap q ≤ (enumerationPrefix e t).countP (hit q)
    rw [← hcount]
    exact h.trans (Finset.card_le_card (Finset.filter_subset_filter _ ht))

end Kolmogorov.PointToSet
