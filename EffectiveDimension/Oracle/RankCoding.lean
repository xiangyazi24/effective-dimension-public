/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.Oracle.Universal.Optimal
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.Oracle.PrefixComplexity.MonotonicityThreshold
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Rank coding for uniformly relatively enumerable families

A single relative enumeration of parameter-record pairs determines
all section orders. Finite output lists remove idle stages. Searching
these lists gives a partial decoder for positions, and a member has a
positive rank decoded by that same partial function.

Reference: Lutz–Lutz (2018), proof of Theorem 5, enumeration and
index coding in the incidence argument.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- Uniform relative semidecidability means relative enumerability
of the parameter-record relation on its product type.
See Lutz–Lutz (2018), Theorem 5, enumeration coding. -/
def UniformlyREIn (A : Set ℕ)
    (P : BitString → BitString → Prop) : Prop :=
  IsREIn A (fun z : BitString × BitString => P z.1 z.2)

/-- A single relative partial function whose domain is the whole
parameter-record relation witnesses uniform semidecidability.
See Lutz–Lutz (2018), Theorem 5, enumeration coding. -/
theorem uniformlyREIn_of_domain
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (f : BitString × BitString →. ℕ)
    (hf : PartrecIn {charOracle A} f)
    (hdom : ∀ a w, P a w ↔ (f (a, w)).Dom) :
    UniformlyREIn A P :=
  ⟨f, hf, fun z => hdom z.1 z.2⟩

private theorem computable_optionMap
    {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → β) (hf : Computable f) :
    Computable (fun o : Option α => o.map f) := by
  have hpost : Computable₂
      (fun (_ : Option α) (x : α) => f x) := by
    have h := hf.comp
      (Computable.snd : Computable (@Prod.snd (Option α) α))
    exact h
  have h := Computable.option_map
    (Computable.id : Computable (id : Option α → Option α)) hpost
  exact h

private def sectionValue (a : BitString)
    (o : Option (BitString × BitString)) : Option BitString :=
  cond (decide (o.map Prod.fst = some a)) (o.map Prod.snd) none

private theorem sectionValue_eq_some
    (a w : BitString) (o : Option (BitString × BitString)) :
    sectionValue a o = some w ↔ o = some (a, w) := by
  cases o with
  | none => simp [sectionValue]
  | some z =>
    rcases z with ⟨b, v⟩
    by_cases h : b = a
    · subst b
      simp [sectionValue]
    · simp [sectionValue, h]

private theorem sectionValue_computable :
    Computable (fun z : BitString × Option (BitString × BitString) =>
      sectionValue z.1 z.2) := by
  have hfstMap := computable_optionMap
    (@Prod.fst BitString BitString) Computable.fst
  have hsndMap := computable_optionMap
    (@Prod.snd BitString BitString) Computable.snd
  have hfst : Computable
      (@Prod.fst BitString (Option (BitString × BitString))) :=
    Computable.fst
  have hsnd : Computable
      (@Prod.snd BitString (Option (BitString × BitString))) :=
    Computable.snd
  have hleft := hfstMap.comp hsnd
  have hright :=
    (Computable.option_some : Computable (some : BitString → Option BitString)).comp hfst
  have heq : Computable
      (fun z : Option BitString × Option BitString => decide (z.1 = z.2)) :=
    Primrec.beq.to_comp
  have htest := heq.comp (hleft.pair hright)
  have hyes := hsndMap.comp hsnd
  have h := Computable.cond htest hyes (Computable.const none)
  exact h

/-- One duplicate-free relative stage enumeration of the entire
parameter-record relation is chosen before taking sections.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
noncomputable def enumStage (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ℕ → Option (BitString × BitString) :=
  Classical.choose (relative_enumeration_injective A
    (fun z : BitString × BitString => P z.1 z.2) hP)

/-- The chosen stage enumeration is relatively computable, has
exactly the required range, and never repeats a parameter-record pair.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
theorem enumStage_spec (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    IsEnumerationIn A (fun z : BitString × BitString => P z.1 z.2)
        (enumStage A P hP) ∧
      ∀ s t z, enumStage A P hP s = some z →
        enumStage A P hP t = some z → s = t := by
  exact Classical.choose_spec (relative_enumeration_injective A
    (fun z : BitString × BitString => P z.1 z.2) hP)

/-- The optional output at a stage for a specified parameter.
Other parameters and idle stages produce no record in this section.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
noncomputable def enumSection (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (t : ℕ) : Option BitString :=
  sectionValue a (enumStage A P hP t)

/-- Section outputs are exactly the corresponding pair outputs
of the single global enumeration.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
theorem enumSection_eq_some (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) (t : ℕ) :
    enumSection A P hP a t = some w ↔
      enumStage A P hP t = some (a, w) :=
  sectionValue_eq_some a w (enumStage A P hP t)

/-- All sections are computable in the same oracle uniformly
in both parameter and stage.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
theorem enumSection_computableIn (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ComputableIn {charOracle A}
      (fun z : BitString × ℕ => enumSection A P hP z.1 z.2) := by
  have he := (enumStage_spec A P hP).1.1
  have ht : ComputableIn {charOracle A} (@Prod.snd BitString ℕ) :=
    ComputableIn.snd
  have ha : ComputableIn {charOracle A} (@Prod.fst BitString ℕ) :=
    ComputableIn.fst
  have hs := he.comp ht
  have h := sectionValue_computable.computableIn.comp (ha.pair hs)
  exact h

/-- The range of a section is its predicate fiber.
See Lutz–Lutz (2018), Theorem 5, uniform enumeration. -/
theorem enumSection_range (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) :
    P a w ↔ ∃ t, enumSection A P hP a t = some w := by
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := ((enumStage_spec A P hP).1.2 (a, w)).mp hw
    exact ⟨t, (enumSection_eq_some A P hP a w t).mpr ht⟩
  · rintro ⟨t, ht⟩
    exact ((enumStage_spec A P hP).1.2 (a, w)).mpr
      ⟨t, (enumSection_eq_some A P hP a w t).mp ht⟩

/-- A section never emits the same record at two different stages.
See Lutz–Lutz (2018), Theorem 5, duplicate-free enumeration. -/
theorem enumSection_injective (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (s t : ℕ) (w : BitString)
    (hs : enumSection A P hP a s = some w)
    (ht : enumSection A P hP a t = some w) : s = t :=
  (enumStage_spec A P hP).2 s t (a, w)
    ((enumSection_eq_some A P hP a w s).mp hs)
    ((enumSection_eq_some A P hP a w t).mp ht)

/-- The finite list of successful outputs before a stage, preserving
stage order and deleting idle stages.
See Lutz–Lutz (2018), Theorem 5, rank enumeration. -/
def enumerationPrefix (e : ℕ → Option BitString) : ℕ → List BitString
  | 0 => []
  | t + 1 => enumerationPrefix e t ++ (e t).toList

/-- Membership in an output list is equivalent to emission at
one of its earlier stages.
See Lutz–Lutz (2018), Theorem 5, rank enumeration. -/
theorem enumerationPrefix_mem (e : ℕ → Option BitString)
    (t : ℕ) (w : BitString) :
    w ∈ enumerationPrefix e t ↔ ∃ s, s < t ∧ e s = some w := by
  induction t with
  | zero => simp [enumerationPrefix]
  | succ t ih =>
    rw [enumerationPrefix, List.mem_append, ih]
    have hlast : w ∈ (e t).toList ↔ e t = some w := by
      cases e t <;> simp [eq_comm]
    rw [hlast]
    constructor
    · rintro (⟨s, hs, he⟩ | he)
      · exact ⟨s, Nat.lt_trans hs (Nat.lt_succ_self t), he⟩
      · exact ⟨t, Nat.lt_succ_self t, he⟩
    · rintro ⟨s, hs, he⟩
      by_cases hst : s = t
      · right
        simpa only [hst] using he
      · left
        exact ⟨s, by omega, he⟩

private theorem enumerationPrefix_append
    (e : ℕ → Option BitString) {s t : ℕ} (h : s ≤ t) :
    ∃ l, enumerationPrefix e t = enumerationPrefix e s ++ l := by
  induction t generalizing s with
  | zero =>
    have hs : s = 0 := by omega
    subst s
    exact ⟨[], by simp⟩
  | succ t ih =>
    by_cases hs : s = t + 1
    · subst s
      exact ⟨[], by simp⟩
    · obtain ⟨l, hl⟩ := ih (by omega : s ≤ t)
      refine ⟨l ++ (e t).toList, ?_⟩
      rw [enumerationPrefix, hl, List.append_assoc]

private theorem lookup_append_some {α : Type*}
    (l tail : List α) (n : ℕ) (w : α)
    (h : l[n]? = some w) : (l ++ tail)[n]? = some w := by
  induction l generalizing n with
  | nil => simp at h
  | cons v l ih =>
    cases n with
    | zero => simpa using h
    | succ n => exact ih n (by simpa using h)

private theorem lookup_snoc {α : Type*} (l : List α) (w : α) :
    (l ++ [w])[l.length]? = some w := by
  induction l with
  | nil => rfl
  | cons v l ih => simp

private theorem mem_of_lookup {α : Type*}
    (l : List α) (n : ℕ) (w : α) (h : l[n]? = some w) : w ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons v l ih =>
    cases n with
    | zero =>
      have hv : v = w := by simpa using h
      subst w
      simp
    | succ n =>
      exact List.mem_cons_of_mem v (ih n (by simpa using h))

private theorem lookup_lt_length {α : Type*}
    (l : List α) (n : ℕ) (w : α) (h : l[n]? = some w) : n < l.length := by
  induction l generalizing n with
  | nil => simp at h
  | cons v l ih =>
    cases n with
    | zero => simp
    | succ n =>
      exact Nat.succ_lt_succ (ih n (by simpa using h))

private theorem exists_lookup_of_lt {α : Type*}
    (l : List α) (n : ℕ) (h : n < l.length) :
    ∃ w, l[n]? = some w := by
  induction l generalizing n with
  | nil => simp at h
  | cons v l ih =>
    cases n with
    | zero => exact ⟨v, rfl⟩
    | succ n =>
      obtain ⟨w, hw⟩ := ih n (by simpa using h)
      exact ⟨w, hw⟩

private theorem lookup_index_unique {α : Type*} (l : List α) :
    l.Nodup → ∀ (i j : ℕ) (w : α), l[i]? = some w → l[j]? = some w → i = j := by
  induction l with
  | nil =>
    intro _ i j w hi _
    simp at hi
  | cons v l ih =>
    intro h i j w hi hj
    obtain ⟨hv, hl⟩ := List.nodup_cons.mp h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hvw : v = w := by simpa using hi
        have hw : w ∈ l := mem_of_lookup l j w (by simpa using hj)
        exact False.elim (hv (hvw.symm ▸ hw))
    | succ i =>
      cases j with
      | zero =>
        have hvw : v = w := by simpa using hj
        have hw : w ∈ l := mem_of_lookup l i w (by simpa using hi)
        exact False.elim (hv (hvw.symm ▸ hw))
      | succ j =>
        exact congrArg Nat.succ
          (ih hl i j w (by simpa using hi) (by simpa using hj))

private theorem enumerationPrefix_lookup_mono
    (e : ℕ → Option BitString) (i : ℕ) {s t : ℕ} {w : BitString}
    (hst : s ≤ t) (hw : w ∈ (enumerationPrefix e s)[i]?) :
    w ∈ (enumerationPrefix e t)[i]? := by
  obtain ⟨tail, htail⟩ := enumerationPrefix_append e hst
  change (enumerationPrefix e s)[i]? = some w at hw
  change (enumerationPrefix e t)[i]? = some w
  rw [htail]
  exact lookup_append_some _ _ _ _ hw

/-- Every finite output list of a duplicate-free stage enumeration
is duplicate-free. See Lutz–Lutz (2018), Theorem 5, rank counting. -/
theorem enumerationPrefix_nodup (e : ℕ → Option BitString)
    (he : ∀ s t w, e s = some w → e t = some w → s = t)
    (t : ℕ) : (enumerationPrefix e t).Nodup := by
  induction t with
  | zero => simp [enumerationPrefix]
  | succ t ih =>
    cases ht : e t with
    | none => simpa [enumerationPrefix, ht] using ih
    | some w =>
      have hw : w ∉ enumerationPrefix e t := by
        intro hmem
        obtain ⟨s, hs, hsw⟩ := (enumerationPrefix_mem e t w).mp hmem
        have hst := he s t w hsw ht
        omega
      rw [enumerationPrefix, ht]
      change (enumerationPrefix e t ++ [w]).Nodup
      apply List.nodup_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro u hu v hv huv
      have hvw : v = w := by simpa using hv
      have huw : u = w := huv.trans hvw
      exact hw (huw ▸ hu)

/-- Finite output lists are relatively computable uniformly in the
parameter and stage whenever the optional stages are.
See Lutz–Lutz (2018), Theorem 5, effective rank decoding. -/
theorem enumerationPrefix_computableIn (A : Set ℕ)
    (e : BitString → ℕ → Option BitString)
    (he : ComputableIn {charOracle A}
      (fun z : BitString × ℕ => e z.1 z.2)) :
    ComputableIn {charOracle A}
      (fun z : BitString × ℕ => enumerationPrefix (e z.1) z.2) := by
  have hargs : Computable
      (fun z : (BitString × ℕ) × (ℕ × List BitString) =>
        (z.1.1, z.2.1)) := by
    have hleft :=
      (Computable.fst : Computable (@Prod.fst BitString ℕ)).comp
        (Computable.fst : Computable
          (@Prod.fst (BitString × ℕ) (ℕ × List BitString)))
    have hright :=
      (Computable.fst : Computable (@Prod.fst ℕ (List BitString))).comp
        (Computable.snd : Computable
          (@Prod.snd (BitString × ℕ) (ℕ × List BitString)))
    have h := hleft.pair hright
    exact h
  have hacc : Computable
      (fun z : (BitString × ℕ) × (ℕ × List BitString) => z.2.2) := by
    have h :=
      (Computable.snd : Computable (@Prod.snd ℕ (List BitString))).comp
        (Computable.snd : Computable
          (@Prod.snd (BitString × ℕ) (ℕ × List BitString)))
    exact h
  have hout := he.comp hargs.computableIn
  have hlist :=
    (Primrec.optionToList.to_comp :
      Computable (Option.toList : Option BitString → List BitString)).computableIn.comp hout
  have happ : Computable
      (fun z : List BitString × List BitString => z.1 ++ z.2) :=
    Primrec.list_append.to_comp
  have hstep' := happ.computableIn.comp (hacc.computableIn.pair hlist)
  have hstep : ComputableIn₂ {charOracle A}
      (fun (z : BitString × ℕ) (p : ℕ × List BitString) =>
        p.2 ++ (e z.1 p.1).toList) := hstep'.to₂
  have hrec := ComputableIn.nat_rec
    (ComputableIn.snd : ComputableIn {charOracle A} (@Prod.snd BitString ℕ))
    (ComputableIn.const ([] : List BitString)) hstep
  refine hrec.of_eq ?_
  intro z
  change
    Nat.rec ([] : List BitString)
        (fun t l => l ++ (e z.1 t).toList) z.2 =
      enumerationPrefix (e z.1) z.2
  induction z.2 with
  | zero => rfl
  | succ t ih =>
    simpa only [enumerationPrefix] using
      congrArg (fun l => l ++ (e z.1 t).toList) ih

/-- The zero-based partial record decoder searches finite output
lists for the specified position. Idle stages are not positions.
See Lutz–Lutz (2018), Theorem 5, enumeration index coding. -/
noncomputable def enumRecord (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (n : ℕ) : Part BitString :=
  Nat.rfindOpt (fun t =>
    (enumerationPrefix (enumSection A P hP a) t)[n]?)

private theorem enumRecord_lists_computableIn (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ComputableIn {charOracle A}
      (fun z : (BitString × ℕ) × ℕ =>
        enumerationPrefix (enumSection A P hP z.1.1) z.2) := by
  have hprefix := enumerationPrefix_computableIn A
    (enumSection A P hP) (enumSection_computableIn A P hP)
  have hargs : Computable
      (fun z : (BitString × ℕ) × ℕ => (z.1.1, z.2)) := by
    have hleft :=
      (Computable.fst : Computable (@Prod.fst BitString ℕ)).comp
        (Computable.fst : Computable (@Prod.fst (BitString × ℕ) ℕ))
    have hright : Computable (@Prod.snd (BitString × ℕ) ℕ) := Computable.snd
    have h := hleft.pair hright
    exact h
  have h := hprefix.comp (hargs.computableIn (O := {charOracle A}))
  exact h

private theorem enumRecord_lookup_computableIn (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ComputableIn {charOracle A}
      (fun z : (BitString × ℕ) × ℕ =>
        (enumerationPrefix (enumSection A P hP z.1.1) z.2)[z.1.2]?) := by
  have hlists := enumRecord_lists_computableIn A P hP
  have hindex : Computable
      (fun z : (BitString × ℕ) × ℕ => z.1.2) := by
    have h :=
      (Computable.snd : Computable (@Prod.snd BitString ℕ)).comp
        (Computable.fst : Computable (@Prod.fst (BitString × ℕ) ℕ))
    exact h
  have hget : Computable
      (fun z : List BitString × ℕ => z.1[z.2]?) :=
    Primrec.list_getElem?.to_comp
  have hpair : ComputableIn {charOracle A}
      (fun z : (BitString × ℕ) × ℕ =>
        (enumerationPrefix (enumSection A P hP z.1.1) z.2, z.1.2)) := by
    have h := hlists.pair (hindex.computableIn (O := {charOracle A}))
    exact h
  have h := (hget.computableIn (O := {charOracle A})).comp hpair
  exact h

/-- The partial record decoder is relatively computable uniformly
in its parameter and zero-based position.
See Lutz–Lutz (2018), Theorem 5, enumeration index coding. -/
theorem enumRecord_partrecIn (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    PartrecIn {charOracle A}
      (fun z : BitString × ℕ => enumRecord A P hP z.1 z.2) := by
  have hlookup := enumRecord_lookup_computableIn A P hP
  have h2 : ComputableIn₂ {charOracle A}
      (fun (a : BitString × ℕ) (t : ℕ) =>
        (enumerationPrefix (enumSection A P hP a.1) t)[a.2]?) :=
    ComputableIn₂.mk hlookup
  have hsearch : PartrecIn {charOracle A}
      (fun a : BitString × ℕ => Nat.rfindOpt (fun t =>
        (enumerationPrefix (enumSection A P hP a.1) t)[a.2]?)) :=
    PartrecIn.rfindOpt h2
  exact hsearch

/-- A partial record decoder returns a string precisely when that
string occupies its position in some finite output list.
See Lutz–Lutz (2018), Theorem 5, rank decoding. -/
theorem enumRecord_mem_iff (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (n : ℕ) (w : BitString) :
    w ∈ enumRecord A P hP a n ↔
      ∃ t, w ∈ (enumerationPrefix (enumSection A P hP a) t)[n]? := by
  unfold enumRecord
  apply Nat.rfindOpt_mono
  intro v s t hst hv
  exact enumerationPrefix_lookup_mono _ n hst hv

/-- Every record returned by a decoder belongs to the required fiber.
See Lutz–Lutz (2018), Theorem 5, sound enumeration. -/
theorem enumRecord_sound (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (n : ℕ) (w : BitString)
    (hw : w ∈ enumRecord A P hP a n) : P a w := by
  obtain ⟨t, ht⟩ := (enumRecord_mem_iff A P hP a n w).mp hw
  have hmem := mem_of_lookup
    (enumerationPrefix (enumSection A P hP a) t) n w ht
  obtain ⟨s, _, hs⟩ :=
    (enumerationPrefix_mem (enumSection A P hP a) t w).mp hmem
  exact (enumSection_range A P hP a w).mpr ⟨s, hs⟩

/-- Emission at a stage puts a record at the next output position,
regardless of the number of intervening idle stages.
See Lutz–Lutz (2018), Theorem 5, rank decoding. -/
theorem enumRecord_at_stage (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (t : ℕ) (w : BitString)
    (ht : enumSection A P hP a t = some w) :
    w ∈ enumRecord A P hP a
      (enumerationPrefix (enumSection A P hP a) t).length := by
  apply (enumRecord_mem_iff A P hP a _ w).mpr
  refine ⟨t + 1, ?_⟩
  change
    (enumerationPrefix (enumSection A P hP a) (t + 1))[
      (enumerationPrefix (enumSection A P hP a) t).length]? = some w
  rw [enumerationPrefix, ht]
  exact lookup_snoc _ w

/-- Distinct defined output positions have distinct records.
See Lutz–Lutz (2018), Theorem 5, duplicate-free rank coding. -/
theorem enumRecord_injective (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) {i j : ℕ} {w : BitString}
    (hi : w ∈ enumRecord A P hP a i)
    (hj : w ∈ enumRecord A P hP a j) : i = j := by
  obtain ⟨s, hs⟩ := (enumRecord_mem_iff A P hP a i w).mp hi
  obtain ⟨t, ht⟩ := (enumRecord_mem_iff A P hP a j w).mp hj
  have hs' := enumerationPrefix_lookup_mono
    (enumSection A P hP a) i (Nat.le_max_left s t) hs
  have ht' := enumerationPrefix_lookup_mono
    (enumSection A P hP a) j (Nat.le_max_right s t) ht
  have hnd := enumerationPrefix_nodup (enumSection A P hP a)
    (enumSection_injective A P hP a) (max s t)
  exact lookup_index_unique _ hnd i j w hs' ht'

/-- The domain of the position decoder is an initial segment:
there are no undefined positions preceding a defined position.
See Lutz–Lutz (2018), Theorem 5, rank enumeration. -/
theorem enumRecord_initial_segment (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) {i j : ℕ} (hij : i ≤ j)
    (hj : ∃ w, w ∈ enumRecord A P hP a j) :
    ∃ v, v ∈ enumRecord A P hP a i := by
  obtain ⟨w, hw⟩ := hj
  obtain ⟨t, ht⟩ := (enumRecord_mem_iff A P hP a j w).mp hw
  have hjt := lookup_lt_length
    (enumerationPrefix (enumSection A P hP a) t) j w ht
  obtain ⟨v, hv⟩ := exists_lookup_of_lt
    (enumerationPrefix (enumSection A P hP a) t) i (hij.trans_lt hjt)
  exact ⟨v, (enumRecord_mem_iff A P hP a i v).mpr ⟨t, hv⟩⟩

/-- A member's first emission stage, with zero used outside the fiber.
The rank below counts outputs before this stage, not stages themselves.
See Lutz–Lutz (2018), Theorem 5, rank enumeration. -/
noncomputable def enumFirstStage (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) : ℕ := by
  classical
  exact if hw : P a w then
    Nat.find ((enumSection_range A P hP a w).mp hw)
  else 0

/-- The selected stage really emits a member.
See Lutz–Lutz (2018), Theorem 5, rank enumeration. -/
theorem enumFirstStage_spec (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) (hw : P a w) :
    enumSection A P hP a (enumFirstStage A P hP a w) = some w := by
  classical
  unfold enumFirstStage
  rw [dite_eq_left hw]
  exact Nat.find_spec ((enumSection_range A P hP a w).mp hw)

/-- The ordered list of records emitted before a member's stage.
It is empty for a nonmember under the selected zero-stage convention.
See Lutz–Lutz (2018), Theorem 5, rank counting. -/
noncomputable def enumEarlier (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) : List BitString :=
  enumerationPrefix (enumSection A P hP a) (enumFirstStage A P hP a w)

/-- A member's one-based output position; zero denotes nonmembership.
No assertion of computability of this totalized function is needed.
See Lutz–Lutz (2018), Theorem 5, rank coding. -/
noncomputable def enumRank (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) : ℕ := by
  classical
  exact if P a w then (enumEarlier A P hP a w).length + 1 else 0

/-- The rank of an emitted record is one plus the number of outputs
at earlier stages. See Lutz–Lutz (2018), Theorem 5, rank coding. -/
theorem enumRank_eq_of_stage (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (t : ℕ) (w : BitString)
    (ht : enumSection A P hP a t = some w) :
    enumRank A P hP a w =
      (enumerationPrefix (enumSection A P hP a) t).length + 1 := by
  classical
  have hw : P a w := (enumSection_range A P hP a w).mpr ⟨t, ht⟩
  have hfirst : enumFirstStage A P hP a w = t :=
    enumSection_injective A P hP a _ t w
      (enumFirstStage_spec A P hP a w hw) ht
  simp only [enumRank, ite_eq_left hw, enumEarlier, hfirst]

/-- The rank of a member is positive.
See Lutz–Lutz (2018), Theorem 5, one-based rank coding. -/
theorem enumRank_pos (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) (hw : P a w) : 0 < enumRank A P hP a w := by
  classical
  simp [enumRank, hw]

/-- The rank and decoder use the same enumeration: subtracting one
from a member's rank and decoding returns exactly that member.
See Lutz–Lutz (2018), Theorem 5, rank coding. -/
theorem enumRecord_enumRank (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) (hw : P a w) :
    enumRecord A P hP a (enumRank A P hP a w - 1) = Part.some w := by
  have ht := enumFirstStage_spec A P hP a w hw
  apply Part.eq_some_iff.mpr
  rw [enumRank_eq_of_stage A P hP a _ w ht, Nat.add_sub_cancel]
  exact enumRecord_at_stage A P hP a _ w ht

/-- A section's partial decoder enumerates exactly its predicate fiber.
See Lutz–Lutz (2018), Theorem 5, rank coding. -/
theorem enumRecord_range (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a w : BitString) :
    P a w ↔ ∃ n, w ∈ enumRecord A P hP a n := by
  constructor
  · intro hw
    exact ⟨enumRank A P hP a w - 1,
      Part.eq_some_iff.mp (enumRecord_enumRank A P hP a w hw)⟩
  · rintro ⟨n, hn⟩
    exact enumRecord_sound A P hP a n w hn

/-- Any defined decoder position is one less than its record's rank.
See Lutz–Lutz (2018), Theorem 5, rank coding. -/
theorem enumRank_of_record (A : Set ℕ)
    (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (a : BitString) (n : ℕ) (w : BitString)
    (hrec : w ∈ enumRecord A P hP a n) :
    enumRank A P hP a w = n + 1 := by
  have hw := enumRecord_sound A P hP a n w hrec
  have hpos := enumRank_pos A P hP a w hw
  have heq : enumRank A P hP a w - 1 = n :=
    enumRecord_injective A P hP a
      (Part.eq_some_iff.mp (enumRecord_enumRank A P hP a w hw)) hrec
  omega

private theorem oracle_partial_parameter_cost (A : Set ℕ)
    (F : BitString × BitString →. BitString)
    (hF : PartrecIn {charOracle A} F) :
    ∃ c : ℕ, ∀ s a w, w ∈ F (s, a) →
      oraclePrefixComplexityNat A w a ≤ oracleComplexity A s + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pa =>
    (U (pa.1, [])).bind (fun s => F (s, pa.2))
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn _ _).mp hU.1
  have hbaseArgs : Computable
      (fun pa : BitString × BitString => (pa.1, ([] : BitString))) := by
    have h :=
      (Computable.fst : Computable (@Prod.fst BitString BitString)).pair
        (Computable.const ([] : BitString))
    exact h
  have htailArgs : Computable
      (fun z : (BitString × BitString) × BitString => (z.2, z.1.2)) := by
    have hleft : Computable (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have hright :=
      (Computable.snd : Computable (@Prod.snd BitString BitString)).comp
        (Computable.fst : Computable (@Prod.fst (BitString × BitString) BitString))
    have h := hleft.pair hright
    exact h
  have hbase := hUpart.comp hbaseArgs.computableIn
  have htail := hF.comp htailArgs.computableIn
  have hDpart : PartrecIn {charOracle A} D := by
    have h := hbase.bind htail.to₂
    exact h
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn _ _).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro a p hp q hq hpre
    have hp' : (U (p, [])).Dom := by
      change ((U (p, [])).bind (fun s => F (s, a))).Dom at hp
      exact hp.1
    have hq' : (U (q, [])).Dom := by
      change ((U (q, [])).bind (fun s => F (s, a))).Dom at hq
      exact hq.1
    exact hU.2.1 [] hp' hq' hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, ?_⟩
  intro s a w hw
  obtain ⟨p, hp, hlen⟩ :=
    exists_program_of_KP_ne_top (exists_optimalOraclePrefix_finite A s [])
  have hlenNat : programLength p = oracleComplexity A s :=
    ENat.natCast_inj.mp
      (hlen.trans (oraclePrefixComplexity_coe A s []).symm)
  have hprod : produces D p a w :=
    Part.mem_bind_iff.mpr ⟨s, hp, hw⟩
  have hbound :
      (oraclePrefixComplexityNat A w a : ENat) ≤
        ((oracleComplexity A s + c : ℕ) : ENat) := by
    calc
      (oraclePrefixComplexityNat A w a : ENat) = KP U w a :=
        oraclePrefixComplexity_coe A w a
      _ ≤ KP D w a + (c : ENat) := hc w a
      _ ≤ (programLength p : ENat) + (c : ENat) :=
        add_le_add (KP_le_programLength_of_produces hprod) le_rfl
      _ = ((oracleComplexity A s + c : ℕ) : ENat) := by
        simp only [hlenNat, Nat.cast_add]
  exact ENat.natCast_le_natCast.mp hbound

private def rankIndex (s : BitString) : ℕ := decodeBits s - 1

private theorem rankIndex_computable : Computable rankIndex := by
  have h := (Computable.pred : Computable Nat.pred).comp decodeBits_computable
  exact h.of_eq (fun s => Nat.pred_eq_sub_one)

/-- A record is described, given its parameter, by an oracle program
for its one-based rank plus one constant fixed before all parameters.
See Lutz–Lutz (2018), Theorem 5, enumeration index coding. -/
theorem oraclePrefixComplexityNat_le_enumRank
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) :
    ∃ c : ℕ, ∀ a w, P a w →
      oraclePrefixComplexityNat A w a ≤
        oracleNatComplexity A (enumRank A P hP a w) + c := by
  let F : BitString × BitString →. BitString := fun sa =>
    enumRecord A P hP sa.2 (rankIndex sa.1)
  have hargs : Computable
      (fun sa : BitString × BitString => (sa.2, rankIndex sa.1)) := by
    have hfirst := rankIndex_computable.comp
      (Computable.fst : Computable (@Prod.fst BitString BitString))
    have h :=
      (Computable.snd : Computable (@Prod.snd BitString BitString)).pair hfirst
    exact h
  have hF : PartrecIn {charOracle A} F := by
    have h := (enumRecord_partrecIn A P hP).comp hargs.computableIn
    exact h
  obtain ⟨c, hc⟩ := oracle_partial_parameter_cost A F hF
  refine ⟨c, ?_⟩
  intro a w hw
  have hmem : w ∈ F (natBits (enumRank A P hP a w), a) := by
    simpa [F, rankIndex, natBits, decodeBits_natBits] using
      (Part.eq_some_iff.mp (enumRecord_enumRank A P hP a w hw))
  exact hc (natBits (enumRank A P hP a w)) a w hmem

/-- A framed pair consisting of the parameter and the binary rank
also describes the record with constant oracle prefix overhead.
See Lutz–Lutz (2018), Theorem 5, enumeration index coding. -/
theorem oracleComplexity_le_framed_enumRank
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) :
    ∃ c : ℕ, ∀ a w, P a w →
      oracleComplexity A w ≤
        oracleComplexity A
          (pairCode a (natBits (enumRank A P hP a w))) + c := by
  let F : BitString × BitString →. BitString := fun sz =>
    enumRecord A P hP (decodeFirst sz.1) (rankIndex (decodeSecond sz.1))
  have hargs : Computable
      (fun sz : BitString × BitString =>
        (decodeFirst sz.1, rankIndex (decodeSecond sz.1))) := by
    have hs : Computable (@Prod.fst BitString BitString) := Computable.fst
    have hleft := decodeFirst_computable.comp hs
    have hsecond := decodeSecond_computable.comp hs
    have hright := rankIndex_computable.comp hsecond
    have h := hleft.pair hright
    exact h
  have hF : PartrecIn {charOracle A} F := by
    have h := (enumRecord_partrecIn A P hP).comp hargs.computableIn
    exact h
  obtain ⟨c, hc⟩ := oracle_partial_parameter_cost A F hF
  refine ⟨c, ?_⟩
  intro a w hw
  have hmem : w ∈ F
      (pairCode a (natBits (enumRank A P hP a w)), []) := by
    simpa [F, rankIndex, natBits, decodeBits_natBits,
      decodeFirst_pairCode, decodeSecond_pairCode] using
      (Part.eq_some_iff.mp (enumRecord_enumRank A P hP a w hw))
  exact hc (pairCode a (natBits (enumRank A P hP a w))) [] w hmem

private theorem nodup_map_on {α β : Type*} (l : List α) (f : α → β) :
    l.Nodup →
      (∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) →
        (l.map f).Nodup := by
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hn hi
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨v, hv, hvf⟩ := List.mem_map.mp hmem
      have hav : a = v :=
        hi a (by simp) v (List.mem_cons_of_mem a hv) hvf.symm
      exact ha (hav.symm ▸ hv)
    · exact ih hl (fun u hu v hv huv =>
        hi u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv)

/-- If the earlier records have distinct keys, the rank is exactly
one plus the number of their keys.
See Lutz–Lutz (2018), Theorem 5, incidence-rank counting. -/
theorem enumRank_eq_one_add_card_before_keys
    {κ : Type*} [DecidableEq κ]
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (key : BitString → κ)
    (a w : BitString) (hw : P a w)
    (hinj : ∀ u ∈ enumEarlier A P hP a w,
      ∀ v ∈ enumEarlier A P hP a w, key u = key v → u = v) :
    enumRank A P hP a w =
      1 + ((enumEarlier A P hP a w).map key).toFinset.card := by
  classical
  have hnd : (enumEarlier A P hP a w).Nodup :=
    enumerationPrefix_nodup (enumSection A P hP a)
      (enumSection_injective A P hP a) (enumFirstStage A P hP a w)
  have hmap := nodup_map_on _ key hnd hinj
  have hcard := List.toFinset_card_of_nodup hmap
  simp only [List.length_map] at hcard
  rw [enumRank, ite_eq_left hw, hcard]
  omega

/-- If all records in a fiber have keys in a finite set and the key
is injective on that fiber, every one-based rank is bounded by the
cardinality of that set. The injectivity includes the current record.
See Lutz–Lutz (2018), Theorem 5, incidence-rank counting. -/
theorem enumRank_le_card
    {κ : Type*} [DecidableEq κ]
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P)
    (key : BitString → κ) (S : BitString → Finset κ)
    (hkey : ∀ a v, P a v → key v ∈ S a)
    (hinj : ∀ a u v, P a u → P a v → key u = key v → u = v)
    (a w : BitString) (hw : P a w) :
    enumRank A P hP a w ≤ (S a).card := by
  let t := enumFirstStage A P hP a w
  let L := enumerationPrefix (enumSection A P hP a) (t + 1)
  have ht : enumSection A P hP a t = some w :=
    enumFirstStage_spec A P hP a w hw
  have hLP : ∀ v ∈ L, P a v := by
    intro v hv
    obtain ⟨s, _, hs⟩ :=
      (enumerationPrefix_mem (enumSection A P hP a) (t + 1) v).mp hv
    exact (enumSection_range A P hP a v).mpr ⟨s, hs⟩
  have hnd : L.Nodup :=
    enumerationPrefix_nodup (enumSection A P hP a)
      (enumSection_injective A P hP a) (t + 1)
  have hmap : (L.map key).Nodup :=
    nodup_map_on L key hnd (fun u hu v hv huv =>
      hinj a u v (hLP u hu) (hLP v hv) huv)
  have hsubset : (L.map key).toFinset ⊆ S a := by
    intro k hk
    have hk' : k ∈ L.map key := by simpa using hk
    obtain ⟨v, hv, hvk⟩ := List.mem_map.mp hk'
    rw [← hvk]
    exact hkey a v (hLP v hv)
  have hrank : enumRank A P hP a w = L.length := by
    rw [enumRank_eq_of_stage A P hP a t w ht]
    simp [L, enumerationPrefix, ht]
  calc
    enumRank A P hP a w = L.length := hrank
    _ = (L.map key).toFinset.card := by
      rw [List.toFinset_card_of_nodup hmap, List.length_map]
    _ ≤ (S a).card := Finset.card_le_card hsubset

/-- The production relation of the optimal oracle prefix machine
is relatively enumerable uniformly in program, condition, and output.
See Lutz–Lutz (2018), Theorem 5, oracle program enumeration. -/
theorem isREIn_produces_optimalOraclePrefix_condition (A : Set ℕ) :
    IsREIn A (fun z : (BitString × BitString) × BitString =>
      produces (optimalOraclePrefix A) z.1.1 z.1.2 z.2) := by
  have hU : PartrecIn {charOracle A} (optimalOraclePrefix A) :=
    (isDecompressorIn_iff_partrecIn _ _).mp
      (exists_optimalOraclePrefix_spec A).1
  refine ⟨fun z : (BitString × BitString) × BitString =>
    (optimalOraclePrefix A z.1).bind (fun v =>
      cond (decide (v = z.2)) (Part.some (0 : ℕ)) Part.none), ?_, ?_⟩
  · have hbase := hU.comp
      (ComputableIn.fst : ComputableIn {charOracle A}
        (@Prod.fst (BitString × BitString) BitString))
    have heq : Computable
        (fun z : BitString × BitString => decide (z.1 = z.2)) :=
      Primrec.beq.to_comp
    have hargs : Computable
        (fun z : ((BitString × BitString) × BitString) × BitString =>
          (z.2, z.1.2)) := by
      have hleft : Computable
          (@Prod.snd ((BitString × BitString) × BitString) BitString) :=
        Computable.snd
      have hright :=
        (Computable.snd : Computable (@Prod.snd (BitString × BitString) BitString)).comp
          (Computable.fst : Computable
            (@Prod.fst ((BitString × BitString) × BitString) BitString))
      have h := hleft.pair hright
      exact h
    have hguard := (heq.computableIn (O := {charOracle A})).comp
      (hargs.computableIn (O := {charOracle A}))
    have htail := PartrecIn.cond hguard
      (ComputableIn.const (0 : ℕ)).partrecIn PartrecIn.none
    have h := hbase.bind htail.to₂
    exact h
  · intro z
    rw [Part.dom_iff_mem]
    constructor
    · intro hz
      exact ⟨0, Part.mem_bind_iff.mpr ⟨z.2, hz, by simp⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨v, hv, hguard⟩ := Part.mem_bind_iff.mp hn
      by_cases heq : v = z.2
      · simpa only [heq] using hv
      · simp [heq] at hguard

/-- A canonical record packs a program and its output, while the
parameter supplies the arbitrary conditional input to the machine.
See Lutz–Lutz (2018), Theorem 5, oracle program enumeration. -/
def oracleOutputRecord (A : Set ℕ) (a w : BitString) : Prop :=
  w = pairCode (decodeFirst w) (decodeSecond w) ∧
    produces (optimalOraclePrefix A) (decodeFirst w) a (decodeSecond w)

/-- On a packed program-output pair the record predicate is exactly
the production relation, with no restriction on the condition.
See Lutz–Lutz (2018), Theorem 5, oracle program enumeration. -/
@[simp] theorem oracleOutputRecord_pair (A : Set ℕ) (a p v : BitString) :
    oracleOutputRecord A a (pairCode p v) ↔
      produces (optimalOraclePrefix A) p a v := by
  simp [oracleOutputRecord, decodeFirst_pairCode, decodeSecond_pairCode]

/-- The canonical program-output records are uniformly relatively
semidecidable in their arbitrary conditional parameter.
See Lutz–Lutz (2018), Theorem 5, oracle program enumeration. -/
theorem oracleOutputRecord_uniformlyREIn (A : Set ℕ) :
    UniformlyREIn A (oracleOutputRecord A) := by
  have hargs : Computable
      (fun z : BitString × BitString =>
        ((decodeFirst z.2, z.1), decodeSecond z.2)) := by
    have hs : Computable (@Prod.snd BitString BitString) := Computable.snd
    have ha : Computable (@Prod.fst BitString BitString) := Computable.fst
    have hp := decodeFirst_computable.comp hs
    have hv := decodeSecond_computable.comp hs
    have h := (hp.pair ha).pair hv
    exact h
  have hproduces :=
    (isREIn_produces_optimalOraclePrefix_condition A).comp hargs.computableIn
  have hpack : Computable
      (fun w : BitString => pairCode (decodeFirst w) (decodeSecond w)) := by
    have h := pairCode_computable.comp
      (decodeFirst_computable.pair decodeSecond_computable)
    exact h
  have heq : Computable
      (fun z : BitString × BitString => decide (z.1 = z.2)) :=
    Primrec.beq.to_comp
  have hcanon : Computable
      (fun z : BitString × BitString =>
        decide (z.2 = pairCode (decodeFirst z.2) (decodeSecond z.2))) := by
    have hs : Computable (@Prod.snd BitString BitString) := Computable.snd
    have hp := hpack.comp hs
    have h := heq.comp (hs.pair hp)
    exact h
  have hcanonical : IsREIn A
      (fun z : BitString × BitString =>
        z.2 = pairCode (decodeFirst z.2) (decodeSecond z.2)) :=
    isREIn_of_computable_decide hcanon
  exact hcanonical.and hproduces

/-- For a fixed condition, canonical program-output records with
the same program key are equal, by single-valuedness of the machine.
See Lutz–Lutz (2018), Theorem 5, enumeration-key counting. -/
theorem oracleOutputRecord_program_injective (A : Set ℕ)
    (a u v : BitString)
    (hu : oracleOutputRecord A a u) (hv : oracleOutputRecord A a v)
    (hprog : decodeFirst u = decodeFirst v) : u = v := by
  have hvo : produces (optimalOraclePrefix A)
      (decodeFirst u) a (decodeSecond v) := by
    simpa only [hprog] using hv.2
  have hout : decodeSecond u = decodeSecond v := Part.mem_unique hu.2 hvo
  calc
    u = pairCode (decodeFirst u) (decodeSecond u) := hu.1
    _ = pairCode (decodeFirst v) (decodeSecond v) := by rw [hprog, hout]
    _ = v := hv.1.symm

end Kolmogorov.PointToSet
