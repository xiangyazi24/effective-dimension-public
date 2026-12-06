/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicBudgetGreedy

/-! # Finite realization of enumerated capped selection -/

namespace Kolmogorov.PointToSet

/-- An earlier enumeration prefix is an initial segment of every later prefix. -/
theorem exists_enumerationPrefix_append (e : ℕ → Option BitString)
    {s t : ℕ} (hst : s ≤ t) :
    ∃ ys, enumerationPrefix e t = enumerationPrefix e s ++ ys := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t _ ih =>
    obtain ⟨ys, hys⟩ := ih
    exact ⟨ys ++ (e t).toList, by rw [enumerationPrefix, hys, List.append_assoc]⟩

section Fold

variable {Cell Scale Address : Type*} [DecidableEq Cell] [DecidableEq Address]

private theorem subset_capGreedyFold
    (scales : Finset Scale) (ancestor : Scale → Cell → Address) (cap : Scale → ℕ)
    (xs : List Cell) (S : Finset Cell) :
    S ⊆ xs.foldl (capGreedyStep scales ancestor cap) S := by
  induction xs generalizing S with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    exact (capGreedyStep_extends scales ancestor cap S x).trans
      (ih (capGreedyStep scales ancestor cap S x))

/-- Extending an input prefix preserves every accepted cell. -/
theorem capGreedySelect_subset_append
    (scales : Finset Scale) (ancestor : Scale → Cell → Address) (cap : Scale → ℕ)
    (xs ys : List Cell) :
    capGreedySelect scales ancestor cap xs ⊆ capGreedySelect scales ancestor cap (xs ++ ys) := by
  unfold capGreedySelect
  rw [List.foldl_append]
  exact subset_capGreedyFold scales ancestor cap ys _

end Fold

/-- A finite range is contained in some enumeration prefix. -/
theorem finite_words_subset_enumerationPrefix (e : ℕ → Option BitString)
    (U : Finset BitString) (hU : ∀ w ∈ U, ∃ j, e j = some w) :
    ∃ t, U ⊆ (enumerationPrefix e t).toFinset := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert w U hw ih =>
    obtain ⟨tw, htw⟩ := hU w (Finset.mem_insert_self _ _)
    obtain ⟨tU, htU⟩ := ih (fun z hz => hU z (Finset.mem_insert_of_mem hz))
    refine ⟨max (tw + 1) tU, ?_⟩
    intro z hz
    apply List.mem_toFinset.mpr
    apply (enumerationPrefix_mem e _ z).mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨tw, (Nat.lt_succ_self _).trans_le (le_max_left _ _), htw⟩
    · obtain ⟨j, hj, hej⟩ :=
        (enumerationPrefix_mem e _ z).mp (List.mem_toFinset.mp (htU hz))
      exact ⟨j, hj.trans_le (le_max_right _ _), hej⟩

/-- An injective enumeration of a finite word family eventually has no
more successful outputs. This assertion does not provide a decision procedure
for whether a given stage is the last successful stage. -/
theorem exists_enumerationPrefix_stabilizes (e : ℕ → Option BitString)
    (U : Finset BitString) (hU : ∀ w, w ∈ U ↔ ∃ j, e j = some w)
    (he : ∀ s t w, e s = some w → e t = some w → s = t) :
    ∃ t, (enumerationPrefix e t).toFinset = U ∧
      ∀ j, t ≤ j → enumerationPrefix e j = enumerationPrefix e t := by
  obtain ⟨t, ht⟩ := finite_words_subset_enumerationPrefix e U (fun w hw => (hU w).mp hw)
  have hstop (j : ℕ) (hj : t ≤ j) : e j = none := by
    cases hjv : e j with
    | none => rfl
    | some w =>
      have hw := ht ((hU w).mpr ⟨j,hjv⟩)
      obtain ⟨s, hs, hsw⟩ := (enumerationPrefix_mem e t w).mp (List.mem_toFinset.mp hw)
      exact False.elim ((Nat.not_lt_of_ge hj) ((he s j w hsw hjv) ▸ hs))
  refine ⟨t, Finset.Subset.antisymm ?_ ht, ?_⟩
  · intro w hw
    obtain ⟨j, _, hej⟩ :=
      (enumerationPrefix_mem e t w).mp (List.mem_toFinset.mp hw)
    exact (hU w).mpr ⟨j,hej⟩
  · intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [enumerationPrefix, hstop j hj]; simpa using ih

/-- With a finite section, the existential accepted-family predicate agrees
with membership in one stabilized finite prefix, on every candidate word. -/
theorem exists_dyadicGreedyStage_stabilizes
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (scales : BitString → List ℕ) (cap : BitString → ℕ → ℕ)
    (key : BitString) (U : Finset BitString) (hU : ∀ w, w ∈ U ↔ P key w) :
    ∃ t, (enumerationPrefix (enumSection A P hP key) t).toFinset = U ∧
      (∀ j, t ≤ j → ∀ w,
        dyadicGreedyStage A P hP scales cap key w j ↔
        dyadicGreedyStage A P hP scales cap key w t) ∧
      ∀ w, (∃ j, dyadicGreedyStage A P hP scales cap key w j) ↔
        dyadicGreedyStage A P hP scales cap key w t := by
  let e := enumSection A P hP key
  obtain ⟨t, ht, hbase⟩ := exists_enumerationPrefix_stabilizes e U
    (fun w => (hU w).trans (enumSection_range A P hP key w))
    (enumSection_injective A P hP key)
  have hlate (j : ℕ) (hj : t ≤ j) (w : BitString) :
      dyadicGreedyStage A P hP scales cap key w j ↔
      dyadicGreedyStage A P hP scales cap key w t := by
    unfold dyadicGreedyStage
    rw [hbase j hj]
  refine ⟨t, ht, hlate, fun w => ⟨?_, fun hw => ⟨t,hw⟩⟩⟩
  rintro ⟨j, hj⟩
  by_cases h : t ≤ j
  · exact (hlate j h w).mp hj
  · rw [dyadicGreedyStage_iff_mem_capGreedySelect] at hj ⊢
    obtain ⟨ys, hys⟩ := exists_enumerationPrefix_append e (Nat.le_of_not_ge h)
    change _ ∈ capGreedySelect _ _ _ (enumerationPrefix e t)
    rw [hys]
    exact capGreedySelect_subset_append _ _ _ _ _ hj


/-- The mathematical input family is the normalized complexity fibre
filtered by the original enumerable relation. -/
noncomputable def dyadicBudgetInputFamily
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a : ℕ) (w : BitString) :
    Finset DyadicCellCode := by
  classical
  exact (dyadicCellComplexityFiber A a n []).filter
    (fun Q => R (pairCode w (natBits n)) (dyadicCellWord n Q))

/-- The mathematical input family has exactly the words enumerated by the
common-key budget intersection. -/
theorem dyadicBudgetInputFamily_words_iff
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a b : ℕ) (w z : BitString) :
    z ∈ (dyadicBudgetInputFamily A R n a w).image (dyadicCellWord n) ↔
      dyadicBudgetIntersection A R (dyadicBudgetKey n a b w) z := by
  classical
  rw [dyadicBudgetIntersection_key_iff]
  unfold dyadicBudgetInputFamily
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, ⟨hQ, hR⟩, rfl⟩
    exact ⟨hR, Q, hQ, rfl⟩
  · rintro ⟨hR, Q, hQ, rfl⟩
    exact ⟨Q, ⟨hQ, hR⟩, rfl⟩

/-- A concrete finite accepted address family has exactly the selected
words. The final finite input list is a real stage prefix, and its order is
preserved in the greedy fold. No stopping time is used in the enumerator. -/
theorem exists_dyadicBudgetSelectedFamily
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicBudgetKey n a b w
    let V := dyadicBudgetInputFamily A R n a w
    ∃ (t : ℕ) (T : Finset DyadicCellCode),
      let xs := enumerationPrefix
        (enumSection A (dyadicBudgetIntersection A R)
          (uniformlyREIn_dyadicBudgetIntersection A R hR) key) t
      xs.toFinset = V.image (dyadicCellWord n) ∧
      T ⊆ V ∧
      T.image (dyadicCellWord n) =
        capGreedySelect (dyadicBudgetScales cutoff key).toFinset
          dyadicGreedyAncestor (dyadicBudgetCap d key) xs ∧
      EnumeratesDyadicFamily (dyadicBudgetSelection A R hR cutoff d)
        n (dyadicProfileAdvice [a,b] w) T := by
  classical
  let key := dyadicBudgetKey n a b w
  let V := dyadicBudgetInputFamily A R n a w
  let E := dyadicBudgetIntersection A R
  have hE : UniformlyREIn A E := uniformlyREIn_dyadicBudgetIntersection A R hR
  obtain ⟨t, ht, _, hstage⟩ := exists_dyadicGreedyStage_stabilizes A E hE
    (dyadicBudgetScales cutoff) (dyadicBudgetCap d) key (V.image (dyadicCellWord n))
    (dyadicBudgetInputFamily_words_iff A R n a b w)
  let xs := enumerationPrefix (enumSection A E hE key) t
  let S := capGreedySelect (dyadicBudgetScales cutoff key).toFinset
    dyadicGreedyAncestor (dyadicBudgetCap d key) xs
  let T := V.filter (fun Q => dyadicCellWord n Q ∈ S)
  have hSV : S ⊆ V.image (dyadicCellWord n) := by
    intro z hz
    have h := (capGreedySelect_spec (dyadicBudgetScales cutoff key).toFinset
      dyadicGreedyAncestor (dyadicBudgetCap d key) xs).1 hz
    rwa [ht] at h
  have himage : T.image (dyadicCellWord n) = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hQ).2
    · intro hz
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (hSV hz)
      exact Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ,hz⟩, rfl⟩
  refine ⟨t, T, ht, Finset.filter_subset _ _, himage, fun z => ?_⟩
  change (∃ i, dyadicGreedyStage A E hE (dyadicBudgetScales cutoff)
    (dyadicBudgetCap d) key z i) ↔ z ∈ T.image (dyadicCellWord n)
  rw [himage, hstage, dyadicGreedyStage_iff_mem_capGreedySelect]

/-- If the original relation enumerates a normalized family, the realized
input family is an actual subfamily of it, not just a subset of its words. -/
theorem dyadicBudgetInputFamily_subset_of_enumerates
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a : ℕ) (w : BitString)
    (P : Finset DyadicCellCode) (hP : EnumeratesDyadicFamily R n w P)
    (hnorm : IsNormalizedDyadicFamily n P) :
    dyadicBudgetInputFamily A R n a w ⊆ P := by
  intro Q hQ
  classical
  obtain ⟨hU,hword⟩ := Finset.mem_filter.mp hQ
  obtain ⟨Q', hQ', heq⟩ := Finset.mem_image.mp ((hP (dyadicCellWord n Q)).mp hword)
  have hQ₀ (i : Fin 2) : 0 ≤ Q i :=
    (((mem_dyadicCellComplexityFiber A a n [] Q).mp hU).1 i).1
  have hQ'₀ (i : Fin 2) : 0 ≤ Q' i := (hnorm Q' hQ' i).1
  have he := ((dyadicCellWord_eq_iff n n Q' Q hQ'₀ hQ₀).mp heq).2
  simpa only [he] using hQ'


/-- Counting matching canonical words dominates counting address descendants. -/
theorem ancestorFibreCard_le_dyadicWordFibre (n m : ℕ) (T : Finset DyadicCellCode)
    (hn : IsNormalizedDyadicFamily n T) (Q : DyadicCellCode) :
    ancestorFibreCard (fun m => dyadicAncestorAddress m n) m Q T ≤
      ancestorFibreCard dyadicGreedyAncestor m (dyadicCellWord m Q)
        (T.image (dyadicCellWord n)) := by
  classical
  let F := T.filter (fun y => dyadicAncestorAddress m n y = Q)
  change F.card ≤ _
  have hinj : Set.InjOn (dyadicCellWord n) (↑F : Set DyadicCellCode) := by
    intro x hx y hy hxy
    have hxT := (Finset.mem_filter.mp (show x ∈ F from hx)).1
    have hyT := (Finset.mem_filter.mp (show y ∈ F from hy)).1
    exact ((dyadicCellWord_eq_iff n n x y (fun i => (hn x hxT i).1)
      (fun i => (hn y hyT i).1)).mp hxy).2
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hyT, ha⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨y, hyT, rfl⟩, by rw [dyadicGreedyAncestor_cell, ha]⟩

/-- The realized address family satisfies the configured caps and retains
each input whose full-universe word fibres are strictly below cap. -/
theorem exists_dyadicBudgetSelectedFamily_spec
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicBudgetKey n a b w
    let V := dyadicBudgetInputFamily A R n a w
    let U := (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)
    ∃ T : Finset DyadicCellCode,
      T ⊆ V ∧ IsNormalizedDyadicFamily n T ∧
      EnumeratesDyadicFamily (dyadicBudgetSelection A R hR cutoff d)
        n (dyadicProfileAdvice [a,b] w) T ∧
      (∀ m, cutoff ≤ m → m ≤ n → ∀ Q,
        ancestorFibreCard (fun m => dyadicAncestorAddress m n) m Q T ≤ dyadicBudgetCap d key m) ∧
      ∀ Q ∈ V, (∀ m, cutoff ≤ m → m ≤ n →
        ancestorFibreCard dyadicGreedyAncestor m
          (dyadicGreedyAncestor m (dyadicCellWord n Q)) U < dyadicBudgetCap d key m) →
        Q ∈ T := by
  classical
  let key := dyadicBudgetKey n a b w
  let V := dyadicBudgetInputFamily A R n a w
  let Uf := dyadicCellComplexityFiber A a n []
  let U := Uf.image (dyadicCellWord n)
  obtain ⟨t,T,hinput,hsub,himage,hR'⟩ :=
    exists_dyadicBudgetSelectedFamily A R hR cutoff d n a b w
  let xs := enumerationPrefix (enumSection A (dyadicBudgetIntersection A R)
      (uniformlyREIn_dyadicBudgetIntersection A R hR) key) t
  have hv (Q : DyadicCellCode) (hQ : Q ∈ V) : Q ∈ Uf := (Finset.mem_filter.mp hQ).1
  have hnormV : IsNormalizedDyadicFamily n V := fun Q hQ =>
    ((mem_dyadicCellComplexityFiber A a n [] Q).mp (hv Q hQ)).1
  have hnormT : IsNormalizedDyadicFamily n T := fun Q hQ => hnormV Q (hsub hQ)
  refine ⟨T,hsub,hnormT,hR',?_,?_⟩
  · intro m hlo hhi Q
    have hm := List.mem_toFinset.mpr ((mem_dyadicBudgetScales_key cutoff n a b m w).mpr ⟨hlo,hhi⟩)
    refine (ancestorFibreCard_le_dyadicWordFibre n m T hnormT Q).trans ?_
    rw [himage]
    exact (capGreedySelect_spec (dyadicBudgetScales cutoff key).toFinset
      dyadicGreedyAncestor (dyadicBudgetCap d key) xs).2 m hm (dyadicCellWord m Q)
  · intro Q hQ hroom
    have hxs (z : BitString) (hz : z ∈ xs) : z ∈ U := by
      have h : z ∈ xs.toFinset := List.mem_toFinset.mpr hz
      rw [hinput] at h
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨Q', hv Q' hQ', rfl⟩
    have hx : dyadicCellWord n Q ∈ xs := by
      apply List.mem_toFinset.mp
      rw [hinput]
      exact Finset.mem_image.mpr ⟨Q,hQ,rfl⟩
    have haccept := mem_capGreedySelect_of_fibres_lt
      (dyadicBudgetScales cutoff key).toFinset dyadicGreedyAncestor
      (dyadicBudgetCap d key) U xs (dyadicCellWord n Q) hxs hx (by
        intro m hm
        obtain ⟨hlo,hhi⟩ := (mem_dyadicBudgetScales_key cutoff n a b m w).mp
          (List.mem_toFinset.mp hm)
        exact hroom m hlo hhi)
    rw [← himage] at haccept
    obtain ⟨Q', hQ', he⟩ := Finset.mem_image.mp haccept
    have heq := ((dyadicCellWord_eq_iff n n Q' Q (fun i => (hnormT Q' hQ' i).1)
      (fun i => (hnormV Q hQ i).1)).mp he).2
    simpa only [heq] using hQ'


/-- Rejection by the full-universe saturation predicate gives exactly
the strict room condition needed to protect a designated leaf. -/
theorem dyadicBudgetFibre_lt_cap_iff_not_saturation
    (A : Set ℕ) (d n a b m : ℕ) (w candidate : BitString) :
    let key := dyadicBudgetKey n a b w
    let U := (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)
    ancestorFibreCard dyadicGreedyAncestor m candidate U < dyadicBudgetCap d key m ↔
      ¬ dyadicBudgetSaturation A d key (pairCode (natBits m) candidate) := by
  dsimp only
  rw [dyadicBudgetSaturation_key_iff, not_le]
  unfold ancestorFibreCard
  have h (z : BitString) :
      dyadicSaturationHit (dyadicBudgetKey n a b w, pairCode (natBits m) candidate) z = true ↔
        dyadicGreedyAncestor m z = candidate := by
    have hd : decodeBits (natBits m) = m := decodeBits_natBits m
    simp only [dyadicSaturationHit, decodeFirst_pairCode, decodeSecond_pairCode,
      hd, dyadicCoarseWordHit, dyadicGreedyAncestor, decide_eq_true_eq]
  simp only [h]

end Kolmogorov.PointToSet
