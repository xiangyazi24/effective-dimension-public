/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicWindowSelection
import EffectiveDimension.Projections.DyadicConditionalBudget

/-!
# Window selection inside the conditional budget universe

The same window keys, scale lists and caps as `DyadicWindowSelection`,
with the input family cut out of the fibre of cells whose complexity,
conditioned on the enumeration advice, is at most the budget.
Csörnyei–Stull, Proposition 3.6 (conditional form, for Theorem 3.5).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The input family: the conditional complexity fibre, filtered by the
original enumerable relation. -/
noncomputable def dyadicCondInputFamily
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a : ℕ) (w : BitString) :
    Finset DyadicCellCode := by
  classical
  exact (dyadicCellComplexityFiber A a n w).filter
    (fun Q => R (pairCode w (natBits n)) (dyadicCellWord n Q))

/-- The input family has exactly the words enumerated by the conditional
budget intersection. -/
theorem dyadicCondInputFamily_words_iff
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a b : ℕ) (w z : BitString) :
    z ∈ (dyadicCondInputFamily A R n a w).image (dyadicCellWord n) ↔
      dyadicCondBudgetIntersection A R (dyadicBudgetKey n a b w) z := by
  classical
  rw [dyadicCondBudgetIntersection_key_iff]
  unfold dyadicCondInputFamily
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, ⟨hQ, hR⟩, rfl⟩
    exact ⟨hR, Q, hQ, rfl⟩
  · rintro ⟨hR, Q, hQ, rfl⟩
    exact ⟨Q, ⟨hQ, hR⟩, rfl⟩

/-- The input family lies inside any normalized family the relation enumerates. -/
theorem dyadicCondInputFamily_subset_of_enumerates
    (A : Set ℕ) (R : BitString → BitString → Prop) (n a : ℕ) (w : BitString)
    (P : Finset DyadicCellCode) (hP : EnumeratesDyadicFamily R n w P)
    (hnorm : IsNormalizedDyadicFamily n P) :
    dyadicCondInputFamily A R n a w ⊆ P := by
  intro Q hQ
  classical
  obtain ⟨hU,hword⟩ := Finset.mem_filter.mp hQ
  obtain ⟨Q', hQ', heq⟩ := Finset.mem_image.mp ((hP (dyadicCellWord n Q)).mp hword)
  have hQ₀ (i : Fin 2) : 0 ≤ Q i :=
    (((mem_dyadicCellComplexityFiber A a n w Q).mp hU).1 i).1
  have hQ'₀ (i : Fin 2) : 0 ≤ Q' i := (hnorm Q' hQ' i).1
  have he := ((dyadicCellWord_eq_iff n n Q' Q hQ'₀ hQ₀).mp heq).2
  simpa only [he] using hQ'

/-- The moving lower cutoff is ignored when reading the original section. -/
def dyadicCondWindowIntersection (A : Set ℕ) (R : BitString → BitString → Prop)
    (key z : BitString) : Prop :=
  dyadicCondBudgetIntersection A R (dyadicWindowBudgetKey key) z

/-- The conditional window intersection is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicCondWindowIntersection
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R) :
    UniformlyREIn A (dyadicCondWindowIntersection A R) := by
  let Z := BitString × BitString
  have hargs : Computable (fun z : Z => (dyadicWindowBudgetKey z.1, z.2)) :=
    (computable_dyadicWindowBudgetKey.comp Computable.fst).pair Computable.snd
  change IsREIn A (fun z : Z => dyadicCondWindowIntersection A R z.1 z.2)
  exact IsREIn.comp
    (F := fun z : Z => dyadicCondBudgetIntersection A R z.1 z.2)
    (f := fun z : Z => (dyadicWindowBudgetKey z.1, z.2))
    (uniformlyREIn_dyadicCondBudgetIntersection A R hR) hargs.computableIn

/-- Words of the input family are those of the conditional window intersection. -/
theorem dyadicCondWindowInputFamily_words_iff
    (A : Set ℕ) (R : BitString → BitString → Prop) (k n a b : ℕ) (w z : BitString) :
    z ∈ (dyadicCondInputFamily A R n a w).image (dyadicCellWord n) ↔
      dyadicCondWindowIntersection A R (dyadicWindowKey n a b k w) z := by
  unfold dyadicCondWindowIntersection
  rw [dyadicWindowBudgetKey_key]
  exact dyadicCondInputFamily_words_iff A R n a b w z

/-- One uniformly enumerable greedy selection for every lower cutoff. -/
def dyadicCondWindowSelection (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : UniformlyREIn A R) (d : ℕ) (key z : BitString) : Prop :=
  ∃ i, dyadicGreedyStage A (dyadicCondWindowIntersection A R)
    (uniformlyREIn_dyadicCondWindowIntersection A R hR) dyadicWindowScales
    (dyadicWindowCap d) key z i

/-- Acceptance of the conditional window selection is uniformly enumerable. -/
theorem uniformlyREIn_dyadicCondWindowSelection
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R) (d : ℕ) :
    UniformlyREIn A (dyadicCondWindowSelection A R hR d) :=
  uniformlyREIn_dyadicGreedyAcceptance A (dyadicCondWindowIntersection A R)
    (uniformlyREIn_dyadicCondWindowIntersection A R hR) dyadicWindowScales
    (dyadicWindowCap d) computable_dyadicWindowScales (computable_dyadicWindowCap d)

/-- A finite accepted family with exactly the selected words. -/
theorem exists_dyadicCondWindowSelectedFamily
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicWindowKey n a b cutoff w
    let V := dyadicCondInputFamily A R n a w
    ∃ (t : ℕ) (T : Finset DyadicCellCode),
      let xs := enumerationPrefix
        (enumSection A (dyadicCondWindowIntersection A R)
          (uniformlyREIn_dyadicCondWindowIntersection A R hR) key) t
      xs.toFinset = V.image (dyadicCellWord n) ∧
      T ⊆ V ∧
      T.image (dyadicCellWord n) =
        capGreedySelect (dyadicWindowScales key).toFinset
          dyadicGreedyAncestor (dyadicWindowCap d key) xs ∧
      EnumeratesDyadicFamily (dyadicCondWindowSelection A R hR d)
        n (dyadicProfileAdvice [a,b,cutoff] w) T := by
  classical
  let key := dyadicWindowKey n a b cutoff w
  let V := dyadicCondInputFamily A R n a w
  let E := dyadicCondWindowIntersection A R
  have hE : UniformlyREIn A E := uniformlyREIn_dyadicCondWindowIntersection A R hR
  obtain ⟨t, ht, _, hstage⟩ := exists_dyadicGreedyStage_stabilizes A E hE
    dyadicWindowScales (dyadicWindowCap d) key (V.image (dyadicCellWord n))
    (dyadicCondWindowInputFamily_words_iff A R cutoff n a b w)
  let xs := enumerationPrefix (enumSection A E hE key) t
  let S := capGreedySelect (dyadicWindowScales key).toFinset
    dyadicGreedyAncestor (dyadicWindowCap d key) xs
  let T := V.filter (fun Q => dyadicCellWord n Q ∈ S)
  have hSV : S ⊆ V.image (dyadicCellWord n) := by
    intro z hz
    have h := (capGreedySelect_spec (dyadicWindowScales key).toFinset
      dyadicGreedyAncestor (dyadicWindowCap d key) xs).1 hz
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
  change (∃ i, dyadicGreedyStage A E hE dyadicWindowScales
    (dyadicWindowCap d) key z i) ↔ z ∈ T.image (dyadicCellWord n)
  rw [himage, hstage, dyadicGreedyStage_iff_mem_capGreedySelect]

/-- The realized family satisfies the caps and retains each input whose
conditional-universe word fibres are strictly below cap. -/
theorem exists_dyadicCondWindowSelectedFamily_spec
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicWindowKey n a b cutoff w
    let V := dyadicCondInputFamily A R n a w
    let U := (dyadicCellComplexityFiber A a n w).image (dyadicCellWord n)
    ∃ T : Finset DyadicCellCode,
      T ⊆ V ∧ IsNormalizedDyadicFamily n T ∧
      EnumeratesDyadicFamily (dyadicCondWindowSelection A R hR d)
        n (dyadicProfileAdvice [a,b,cutoff] w) T ∧
      (∀ m, cutoff ≤ m → m ≤ n → ∀ Q,
        ancestorFibreCard (fun m => dyadicAncestorAddress m n) m Q T ≤ dyadicWindowCap d key m) ∧
      ∀ Q ∈ V, (∀ m, cutoff ≤ m → m ≤ n →
        ancestorFibreCard dyadicGreedyAncestor m
          (dyadicGreedyAncestor m (dyadicCellWord n Q)) U < dyadicWindowCap d key m) →
        Q ∈ T := by
  classical
  let key := dyadicWindowKey n a b cutoff w
  let V := dyadicCondInputFamily A R n a w
  let Uf := dyadicCellComplexityFiber A a n w
  let U := Uf.image (dyadicCellWord n)
  obtain ⟨t,T,hinput,hsub,himage,hR'⟩ :=
    exists_dyadicCondWindowSelectedFamily A R hR cutoff d n a b w
  let xs := enumerationPrefix (enumSection A (dyadicCondWindowIntersection A R)
      (uniformlyREIn_dyadicCondWindowIntersection A R hR) key) t
  have hv (Q : DyadicCellCode) (hQ : Q ∈ V) : Q ∈ Uf := (Finset.mem_filter.mp hQ).1
  have hnormV : IsNormalizedDyadicFamily n V := fun Q hQ =>
    ((mem_dyadicCellComplexityFiber A a n w Q).mp (hv Q hQ)).1
  have hnormT : IsNormalizedDyadicFamily n T := fun Q hQ => hnormV Q (hsub hQ)
  refine ⟨T,hsub,hnormT,hR',?_,?_⟩
  · intro m hlo hhi Q
    have hm := List.mem_toFinset.mpr ((mem_dyadicWindowScales_key cutoff n a b m w).mpr ⟨hlo,hhi⟩)
    refine (ancestorFibreCard_le_dyadicWordFibre n m T hnormT Q).trans ?_
    rw [himage]
    exact (capGreedySelect_spec (dyadicWindowScales key).toFinset
      dyadicGreedyAncestor (dyadicWindowCap d key) xs).2 m hm (dyadicCellWord m Q)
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
      (dyadicWindowScales key).toFinset dyadicGreedyAncestor
      (dyadicWindowCap d key) U xs (dyadicCellWord n Q) hxs hx (by
        intro m hm
        obtain ⟨hlo,hhi⟩ := (mem_dyadicWindowScales_key cutoff n a b m w).mp
          (List.mem_toFinset.mp hm)
        exact hroom m hlo hhi)
    rw [← himage] at haccept
    obtain ⟨Q', hQ', he⟩ := Finset.mem_image.mp haccept
    have heq := ((dyadicCellWord_eq_iff n n Q' Q (fun i => (hnormT Q' hQ' i).1)
      (fun i => (hnormV Q hQ i).1)).mp he).2
    simpa only [heq] using hQ'

end Kolmogorov.PointToSet
