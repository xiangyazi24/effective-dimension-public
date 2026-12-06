/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicGreedyStabilization

/-! # Uniform dyadic selection with an encoded lower cutoff -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A window section stores the upper budget, slope numerator, and lower
cutoff as a three-number profile, followed by the original advice. -/
def dyadicWindowKey (n a b k : ℕ) (w : BitString) : BitString :=
  pairCode (dyadicProfileAdvice [a,b,k] w) (natBits n)

private def dyadicWindowTail (key : BitString) : BitString :=
  decodeSecond (decodeFirst key)

private def dyadicWindowAfterUpper (key : BitString) : BitString :=
  decodeSecond (dyadicWindowTail key)

private def dyadicWindowAfterSlope (key : BitString) : BitString :=
  decodeSecond (dyadicWindowAfterUpper key)

/-- Project a window key to the underlying budget key. This does not
encode the cutoff in the input family's advice or in the budget universe. -/
def dyadicWindowBudgetKey (key : BitString) : BitString :=
  pairCode
    (pairCode (natBits 2)
      (pairCode (decodeFirst (dyadicWindowTail key))
        (pairCode (decodeFirst (dyadicWindowAfterUpper key))
          (decodeSecond (dyadicWindowAfterSlope key)))))
    (decodeSecond key)

/-- Reading the budget key out of a window key recovers the budget key of its data. -/
theorem dyadicWindowBudgetKey_key (n a b k : ℕ) (w : BitString) :
    dyadicWindowBudgetKey (dyadicWindowKey n a b k w) = dyadicBudgetKey n a b w := by
  simp only [dyadicWindowBudgetKey, dyadicWindowAfterSlope, dyadicWindowAfterUpper,
    dyadicWindowTail, dyadicWindowKey, dyadicBudgetKey, dyadicProfileAdvice,
    List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil,
    decodeFirst_pairCode, decodeSecond_pairCode]

private theorem comp_windowTail : Computable dyadicWindowTail :=
  decodeSecond_computable.comp decodeFirst_computable

private theorem comp_windowAfterUpper : Computable dyadicWindowAfterUpper :=
  decodeSecond_computable.comp comp_windowTail

private theorem comp_windowAfterSlope : Computable dyadicWindowAfterSlope :=
  decodeSecond_computable.comp comp_windowAfterUpper

private theorem comp_pairCode {X : Type*} [Primcodable X]
    {f g : X → BitString} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => pairCode (f x) (g x)) :=
  Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
    (g := fun x => (f x, g x)) pairCode_computable (hf.pair hg)

/-- Extracting the budget key from a window key is computable. -/
theorem computable_dyadicWindowBudgetKey : Computable dyadicWindowBudgetKey :=
  comp_pairCode
    (comp_pairCode (Computable.const (natBits 2))
      (comp_pairCode (decodeFirst_computable.comp comp_windowTail)
        (comp_pairCode (decodeFirst_computable.comp comp_windowAfterUpper)
          (decodeSecond_computable.comp comp_windowAfterSlope))))
    decodeSecond_computable

/-- Active scales are decoded from the same key as the complexity budgets. -/
def dyadicWindowScales (key : BitString) : List ℕ :=
  (List.range (dyadicBudgetScale (dyadicWindowBudgetKey key) + 1)).drop
    (decodeBits (decodeFirst (dyadicWindowAfterSlope key)))

/-- The list of active scales is computable from the window key. -/
theorem computable_dyadicWindowScales : Computable dyadicWindowScales := by
  have hn : Computable (fun key => dyadicBudgetScale (dyadicWindowBudgetKey key) + 1) :=
    Primrec.succ.to_comp.comp
      ((decodeBits_computable.comp decodeSecond_computable).comp computable_dyadicWindowBudgetKey)
  have hr : Computable (fun key => List.range (dyadicBudgetScale (dyadicWindowBudgetKey key) + 1)) :=
    Primrec.list_range.to_comp.comp hn
  have hk := decodeBits_computable.comp (decodeFirst_computable.comp comp_windowAfterSlope)
  exact Primrec.list_drop.to_comp.comp hk hr

/-- On a packed window key, the active scales are those from the lower cutoff `k` up to the precision `n`. -/
theorem dyadicWindowScales_key (n a b k : ℕ) (w : BitString) :
    dyadicWindowScales (dyadicWindowKey n a b k w) =
      dyadicBudgetScales k (dyadicBudgetKey n a b w) := by
  unfold dyadicWindowScales dyadicBudgetScales
  rw [dyadicWindowBudgetKey_key]
  simp only [dyadicWindowAfterSlope, dyadicWindowAfterUpper, dyadicWindowTail,
    dyadicWindowKey, dyadicProfileAdvice, List.foldr_cons, List.foldr_nil,
    decodeFirst_pairCode, decodeSecond_pairCode]
  have hk : decodeBits (natBits k) = k := decodeBits_natBits k
  rw [hk]

/-- A scale `m` is active on a packed key exactly when `k ≤ m ≤ n`. -/
theorem mem_dyadicWindowScales_key (k n a b m : ℕ) (w : BitString) :
    m ∈ dyadicWindowScales (dyadicWindowKey n a b k w) ↔ k ≤ m ∧ m ≤ n := by
  rw [dyadicWindowScales_key, mem_dyadicBudgetScales_key]

/-- Caps are unchanged; the additional field only controls where they apply. -/
def dyadicWindowCap (d : ℕ) (key : BitString) (m : ℕ) : ℕ :=
  dyadicBudgetCap d (dyadicWindowBudgetKey key) m

/-- On a packed window key, the cap equals the budget cap of the underlying budget key. -/
theorem dyadicWindowCap_key (d n a b k m : ℕ) (w : BitString) :
    dyadicWindowCap d (dyadicWindowKey n a b k w) m =
      dyadicBudgetCap d (dyadicBudgetKey n a b w) m := by
  unfold dyadicWindowCap
  rw [dyadicWindowBudgetKey_key]

/-- The window cap is computable, uniformly in the key and the scale. -/
theorem computable_dyadicWindowCap (d : ℕ) : Computable₂ (dyadicWindowCap d) :=
  (computable_dyadicBudgetCap d).comp
    (computable_dyadicWindowBudgetKey.comp Computable.fst) Computable.snd

/-- The moving lower cutoff is ignored when reading the original section. -/
def dyadicWindowIntersection (A : Set ℕ) (R : BitString → BitString → Prop)
    (key z : BitString) : Prop :=
  dyadicBudgetIntersection A R (dyadicWindowBudgetKey key) z

/-- The window intersection relation is uniformly recursively enumerable relative to the oracle. -/
theorem uniformlyREIn_dyadicWindowIntersection
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R) :
    UniformlyREIn A (dyadicWindowIntersection A R) := by
  let Z := BitString × BitString
  have hargs : Computable (fun z : Z => (dyadicWindowBudgetKey z.1, z.2)) :=
    (computable_dyadicWindowBudgetKey.comp Computable.fst).pair Computable.snd
  change IsREIn A (fun z : Z => dyadicWindowIntersection A R z.1 z.2)
  exact IsREIn.comp
    (F := fun z : Z => dyadicBudgetIntersection A R z.1 z.2)
    (f := fun z : Z => (dyadicWindowBudgetKey z.1, z.2))
    (uniformlyREIn_dyadicBudgetIntersection A R hR) hargs.computableIn


/-- A word is the cell word of a member of the budget input family exactly when it satisfies the window intersection relation on the packed key. -/
theorem dyadicWindowInputFamily_words_iff
    (A : Set ℕ) (R : BitString → BitString → Prop) (k n a b : ℕ) (w z : BitString) :
    z ∈ (dyadicBudgetInputFamily A R n a w).image (dyadicCellWord n) ↔
      dyadicWindowIntersection A R (dyadicWindowKey n a b k w) z := by
  unfold dyadicWindowIntersection
  rw [dyadicWindowBudgetKey_key]
  exact dyadicBudgetInputFamily_words_iff A R n a b w z

/-- A single uniformly enumerable selection handles every lower cutoff,
rather than fixing that cutoff as part of the enumerator's program. -/
def dyadicWindowSelection (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : UniformlyREIn A R) (d : ℕ) (key z : BitString) : Prop :=
  ∃ i, dyadicGreedyStage A (dyadicWindowIntersection A R)
    (uniformlyREIn_dyadicWindowIntersection A R hR) dyadicWindowScales
    (dyadicWindowCap d) key z i

/-- Acceptance of the greedy window selection is uniformly recursively enumerable relative to the oracle. -/
theorem uniformlyREIn_dyadicWindowSelection
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R) (d : ℕ) :
    UniformlyREIn A (dyadicWindowSelection A R hR d) :=
  uniformlyREIn_dyadicGreedyAcceptance A (dyadicWindowIntersection A R)
    (uniformlyREIn_dyadicWindowIntersection A R hR) dyadicWindowScales
    (dyadicWindowCap d) computable_dyadicWindowScales (computable_dyadicWindowCap d)

/-- A concrete finite accepted address family has exactly the selected
words. The final finite input list is a real stage prefix, and its order is
preserved in the greedy fold. No stopping time is used in the enumerator. -/
theorem exists_dyadicWindowSelectedFamily
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicWindowKey n a b cutoff w
    let V := dyadicBudgetInputFamily A R n a w
    ∃ (t : ℕ) (T : Finset DyadicCellCode),
      let xs := enumerationPrefix
        (enumSection A (dyadicWindowIntersection A R)
          (uniformlyREIn_dyadicWindowIntersection A R hR) key) t
      xs.toFinset = V.image (dyadicCellWord n) ∧
      T ⊆ V ∧
      T.image (dyadicCellWord n) =
        capGreedySelect (dyadicWindowScales key).toFinset
          dyadicGreedyAncestor (dyadicWindowCap d key) xs ∧
      EnumeratesDyadicFamily (dyadicWindowSelection A R hR d)
        n (dyadicProfileAdvice [a,b,cutoff] w) T := by
  classical
  let key := dyadicWindowKey n a b cutoff w
  let V := dyadicBudgetInputFamily A R n a w
  let E := dyadicWindowIntersection A R
  have hE : UniformlyREIn A E := uniformlyREIn_dyadicWindowIntersection A R hR
  obtain ⟨t, ht, _, hstage⟩ := exists_dyadicGreedyStage_stabilizes A E hE
    dyadicWindowScales (dyadicWindowCap d) key (V.image (dyadicCellWord n))
    (dyadicWindowInputFamily_words_iff A R cutoff n a b w)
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

/-- The realized address family satisfies the configured caps and retains
each input whose full-universe word fibres are strictly below cap. -/
theorem exists_dyadicWindowSelectedFamily_spec
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d n a b : ℕ) (w : BitString) :
    let key := dyadicWindowKey n a b cutoff w
    let V := dyadicBudgetInputFamily A R n a w
    let U := (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)
    ∃ T : Finset DyadicCellCode,
      T ⊆ V ∧ IsNormalizedDyadicFamily n T ∧
      EnumeratesDyadicFamily (dyadicWindowSelection A R hR d)
        n (dyadicProfileAdvice [a,b,cutoff] w) T ∧
      (∀ m, cutoff ≤ m → m ≤ n → ∀ Q,
        ancestorFibreCard (fun m => dyadicAncestorAddress m n) m Q T ≤ dyadicWindowCap d key m) ∧
      ∀ Q ∈ V, (∀ m, cutoff ≤ m → m ≤ n →
        ancestorFibreCard dyadicGreedyAncestor m
          (dyadicGreedyAncestor m (dyadicCellWord n Q)) U < dyadicWindowCap d key m) →
        Q ∈ T := by
  classical
  let key := dyadicWindowKey n a b cutoff w
  let V := dyadicBudgetInputFamily A R n a w
  let Uf := dyadicCellComplexityFiber A a n []
  let U := Uf.image (dyadicCellWord n)
  obtain ⟨t,T,hinput,hsub,himage,hR'⟩ :=
    exists_dyadicWindowSelectedFamily A R hR cutoff d n a b w
  let xs := enumerationPrefix (enumSection A (dyadicWindowIntersection A R)
      (uniformlyREIn_dyadicWindowIntersection A R hR) key) t
  have hv (Q : DyadicCellCode) (hQ : Q ∈ V) : Q ∈ Uf := (Finset.mem_filter.mp hQ).1
  have hnormV : IsNormalizedDyadicFamily n V := fun Q hQ =>
    ((mem_dyadicCellComplexityFiber A a n [] Q).mp (hv Q hQ)).1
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
