/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicCoding
import EffectiveDimension.Distance.NestedCellChoquet
import Mathlib.Topology.MetricSpace.PiNat

/-! # Clopen prefixes of Euclidean binary addresses -/

namespace Kolmogorov.PointToSet.EuclideanDyadic

open Set

variable {d : ℕ}

/-- Extend a finite Euclidean address by zero digits. -/
def extend (w : Word d) (j : ℕ) : (Fin d → Fin 2) :=
  if h : j < w.1 then w.2 ⟨j, h⟩ else fun _ => 0

/-- The zero extension belongs to its prefix cylinder. -/
theorem extend_mem (w : Word d) : extend w ∈ wordCell w := by
  intro i
  simp [extend, i.isLt]

/-- Every Euclidean prefix cylinder contains an address. -/
theorem wordCell_nonempty (w : Word d) : (wordCell w).Nonempty := ⟨extend w, extend_mem w⟩

/-- Euclidean prefix cylinders are the standard product-space cylinders. -/
theorem wordCell_eq_cylinder (w : Word d) : wordCell w = PiNat.cylinder (extend w) w.1 := by
  ext x
  rw [PiNat.mem_cylinder_iff]
  constructor
  · intro h i hi
    simpa [extend, hi] using h ⟨i, hi⟩
  · intro h i
    simpa [extend, i.isLt] using h i.1 i.isLt

/-- Euclidean prefix cylinders are open in the product topology. -/
theorem wordCell_isOpen (w : Word d) : IsOpen (wordCell w) := by
  rw [wordCell_eq_cylinder]
  exact PiNat.isOpen_cylinder (fun _ : ℕ => (Fin d → Fin 2)) (extend w) w.1

/-- Euclidean prefix cylinders are closed in the product topology. -/
theorem wordCell_isClosed (w : Word d) : IsClosed (wordCell w) := by
  have eq : wordCell w = ⋂ i : Fin w.1, (fun x : Address d => x i.1) ⁻¹' {w.2 i} := by
    ext x
    simp [wordCell]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.1)

/-- Euclidean prefix cylinders are compact. -/
theorem wordCell_isCompact (w : Word d) : IsCompact (wordCell w) :=
  (wordCell_isClosed w).isCompact

/-- Every open neighborhood of an address contains a prefix cylinder about it. -/
theorem wordCell_basis (U : Set (Address d)) (hU : IsOpen U)
    (x : Address d) (hx : x ∈ U) : ∃ w, x ∈ wordCell w ∧ wordCell w ⊆ U := by
  obtain ⟨V, ⟨y, n, rfl⟩, hxV, hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => (Fin d → Fin 2))).exists_subset_of_mem_open hx hU
  let w : Word d := ⟨n, fun i => y i.1⟩
  have h : wordCell w = PiNat.cylinder y n := by
    ext z
    rw [PiNat.mem_cylinder_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.isLt⟩
  exact ⟨w, h ▸ hxV, h ▸ hVU⟩

/-- In positive dimension, a containing cylinder cannot have a longer prefix. -/
theorem word_length_le_of_subset (hd : 0 < d) {a b : Word d} (h : wordCell a ⊆ wordCell b) : b.1 ≤ a.1 := by
  by_contra! hn
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let i : Fin b.1 := ⟨a.1, hn⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin d → Fin 2), c ≠ b.2 i := exists_ne _
  let y := Function.update (extend a) a.1 c
  have hya : y ∈ wordCell a := by
    intro j
    dsimp [y]
    rw [Function.update_of_ne j.isLt.ne]
    exact extend_mem a j
  have hyi : y a.1 = c := by simp [y]
  exact hc (hyi.symm.trans (h hya i))

/-- Any intersecting pair of prefix cylinders is nested. -/
theorem wordCell_nested (a b : Word d) (hd : ¬ Disjoint (wordCell a) (wordCell b)) :
    wordCell a ⊆ wordCell b ∨ wordCell b ⊆ wordCell a := by
  obtain ⟨x, hxa, hxb⟩ := not_disjoint_iff.mp hd
  rcases le_total b.1 a.1 with hl | hl
  · left
    intro z hz j
    let i : Fin a.1 := ⟨j.1, j.isLt.trans_le hl⟩
    exact (hz i).trans ((hxa i).symm.trans (hxb j))
  · right
    intro z hz j
    let i : Fin b.1 := ⟨j.1, j.isLt.trans_le hl⟩
    exact (hz i).trans ((hxb i).symm.trans (hxa j))

/-- In positive dimension a cylinder determines its prefix word uniquely. -/
theorem wordCell_injective (hd : 0 < d) : Function.Injective (wordCell (d := d)) := by
  intro a b h
  obtain ⟨m, f⟩ := a
  obtain ⟨n, g⟩ := b
  have hs : wordCell ⟨m, f⟩ ⊆ wordCell ⟨n, g⟩ := h.le
  have ht : wordCell ⟨n, g⟩ ⊆ wordCell ⟨m, f⟩ := h.ge
  have hlen : m = n := le_antisymm (word_length_le_of_subset hd ht) (word_length_le_of_subset hd hs)
  subst n
  have hfg : f = g := by
    funext i
    exact (extend_mem ⟨m, f⟩ i).symm.trans (hs (extend_mem ⟨m, f⟩) i)
  rw [hfg]

/-- Shorten a Euclidean digit word to a specified initial length. -/
def shortening (w : Word d) (k : Fin (w.1 + 1)) : Word d :=
  ⟨k.1, fun i => w.2 ⟨i.1, i.isLt.trans_le (Nat.le_of_lt_succ k.isLt)⟩⟩

/-- Finite list, as a finset, of the prefixes of a Euclidean word. -/
noncomputable def wordAncestors (w : Word d) : Finset (Word d) :=
  Finset.univ.image (shortening w)

/-- The finite prefix list indexes exactly the cylinders containing the given one. -/
theorem mem_wordAncestors_iff (hd : 0 < d) (a b : Word d) :
    b ∈ wordAncestors a ↔ wordCell a ⊆ wordCell b := by
  classical
  constructor
  · intro h x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    intro i
    exact hx ⟨i.1, i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩
  · intro h
    obtain ⟨n, f⟩ := b
    have hn : n ≤ a.1 := word_length_le_of_subset hd h
    let j : Fin (a.1 + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hj : shortening a j = (⟨n, f⟩ : Word d) := by
      change (⟨n, fun i : Fin n => a.2 ⟨i.1, i.isLt.trans_le hn⟩⟩ : Word d) = ⟨n, f⟩
      apply congrArg (fun g : Fin n → (Fin d → Fin 2) => (⟨n, g⟩ : Word d))
      funext i
      exact (extend_mem a ⟨i.1, i.isLt.trans_le hn⟩).symm.trans (h (extend_mem a) i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

end Kolmogorov.PointToSet.EuclideanDyadic

