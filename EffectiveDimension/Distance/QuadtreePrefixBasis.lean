/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.NestedCellChoquet
import Mathlib.Topology.MetricSpace.PiNat

/-! The clopen cells of the four-letter sequence space. -/

namespace Kolmogorov.PointToSet.Quadtree

open Set
open scoped ENNReal

abbrev Address := ℕ → Fin 4
abbrev Word := Σ n : ℕ, Fin n → Fin 4

def wordCell (w : Word) : Set Address :=
  {x | ∀ i : Fin w.1, x i.1 = w.2 i}

def extend (w : Word) (j : ℕ) : Fin 4 :=
  if h : j < w.1 then w.2 ⟨j, h⟩ else 0

theorem extend_mem (w : Word) : extend w ∈ wordCell w := by
  intro i
  simp [extend, i.isLt]

theorem wordCell_nonempty (w : Word) : (wordCell w).Nonempty := ⟨extend w, extend_mem w⟩

theorem wordCell_eq_cylinder (w : Word) : wordCell w = PiNat.cylinder (extend w) w.1 := by
  ext x
  rw [PiNat.mem_cylinder_iff]
  constructor
  · intro h i hi
    simpa [extend, hi] using h ⟨i, hi⟩
  · intro h i
    simpa [extend, i.isLt] using h i.1 i.isLt

theorem wordCell_isOpen (w : Word) : IsOpen (wordCell w) := by
  rw [wordCell_eq_cylinder]
  exact PiNat.isOpen_cylinder (fun _ : ℕ => Fin 4) (extend w) w.1

theorem wordCell_isClosed (w : Word) : IsClosed (wordCell w) := by
  have eq : wordCell w = ⋂ i : Fin w.1, (fun x : Address => x i.1) ⁻¹' {w.2 i} := by
    ext x
    simp [wordCell]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.1)

theorem wordCell_isCompact (w : Word) : IsCompact (wordCell w) :=
  (wordCell_isClosed w).isCompact

theorem wordCell_basis (U : Set Address) (hU : IsOpen U)
    (x : Address) (hx : x ∈ U) : ∃ w, x ∈ wordCell w ∧ wordCell w ⊆ U := by
  obtain ⟨V, ⟨y, n, rfl⟩, hxV, hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 4)).exists_subset_of_mem_open hx hU
  let w : Word := ⟨n, fun i => y i.1⟩
  have h : wordCell w = PiNat.cylinder y n := by
    ext z
    rw [PiNat.mem_cylinder_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.isLt⟩
  exact ⟨w, h ▸ hxV, h ▸ hVU⟩

theorem word_length_le_of_subset {a b : Word} (h : wordCell a ⊆ wordCell b) : b.1 ≤ a.1 := by
  by_contra! hn
  let i : Fin b.1 := ⟨a.1, hn⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ≠ b.2 i := exists_ne _
  let y := Function.update (extend a) a.1 c
  have hya : y ∈ wordCell a := by
    intro j
    dsimp [y]
    rw [Function.update_of_ne j.isLt.ne]
    exact extend_mem a j
  have hyi : y a.1 = c := by simp [y]
  exact hc (hyi.symm.trans (h hya i))

theorem wordCell_nested (a b : Word) (hd : ¬ Disjoint (wordCell a) (wordCell b)) :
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

theorem wordCell_injective : Function.Injective wordCell := by
  intro a b h
  obtain ⟨m, f⟩ := a
  obtain ⟨n, g⟩ := b
  have hs : wordCell ⟨m, f⟩ ⊆ wordCell ⟨n, g⟩ := h.le
  have ht : wordCell ⟨n, g⟩ ⊆ wordCell ⟨m, f⟩ := h.ge
  have hlen : m = n := le_antisymm (word_length_le_of_subset ht) (word_length_le_of_subset hs)
  subst n
  have hfg : f = g := by
    funext i
    exact (extend_mem ⟨m, f⟩ i).symm.trans (hs (extend_mem ⟨m, f⟩) i)
  rw [hfg]

def shortening (w : Word) (k : Fin (w.1 + 1)) : Word :=
  ⟨k.1, fun i => w.2 ⟨i.1, i.isLt.trans_le (Nat.le_of_lt_succ k.isLt)⟩⟩

noncomputable def wordAncestors (w : Word) : Finset Word :=
  Finset.univ.image (shortening w)

theorem mem_wordAncestors_iff (a b : Word) :
    b ∈ wordAncestors a ↔ wordCell a ⊆ wordCell b := by
  classical
  constructor
  · intro h x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    intro i
    exact hx ⟨i.1, i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩
  · intro h
    obtain ⟨n, f⟩ := b
    have hn : n ≤ a.1 := word_length_le_of_subset h
    let j : Fin (a.1 + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hj : shortening a j = (⟨n, f⟩ : Word) := by
      change (⟨n, fun i : Fin n => a.2 ⟨i.1, i.isLt.trans_le hn⟩⟩ : Word) = ⟨n, f⟩
      apply congrArg (fun g : Fin n → Fin 4 => (⟨n, g⟩ : Word))
      funext i
      exact (extend_mem a ⟨i.1, i.isLt.trans_le hn⟩).symm.trans (h (extend_mem a) i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

end Kolmogorov.PointToSet.Quadtree

