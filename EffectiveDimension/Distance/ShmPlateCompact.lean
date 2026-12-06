/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Compact pin selection in Shmerkin's Proposition B.2

A finite family of measurable sets partitions a measurable good set of pins
into finitely many membership patterns. One can choose a compact subset of
the good set on which each such pattern is compact, with arbitrarily small
additional loss of measure. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- The compact refinement in Shmerkin's Proposition B.2: preserve the
membership patterns of finitely many measurable sets on a compact good set
at arbitrarily small additional measure cost. -/
theorem shm_compact_partition {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {G : Set X} (hG : MeasurableSet G) (T : I → Set X)
    (hT : ∀ i, MeasurableSet (T i)) (F : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, IsCompact E ∧ E ⊆ G ∧ μ Eᶜ ≤ μ Gᶜ + ENNReal.ofReal ε ∧
      ∀ j : Finset I, IsCompact (E ∩ {x | ∀ i ∈ F, x ∈ T i ↔ i ∈ j}) := by
  classical
  induction F using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨K, hKs, hKc, hKm⟩ :=
      hG.exists_isCompact_sdiff_lt (measure_ne_top μ G)
        ((ENNReal.ofReal_pos.mpr hε).ne')
    refine ⟨K, hKc, hKs, ?_, fun j => ?_⟩
    · have hs : Kᶜ ⊆ Gᶜ ∪ (G \ K) := by
        intro x hx
        by_cases hxG : x ∈ G
        · exact Or.inr ⟨hxG, hx⟩
        · exact Or.inl hxG
      exact (measure_mono hs).trans ((measure_union_le _ _).trans
        (add_le_add_right hKm.le _))
    · simpa using hKc
  | @insert i F _hi ih =>
    obtain ⟨E, hEc, hEs, hEm, hEp⟩ := ih (ε := ε / 2) (by positivity)
    obtain ⟨K, hKs, hKc, hKm⟩ :=
      (hEc.isClosed.measurableSet.inter (hT i)).exists_isCompact_sdiff_lt
        (measure_ne_top μ (E ∩ T i))
        ((ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)).ne')
    obtain ⟨L, hLs, hLc, hLm⟩ :=
      (hEc.isClosed.measurableSet.diff (hT i)).exists_isCompact_sdiff_lt
        (measure_ne_top μ (E \ T i))
        ((ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)).ne')
    refine ⟨K ∪ L, hKc.union hLc, ?_, ?_, ?_⟩
    · exact union_subset (hKs.trans (inter_subset_left.trans hEs))
        (hLs.trans (sdiff_subset.trans hEs))
    · have hs : (K ∪ L)ᶜ ⊆ Eᶜ ∪ ((E ∩ T i) \ K) ∪ ((E \ T i) \ L) := by
        intro x hx
        by_cases hxE : x ∈ E
        · by_cases hxi : x ∈ T i
          · exact Or.inl (Or.inr ⟨⟨hxE, hxi⟩, fun hxK => hx (Or.inl hxK)⟩)
          · exact Or.inr ⟨⟨hxE, hxi⟩, fun hxL => hx (Or.inr hxL)⟩
        · exact Or.inl (Or.inl hxE)
      calc
        _ ≤ μ (Eᶜ ∪ ((E ∩ T i) \ K) ∪ ((E \ T i) \ L)) := measure_mono hs
        _ ≤ (μ Eᶜ + μ ((E ∩ T i) \ K)) + μ ((E \ T i) \ L) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ ((μ Gᶜ + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 4)) +
            ENNReal.ofReal (ε / 4) :=
          add_le_add (add_le_add hEm hKm.le) hLm.le
        _ = μ Gᶜ + ENNReal.ofReal (ε / 2 + ε / 4 + ε / 4) := by
          rw [ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2 + ε / 4) (by positivity),
            ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2) (by positivity)]
          ac_rfl
        _ = _ := by rw [show ε / 2 + ε / 4 + ε / 4 = ε by ring]
    · intro j
      by_cases hij : i ∈ j
      · have hp : (K ∪ L) ∩ {x | ∀ a ∈ insert i F, x ∈ T a ↔ a ∈ j} =
            (E ∩ {x | ∀ a ∈ F, x ∈ T a ↔ a ∈ j}) ∩ K := by
          ext x
          constructor
          · rintro ⟨hxKL, hxpat⟩
            have hxTi : x ∈ T i := (hxpat i (Finset.mem_insert_self i F)).2 hij
            have hxK : x ∈ K := hxKL.elim id (fun hxL => False.elim ((hLs hxL).2 hxTi))
            exact ⟨⟨(hKs hxK).1, fun a ha => hxpat a (Finset.mem_insert_of_mem ha)⟩, hxK⟩
          · rintro ⟨⟨_, hxpat⟩, hxK⟩
            refine ⟨Or.inl hxK, ?_⟩
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact ⟨fun _ => hij, fun _ => (hKs hxK).2⟩
            · exact hxpat a ha
        rw [hp]
        exact (hEp j).inter_right hKc.isClosed
      · have hp : (K ∪ L) ∩ {x | ∀ a ∈ insert i F, x ∈ T a ↔ a ∈ j} =
            (E ∩ {x | ∀ a ∈ F, x ∈ T a ↔ a ∈ j}) ∩ L := by
          ext x
          constructor
          · rintro ⟨hxKL, hxpat⟩
            have hxTi : x ∉ T i := fun h => hij ((hxpat i (Finset.mem_insert_self i F)).1 h)
            have hxL : x ∈ L := hxKL.elim (fun hxK => False.elim (hxTi (hKs hxK).2)) id
            exact ⟨⟨(hLs hxL).1, fun a ha => hxpat a (Finset.mem_insert_of_mem ha)⟩, hxL⟩
          · rintro ⟨⟨_, hxpat⟩, hxL⟩
            refine ⟨Or.inr hxL, ?_⟩
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact ⟨fun h => False.elim ((hLs hxL).2 h), fun h => False.elim (hij h)⟩
            · exact hxpat a ha
        rw [hp]
        exact (hEp j).inter_right hLc.isClosed

/-- Shmerkin's Proposition B.2: an open excluded set chosen according to a
finite candidate membership pattern gives a compact retained relation on
the compactly refined set of pins. -/
theorem shm_compact_pattern_relation {X Y I : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (T : I → Set X) (F : Finset I) {E : Set X}
    (hEp : ∀ j : Finset I, IsCompact (E ∩ {x | ∀ i ∈ F, x ∈ T i ↔ i ∈ j}))
    (J : X → Finset I) (hJ : ∀ x, J x ⊆ F ∧ ∀ i ∈ F, x ∈ T i ↔ i ∈ J x)
    (P : Finset I → Set Y) (hP : ∀ j, IsOpen (P j))
    {S : Set Y} (hS : IsCompact S) :
    IsCompact {z : X × Y | z.1 ∈ E ∧ z.2 ∈ S \ P (J z.1)} := by
  classical
  have hEq : {z : X × Y | z.1 ∈ E ∧ z.2 ∈ S \ P (J z.1)} =
      ⋃ j ∈ F.powerset, (E ∩ {x | ∀ i ∈ F, x ∈ T i ↔ i ∈ j}) ×ˢ (S \ P j) := by
    ext z
    constructor
    · rintro ⟨hzE, hzS⟩
      exact mem_iUnion₂.mpr ⟨J z.1, Finset.mem_powerset.mpr (hJ z.1).1,
        ⟨hzE, (hJ z.1).2⟩, hzS⟩
    · intro hz
      obtain ⟨j, hj, ⟨hzE, hzpat⟩, hzS⟩ := mem_iUnion₂.mp hz
      have hJj : J z.1 = j := by
        ext i
        constructor
        · intro hi
          have hiF : i ∈ F := (hJ z.1).1 hi
          exact (hzpat i hiF).1 (((hJ z.1).2 i hiF).2 hi)
        · intro hi
          have hiF : i ∈ F := (Finset.mem_powerset.mp hj) hi
          exact ((hJ z.1).2 i hiF).1 ((hzpat i hiF).2 hi)
      exact ⟨hzE, by simpa only [hJj] using hzS⟩
  rw [hEq]
  exact F.powerset.isCompact_biUnion fun j _ =>
    (hEp j).prod (hS.inter_right (hP j).isClosed_compl)

end Kolmogorov.PointToSet
