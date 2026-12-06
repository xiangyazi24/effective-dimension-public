/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Generalized Kraft inequality for `ν`-`s`-supergales (Lutz–Mayordomo, Lemma 3.5)

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*
(47-page author manuscript, Lemma 3.5): for a finite alphabet `Σ`, a
probability measure `ν` on `Σ*`, `s ∈ [0, ∞)`, a `ν`-`s`-supergale `d`,
a word `w`, and a prefix set `B ⊆ Σ*`,

  `∑_{u ∈ B} d(wu) ν(wu)^s ≤ d(w) ν(w)^s`.

The proof only uses the supergale inequality: the quantity
`m(w) = d(w) ν(w)^s` is a nonnegative function on the `Σ`-ary tree whose
children sum to at most the parent, and every such function satisfies the
antichain bound.  We prove the general tree statement over an arbitrary
finite alphabet, then the paper's statement in real-valued and
extended-real-valued forms.
-/

open scoped BigOperators ENNReal NNReal

namespace Kolmogorov
namespace LutzMayordomo

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A prefix set (prefix-free set) of words: no element is a proper prefix
of another. -/
def IsPrefixSet (B : Set (List α)) : Prop :=
  ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u <+: v → u = v

/-- A probability measure on `Σ*` in the sense of Lutz–Mayordomo:
`ν(λ) = 1` and `ν(w) = ∑_{a ∈ Σ} ν(wa)`, with values in `[0, 1]`. -/
def IsWordProbabilityMeasure (ν : List α → ℝ) : Prop :=
  (∀ w, 0 ≤ ν w ∧ ν w ≤ 1) ∧ ν [] = 1 ∧ ∀ w, ν w = ∑ a, ν (w ++ [a])

/-- A `ν`-`s`-supergale: `d : Σ* → [0, ∞)` with
`d(w) ν(w)^s ≥ ∑_{a ∈ Σ} d(wa) ν(wa)^s`. -/
def IsMeasureSupergale (ν : List α → ℝ) (s : ℝ) (d : List α → ℝ) : Prop :=
  (∀ w, 0 ≤ d w) ∧
    ∀ w, ∑ a, d (w ++ [a]) * ν (w ++ [a]) ^ s ≤ d w * ν w ^ s

section Tree

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- Antichain bound for a finite prefix set, by induction on the maximal
length, for any nonnegative tree mass whose children sum to at most the
parent. -/
theorem treeMass_finset_le (m : List α → M) (hm0 : ∀ w, 0 ≤ m w)
    (hm : ∀ w, ∑ a, m (w ++ [a]) ≤ m w) :
    ∀ (n : ℕ) (w : List α) (F : Finset (List α)),
      IsPrefixSet (F : Set (List α)) → (∀ u ∈ F, u.length ≤ n) →
        ∑ u ∈ F, m (w ++ u) ≤ m w := by
  intro n
  induction n with
  | zero =>
    intro w F hF hlen
    by_cases h0 : ([] : List α) ∈ F
    · have hFeq : F = {[]} := by
        ext u
        constructor
        · intro hu
          have := hF h0 hu (List.nil_prefix)
          simp [this]
        · intro hu
          simp at hu
          simpa [hu] using h0
      simp [hFeq]
    · have hE : ∑ u ∈ F, m (w ++ u) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have : u = [] := List.eq_nil_of_length_eq_zero (by have := hlen u hu; omega)
        exact absurd (this ▸ hu) h0
      rw [hE]
      exact hm0 w
  | succ n ih =>
    intro w F hF hlen
    by_cases h0 : ([] : List α) ∈ F
    · have hFeq : F = {[]} := by
        ext u
        constructor
        · intro hu
          have := hF h0 hu (List.nil_prefix)
          simp [this]
        · intro hu
          simp at hu
          simpa [hu] using h0
      simp [hFeq]
    · -- split by first letter
      have hfib : ∑ u ∈ F, m (w ++ u) =
          ∑ o : Option α, ∑ u ∈ F.filter (fun u => u.head? = o), m (w ++ u) := by
        rw [Finset.sum_fiberwise]
      have hnone : ∑ u ∈ F.filter (fun u => u.head? = none), m (w ++ u) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.mem_filter, List.head?_eq_none_iff] at hu
        exact absurd (hu.2 ▸ hu.1) h0
      have hsome : ∀ a : α,
          ∑ u ∈ F.filter (fun u => u.head? = some a), m (w ++ u) ≤ m (w ++ [a]) := by
        intro a
        set S := F.filter (fun u => u.head? = some a) with hS
        have hcons : ∀ u ∈ S, u = a :: u.tail := by
          intro u hu
          rw [hS, Finset.mem_filter] at hu
          cases u with
          | nil => simp at hu
          | cons b t => simp at hu; simp [hu.2]
        have hinj : Set.InjOn List.tail (S : Set (List α)) := by
          intro u hu v hv huv
          rw [hcons u hu, hcons v hv, huv]
        have hrw : ∑ u ∈ S, m (w ++ u) = ∑ u ∈ S, m ((w ++ [a]) ++ u.tail) := by
          apply Finset.sum_congr rfl
          intro u hu
          conv_lhs => rw [hcons u hu]
          simp
        rw [hrw, ← Finset.sum_image (f := fun v => m ((w ++ [a]) ++ v)) hinj]
        apply ih
        · intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
          obtain ⟨u, hu, rfl⟩ := hx
          obtain ⟨v, hv, rfl⟩ := hy
          have hpre : u <+: v := by
            rw [hcons u hu, hcons v hv]
            exact (List.prefix_cons_inj a).mpr hxy
          have := hF (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hpre
          rw [this]
        · intro x hx
          simp only [Finset.mem_image] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          have h1 := hlen u (Finset.mem_filter.mp hu).1
          have h2 := congrArg List.length (hcons u hu)
          simp at h2
          simp
          omega
      rw [hfib, Fintype.sum_option, hnone, zero_add]
      exact (Finset.sum_le_sum fun a _ => hsome a).trans (hm w)

/-- Antichain bound for every finite prefix set. -/
theorem treeMass_finset_le' (m : List α → M) (hm0 : ∀ w, 0 ≤ m w)
    (hm : ∀ w, ∑ a, m (w ++ [a]) ≤ m w) (w : List α) (F : Finset (List α))
    (hF : IsPrefixSet (F : Set (List α))) :
    ∑ u ∈ F, m (w ++ u) ≤ m w :=
  treeMass_finset_le m hm0 hm (F.sup List.length) w F hF
    (fun _ hu => Finset.le_sup (f := List.length) hu)

end Tree

/-- Extended-real tree mass: the antichain bound for an arbitrary
(possibly infinite) prefix set. -/
theorem treeMass_tsum_le (m : List α → ℝ≥0∞)
    (hm : ∀ w, ∑ a, m (w ++ [a]) ≤ m w) (w : List α) (B : Set (List α))
    (hB : IsPrefixSet B) :
    ∑' u : B, m (w ++ (u : List α)) ≤ m w := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hsub : IsPrefixSet ((s.map (Function.Embedding.subtype _) : Finset (List α)) :
      Set (List α)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨u, -, rfl⟩ := hx
    obtain ⟨v, -, rfl⟩ := hy
    exact hB u.2 v.2 hxy
  have := treeMass_finset_le' m (fun _ => zero_le) hm w _ hsub
  simpa [Finset.sum_map] using this

/-- **Lutz–Mayordomo, Lemma 3.5 (generalized Kraft inequality).**
For a finite alphabet, a probability measure `ν` on `Σ*`, `s ≥ 0`, a
`ν`-`s`-supergale `d`, any word `w` and any prefix set `B`, the family
`u ↦ d(wu) ν(wu)^s` over `B` is summable and
`∑_{u ∈ B} d(wu) ν(wu)^s ≤ d(w) ν(w)^s`.

The measure and exponent hypotheses are those printed; the proof does not
use them beyond nonnegativity. -/
theorem lutzMayordomo_lemma3_5 (ν : List α → ℝ)
    (hν : IsWordProbabilityMeasure ν) (s : ℝ) (_hs : 0 ≤ s)
    (d : List α → ℝ) (hd : IsMeasureSupergale ν s d)
    (w : List α) (B : Set (List α)) (hB : IsPrefixSet B) :
    Summable (fun u : B => d (w ++ (u : List α)) * ν (w ++ (u : List α)) ^ s) ∧
      ∑' u : B, d (w ++ (u : List α)) * ν (w ++ (u : List α)) ^ s ≤
        d w * ν w ^ s := by
  set m : List α → ℝ := fun v => d v * ν v ^ s with hmdef
  have hm0 : ∀ v, 0 ≤ m v := fun v =>
    mul_nonneg (hd.1 v) (Real.rpow_nonneg (hν.1 v).1 s)
  have hfin : ∀ t : Finset B, ∑ u ∈ t, m (w ++ (u : List α)) ≤ m w := by
    intro t
    have hsub : IsPrefixSet ((t.map (Function.Embedding.subtype _) : Finset (List α)) :
        Set (List α)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, rfl⟩ := hy
      exact hB u.2 v.2 hxy
    have := treeMass_finset_le' m hm0 hd.2 w _ hsub
    simpa [Finset.sum_map] using this
  have hsum : Summable (fun u : B => m (w ++ (u : List α))) :=
    summable_of_sum_le (fun u => hm0 _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- The extended-real form of Lemma 3.5, for `d, ν` with values in
`[0, ∞]` (no summability side condition). -/
theorem lutzMayordomo_lemma3_5_ennreal (ν d : List α → ℝ≥0∞) (s : ℝ)
    (hd : ∀ w, ∑ a, d (w ++ [a]) * ν (w ++ [a]) ^ s ≤ d w * ν w ^ s)
    (w : List α) (B : Set (List α)) (hB : IsPrefixSet B) :
    ∑' u : B, d (w ++ (u : List α)) * ν (w ++ (u : List α)) ^ s ≤ d w * ν w ^ s :=
  treeMass_tsum_le (fun v => d v * ν v ^ s) hd w B hB

end LutzMayordomo
end Kolmogorov
