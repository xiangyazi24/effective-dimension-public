/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.JumpGaugeDefinitions
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Separated nets and open-ball covering numbers

Elementary covering-number facts used in the specified-radius packing arguments of Lutz, Lutz
and Mayordomo (2023), Theorem 5.2: a separated family is a lower bound for the open-ball
covering number, a finite maximal separated set containing a prescribed point is a net, and
compact sets have finite covering numbers.
-/

namespace Kolmogorov.PointToSet

open Metric
open scoped ENNReal

variable {W : Type*} [MetricSpace W]

/-- A finite family of members of `S` that are pairwise at distance at least `2r` needs at
least that many balls of radius `r` to cover `S`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.23). -/
theorem card_le_openBallCoveringNumber_of_separated {ι : Type*} {S : Set W} {r : ℝ}
    (P : Finset ι) (g : ι → W) (hg : ∀ i ∈ P, g i ∈ S)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 2 * r ≤ dist (g i) (g j)) :
    (P.card : ℝ≥0∞) ≤ openBallCoveringNumber S r := by
  classical
  rcases P.eq_empty_or_nonempty with hP | ⟨i₀, hi₀⟩
  · simp [hP]
  have : Nonempty W := ⟨g i₀⟩
  refine le_iInf₂ fun C hC => ?_
  have hex : ∀ i : ι, i ∈ P → ∃ c ∈ C, g i ∈ ball c r := by
    intro i hi
    have h := hC (hg i hi)
    simpa only [Set.mem_iUnion, exists_prop] using h
  choose! c hcC hci using hex
  have hmaps : Set.MapsTo c (↑P : Set ι) C := fun i hi => hcC i hi
  have hinj : Set.InjOn c (↑P : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have h1 : dist (g i) (c i) < r := mem_ball.mp (hci i hi)
    have h2 : dist (g j) (c j) < r := mem_ball.mp (hci j hj)
    have h3 := hsep i hi j hj hne
    have h4 := dist_triangle4 (g i) (c i) (c j) (g j)
    have hcc : dist (c i) (c j) = 0 := by rw [hij, dist_self]
    rw [dist_comm (c j) (g j)] at h4
    linarith
  have h := Set.encard_le_encard_of_injOn hmaps hinj
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact ENat.toENNReal_le.mpr h

/-- Covering numbers of compact sets are finite.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem openBallCoveringNumber_ne_top_of_isCompact {E : Set W} (hE : IsCompact E) {ε : ℝ}
    (hε : 0 < ε) : openBallCoveringNumber E ε ≠ ⊤ := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hE hε
  have hle : openBallCoveringNumber E ε ≤ (t.encard : ℝ≥0∞) :=
    iInf₂_le t (by simpa only [Set.mem_iUnion, exists_prop] using hcov)
  refine ne_top_of_le_ne_top ?_ hle
  rw [ht.encard_eq_coe_toFinset_card]
  exact ENNReal.natCast_ne_top _

/-- A finite maximal-cardinality `ρ`-separated subset of `A` containing a prescribed point
is a `ρ`-net of `A`, provided separated finite subsets have bounded cardinality.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equations (4.11),
(4.19). -/
theorem exists_separated_net (A : Set W) {x₀ : W} (hx₀ : x₀ ∈ A) {ρ : ℝ} (hρ : 0 < ρ)
    (B : ℕ)
    (hB : ∀ P : Finset W, (↑P : Set W) ⊆ A → x₀ ∈ P →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) → P.card ≤ B) :
    ∃ P : Finset W, (↑P : Set W) ⊆ A ∧ x₀ ∈ P ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) ∧ A ⊆ ⋃ p ∈ P, ball p ρ := by
  classical
  let S : Set ℕ := {n | ∃ P : Finset W, (↑P : Set W) ⊆ A ∧ x₀ ∈ P ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) ∧ P.card = n}
  have hne : S.Nonempty := by
    refine ⟨1, {x₀}, by simpa using hx₀, by simp, ?_, by simp⟩
    intro p hp q hq hpq
    simp only [Finset.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  have hbdd : BddAbove S := ⟨B, by
    rintro n ⟨P, hPA, hxP, hsep, rfl⟩
    exact hB P hPA hxP hsep⟩
  obtain ⟨P, hPA, hxP, hsep, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨P, hPA, hxP, hsep, fun a ha => ?_⟩
  by_contra hnot
  have hfar : ∀ p ∈ P, ρ ≤ dist a p := by
    intro p hp
    by_contra hlt
    exact hnot (Set.mem_iUnion₂.mpr ⟨p, hp, mem_ball.mpr (not_le.mp hlt)⟩)
  have haP : a ∉ P := fun h => by
    have := hfar a h
    rw [dist_self] at this
    linarith
  have hmem : P.card + 1 ∈ S := by
    refine ⟨insert a P, ?_, Finset.mem_insert_of_mem hxP, ?_, Finset.card_insert_of_notMem haP⟩
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
      · exact ha
      · exact hPA hz'
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · exact hfar q hq'
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [dist_comm]; exact hfar p hp'
        · exact hsep p hp' q hq' hpq
  have := le_csSup hbdd hmem
  rw [← hcard] at this
  omega

/-- A net bounds the open-ball covering number by its cardinality.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem openBallCoveringNumber_le_of_net {A : Set W} {ρ : ℝ} (P : Finset W)
    (hcov : A ⊆ ⋃ p ∈ P, ball p ρ) : openBallCoveringNumber A ρ ≤ P.card := by
  have h : openBallCoveringNumber A ρ ≤ ((↑P : Set W).encard : ℝ≥0∞) :=
    iInf₂_le (↑P : Set W) (by simpa only [Finset.mem_coe] using hcov)
  rwa [Set.encard_coe_eq_coe_finsetCard] at h

/-- In a compact set, separated finite subsets have cardinality bounded by a covering number.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.19). -/
theorem exists_bound_separated_of_isCompact {E : Set W} (hE : IsCompact E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ B : ℕ, ∀ V ⊆ E, ∀ P : Finset W, (↑P : Set W) ⊆ V →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ dist p q) → P.card ≤ B := by
  have hfin := openBallCoveringNumber_ne_top_of_isCompact hE (half_pos hρ)
  refine ⟨⌈(openBallCoveringNumber E (ρ / 2)).toReal⌉₊, fun V hV P hPV hsep => ?_⟩
  have h1 := card_le_openBallCoveringNumber_of_separated (S := E) (r := ρ / 2) P id
    (fun i hi => hV (hPV hi)) (fun i hi j hj hij => by
      have := hsep i hi j hj hij
      simp only [id]
      linarith)
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_natCast] at h2
  exact_mod_cast h2.trans (Nat.le_ceil _)

end Kolmogorov.PointToSet
