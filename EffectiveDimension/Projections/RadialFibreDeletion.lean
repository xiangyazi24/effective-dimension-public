/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentration

/-!
# Deletion at finitely many fibre thresholds

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. Delete every pair
whose reverse line fibre exceeds the threshold at some selected level.
The weighted mass loss is at most the sum of the individual level losses.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- The weighted mass of a fibre with a prescribed line label. -/
def radialLineFibreMass {X Y I : Type*} [DecidableEq I]
    (Ys : Finset Y) (ν : Y → ℝ) (f : X → Y → ℝ) (label : X → Y → I)
    (x : X) (L : I) : ℝ :=
  ∑ y ∈ Ys, if label x y = L then ν y * f x y else 0

/-- The total mass of a relation measured with the two finite weights. -/
def radialRelationMass {X Y : Type*} (Xs : Finset X) (Ys : Finset Y)
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) : ℝ :=
  ∑ x ∈ Xs, ∑ y ∈ Ys, (μ x * ν y) * f x y

/-- The mass of the relation read in one fibre from the target side. -/
def radialReverseFibreMass {X Y I : Type*} [DecidableEq I] (Xs : Finset X)
    (μ : X → ℝ) (f : X → Y → ℝ) (label : X → Y → I) (y : Y) (L : I) : ℝ :=
  radialLineFibreMass Xs μ (fun y x => f x y) (fun y x => label x y) y L

/-- The mass of the pairs in reverse fibres above the threshold. -/
def radialBadFibreMass {X Y I : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (μ : X → ℝ) (ν : Y → ℝ)
    (f : X → Y → ℝ) (label : X → Y → I) (H : ℝ) : ℝ :=
  radialRelationMass Xs Ys μ ν fun x y =>
    if H < radialReverseFibreMass Xs μ f label y (label x y) then f x y else 0

/-- Simultaneous deletion gives the fibre bound at every included level.
Any pair counted at several levels only needs to be removed once. -/
theorem exists_radialRelation_bounded_reverseFibres {X Y I K : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (levels : Finset K)
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ)
    (label : K → X → Y → I) (H : K → ℝ)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hν : ∀ y ∈ Ys, 0 ≤ ν y)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y) (hH : ∀ k ∈ levels, 0 ≤ H k) :
    ∃ g : X → Y → ℝ,
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ g x y ∧ g x y ≤ f x y) ∧
      radialRelationMass Xs Ys μ ν f -
          (∑ k ∈ levels, radialBadFibreMass Xs Ys μ ν f (label k) (H k)) ≤
        radialRelationMass Xs Ys μ ν g ∧
      (∀ k ∈ levels, ∀ y ∈ Ys, ∀ L,
        radialReverseFibreMass Xs μ g (label k) y L ≤ H k) := by
  classical
  let bad (k : K) (x : X) (y : Y) : Prop :=
    H k < radialReverseFibreMass Xs μ f (label k) y (label k x y)
  let omitted (x : X) (y : Y) := ∃ k ∈ levels, bad k x y
  let g (x : X) (y : Y) := if omitted x y then 0 else f x y
  have hg (x : X) (hx : x ∈ Xs) (y : Y) (hy : y ∈ Ys) :
      0 ≤ g x y ∧ g x y ≤ f x y := by
    by_cases ho : omitted x y
    · simp only [g, ho, ite_true]
      exact ⟨le_rfl, hf x hx y hy⟩
    · simp only [g, ho, ite_false]
      exact ⟨hf x hx y hy, le_rfl⟩
  let lost (k : K) (x : X) (y : Y) :=
    (μ x * ν y) *
      (if H k < radialReverseFibreMass Xs μ f (label k) y (label k x y) then f x y else 0)
  have hlost (x : X) (hx : x ∈ Xs) (y : Y) (hy : y ∈ Ys) (k : K) :
      0 ≤ lost k x y := by
    unfold lost
    apply mul_nonneg (mul_nonneg (hμ x hx) (hν y hy))
    split_ifs
    · exact hf x hx y hy
    · exact le_rfl
  have hpair (x : X) (hx : x ∈ Xs) (y : Y) (hy : y ∈ Ys) :
      (μ x * ν y) * f x y ≤
        (μ x * ν y) * g x y + ∑ k ∈ levels, lost k x y := by
    by_cases ho : omitted x y
    · have hzero : g x y = 0 := ite_eq_left ho
      obtain ⟨k, hk, hbad⟩ := ho
      have hs : lost k x y ≤ ∑ l ∈ levels, lost l x y :=
        single_le_sum (fun l _ => hlost x hx y hy l) hk
      change H k < radialReverseFibreMass Xs μ f (label k) y (label k x y) at hbad
      rw [hzero, mul_zero, zero_add]
      simpa only [lost, ite_eq_left hbad] using hs
    · simp only [g, ite_eq_right ho]
      exact le_add_of_nonneg_right (sum_nonneg fun k _ => hlost x hx y hy k)
  refine ⟨g, hg, (sub_le_iff_le_add).mpr ?_, ?_⟩
  · calc
      radialRelationMass Xs Ys μ ν f ≤
          ∑ x ∈ Xs, ∑ y ∈ Ys,
            ((μ x * ν y) * g x y + ∑ k ∈ levels, lost k x y) := by
        exact sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x hx y hy
      _ = radialRelationMass Xs Ys μ ν g +
          ∑ x ∈ Xs, ∑ y ∈ Ys, ∑ k ∈ levels, lost k x y := by
        simp only [radialRelationMass, sum_add_distrib]
      _ = radialRelationMass Xs Ys μ ν g +
          ∑ x ∈ Xs, ∑ k ∈ levels, ∑ y ∈ Ys, lost k x y := by
        congr 1
        exact sum_congr rfl fun _ _ => sum_comm
      _ = radialRelationMass Xs Ys μ ν g +
          ∑ k ∈ levels, radialBadFibreMass Xs Ys μ ν f (label k) (H k) := by
        congr 1
        exact sum_comm
  · intro k hk y hy L
    by_cases hbad : H k < radialReverseFibreMass Xs μ f (label k) y L
    · have hz : radialReverseFibreMass Xs μ g (label k) y L = 0 := by
        unfold radialReverseFibreMass radialLineFibreMass
        apply sum_eq_zero
        intro x _
        by_cases hL : label k x y = L
        · have ho : omitted x y := ⟨k, hk, by simpa only [bad, hL] using hbad⟩
          simp only [hL, ite_true, g, ho, mul_zero]
        · simp only [hL, ite_false]
      rw [hz]
      exact hH k hk
    · refine le_trans ?_ (not_lt.mp hbad)
      unfold radialReverseFibreMass radialLineFibreMass
      apply sum_le_sum
      intro x hx
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hg x hx y hy).2 (hμ x hx)
      · exact le_rfl

end

end Kolmogorov.PointToSet
