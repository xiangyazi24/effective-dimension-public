/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Hamel bases of the reals over the rationals

The predicate `IsHamelBasis` (rationally independent with rational span all of ℝ), its equivalence with a
Mathlib basis indexed by the set, and the insertion and monotonicity steps used by the transfinite
construction in Lutz–Qi–Yu, "The point-to-set principle and the dimensions of Hamel bases"
(Computability 13 (2024)), Theorem 1.
-/

namespace Kolmogorov.PointToSet

open Module

/-- A Hamel basis of the real vector space over the rationals is a
linearly independent set whose rational span is the whole real line.
Lutz–Qi–Yu, The Point-to-Set Principle and the Dimensions of Hamel
Bases, Theorem 1 (arXiv:2109.10981). -/
def IsHamelBasis (B : Set ℝ) : Prop :=
  LinearIndepOn ℚ id B ∧
    Submodule.span ℚ B = (⊤ : Submodule ℚ ℝ)

/-- A subset of the reals is a Hamel basis over the rationals exactly
when its subtype-indexed inclusion map is a Mathlib basis.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981). -/
theorem isHamelBasis_iff_exists_basis (B : Set ℝ) :
    IsHamelBasis B ↔
      ∃ b : Basis B ℚ ℝ, ∀ x : B, b x = (x : ℝ) := by
  constructor
  · rintro ⟨hli, hspan⟩
    have hrange : Set.range (fun x : B => (x : ℝ)) = B := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
    have hsp :
        (⊤ : Submodule ℚ ℝ) ≤
          Submodule.span ℚ (Set.range (fun x : B => (x : ℝ))) := by
      rw [hrange, hspan]
    refine ⟨Basis.mk hli hsp, ?_⟩
    intro x
    exact Basis.mk_apply hli hsp x
  · rintro ⟨b, hb⟩
    constructor
    · change LinearIndependent ℚ (fun x : B => (x : ℝ))
      have hfun : (⇑b) = fun x : B => (x : ℝ) := funext hb
      rw [← hfun]
      exact b.linearIndependent
    · have hrange : Set.range (b : B → ℝ) = B := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          rw [hb x]
          exact x.property
        · intro hy
          exact ⟨⟨y, hy⟩, hb ⟨y, hy⟩⟩
      rw [← b.span_eq, hrange]

/-- Inserting a real outside the rational span preserves linear
independence. This is the one-step independence invariant in the
transfinite Hamel-basis construction.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981). -/
theorem linearIndepOn_insert_of_not_mem_span
    {B : Set ℝ} {x : ℝ}
    (hB : LinearIndepOn ℚ id B)
    (hx : x ∉ Submodule.span ℚ B) :
    LinearIndepOn ℚ id (insert x B) := by
  exact hB.id_insert hx

/-- Inclusion of generating sets gives inclusion of their rational
spans. This is the monotonicity invariant for the Hamel-basis
construction.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981). -/
theorem span_mono_of_subset {B C : Set ℝ} (hBC : B ⊆ C) :
    Submodule.span ℚ B ≤ Submodule.span ℚ C :=
  Submodule.span_mono hBC

end Kolmogorov.PointToSet
