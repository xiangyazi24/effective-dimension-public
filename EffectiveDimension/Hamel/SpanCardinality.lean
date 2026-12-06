/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.HamelBasis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Rat

/-!
# Rational spans of small sets of reals

The rational span of fewer than continuum many reals has fewer than continuum many elements, so every set of
size continuum has a point outside it. This is the stagewise cardinality step of the transfinite construction in
Lutz–Qi–Yu, Theorem 1; it uses only |γ| < 𝔠 at each stage, not regularity of 𝔠.
-/

namespace Kolmogorov.PointToSet

open scoped Cardinal

/-- Finitely supported rational coefficient functions on a set of
generators have cardinality at most the maximum of the generator
cardinality and countable infinity.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981), cardinality estimate for
the transfinite recursion. -/
private theorem finsupp_card_le_max (B : Set ℝ) :
    #(B →₀ ℚ) ≤ max ℵ₀ #B := by
  classical
  have hprod : #(B × ℚ) ≤ max ℵ₀ #B := by
    rw [Cardinal.mk_prod, Cardinal.mkRat]
    simp only [Cardinal.lift_id]
    calc
      #B * ℵ₀ ≤ max (max #B ℵ₀) ℵ₀ :=
        Cardinal.mul_le_max #B ℵ₀
      _ = max ℵ₀ #B := by
        rw [max_eq_left (le_max_right #B ℵ₀), max_comm]
  calc
    #(B →₀ ℚ) ≤ #(Finset (B × ℚ)) :=
      Cardinal.mk_le_of_injective (Finsupp.graph_injective B ℚ)
    _ ≤ #(List (B × ℚ)) :=
      Cardinal.mk_le_of_surjective List.toFinset_surjective
    _ ≤ max ℵ₀ #(B × ℚ) := Cardinal.mk_list_le_max _
    _ ≤ max ℵ₀ (max ℵ₀ #B) := max_le_max le_rfl hprod
    _ = max ℵ₀ #B := max_eq_right (le_max_left _ _)

/-- The rational span of a set of reals has cardinality at most
max ℵ₀ #B: every element is the image of a finitely supported
rational coefficient function on B.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981), cardinality estimate for
the transfinite recursion. -/
theorem mk_span_le_max (B : Set ℝ) :
    #(Submodule.span ℚ B) ≤ max ℵ₀ #B := by
  classical
  let encode : (B →₀ ℚ) → Submodule.span ℚ B :=
    fun c =>
      ⟨Finsupp.linearCombination ℚ (fun x : B => (x : ℝ)) c,
        (Finsupp.mem_span_iff_linearCombination (R := ℚ) B _).2
          ⟨c, rfl⟩⟩
  have hencode : Function.Surjective encode := by
    intro y
    obtain ⟨c, hc⟩ :=
      (Finsupp.mem_span_iff_linearCombination (R := ℚ) B y.1).1 y.2
    exact ⟨c, Subtype.ext hc⟩
  exact (Cardinal.mk_le_of_surjective hencode).trans
    (finsupp_card_le_max B)

/-- If B has cardinality strictly below the continuum, then its
rational span also has cardinality strictly below the continuum.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981), small-span estimate used
at each stage of the transfinite recursion. -/
theorem mk_span_lt_continuum {B : Set ℝ} (hB : #B < 𝔠) :
    #(Submodule.span ℚ B) < 𝔠 := by
  exact (mk_span_le_max B).trans_lt
    (max_lt_iff.mpr ⟨Cardinal.aleph0_lt_continuum, hB⟩)

/-- A set of continuum cardinality contains a real outside the
rational span of every set of smaller cardinality.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981), choice of a fresh vector
at each stage of the transfinite recursion. -/
theorem exists_mem_not_mem_span_of_card_eq_continuum
    (S B : Set ℝ) (hS : #S = 𝔠) (hB : #B < 𝔠) :
    ∃ x ∈ S, x ∉ Submodule.span ℚ B := by
  classical
  by_contra h
  have hsubset : S ⊆ (Submodule.span ℚ B : Set ℝ) := by
    intro x hx
    by_contra hxspan
    exact h ⟨x, hx, hxspan⟩
  have hinj : Function.Injective
      (fun x : S =>
        (⟨(x : ℝ), hsubset x.property⟩ : Submodule.span ℚ B)) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : Submodule.span ℚ B => (z : ℝ)) hxy
  have hle : #S ≤ #(Submodule.span ℚ B) :=
    Cardinal.mk_le_of_injective hinj
  rw [hS] at hle
  exact (not_lt_of_ge hle) (mk_span_lt_continuum hB)

end Kolmogorov.PointToSet
