/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ShortestProgram
import KolmogorovMathlib.Complexity.Incompressibility
import Mathlib.Data.Set.Finite.Basic

/-! # Finite universes of oracle descriptions with a length budget -/

namespace Kolmogorov.PointToSet

private theorem shortestProgram_injective (A : Set ℕ) (w : BitString) :
    Function.Injective (shortestConditionalProgram A w) := by
  intro x y hxy
  have hx := shortestConditionalProgram_produces A w x
  have hy := shortestConditionalProgram_produces A w y
  change x ∈ (optimalOraclePrefix A) (shortestConditionalProgram A w x,w) at hx
  change y ∈ (optimalOraclePrefix A) (shortestConditionalProgram A w y,w) at hy
  rw [← hxy] at hy
  exact Part.mem_unique hx hy

private theorem shortestProgram_mem_budget (A : Set ℕ) (w x : BitString) {a : ℕ}
    (hx : oraclePrefixComplexity A x w ≤ (a : ENat)) :
    shortestConditionalProgram A w x ∈ programsLe a := by
  apply mem_programsLe
  rw [shortestConditionalProgram_length]
  exact ENat.natCast_le_natCast.mp (by simpa only [oraclePrefixComplexity_coe] using hx)

/-- Any finite set of distinct words of conditional complexity at most a
has fewer than 2^(a+1) members. -/
theorem oracleBudget_card_lt (A : Set ℕ) (w : BitString) (a : ℕ)
    (S : Finset BitString)
    (hS : ∀ x ∈ S, oraclePrefixComplexity A x w ≤ (a : ENat)) :
    S.card < 2^(a+1) := by
  have hcard : S.card ≤ (programsLe a).toFinset.card :=
    Finset.card_le_card_of_injOn (shortestConditionalProgram A w)
      (fun x hx => List.mem_toFinset.mpr (shortestProgram_mem_budget A w x (hS x hx)))
      (shortestProgram_injective A w).injOn
  exact hcard.trans_lt (by
    rw [← length_programsLe_add_one]
    exact (List.toFinset_card_le _).trans_lt (Nat.lt_succ_self _))

/-- The entire budget set is finite; its finiteness does not give a
computable enumeration cutoff. -/
theorem oracleBudget_set_finite (A : Set ℕ) (w : BitString) (a : ℕ) :
    {x : BitString | oraclePrefixComplexity A x w ≤ (a : ENat)}.Finite := by
  have hfin : {p : BitString | p ∈ programsLe a}.Finite := by
    exact (programsLe a).toFinset.finite_toSet.subset (fun _ hx => List.mem_toFinset.mpr hx)
  exact hfin.of_injOn
    (fun x hx => shortestProgram_mem_budget A w x hx) (shortestProgram_injective A w).injOn

/-- A finite model of the whole budget set, with the strict uniform count.
Taking the condition to be [] gives the unconditional budget universe. -/
theorem exists_oracleBudget_finset (A : Set ℕ) (w : BitString) (a : ℕ) :
    ∃ U : Finset BitString, (∀ x, x ∈ U ↔ oraclePrefixComplexity A x w ≤ (a : ENat)) ∧
      U.card < 2^(a+1) := by
  classical
  let f := oracleBudget_set_finite A w a
  have h : ∀ x, x ∈ f.toFinset ↔ oraclePrefixComplexity A x w ≤ (a : ENat) :=
    fun _ => f.mem_toFinset
  exact ⟨f.toFinset, h, oracleBudget_card_lt A w a _ (fun x hx => (h x).mp hx)⟩

end Kolmogorov.PointToSet
