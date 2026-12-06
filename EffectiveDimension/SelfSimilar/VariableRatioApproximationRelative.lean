/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.SelfSimilar.VariableRatioApproximationFromRatios
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Relative approximation tables for variable-ratio systems

The table of rational approximations of the contraction ratios, required to be computable relative to an oracle rather
than absolutely, and its existence for every represented IFS. This is the interface change that relativizes the
point-dimension identities of Lutz–Mayordomo (2008), Theorem 4.6, to an arbitrary oracle.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

/-- The rational stopping-approximation table is computable relative to
the oracle used to represent the variable-ratio system.
Lutz–Mayordomo (2008), Appendix C. -/
def VariableRatioApproximationComputableIn {k : ℕ}
    (O : Set ℕ)
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S) : Prop :=
  ComputableIn {charOracle O}
    (fun p : Fin k × ℕ => A.approx p.1 p.2)

/-- An absolutely computable rational stopping-approximation table is
computable relative to every oracle.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioApproximationComputableIn_of_computable
    {k : ℕ} (O : Set ℕ)
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (hA : VariableRatioApproximationComputable S A) :
    VariableRatioApproximationComputableIn O S A := by
  exact (hA.computableIn : ComputableIn {charOracle O}
    (fun p : Fin k × ℕ => A.approx p.1 p.2))

/-- Clipping an approximation into an interval containing a real
number cannot increase its absolute error.
Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioRelativeClampError
    (l u x y ε : ℝ)
    (hl : l ≤ x) (hu : x ≤ u)
    (hε : 0 ≤ ε) (hy : |y - x| ≤ ε) :
    |max l (min u y) - x| ≤ ε := by
  have hylo : x - ε ≤ y := by
    have h := (abs_le.mp hy).1
    linarith only [h]
  have hyhi : y ≤ x + ε := by
    have h := (abs_le.mp hy).2
    linarith only [h]
  have hmin : x - ε ≤ min u y :=
    le_min (by linarith only [hu, hε]) hylo
  have hlow : x - ε ≤ max l (min u y) :=
    hmin.trans (le_max_right _ _)
  have hhigh : max l (min u y) ≤ x + ε := by
    apply max_le
    · linarith only [hl, hε]
    · have h := min_le_right u y
      linarith only [h, hyhi]
  apply abs_le.mpr
  constructor
  · linarith only [hlow]
  · linarith only [hhigh]

/-- A represented variable-ratio IFS has a rational stopping
approximation table computable in its representing oracle.
The construction uses a uniform rational margin and clips the
relative rational names of the contraction ratios.
Lutz–Mayordomo (2008), Appendix C and Lemma 4.5. -/
theorem exists_variableRatioApproximation_computableIn
    {n k : ℕ} (hn : 0 < n) (O : Set ℕ)
    (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S) :
    ∃ A : VariableRatioApproximation S.ratios,
      VariableRatioApproximationComputableIn O S.ratios A := by
  obtain ⟨q, hqOracle, hqErr⟩ :=
    variableRatio_ratios_computableIn hn O S hS
  have hmargin :
      (0 : ℝ) <
        min S.ratios.minRatio (1 - S.ratios.maxRatio) :=
    lt_min S.ratios.minRatio_pos
      (sub_pos.mpr S.ratios.maxRatio_lt_one)
  obtain ⟨δ, hδposReal, hδsmall⟩ :=
    exists_rat_btwn hmargin
  have hδpos : (0 : ℚ) < δ := by
    exact_mod_cast hδposReal
  have hδmin : (δ : ℝ) < S.ratios.minRatio :=
    hδsmall.trans_le (min_le_left _ _)
  have hδmax : (δ : ℝ) < 1 - S.ratios.maxRatio :=
    hδsmall.trans_le (min_le_right _ _)
  have hlow (i : Fin k) : (δ : ℝ) < S.ratios.ratio i :=
    hδmin.trans_le (S.ratios.minRatio_le_ratio i)
  have hupp (i : Fin k) :
      S.ratios.ratio i < 1 - (δ : ℝ) := by
    have h := S.ratios.ratio_le_maxRatio i
    linarith only [h, hδmax]
  have hδorder : δ ≤ 1 - δ := by
    let i : Fin k :=
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2)
        S.ratios.card_ge_two⟩
    have h : (δ : ℝ) ≤ 1 - (δ : ℝ) :=
      le_of_lt ((hlow i).trans (hupp i))
    exact_mod_cast h
  let approx : Fin k → ℕ → ℚ :=
    fun i t => max δ (min (1 - δ) (q (i, t)))
  have hmin : ComputableIn {charOracle O}
      (fun p : Fin k × ℕ => min (1 - δ) (q p)) := by
    exact
      (ComputableReals.primrec_ratMin.to_comp.computableIn₂.comp
        (ComputableIn.const (1 - δ)) hqOracle).of_eq
          (fun _ => rfl)
  have hApproxComp : ComputableIn {charOracle O}
      (fun p : Fin k × ℕ => approx p.1 p.2) := by
    have hmax : ComputableIn {charOracle O}
        (fun p : Fin k × ℕ => max δ (min (1 - δ) (q p))) := by
      exact
        (ComputableReals.primrec_ratMax.to_comp.computableIn₂.comp
          (ComputableIn.const δ) hmin).of_eq
            (fun _ => rfl)
    exact hmax.of_eq (fun _ => rfl)
  have hApproxLower (i : Fin k) (t : ℕ) :
      δ ≤ approx i t := by
    exact le_max_left _ _
  have hApproxUpper (i : Fin k) (t : ℕ) :
      approx i t ≤ 1 - δ := by
    exact max_le hδorder (min_le_left _ _)
  have hApproxError (i : Fin k) (t : ℕ) :
      |(approx i t : ℝ) - S.ratios.ratio i| ≤
        (2 : ℝ)⁻¹ ^ t := by
    have hname := (hqErr i t).le
    have hε : 0 ≤ (2 : ℝ)⁻¹ ^ t :=
      pow_nonneg (by norm_num) _
    have hclamp :
        |max (δ : ℝ)
          (min (1 - (δ : ℝ)) (q (i, t) : ℝ)) -
            S.ratios.ratio i| ≤ (2 : ℝ)⁻¹ ^ t :=
      variableRatioRelativeClampError
        (δ : ℝ) (1 - (δ : ℝ))
        (S.ratios.ratio i) (q (i, t) : ℝ)
        ((2 : ℝ)⁻¹ ^ t)
        (hlow i).le (hupp i).le hε hname
    change
      |((max δ (min (1 - δ) (q (i, t))) : ℚ) : ℝ) -
          S.ratios.ratio i| ≤ (2 : ℝ)⁻¹ ^ t
    simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_sub,
      Rat.cast_one] using hclamp
  let A : VariableRatioApproximation S.ratios :=
    ⟨δ, hδpos, hlow, hupp, approx,
      hApproxLower, hApproxUpper, hApproxError⟩
  exact ⟨A, hApproxComp⟩

end Kolmogorov.PointToSet
