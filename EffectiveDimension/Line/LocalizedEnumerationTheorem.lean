/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedEnumerationRefinement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Localized enumeration of lines with finite advice

The fixed-oracle midpoint search identifies an incident line using a
bounded integer search budget. The long-gap separation argument and
the short-gap midpoint estimate give a uniform bound at all scales.

Reference: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines" (2022), Lemma 6.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- When the point-grid precision is sufficiently finer than the
midpoint scale, bounded localized enumeration and separation yield
the parameter-refinement loss 4 ε r / δ. The oracle stays fixed and
all constants are uniform in the finite condition and rate parameters.
Stull (2022), Lemma 6. -/
theorem localizedLine_long_gap_refinement
    (A : Set ℕ) (a b x δ M : ℝ)
    (hδ : 0 < δ) :
    ∃ (H : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (σ : BitString) (r m : ℕ) (η ε : ℝ),
        m + H ≤ r → 0 < ε → 0 ≤ η → η + ε ≤ M →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters u v)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m) r m
            (Nat.ceil ((η + ε) * (r : ℝ)))) : ℝ) ≤
          (4 * ε / δ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨p₀, Mtest, H, hp₀, hMtest, _hH, hsearch⟩ :=
    localizedLine_midpoint_search_choice A a b x
  obtain ⟨B, cIncident, hB, hcIncident, hincident⟩ :=
    localizedLine_incident_code_bounds
      A a b x p₀ Mtest hp₀ hMtest
  obtain ⟨cSearch, hsearchCost⟩ :=
    localizedLine_output_midpoint_condition_cost A p₀ Mtest
  obtain ⟨cCanonical, hcCanonical, hcanonical⟩ :=
    localizedLine_canonical_code_cost A
  let c : ℝ := cIncident + 1
  have hc : 0 ≤ c := by
    dsimp only [c]
    linarith only [hcIncident]
  obtain ⟨cRefine, hcRefine, hrefine⟩ :=
    localizedLine_selected_code_refinement
      A a b x δ B c hδ hB hc
  let C : ℝ :=
    |cSearch| + cCanonical + ((2 / δ) * c + cRefine) + 1
  have hRatio : 0 ≤ (2 / δ) * c :=
    mul_nonneg (div_nonneg (by norm_num) hδ.le) hc
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cSearch, hcCanonical, hRatio, hcRefine]
  refine ⟨H, C, hC, ?_⟩
  intro σ r m η ε hgap hε hη hrate hcost hsep
  let budget : ℕ := Nat.ceil ((η + ε) * (r : ℝ))
  let X : BitString := linePointGridCode a b x r
  let center : BitString := lineParameterMidpointCode a b m
  let condition : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hmr : m ≤ r := by omega
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hr]
  have hbudgetPair :=
    localizedLine_budget_bound
      A a b σ r η ε M hη hε hrate hcost
  have hbudget :
      advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ ≤ budget := by
    simpa only [budget] using hbudgetPair.1
  obtain ⟨y, hfound, htest, hyCost, hlocal⟩ :=
    hsearch σ m r budget hgap hbudget
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint :=
    lineParameters (u 0 : ℝ) (a * x + b - (u 0 : ℝ) * x)
  have hIncidentPair := hincident σ m r y htest
  dsimp only at hIncidentPair
  have hNear :
      dist (rationalEuclideanPoint u) q ≤
        B * dyadicRadius r := by
    simpa only [u, q] using hIncidentPair.1
  have hIncidentCost :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ) +
          cIncident * L + cIncident := by
    simpa only [u, q, L] using hIncidentPair.2
  have hLocal :
      dist q (lineParameters a b) < dyadicRadius m := by
    simpa only [q, u] using hlocal
  have hyCostReal :
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (budget : ℝ) := by
    exact_mod_cast hyCost
  have hBudgetUpper :
      (budget : ℝ) < (η + ε) * (r : ℝ) + 1 := by
    dsimp only [budget]
    exact Nat.ceil_lt_add_one
      (mul_nonneg (add_nonneg hη hε.le) hr)
  have hUpperQ :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (η + ε) * (r : ℝ) + c * L + c := by
    dsimp only [c]
    nlinarith only [hIncidentCost, hyCostReal, hBudgetUpper, hL]
  have hSearchCode :
      (oraclePrefixComplexityNat A y condition : ℝ) ≤
        cSearch := by
    simpa only [condition, X, center] using
      hsearchCost σ
        (linePointGridCode a b x r)
        (lineParameterMidpointCode a b m)
        r m budget y hfound
  have hCanonicalCode :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
        cSearch + cCanonical := by
    have hh := hcanonical y condition
    change
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      (oraclePrefixComplexityNat A y condition : ℝ) +
        cCanonical at hh
    linarith only [hh, hSearchCode]
  have hSelectedRaw :=
    hrefine σ condition y m r η ε
      (cSearch + cCanonical) hmr hε
  dsimp only at hSelectedRaw
  have hSelected :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        (cSearch + cCanonical) +
          (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + cRefine) * L +
          ((2 / δ) * c + cRefine) := by
    simpa only [u, q, L] using
      (hSelectedRaw hLocal hNear hUpperQ hsep hCanonicalCode)
  have hCoeff : ((2 / δ) * c + cRefine) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cSearch, hcCanonical]
  have hConstant :
      cSearch + cCanonical +
        ((2 / δ) * c + cRefine) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cSearch]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤
      (4 * ε / δ) * (r : ℝ) + C * L + C
  linarith only [hSelected, hScaled, hConstant]

/-- An integer search budget at most linear in the precision
has logarithmic description cost, uniformly over the scales.
The rate parameter is used only to select that integer budget.
Stull (2022), Lemma 6, finite search metadata. -/
theorem localizedLine_budget_logarithmic
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r budget : ℕ),
        (budget : ℝ) + 2 ≤ (M + 2) * ((r : ℝ) + 2) →
        2 * Real.logb 2 ((budget : ℝ) + 2) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  have hLogM :
      0 ≤ Real.logb 2 (M + 2) :=
    Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by linarith only [hM])
  let C : ℝ := 2 * Real.logb 2 (M + 2) + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hLogM]
  refine ⟨C, hC, ?_⟩
  intro r budget hbudget
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hb : (0 : ℝ) ≤ (budget : ℝ) := Nat.cast_nonneg budget
  have hMpos : 0 < M + 2 := by linarith only [hM]
  have hrpos : (0 : ℝ) < (r : ℝ) + 2 := by
    linarith only [hr]
  have hbpos : (0 : ℝ) < (budget : ℝ) + 2 := by
    linarith only [hb]
  have hLogR : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by linarith only [hr])
  have hLogBound :
      Real.logb 2 ((budget : ℝ) + 2) ≤
        Real.logb 2 (M + 2) +
          Real.logb 2 ((r : ℝ) + 2) := by
    calc
      Real.logb 2 ((budget : ℝ) + 2) ≤
          Real.logb 2 ((M + 2) * ((r : ℝ) + 2)) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hbpos hbudget
      _ = Real.logb 2 (M + 2) +
          Real.logb 2 ((r : ℝ) + 2) := by
        rw [Real.logb_mul (ne_of_gt hMpos) (ne_of_gt hrpos)]
  have hCoeff : (2 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hLogM]
  have hConstant : 2 * Real.logb 2 (M + 2) ≤ C := by
    dsimp only [C]
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLogR
  change
    2 * Real.logb 2 ((budget : ℝ) + 2) ≤
      C * Real.logb 2 ((r : ℝ) + 2) + C
  linarith only [hLogBound, hScaled, hConstant]

/-- Localized finite-advice line enumeration charges the midpoint
information once and loses at most 4 ε r / δ in parameter refinement.
The estimate holds at every pair of dyadic scales and uniformly over
all finite advice and all rate parameters bounded by M, with a fixed
oracle. Stull (2022), Lemma 6. -/
theorem localized_line_enumeration_with_advice
    (A : Set ℕ) (a b x δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (r m : ℕ) (η ε : ℝ),
        m ≤ r → 0 < ε → 0 ≤ η → η + ε ≤ M →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters u v)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (4 * ε / δ) * (r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cTriple, hcTriple, htriple⟩ :=
    localizedLine_triple_midpoint_conditional A a b x
  obtain ⟨H, cLong, hcLong, hlong⟩ :=
    localizedLine_long_gap_refinement A a b x δ M hδ
  obtain ⟨cShort, hcShort, hshort⟩ :=
    localizedLine_bounded_gap_refinement A a b x H
  obtain ⟨cBudget, hcBudget, hbudgetLogarithmic⟩ :=
    localizedLine_budget_logarithmic M hM
  let C : ℝ := cTriple + cLong + cShort + cBudget
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hcTriple, hcLong, hcShort, hcBudget]
  refine ⟨C, hC, ?_⟩
  intro σ r m η ε hmr hε hη hrate hcost hsep
  let budget : ℕ := Nat.ceil ((η + ε) * (r : ℝ))
  let condition : BitString :=
    lineMidpointBudgetContext σ
      (linePointGridCode a b x r)
      (lineParameterMidpointCode a b m) r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lbudget : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hr]
  have hRateNonneg : 0 ≤ (4 * ε / δ) * (r : ℝ) := by
    apply mul_nonneg
    · exact div_nonneg (mul_nonneg (by norm_num) hε.le) hδ.le
    · exact hr
  have hBudgetUpper :
      (budget : ℝ) + 2 ≤ (M + 2) * ((r : ℝ) + 2) := by
    simpa only [budget] using
      (localizedLine_budget_bound
        A a b σ r η ε M hη hε hrate hcost).2
  have hLogBudget :
      2 * Lbudget ≤ cBudget * L + cBudget := by
    simpa only [Lbudget, L] using
      hbudgetLogarithmic r budget hBudgetUpper
  have hTripleBound :
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) +
        cTriple * L + 2 * Lbudget + cTriple := by
    simpa only [condition, L, Lbudget] using
      htriple σ m r budget hmr
  change
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      A (linePoint a b x) (dyadicRadius r) : ℝ) +
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) A
      (lineParameters a b) (linePoint a b x) m r : ℝ) +
    (4 * ε / δ) * (r : ℝ) + C * L + C
  by_cases hgap : m + H ≤ r
  · have hParam :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          (4 * ε / δ) * (r : ℝ) +
            cLong * L + cLong := by
      simpa only [condition, budget, L] using
        hlong σ r m η ε hgap hε hη hrate hcost hsep
    have hCoeff : cTriple + cLong + cBudget ≤ C := by
      dsimp only [C]
      linarith only [hcShort]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hTripleBound, hParam, hLogBudget,
      hCoeff, hScaled]
  · have hShortGap : r < m + H := by omega
    have hParam :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          cShort * L + cShort := by
      simpa only [condition, L] using
        hshort σ m r budget hmr hShortGap
    have hCoeff : cTriple + cShort + cBudget ≤ C := by
      dsimp only [C]
      linarith only [hcLong]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hTripleBound, hParam, hLogBudget,
      hCoeff, hScaled, hRateNonneg]

end Kolmogorov.PointToSet
