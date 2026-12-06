/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedEnumerationContexts
import EffectiveDimension.Line.LocalizedEnumerationMidpoint
import EffectiveDimension.Line.LocalizedEnumerationInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-information refinement for localized incident lines

The information cost of a rational midpoint is charged once, relative
to the dyadic grid of the point on the line. A fixed-oracle chain rule
transports parameter descriptions from the point condition to its
enrichment by the midpoint. Short scale gaps are resolved directly
from that midpoint, while long gaps use the separation estimate for
an exact incident line.

References: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines", ICALP (2022), Lemma 6; N. Lutz and D. M. Stull,
"Bounding the Dimension of Points on a Line" (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem lineRefinement_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
    (by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr])

private theorem lineRefinement_log_mono
    (m r : ℕ) (hmr : m ≤ r) :
    Real.logb 2 ((m : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hcast : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  linarith only [hcast]

/-- Supplying a rational midpoint to a finite line-point condition
costs at most its conditional prefix information given the point
grid and original advice, with logarithmic precision metadata.
The oracle and machine condition are not enlarged.
Stull (2022), Lemma 6, conditional information accounting. -/
theorem lineMidpoint_condition_information_transfer (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ X center E : BitString) (m r budget : ℕ),
        m ≤ r →
        (oraclePrefixComplexityNat A E
          (linePointBudgetContext σ X r budget) : ℝ) ≤
        (oraclePrefixComplexityNat A E
          (lineMidpointBudgetContext
            σ X center r m budget) : ℝ) +
        (oraclePrefixComplexityNat A center
          (pairCode X σ) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRecover, hRecover⟩ := oracle_recover_advice A
  obtain ⟨cAdjoin, hAdjoin⟩ := oracle_condition_map_le A
    lineAdjoinMidpoint lineAdjoinMidpoint_computable
  obtain ⟨cGrid, hGrid⟩ := oracle_condition_map_le A
    linePointGridCondition linePointGridCondition_computable
  obtain ⟨cScale, hScale⟩ :=
    oracle_precision_parameter_conditional_cost A
      lineCenterScaleCode lineCenterScaleCode_computable
  let C : ℝ :=
    (cRecover : ℝ) + (cAdjoin : ℝ) + (cGrid : ℝ) +
      |cScale| + 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ X center E m r budget hmr
  let base : BitString := linePointBudgetContext σ X r budget
  let extra : BitString := pairCode center (natBits m)
  let enriched : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := lineRefinement_log_nonneg r
  have hRecoverNat :
      oraclePrefixComplexityNat A E base ≤
        oraclePrefixComplexityNat A E (pairCode base extra) +
          oraclePrefixComplexityNat A extra base + cRecover :=
    hRecover extra E base
  have hRecoverReal :
      (oraclePrefixComplexityNat A E base : ℝ) ≤
        (oraclePrefixComplexityNat A E (pairCode base extra) : ℝ) +
          (oraclePrefixComplexityNat A extra base : ℝ) +
          (cRecover : ℝ) := by
    exact_mod_cast hRecoverNat
  have hAdjoinNat :
      oraclePrefixComplexityNat A E (pairCode base extra) ≤
        oraclePrefixComplexityNat A E enriched + cAdjoin := by
    simpa only [base, extra, enriched, lineAdjoinMidpoint_spec] using
      hAdjoin E (pairCode base extra)
  have hAdjoinReal :
      (oraclePrefixComplexityNat A E (pairCode base extra) : ℝ) ≤
        (oraclePrefixComplexityNat A E enriched : ℝ) +
          (cAdjoin : ℝ) := by
    exact_mod_cast hAdjoinNat
  have hGridNat :
      oraclePrefixComplexityNat A center base ≤
        oraclePrefixComplexityNat A center (pairCode X σ) + cGrid := by
    simpa only [base, linePointGridCondition_spec] using
      hGrid center base
  have hGridReal :
      (oraclePrefixComplexityNat A center base : ℝ) ≤
        (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) +
          (cGrid : ℝ) := by
    exact_mod_cast hGridNat
  have hScaleReal :
      (oraclePrefixComplexityNat A extra base : ℝ) ≤
        (oraclePrefixComplexityNat A center base : ℝ) +
          2 * Real.logb 2 ((m : ℝ) + 1) + cScale := by
    simpa only [extra, lineCenterScaleCode] using
      hScale center base m
  have hLogMono :
      Real.logb 2 ((m : ℝ) + 1) ≤ L := by
    simpa only [L] using lineRefinement_log_mono m r hmr
  have hCoeff : (2 : ℝ) ≤ C := by
    dsimp [C]
    have h₀ : (0 : ℝ) ≤ (cRecover : ℝ) := Nat.cast_nonneg _
    have h₁ : (0 : ℝ) ≤ (cAdjoin : ℝ) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ (cGrid : ℝ) := Nat.cast_nonneg _
    linarith only [h₀, h₁, h₂, abs_nonneg cScale]
  have hConst :
      (cRecover : ℝ) + (cAdjoin : ℝ) +
        (cGrid : ℝ) + cScale ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cScale]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (oraclePrefixComplexityNat A E base : ℝ) ≤
      (oraclePrefixComplexityNat A E enriched : ℝ) +
        (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) +
        C * L + C
  linarith only [hRecoverReal, hAdjoinReal, hGridReal,
    hScaleReal, hLogMono, hScaled, hConst]

/-- The advised complexity of the line triple is bounded by the
unadvised precision complexity of its point, one mixed-precision
conditional midpoint description, and a fine parameter description
conditioned on the supplied midpoint. The midpoint information is
charged exactly once and all constants are uniform in finite advice.
Stull (2022), Lemma 6; Lutz–Stull (2020), Lemma 3.1. -/
theorem localizedLine_triple_midpoint_conditional
    (A : Set ℕ) (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (m r budget : ℕ), m ≤ r →
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m)
            r m budget) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((budget : ℝ) + 2) + C := by
  obtain ⟨cTriple, hTriple⟩ :=
    lineTriple_pointPrecisionWord_bound A a b x
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  obtain ⟨cTransfer, hTransferNonneg, hTransfer⟩ :=
    lineMidpoint_condition_information_transfer A
  obtain ⟨cCenter, hCenterNonneg, hCenter⟩ :=
    localizedLine_midpoint_center_cost A a b x
  let C : ℝ := |cTriple| + 2 * |cGrid| +
    cTransfer + cCenter + (cIgnore : ℝ) + 5
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ m r budget hmr
  let X : BitString := linePointGridCode a b x r
  let E : BitString :=
    rationalEuclideanVectorCode 2
      (realDyadicGrid (lineParameters a b) r)
  let center : BitString := lineParameterMidpointCode a b m
  let base : BitString := linePointBudgetContext σ X r budget
  let enriched : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lbudget : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hL : 0 ≤ L := lineRefinement_log_nonneg r
  have hWord :
      linePointPrecisionWord a b x r = pairCode X (natBits r) := rfl
  have hTripleBound :
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A
        (linePoint a b x) r σ : ℝ) +
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r base : ℝ) +
      cTriple * L + 2 * Lbudget + cTriple := by
    have h := hTriple σ r budget
    rw [hWord] at h
    simpa only [base, linePointBudgetContext, L, Lbudget] using h
  have hIgnoreBound :
      (advisedPrecisionComplexityNat 2 A
        (linePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        A (linePoint a b x) (dyadicRadius r) : ℝ) +
      (cIgnore : ℝ) := by
    exact_mod_cast hIgnore σ (linePoint a b x) r
  have hGridBase :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r base : ℝ) ≤
      (oraclePrefixComplexityNat A E base : ℝ) +
        cGrid * L + cGrid := by
    simpa only [E, L] using
      (hGrid base (lineParameters a b) r).1
  have hTransferBound :
      (oraclePrefixComplexityNat A E base : ℝ) ≤
      (oraclePrefixComplexityNat A E enriched : ℝ) +
        (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) +
        cTransfer * L + cTransfer := by
    simpa only [base, enriched, L] using
      hTransfer σ X center E m r budget hmr
  have hGridEnriched :
      (oraclePrefixComplexityNat A E enriched : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r enriched : ℝ) +
        cGrid * L + cGrid := by
    simpa only [E, L] using
      (hGrid enriched (lineParameters a b) r).2
  have hCenterBound :
      (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) A
        (lineParameters a b) (linePoint a b x) m r : ℝ) +
        cCenter * L + cCenter := by
    simpa only [center, X, lineParameterMidpointCode,
      linePointGridCode, L] using
        hCenter σ m r hmr
  have hCoeff :
      cTriple + 2 * cGrid + cTransfer + cCenter ≤ C := by
    dsimp [C]
    have hIgnoreNonneg : (0 : ℝ) ≤ (cIgnore : ℝ) :=
      Nat.cast_nonneg _
    linarith only [le_abs_self cTriple, le_abs_self cGrid,
      hIgnoreNonneg, hTransferNonneg, hCenterNonneg,
      abs_nonneg cGrid]
  have hConst :
      cTriple + 2 * cGrid + cTransfer + cCenter +
        (cIgnore : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cTriple, le_abs_self cGrid,
      abs_nonneg cGrid]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      A (linePoint a b x) (dyadicRadius r) : ℝ) +
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) A
      (lineParameters a b) (linePoint a b x) m r : ℝ) +
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r enriched : ℝ) +
    C * L + 2 * Lbudget + C
  linarith only [hTripleBound, hIgnoreBound, hGridBase,
    hTransferBound, hGridEnriched, hCenterBound,
    hScaled, hConst]

/-- If the fine scale is fewer than a fixed number of steps beyond
the midpoint scale, the midpoint alone yields a parameter refinement
at logarithmic overhead. The fixed oracle and finite advice are
unchanged. Stull (2022), Lemma 6, short-scale case. -/
theorem localizedLine_bounded_gap_refinement
    (A : Set ℕ) (a b x : ℝ) (H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (m r budget : ℕ),
        m ≤ r → r < m + H →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m)
            r m budget) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRefine, hRefine⟩ :=
    localizedLine_refinement_from_code A 1
  obtain ⟨cCenter, hCenterNonneg, hCenter⟩ :=
    lineMidpoint_context_center_cost A
  obtain ⟨cCanonical, hCanonicalNonneg, hCanonical⟩ :=
    localizedLine_canonical_code_cost A
  let C : ℝ := |cRefine| + cCenter + cCanonical +
    2 * (H : ℝ) + 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ m r budget hmr hgap
  let X : BitString := linePointGridCode a b x r
  let center : BitString := lineParameterMidpointCode a b m
  let condition : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 center
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := lineRefinement_log_nonneg r
  have hCenterCost :
      (oraclePrefixComplexityNat A center condition : ℝ) ≤
        cCenter := by
    simpa only [condition, X, center] using
      hCenter σ (linePointGridCode a b x r)
        (lineParameterMidpointCode a b m) r m budget
  have hCanonicalCost :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      cCenter + cCanonical := by
    have h := hCanonical center condition
    change
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      (oraclePrefixComplexityNat A center condition : ℝ) +
        cCanonical at h
    linarith only [h, hCenterCost]
  have hNear :
      dist (rationalEuclideanPoint u) (lineParameters a b) ≤
        dyadicRadius m := by
    simpa only [u, center] using
      lineParameterMidpoint_distance a b m
  have hRefineBound :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) +
      2 * ((r : ℝ) - (m : ℝ)) + cRefine * L + cRefine := by
    have h := hRefine condition (lineParameters a b) u r m
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ)
      hmr (by simpa only [one_mul] using hNear) le_rfl
    simpa only [L] using h
  have hgapLe : r ≤ m + H := Nat.le_of_lt hgap
  have hgapReal : ((r : ℝ) - (m : ℝ)) ≤ (H : ℝ) := by
    have hcast : (r : ℝ) ≤ (m : ℝ) + (H : ℝ) := by
      exact_mod_cast hgapLe
    linarith only [hcast]
  have hCoeff : cRefine ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine, hCenterNonneg,
      hCanonicalNonneg, (Nat.cast_nonneg H : (0 : ℝ) ≤ (H : ℝ))]
  have hConst : cRefine + cCenter + cCanonical +
      2 * (H : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤ C * L + C
  linarith only [hRefineBound, hCanonicalCost, hgapReal,
    hScaled, hConst]

/-- A cheap rational code describing an exact incident line within
the prescribed local ball determines the parameters at loss
4εr/δ, plus a uniform logarithmic precision overhead.
The selected word need not come from a particular search.
Stull (2022), Lemma 6, localized coarse-to-fine refinement. -/
theorem localizedLine_selected_code_refinement
    (A : Set ℕ) (a b x δ B c : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ condition y : BitString) (m r : ℕ)
        (η ε D : ℝ), m ≤ r → 0 < ε →
        let u := rationalEuclideanVectorDecode 2 y
        let q := lineParameters (u 0 : ℝ)
          (a * x + b - (u 0 : ℝ) * x)
        dist q (lineParameters a b) < dyadicRadius m →
        dist (rationalEuclideanPoint u) q ≤
          B * dyadicRadius r →
        (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (η + ε) * (r : ℝ) +
            c * Real.logb 2 ((r : ℝ) + 2) + c →
        (∀ v w : ℝ, v * x + w = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters v w) (lineParameters a b) →
          dist (lineParameters v w) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters v w)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters v w) r σ : ℝ)) →
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤ D →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          D + (4 * ε / δ) * (r : ℝ) +
            ((2 / δ) * c + C) *
              Real.logb 2 ((r : ℝ) + 2) +
            ((2 / δ) * c + C) := by
  obtain ⟨cRefine, hRefine⟩ :=
    localizedLine_refinement_from_code A (B + 1)
  let C : ℝ := |cRefine| + 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro σ condition y m r η ε D hmr hε
  dsimp only
  intro hwithin hnear hupper hSep hcode
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint := lineParameters (u 0 : ℝ)
    (a * x + b - (u 0 : ℝ) * x)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let E : ℝ := c * L + c
  let V : ℝ := (2 * ε * (r : ℝ) + E) / δ
  let s : ℕ := r - min r (Nat.ceil V)
  have hL : 0 ≤ L := lineRefinement_log_nonneg r
  have hloc :=
    localizedLine_complexity_localization A a b x δ B c
      hδ hB hc σ r m η ε y hmr hε
      hwithin hnear hupper hSep
  have hs : s ≤ r := by
    simpa only [s, V, E, L] using hloc.1
  have hnearS :
      dist (rationalEuclideanPoint u) (lineParameters a b) ≤
        (B + 1) * dyadicRadius s := by
    simpa only [s, V, E, L, u] using hloc.2.1
  have hscale :
      2 * ((r : ℝ) - (s : ℝ)) ≤
        (4 * ε / δ) * (r : ℝ) +
          (2 / δ) * E + 2 := by
    simpa only [s, V, E, L] using hloc.2.2
  have hRefineBound :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        D + 2 * ((r : ℝ) - (s : ℝ)) +
          cRefine * L + cRefine := by
    have h := hRefine condition (lineParameters a b) u r s D
      hs hnearS hcode
    simpa only [L] using h
  have hExpand :
      (2 / δ) * E =
        ((2 / δ) * c) * L + (2 / δ) * c := by
    dsimp only [E]
    ring
  have hCoeff : cRefine ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hConst : cRefine + 2 ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hSum :
      (2 / δ) * c + cRefine ≤
        (2 / δ) * c + C :=
    add_le_add le_rfl hCoeff
  have hScaled := mul_le_mul_of_nonneg_right hSum hL
  have hConstSum :
      (2 / δ) * c + cRefine + 2 ≤
        (2 / δ) * c + C := by
    linarith only [hConst]
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤
      D + (4 * ε / δ) * (r : ℝ) +
        ((2 / δ) * c + C) * L + ((2 / δ) * c + C)
  calc
    (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        D + 2 * ((r : ℝ) - (s : ℝ)) +
          cRefine * L + cRefine := hRefineBound
    _ ≤ D + ((4 * ε / δ) * (r : ℝ) +
        (2 / δ) * E + 2) + cRefine * L + cRefine := by
          linarith only [hscale]
    _ = D + (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + cRefine) * L +
          ((2 / δ) * c + cRefine + 2) := by
          rw [hExpand]
          ring
    _ ≤ D + (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + C) * L +
          ((2 / δ) * c + C) := by
          linarith only [hScaled, hConstSum]

end Kolmogorov.PointToSet
