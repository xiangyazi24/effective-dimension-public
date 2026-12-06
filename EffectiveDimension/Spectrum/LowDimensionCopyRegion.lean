/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Line.LocalizedEnumerationTheorem
import EffectiveDimension.Line.PointsOnLines
import EffectiveDimension.Line.LineSeparation
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.ConditionalDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Copy-region lower bounds for points on lines

The copied initial slope digits and the free filler digits give a
uniform lower bound for the finite-precision information in the
incidence triple.  Localized enumeration transfers that information
to the point on the line.  Stull (2022), Lemmas 10–12; Lutz–Stull
(2020), Theorem 1.1.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem copyRegion_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem copyRegion_log_one_le (r : ℕ) :
    1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  have htwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hmono :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (r : ℝ) + 2 by linarith only [hr])
  linarith only [hmono, htwo]

private theorem copyRegion_cut_real_lt
    (s : ℝ) (h : ℕ → ℕ) (j r : ℕ)
    (hqr : slopeCopyCut s h j < r) :
    s * (h j : ℝ) < (r : ℝ) := by
  have hfloor : s * (h j : ℝ) <
      (slopeCopyCut s h j : ℝ) + 1 := by
    change s * (h j : ℝ) <
      (⌊s * (h j : ℝ)⌋₊ : ℝ) + 1
    exact Nat.lt_floor_add_one _
  have hcast : (slopeCopyCut s h j : ℝ) + 1 ≤ (r : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hqr)
  exact hfloor.trans_le hcast

private theorem copyRegion_cut_real_lower
    (s : ℝ) (h : ℕ → ℕ) (j : ℕ) :
    s * (h j : ℝ) - 1 < (slopeCopyCut s h j : ℝ) := by
  have hfloor := Nat.lt_floor_add_one (s * (h j : ℝ))
  change s * (h j : ℝ) <
    (slopeCopyCut s h j : ℝ) + 1 at hfloor
  linarith only [hfloor]

/-- In every copy block the endpoint logarithm is bounded by a
constant multiple of the current precision logarithm.
Stull (2022), Lemma 12, scale comparison. -/
private theorem copyRegion_endpoint_log
    (s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (j r : ℕ)
    (hqr : slopeCopyCut s h j < r) :
    Real.logb 2 ((h j : ℝ) + 2) ≤
      (1 + |Real.logb 2 s|) *
        Real.logb 2 ((r : ℝ) + 2) := by
  have hscale := copyRegion_cut_real_lt s h j r hqr
  have hsTwo : 2 * s ≤ 2 := by linarith only [hs.2]
  have hmul : s * ((h j : ℝ) + 2) ≤ (r : ℝ) + 2 := by
    nlinarith only [hscale, hsTwo]
  have hlog :
      Real.logb 2 (s * ((h j : ℝ) + 2)) ≤
        Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (mul_pos hs.1 (by positivity)) hmul
  rw [Real.logb_mul (ne_of_gt hs.1)
    (show (h j : ℝ) + 2 ≠ 0 by positivity)] at hlog
  have hLone := copyRegion_log_one_le r
  have hAbs : -Real.logb 2 s ≤ |Real.logb 2 s| :=
    neg_le_abs _
  have hScaled :=
    mul_le_mul_of_nonneg_left hLone
      (abs_nonneg (Real.logb 2 s))
  nlinarith only [hlog, hAbs, hScaled]

private theorem copyRegion_radius_antitone
    (m n : ℕ) (hmn : m ≤ n) :
    dyadicRadius n ≤ dyadicRadius m := by
  change ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ m
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      rw [pow_succ]
      have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
      have hbase : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
      have hstep := mul_le_mul_of_nonneg_left hbase hp
      calc
        ((2 : ℝ)⁻¹) ^ n * (2 : ℝ)⁻¹ ≤
            ((2 : ℝ)⁻¹) ^ n := by
          simpa only [mul_one] using hstep
        _ ≤ ((2 : ℝ)⁻¹) ^ m := ih

private theorem copyRegion_scale_index
    (h : ℕ → ℕ) (hzero : h 0 = 1)
    (hmono : StrictMono h) (j : ℕ) :
    j + 1 ≤ h j := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
      have hlt : h j < h (j + 1) := hmono (Nat.lt_succ_self j)
      omega

/-- Every copy-region output prefix of the inserted abscissa has
near-maximal conditional information given the line parameters,
even in the finite threshold-cap condition.  The constant is
uniform in the cap threshold. Stull (2022), Lemma 11(1), and
Lutz–Stull (2020), Lemma 3.3. -/
theorem slopeInsertion_copyRegion_advised_conditional_lower
    (a b s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℝ, 0 ≤ η →
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ, slopeCopyCut s h j < r → r ≤ h j →
      ∀ t : ℕ, t ≤ slopeCopyCut s h j →
        (t : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) ∅
            (euclideanOne
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (lineParameters a b) t r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  obtain ⟨cFresh, hcFresh, hFresh⟩ :=
    slopeInsertion_fresh_prefix_lower
      (lineParameterOracle ∅ a b) a s y h J₀
      hs hRandom hmono hgrowth hsep
  obtain ⟨cOracle, cOracleConst, hcOracle, hcOracleConst, hOracle⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ (lineParameters a b)
  obtain ⟨cPres, hcPres, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ (lineParameters a b)
  let M : ℝ := 1 + |Real.logb 2 s|
  let C : ℝ :=
    8 + cFresh * M + cFresh + cOracle + cOracleConst + cPres
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCoeff : cFresh * M + cOracle + cPres ≤ C := by
    dsimp only [C]
    linarith only [hcFresh, hcOracleConst]
  have hConst :
      cFresh + cOracleConst + cPres ≤ C := by
    dsimp only [C]
    have hmult : 0 ≤ cFresh * M := mul_nonneg hcFresh hM
    linarith only [hmult, hcOracle]
  refine ⟨C, hC, ?_⟩
  intro η hη j hj r hqr hr t ht
  have htr : t ≤ r := ht.trans hqr.le
  have hlog := copyRegion_endpoint_log s hs h j r hqr
  have hFreshLower :=
    hFresh j hj t ht
  have hFreshBound :
      (t : ℝ) - cFresh * M *
        Real.logb 2 ((r : ℝ) + 2) - cFresh ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) := by
    have hmult := mul_le_mul_of_nonneg_left hlog hcFresh
    dsimp only [M]
    dsimp only [x] at hFreshLower
    linarith only [hFreshLower, hmult]
  have hOracleBound :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) t r : ℝ) +
      cOracle * Real.logb 2 ((r : ℝ) + 2) + cOracleConst := by
    simpa only [lineParameterOracle, x] using
      hOracle (euclideanOne x) t r htr
  have hPresBound :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) t r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) t r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) +
      cPres * Real.logb 2 ((r : ℝ) + 2) + cPres :=
    hPres η hη (euclideanOne x) t r
  have hScale :=
    mul_le_mul_of_nonneg_right hCoeff
      (copyRegion_log_nonneg r)
  dsimp only [x]
  linarith only [hFreshBound, hOracleBound, hPresBound,
    hScale, hConst]

/-- A lower information bound for the parameter–abscissa triple,
uniform in the threshold-cap advice and throughout the copied
region. Stull (2022), Lemma 12, joint-information estimate (A6);
Lutz–Stull (2020), Theorem 1.1. -/
theorem slopeInsertion_copyRegion_joint_lower
    (a b s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℝ, 0 ≤ η →
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ, slopeCopyCut s h j < r → r ≤ h j →
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) +
      (slopeCopyCut s h j : ℝ) -
        C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b
          (slopeInsertedAbscissa a (y 0) s h J₀)) r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  obtain ⟨cFresh, hcFresh, hFresh⟩ :=
    slopeInsertion_fresh_prefix_lower
      (lineParameterOracle ∅ a b) a s y h J₀
      hs hRandom hmono hgrowth hsep
  obtain ⟨cOracle, cOracleConst, hcOracle, hcOracleConst, hOracle⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ (lineParameters a b)
  obtain ⟨cPres, hcPres, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ (lineParameters a b)
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain_with_advice
      1 2 (by decide) (by decide) ∅
      (euclideanOne x) (lineParameters a b)
  let M : ℝ := 1 + |Real.logb 2 s|
  let C : ℝ :=
    8 + |cChain| + cFresh * M + cFresh +
      cOracle + cOracleConst + cPres
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCoeff :
      cChain + cFresh * M + cOracle + cPres ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cChain, hcFresh, hcOracleConst]
  have hConst :
      cChain + cFresh + cOracleConst + cPres ≤ C := by
    dsimp only [C]
    have hmult : 0 ≤ cFresh * M := mul_nonneg hcFresh hM
    linarith only [le_abs_self cChain, hmult, hcOracle]
  refine ⟨C, hC, ?_⟩
  intro η hη j hj r hqr hr
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅ (lineParameters a b) η r
  have hqle : slopeCopyCut s h j ≤ r := hqr.le
  have hFreshLower :=
    hFresh j hj (slopeCopyCut s h j) le_rfl
  have hMonoNat :=
    euclideanPrecisionComplexityNat_scale_monotone
      1 (lineParameterOracle ∅ a b) (euclideanOne x)
      (slopeCopyCut s h j) r hqle
  have hMono :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius (slopeCopyCut s h j)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius r) : ℝ) := by
    exact_mod_cast hMonoNat
  have hOracleBound :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) r r : ℝ) +
      cOracle * Real.logb 2 ((r : ℝ) + 2) + cOracleConst := by
    simpa only [lineParameterOracle] using
      hOracle (euclideanOne x) r r le_rfl
  have hPresBound :
      (conditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) r r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) r r σ : ℝ) +
      cPres * Real.logb 2 ((r : ℝ) + 2) + cPres :=
    hPres η hη (euclideanOne x) r r
  have hChainBound :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b) r r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) +
      cChain * Real.logb 2 ((r : ℝ) + 2) + cChain := by
    simpa only [lineTriplePoint] using (hChain σ r).2
  have hLog := copyRegion_endpoint_log s hs h j r hqr
  have hFreshBound :
      (slopeCopyCut s h j : ℝ) -
        cFresh * M * Real.logb 2 ((r : ℝ) + 2) - cFresh ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius (slopeCopyCut s h j)) : ℝ) := by
    have hmult := mul_le_mul_of_nonneg_left hLog hcFresh
    dsimp only [x] at hFreshLower
    dsimp only [M]
    linarith only [hFreshLower, hmult]
  have hCoeffScale :=
    mul_le_mul_of_nonneg_right hCoeff
      (copyRegion_log_nonneg r)
  change
    (advisedPrecisionComplexityNat 2 ∅
      (lineParameters a b) r σ : ℝ) +
    (slopeCopyCut s h j : ℝ) -
      C * Real.logb 2 ((r : ℝ) + 2) - C ≤
    (advisedPrecisionComplexityNat 3 ∅
      (lineTriplePoint a b x) r σ : ℝ)
  linarith only [hFreshBound, hMono, hOracleBound,
    hPresBound, hChainBound, hCoeffScale, hConst]


/-- A uniform annular separation estimate for every competing line
through a point in a copied block.  It combines the point-oracle
lower bound, the threshold-cap profile and the line-incidence
information inequality. Stull (2022), Lemma 12, estimates (A3)–(A4);
Lutz–Stull (2020), Lemmas 3.2–3.3. -/
theorem slopeInsertion_copyRegion_local_separation
    (a b d s η θ ζ : ℝ)
    (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (hη : 0 ≤ η) (hθ : 0 < θ)
    (hδ : 0 ≤ 1 - η) (hmargin : 0 ≤ d - ζ - η)
    (D : ℝ)
    (hParameter : ∀ k : ℕ,
      (d - ζ) * (k : ℝ) - D ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ)) :
    ∃ R : ℕ, ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ, R ≤ r →
        slopeCopyCut s h j < r → r ≤ h j →
      ∀ u v : ℝ, u * slopeInsertedAbscissa a (y 0) s h J₀ + v =
          a * slopeInsertedAbscissa a (y 0) s h J₀ + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius (r - slopeCopyCut s h j) →
        (η - θ) * (r : ℝ) +
          (1 - η) * ((r : ℝ) +
            Real.logb 2 (dist
              (lineParameters u v) (lineParameters a b))) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r
          (advisedCapAdvice 2 (by decide) ∅
            (lineParameters a b) η r) : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  obtain ⟨cCond, hcCond, hCond⟩ :=
    slopeInsertion_copyRegion_advised_conditional_lower
      a b s y h J₀ hs hRandom hmono hgrowth hsep
  obtain ⟨cCap, hcCap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  obtain ⟨cAlt, hAlt⟩ :=
    lineAlternative_complexity_with_advice ∅ a b x
  let E : ℝ := 8 + cCond + cCap + |cAlt| + |D|
  have _hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hVcoeff : cCond + cCap + cAlt ≤ E := by
    dsimp only [E]
    linarith only [le_abs_self cAlt, abs_nonneg D]
  have hVconst : cCond + cCap + cAlt + |D| ≤ E := by
    dsimp only [E]
    linarith only [le_abs_self cAlt]
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound E θ hθ
  refine ⟨R, ?_⟩
  intro j hj r hrR hqr hr u v hinc hdistLow hdistHigh
  let q : ℕ := slopeCopyCut s h j
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅
      (lineParameters a b) η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let distance : ℝ :=
    dist (lineParameters u v) (lineParameters a b)
  have hL : 0 ≤ L := copyRegion_log_nonneg r
  have hRR : E * L + E ≤ θ * (r : ℝ) := hR r hrR
  have hdpos : 0 < distance :=
    (dyadicRadius_pos r).trans_le hdistLow
  have hmpos : 0 < r - q := by
    dsimp only [q]
    omega
  have hmone : 1 ≤ r - q := hmpos
  have hdlessOne : distance < 1 := by
    have hsmall := copyRegion_radius_antitone 1 (r - q) hmone
    have hone : dyadicRadius 1 = (1 / 2 : ℝ) := by
      norm_num [dyadicRadius]
    dsimp only [distance] at *
    rw [hone] at hsmall
    linarith only [hdistHigh, hsmall]
  obtain ⟨k, hkr, hAnnLow, hAnnHigh⟩ :=
    exists_dyadicRadius_bracket distance r hdpos hdlessOne
      hdistLow
  have hmk : r - q ≤ k := by
    by_contra hbad
    have hk : k + 1 ≤ r - q := by omega
    have hrad := copyRegion_radius_antitone (k + 1) (r - q) hk
    linarith only [hAnnLow, hdistHigh, hrad]
  have hRkCut : r - k ≤ q := by omega
  have hRkReal : ((r - k : ℕ) : ℝ) =
      (r : ℝ) - (k : ℝ) := by
    have hh : ((r - k : ℕ) : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hkr)
    linarith only [hh]
  have hRkMul : η * ((r - k : ℕ) : ℝ) =
      η * (r : ℝ) - η * (k : ℝ) := by
    rw [hRkReal]
    ring
  have hkreal : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hRkNonneg : 0 ≤ ((r - k : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hneq : (u, v) ≠ (a, b) := by
    intro hp
    have hu : u = a := congrArg Prod.fst hp
    have hv : v = b := congrArg Prod.snd hp
    subst u
    subst v
    have hpositive := dyadicRadius_pos r
    simp only [dist_self] at hdistLow
    linarith only [hpositive, hdistLow]
  have hAltBound :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
      cAlt * L + cAlt := by
    apply hAlt σ u v r k
    · simpa only [x] using hinc
    · exact hneq
    · simpa only [distance, dist_comm] using hAnnLow.le
    · simpa only [distance, dist_comm] using hAnnHigh
    · exact hkr
  have hCapAt := (hCap η hη r).2 k hkr
  have hCapLower :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
      cCap * L + cCap := by
    have hlow := (abs_le.mp hCapAt).1
    dsimp only [σ, L] at hlow ⊢
    linarith only [hlow]
  have hCondLower :
      ((r - k : ℕ) : ℝ) - cCond * L - cCond ≤
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) := by
    simpa only [σ, x, L] using
      hCond η hη j hj r hqr hr (r - k) hRkCut
  have hA3 :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) +
        ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
        (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) := by
    linarith only [hAltBound, hCapLower, hCondLower]
  have hV :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ E * L + E := by
    have hscaled := mul_le_mul_of_nonneg_right hVcoeff hL
    linarith only [hscaled, hVconst]
  have hVsmall :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ θ * (r : ℝ) :=
    hV.trans hRR
  have hA4 :
      (η - θ) * (r : ℝ) +
        (1 - η) * ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) := by
    by_cases hmin :
        η * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ)
    · rw [min_eq_left hmin] at hA3
      have hηRk : 0 ≤ η * ((r - k : ℕ) : ℝ) :=
        mul_nonneg hη hRkNonneg
      have hDabs : 0 ≤ |D| := abs_nonneg D
      linarith only [hA3, hVsmall, hηRk, hRkReal, hDabs]
    · have hmin' :
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) ≤
          η * (r : ℝ) :=
        (lt_of_not_ge hmin).le
      rw [min_eq_right hmin'] at hA3
      have hP := hParameter k
      have hMarginK :
          0 ≤ (d - ζ - η) * (k : ℝ) :=
        mul_nonneg hmargin hkreal
      have hDabs : D ≤ |D| := le_abs_self D
      linarith only [hA3, hP, hVsmall,
        hMarginK, hDabs, hRkReal, hRkMul]
  have hLogRadius :
      Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹) ^ k) = -(k : ℝ)
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hLogDistance :
      Real.logb 2 distance ≤ -(k : ℝ) := by
    calc
      Real.logb 2 distance ≤
          Real.logb 2 (dyadicRadius k) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hdpos hAnnHigh
      _ = -(k : ℝ) := hLogRadius
  have hDeltaLog :
      (1 - η) * ((r : ℝ) + Real.logb 2 distance) ≤
        (1 - η) * ((r - k : ℕ) : ℝ) := by
    have hmult :=
      mul_le_mul_of_nonneg_left
        (show (r : ℝ) + Real.logb 2 distance ≤
          ((r - k : ℕ) : ℝ) by
            linarith only [hLogDistance, hRkReal]) hδ
    exact hmult
  change
    (η - θ) * (r : ℝ) +
      (1 - η) * ((r : ℝ) + Real.logb 2 distance) ≤
    (advisedPrecisionComplexityNat 2 ∅
      (lineParameters u v) r σ : ℝ)
  exact (add_le_add le_rfl hDeltaLog).trans hA4


/-- Inside each sufficiently late slope-copy block, the effective
precision complexity of the corresponding point on the line is at
least (d+s-γ) times the precision.  The same cap threshold is used
for all competing lines at each precision. Stull (2022),
Lemma 12, copied-block lower bound; Lutz–Stull (2020), Theorem 1.1. -/
theorem slopeInsertion_copyRegion_lower
    (a b d s γ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d) (hγ : 0 < γ)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅
      (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ r : ℕ, slopeCopyCut s h j < r → r ≤ h j →
        (d + s - γ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius r) : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  let ε : ℝ := min γ (1 / 8)
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min hγ (by norm_num)
  have hεγ : ε ≤ γ := min_le_left _ _
  have hεsmall : ε ≤ (1 / 8 : ℝ) := min_le_right _ _
  let τ : ℝ := min (ε / 8) (d / 2)
  have hτ : 0 < τ := by
    dsimp only [τ]
    exact lt_min (by linarith only [hε]) (by linarith only [hd.1])
  have hτBound : τ ≤ ε / 8 := min_le_left _ _
  have hτD : τ ≤ d / 2 := min_le_right _ _
  let η : ℝ := d - τ
  let ζ : ℝ := τ / 2
  let δ : ℝ := 1 - η
  let θ : ℝ := ε * δ / 64
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hη : 0 ≤ η := by
    dsimp only [η]
    linarith only [hτD, hd.1]
  have hδ : 0 < δ := by
    dsimp only [δ, η]
    linarith only [hd.2, hτ]
  have hθ : 0 < θ := by
    dsimp only [θ]
    positivity
  have hmargin : 0 < d - ζ - η := by
    dsimp only [ζ, η]
    linarith only [hτ]
  have hθle : θ ≤ δ := by
    have hfrac : ε / 64 ≤ (1 : ℝ) := by
      linarith only [hεsmall]
    have hmult :=
      mul_le_mul_of_nonneg_right hfrac hδ.le
    dsimp only [θ]
    nlinarith only [hmult]
  have hrate : η + θ ≤ (1 : ℝ) := by
    dsimp only [δ] at hθle
    linarith only [hθle]
  have hLoss :
      4 * θ / δ = ε / 16 := by
    dsimp only [θ]
    field_simp [ne_of_gt hδ]
    ring
  have hsOne : 0 < s ∧ s < 1 :=
    ⟨hs.1, hs.2.trans_le hd.2⟩
  have hmono : StrictMono h := hStage.2.1
  have hgrowth : ∀ j : ℕ, 2 ^ (h j) ≤ h (j + 1) :=
    fun j => hStage.growth j
  obtain ⟨D, hParameter⟩ :=
    staticPointDimension_linear_lower 2 ∅
      (lineParameters a b) d hd.1.le hDim.ge ζ hζ
  obtain ⟨Cjoint, hCjoint, hJoint⟩ :=
    slopeInsertion_copyRegion_joint_lower
      a b s y h J₀ hsOne hRandom hmono hgrowth hCopy
  obtain ⟨Crec, hCrec, hRecovery⟩ :=
    slopeInsertion_recovers_parameters
      a b (y 0) s h J₀ hCopy
  obtain ⟨Ccap, _hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  obtain ⟨Cloc, hCloc, hLocal⟩ :=
    localized_line_enumeration_with_advice
      ∅ a b x δ 1 hδ (by norm_num)
  obtain ⟨Rsep, hSeparation⟩ :=
    slopeInsertion_copyRegion_local_separation
      a b d s η θ ζ y h J₀ hsOne hRandom
      hmono hgrowth hCopy hη hθ hδ.le hmargin.le
      D hParameter
  have hmarginParam : 0 ≤ |D| + 1 := by positivity
  obtain ⟨Rparam, hRparam⟩ :=
    eventually_logarithmic_precision_bound
      (|D| + 1) (d - ζ - η) hmargin
  obtain ⟨Rcap, hRcap⟩ :=
    eventually_logarithmic_precision_bound
      Ccap θ hθ
  let M : ℝ := 1 + |Real.logb 2 s|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let E : ℝ :=
    10 + Cjoint + Ccap + Cloc + Crec * M + Crec
  have _hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hECoeff :
      Cjoint + Ccap + Cloc + Crec * M ≤ E := by
    dsimp only [E]
    linarith only [hCrec]
  have hEConst :
      Cjoint + Ccap + Cloc + Crec + 1 ≤ E := by
    dsimp only [E]
    have hmult : 0 ≤ Crec * M := mul_nonneg hCrec hM
    linarith only [hmult]
  obtain ⟨Rerror, hRerror⟩ :=
    eventually_logarithmic_precision_bound
      E (ε / 2) (by positivity)
  let R : ℕ := max Rsep (max Rparam (max Rcap Rerror))
  obtain ⟨Jlarge, hJlarge⟩ :=
    exists_nat_gt ((R : ℝ) / s)
  refine ⟨max J₀ Jlarge, ?_⟩
  intro j hj r hqr hr
  have hjStart : J₀ ≤ j := (le_max_left _ _).trans hj
  have hjLarge : Jlarge ≤ j := (le_max_right _ _).trans hj
  have hIndex : j + 1 ≤ h j :=
    copyRegion_scale_index h hStage.1 hmono j
  have hJh : (Jlarge : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast (show Jlarge ≤ h j by omega)
  have hRJ : (R : ℝ) < s * (Jlarge : ℝ) := by
    have hh := (div_lt_iff₀ hsOne.1).mp hJlarge
    simpa only [mul_comm] using hh
  have hRr : (R : ℝ) < (r : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hJh hsOne.1.le
    exact (hRJ.trans_le hh).trans
      (copyRegion_cut_real_lt s h j r hqr)
  have hrR : R ≤ r := by
    exact_mod_cast hRr.le
  have hrSep : Rsep ≤ r := (le_max_left _ _).trans hrR
  have hrParam : Rparam ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hrR)
  have hrCap : Rcap ≤ r :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hrR))
  have hrError : Rerror ≤ r :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hrR))
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅
      (lineParameters a b) η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let q : ℕ := slopeCopyCut s h j
  have hL : 0 ≤ L := copyRegion_log_nonneg r
  have hPη :
      η * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) := by
    have hP := hParameter r
    have hLarge := hRparam r hrParam
    have hNonneg :
        0 ≤ (|D| + 1) * L :=
      mul_nonneg hmarginParam hL
    have hDabs : D ≤ |D| := le_abs_self D
    have hD :
        D ≤ (d - ζ - η) * (r : ℝ) := by
      dsimp only [L] at hNonneg
      linarith only [hLarge, hNonneg, hDabs]
    linarith only [hP, hD]
  have hCapAt := (hCap η hη r).2 r (le_refl r)
  have hMin :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) =
        η * (r : ℝ) :=
    min_eq_left hPη
  rw [hMin] at hCapAt
  have hCapLower :
      η * (r : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters a b) r σ : ℝ) +
        Ccap * L + Ccap := by
    have hlow := (abs_le.mp hCapAt).1
    dsimp only [σ, L] at hlow ⊢
    linarith only [hlow]
  have hCapUpper :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r σ : ℝ) ≤
        (η + θ) * (r : ℝ) := by
    have hhigh := (abs_le.mp hCapAt).2
    have hsmall := hRcap r hrCap
    dsimp only [σ, L] at hhigh ⊢
    linarith only [hhigh, hsmall]
  have hLocalSeparation :
      ∀ u v : ℝ, u * x + v = a * x + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius (r - q) →
        (η - θ) * (r : ℝ) +
          δ * ((r : ℝ) +
            Real.logb 2
              (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r σ : ℝ) := by
    intro u v hinc hdistLow hdistHigh
    simpa only [δ, σ, x, q] using
      hSeparation j hjStart r hrSep hqr hr
        u v hinc hdistLow hdistHigh
  have hLocalUpper :
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x)
        (r - q) r : ℝ) +
      (4 * θ / δ) * (r : ℝ) + Cloc * L + Cloc := by
    have hmr : r - q ≤ r := Nat.sub_le r q
    simpa only [σ, q, L] using
      hLocal σ r (r - q) η θ hmr
        hθ hη hrate hCapUpper hLocalSeparation
  have hJointLower :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r σ : ℝ) +
      (q : ℝ) - Cjoint * L - Cjoint ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) := by
    simpa only [σ, x, q, L] using
      hJoint η hη j hjStart r hqr hr
  have hRec :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x)
        (r - q) r : ℝ) ≤
      Crec * Real.logb 2 ((h j : ℝ) + 2) + Crec := by
    simpa only [x, q] using
      hRecovery j hjStart r hqr hr
  have hRecUpper :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x)
        (r - q) r : ℝ) ≤
        (Crec * M) * L + Crec := by
    have hlog := copyRegion_endpoint_log s hsOne h j r hqr
    have hmul := mul_le_mul_of_nonneg_left hlog hCrec
    dsimp only [M, L]
    linarith only [hRec, hmul]
  have hMain :
      η * (r : ℝ) + (q : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius r) : ℝ) +
        (4 * θ / δ) * (r : ℝ) +
        (Cjoint + Ccap + Cloc + Crec * M) * L +
        (Cjoint + Ccap + Cloc + Crec) := by
    linarith only [hCapLower, hJointLower, hLocalUpper,
      hRecUpper]
  have hScaled :=
    mul_le_mul_of_nonneg_right hECoeff hL
  have hError :
      (Cjoint + Ccap + Cloc + Crec * M) * L +
        (Cjoint + Ccap + Cloc + Crec) + 1 ≤
          (ε / 2) * (r : ℝ) := by
    have hEbound := hRerror r hrError
    linarith only [hScaled, hEConst, hEbound]
  have hrH : (r : ℝ) ≤ (h j : ℝ) := by exact_mod_cast hr
  have hCut := copyRegion_cut_real_lower s h j
  have hCutR : s * (r : ℝ) - 1 < (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hrH hsOne.1.le
    dsimp only [q] at *
    linarith only [hCut, hmul]
  have hLossBound :
      4 * θ / δ ≤ ε / 16 := hLoss.le
  have hrNonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hLossScaled :=
    mul_le_mul_of_nonneg_right hLossBound hrNonneg
  have hτScaled :=
    mul_le_mul_of_nonneg_right hτBound hrNonneg
  have hBudget :
      τ * (r : ℝ) + (4 * θ / δ) * (r : ℝ) +
        (ε / 2) * (r : ℝ) ≤ ε * (r : ℝ) := by
    nlinarith only [hLossScaled, hτScaled, hε.le, hrNonneg]
  have hStrong :
      (d + s - ε) * (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius r) : ℝ) := by
    dsimp only [η] at hMain
    linarith only [hMain, hError, hCutR, hBudget]
  have hSmallGamma :
      (d + s - γ) * (r : ℝ) ≤
        (d + s - ε) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hεγ]) hrNonneg
  exact hSmallGamma.trans hStrong

end Kolmogorov.PointToSet
