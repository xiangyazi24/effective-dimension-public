/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import EffectiveDimension.SelfSimilar.VariableRatioComparisonsIn
import EffectiveDimension.SelfSimilar.VariableRatioApproximationRelative

/-!
# Oracle-relative point dimensions of variable-ratio codings

The stopping-band, canonical-prefix limit-transfer, and Billingsley
arguments are unchanged. Only the finite stopping-word computation is
relativized to the oracle representing the contractions.

Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

/-- The lower and upper point dimensions are the corresponding lower
and upper information rates along canonical stopping prefixes, when
the rational approximation table is computable in the representing
oracle. Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4). -/
theorem variableRatioCoding_pointDimensions_information_rates_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G) (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * liminf (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop ∧
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * limsup (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := by
  let w : ℕ → List (Fin k) :=
    fun r => canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T
  let a : ℕ → ℝ := fun r =>
    (precisionComplexityNat (euclideanPresentation n) O
      (variableCodingMap S T) (dyadicRadius r) : ℝ)
  let b : ℕ → ℝ := fun r => (kAryWordComplexity k O (w r) : ℝ)
  let I : ℕ → ℝ := fun r =>
    billingsleyInformation
      (similarityBillingsleyProbability S.ratios d hd) (w r)
  obtain ⟨C₁, hC₁, C₂, hC₂, hcomp⟩ :=
    variableRatioCoding_information_comparisons_relative
      hn O S A hA hS d α m₀ hm₀ g scale hOSC
  have h₁ : ∀ r : ℕ, a r ≤
      b (r + scale.l) + (C₁ + C₂) +
        2 * Real.logb 2 ((r : ℝ) + 1) := by
    intro r
    have hbase : a r ≤ b (r + scale.l) + C₁ := by
      simpa only [a, b, w, kAryWordComplexity] using (hcomp T r).1
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 1) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    linarith only [hbase, hC₂, hlog]
  have h₂ : ∀ r : ℕ, b (r + scale.l) ≤
      a r + (C₁ + C₂) +
        2 * Real.logb 2 ((r : ℝ) + 1) := by
    intro r
    have hbase : b (r + scale.l) ≤
        a r + 2 * Real.logb 2 ((r : ℝ) + 1) + C₂ := by
      simpa only [a, b, w, kAryWordComplexity] using (hcomp T r).2
    linarith only [hbase, hC₁]
  have hshift :=
    rate_shift_log_liminf_limsup a b scale.l (C₁ + C₂) h₁ h₂
  have hband : ∀ r : ℕ,
      (r : ℝ) * d < I r ∧ I r < (r : ℝ) * d + α := by
    intro r
    simpa only [I, w, similarityBillingsleyProbability_information_eq] using
      variableCanonicalPrefix_information_band
        S.ratios A d α hd m₀ hm₀ r T
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T)
        (canonicalApproxPrefix_isCanonical S.ratios A m₀ hm₀.1 r T)
  have hnormalize := rate_band_liminf_limsup b I d α hd.1 hband
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity
        (euclideanPresentation n) O (variableCodingMap S T) (dyadicRadius r))
        =ᶠ[atTop] (fun r : ℕ => ENNReal.ofReal (a r / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    simpa only [a, normalizedPrecisionComplexity, dyadicRadius, one_div] using
      dyadic_normalized_eq
        (precisionComplexityNat (euclideanPresentation n) O
          (variableCodingMap S T) (dyadicRadius r)) r (by omega)
  have hdims := staticPointDimensions_dyadic
    (euclideanPresentation n) O (variableCodingMap S T)
  simpa only [b, I, w] using
    And.intro
      ((hdims.1.trans (Filter.liminf_congr hdyadic)).trans
        (hshift.1.trans hnormalize.1))
      ((hdims.2.trans (Filter.limsup_congr hdyadic)).trans
        (hshift.2.trans hnormalize.2))

/-- The lower point dimension of a variable-ratio coding equals the
similarity dimension times its Billingsley dimension when the stopping
approximation is computable in the representing oracle.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.3). -/
theorem variableRatioCoding_pointDimension_eq_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i))
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * billingsleyDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  let π := similarityBillingsleyProbability S.ratios d hd
  have hπ : IsComputableRealFamilyIn O (fun i => π.weight i) := hπc
  have hmain := variableRatioCoding_pointDimensions_information_rates_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T
  have hstop :
      liminf (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop =
      liminf (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) atTop := by
    simpa only [π] using variableRatioCanonicalPrefix_liminf_transfer
      O S.ratios A d α hd m₀ hm₀ T
  have hrate :
      (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) =ᶠ[atTop]
        billingsleyComplexityRate π O T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (billingsleyComplexityRate_eq_ofReal_div
      π S.ratios.card_ge_two O T m (by omega)).symm
  calc
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
        ENNReal.ofReal d * liminf (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := hmain.1
    _ = ENNReal.ofReal d * liminf (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
            billingsleyInformation π (kAryPrefix T m))) atTop := by rw [hstop]
    _ = ENNReal.ofReal d * billingsleyLowerComplexityRate π O T :=
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
        (Filter.liminf_congr hrate)
    _ = ENNReal.ofReal d * billingsleyDimension π O T := by
      rw [billingsleyDimension_eq_lowerComplexityRate
        π S.ratios.card_ge_two O T hπ]

/-- The upper point dimension of a variable-ratio coding equals the
similarity dimension times its Billingsley strong dimension when the
stopping approximation is computable in the representing oracle.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.4). -/
theorem variableRatioCoding_strongPointDimension_eq_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i))
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * billingsleyStrongDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  let π := similarityBillingsleyProbability S.ratios d hd
  have hπ : IsComputableRealFamilyIn O (fun i => π.weight i) := hπc
  have hmain := variableRatioCoding_pointDimensions_information_rates_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T
  have hstop :
      limsup (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop =
      limsup (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) atTop := by
    simpa only [π] using variableRatioCanonicalPrefix_limsup_transfer
      O S.ratios A d α hd m₀ hm₀ T
  have hrate :
      (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) =ᶠ[atTop]
        billingsleyComplexityRate π O T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (billingsleyComplexityRate_eq_ofReal_div
      π S.ratios.card_ge_two O T m (by omega)).symm
  calc
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
        ENNReal.ofReal d * limsup (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := hmain.2
    _ = ENNReal.ofReal d * limsup (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
            billingsleyInformation π (kAryPrefix T m))) atTop := by rw [hstop]
    _ = ENNReal.ofReal d * billingsleyUpperComplexityRate π O T :=
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
        (Filter.limsup_congr hrate)
    _ = ENNReal.ofReal d * billingsleyStrongDimension π O T := by
      rw [billingsleyStrongDimension_eq_upperComplexityRate
        π S.ratios.card_ge_two O T hπ]

end Kolmogorov.PointToSet
