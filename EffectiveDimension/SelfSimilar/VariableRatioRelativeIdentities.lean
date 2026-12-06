/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioPointDimensionIn
import EffectiveDimension.SelfSimilar.VariableRatioPointDimensionComputableIFS
import EffectiveDimension.SelfSimilar.MoranRootBisection
import EffectiveDimension.SelfSimilar.VariableRatioApproximationRelative

/-!
# Oracle-relative Moran and point-dimension identities

The represented contractions compute the Moran root and its similarity
probabilities in the same oracle. The stopping approximation, OSC
geometry, scale geometry, and safety margin are obtained internally.

Lutz–Mayordomo (2008), Lemma 6.5, Theorem 6.6, and Corollary 6.7.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability ENNReal

/-- The lower point-dimension identity when the similarity dimension
is computed from the representing oracle.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6, equation (6.10). -/
theorem variableRatioCoding_pointDimension_eq_of_similarityDimension_relative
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
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * billingsleyDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  have hd' : IsComputableRealIn O d :=
    similarityDimension_computableIn O S.ratios
      (variableRatio_ratios_computableIn hn O S hS) d hd
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_pointDimension_eq_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

/-- The upper point-dimension identity when the similarity dimension
is computed from the representing oracle.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6, equation (6.11). -/
theorem variableRatioCoding_strongPointDimension_eq_of_similarityDimension_relative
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
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * billingsleyStrongDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  have hd' : IsComputableRealIn O d :=
    similarityDimension_computableIn O S.ratios
      (variableRatio_ratios_computableIn hn O S hS) d hd
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_strongPointDimension_eq_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

/-- The lower point-dimension identity for a represented variable-ratio
IFS, with the approximation table, OSC geometry, and safety margin
constructed relative to its representing oracle.
Lutz–Mayordomo (2008), Theorem 4.6, and Corollary 6.7. -/
theorem variableRatioCoding_pointDimension_eq_representedIFS_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d *
        billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  obtain ⟨A, hA⟩ :=
    exists_variableRatioApproximation_computableIn hn O S hS
  obtain ⟨g⟩ := VariableRatioOSCGeometry.exists hOSC
  obtain ⟨scale⟩ := VariableRatioOSCScaleGeometry.exists g hOSC
  let α : ℝ := d * Real.logb 2 (S.ratios.minRatio⁻¹) + 1
  have hα : d * Real.logb 2 (S.ratios.minRatio⁻¹) < α := by
    dsimp [α]
    linarith
  obtain ⟨m₀, hm₀⟩ :=
    exists_stoppingSafetyMargin S.ratios d α hd hα
  exact variableRatioCoding_pointDimension_eq_of_similarityDimension_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T

/-- The upper point-dimension identity for a represented variable-ratio
IFS, with the approximation table, OSC geometry, and safety margin
constructed relative to its representing oracle.
Lutz–Mayordomo (2008), Theorem 4.6, and Corollary 6.7. -/
theorem variableRatioCoding_strongPointDimension_eq_representedIFS_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d *
        billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  obtain ⟨A, hA⟩ :=
    exists_variableRatioApproximation_computableIn hn O S hS
  obtain ⟨g⟩ := VariableRatioOSCGeometry.exists hOSC
  obtain ⟨scale⟩ := VariableRatioOSCScaleGeometry.exists g hOSC
  let α : ℝ := d * Real.logb 2 (S.ratios.minRatio⁻¹) + 1
  have hα : d * Real.logb 2 (S.ratios.minRatio⁻¹) < α := by
    dsimp [α]
    linarith
  obtain ⟨m₀, hm₀⟩ :=
    exists_stoppingSafetyMargin S.ratios d α hd hα
  exact variableRatioCoding_strongPointDimension_eq_of_similarityDimension_relative
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T

end Kolmogorov.PointToSet
