/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import EffectiveDimension.SelfSimilar.SimilarityProbabilityRealPower

/-!
# Point dimensions of represented variable-ratio codings

The computability of the similarity-probability family follows from
computable represented contraction ratios and a computable positive
similarity dimension. Lutz–Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The lower point dimension identity for a represented variable-ratio
coding, with computability of the similarity-probability family obtained
from the represented IFS and the computable similarity dimension.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.3). -/
theorem variableRatioCoding_pointDimension_eq_of_representedIFS
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (hd' : IsComputableRealIn O d)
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
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_pointDimension_eq
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

/-- The upper point dimension identity for a represented variable-ratio
coding, with computability of the similarity-probability family obtained
from the represented IFS and the computable similarity dimension.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.4). -/
theorem variableRatioCoding_strongPointDimension_eq_of_representedIFS
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (hd' : IsComputableRealIn O d)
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
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_strongPointDimension_eq
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

end Kolmogorov.PointToSet
