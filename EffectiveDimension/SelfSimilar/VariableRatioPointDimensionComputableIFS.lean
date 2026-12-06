/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.MoranRootBisection
import EffectiveDimension.SelfSimilar.VariableRatioApproximationFromRatios
import EffectiveDimension.SelfSimilar.VariableRatioComputable
import EffectiveDimension.Euclidean.Presentation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Point dimensions for computable variable-ratio similarities

The open set condition supplies a rational interior ball. This
eliminates the geometric parameters from the two point-dimension
identities.

Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3), (4.4).
-/

namespace Kolmogorov.PointToSet

open Metric
open scoped ENNReal

noncomputable section

/-- Every nonempty open OSC witness contains a ball with rational
Euclidean centre and dyadic radius, independent of the symbolic
address and the precision.

Lutz–Mayordomo (2008), Theorem 4.6, OSC geometry. -/
theorem VariableRatioOSCGeometry.exists
    {n k : ℕ} {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G) :
    Nonempty (VariableRatioOSCGeometry S G) := by
  classical
  obtain ⟨x, hx⟩ := hOSC.nonemptyG
  obtain ⟨ε, hε, hεG⟩ :=
    (Metric.isOpen_iff.mp hOSC.openG) x hx
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨j, hj⟩ :=
    (Metric.denseRange_iff.mp (euclideanPresentation n).dense)
      x (ε / 2) hεhalf
  let q : Fin n → ℚ :=
    ((@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) j).getD 0)
  have hcenter :
      (euclideanPresentation n).ι j = rationalEuclideanPoint q := by
    apply PiLp.ext
    intro i
    rfl
  have hq : dist (rationalEuclideanPoint q) x < ε / 2 := by
    simpa only [hcenter, dist_comm] using hj
  obtain ⟨l, hl⟩ :=
    exists_pow_lt_of_lt_one hεhalf
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨⟨q, l, ?_⟩⟩
  intro y hy
  apply hεG
  have hdist :
      dist y (rationalEuclideanPoint q) < (2 : ℝ)⁻¹ ^ l :=
    Metric.mem_ball.mp hy
  have htri :
      dist y x ≤
        dist y (rationalEuclideanPoint q) +
          dist (rationalEuclideanPoint q) x :=
    dist_triangle y (rationalEuclideanPoint q) x
  exact Metric.mem_ball.mpr (by
    linarith only [htri, hdist, hq, hl])

/-- Lower point dimension of a coding point in a computable
variable-ratio IFS with OSC, expressed using the similarity
probability and Billingsley dimension, without auxiliary
approximation, safety-margin, or OSC-scale parameters.

Lutz–Mayordomo (2008), Theorem 4.6, equation (4.3). -/
theorem variableRatioCoding_pointDimension_eq_computableIFS
    {n k : ℕ} (hn : 0 < n) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn (∅ : Set ℕ) S)
    {G : Set (VariableRatioSpace n)} (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d *
        billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd)
          (∅ : Set ℕ) T := by
  obtain ⟨A, hA⟩ :=
    exists_variableRatioApproximation_computable hn S hS
  obtain ⟨g⟩ := VariableRatioOSCGeometry.exists hOSC
  obtain ⟨scale⟩ := VariableRatioOSCScaleGeometry.exists g hOSC
  let α : ℝ := d * Real.logb 2 (S.ratios.minRatio⁻¹) + 1
  have hα :
      d * Real.logb 2 (S.ratios.minRatio⁻¹) < α := by
    dsimp [α]
    linarith
  obtain ⟨m₀, hm₀⟩ :=
    exists_stoppingSafetyMargin S.ratios d α hd hα
  exact variableRatioCoding_pointDimension_eq_of_similarityDimension
    hn (∅ : Set ℕ) S A hA hS d α hd m₀ hm₀ g scale hOSC T

/-- Strong point dimension of a coding point in a computable
variable-ratio IFS with OSC, expressed using the similarity
probability and strong Billingsley dimension, without auxiliary
approximation, safety-margin, or OSC-scale parameters.

Lutz–Mayordomo (2008), Theorem 4.6, equation (4.4). -/
theorem variableRatioCoding_strongPointDimension_eq_computableIFS
    {n k : ℕ} (hn : 0 < n) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn (∅ : Set ℕ) S)
    {G : Set (VariableRatioSpace n)} (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d *
        billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd)
          (∅ : Set ℕ) T := by
  obtain ⟨A, hA⟩ :=
    exists_variableRatioApproximation_computable hn S hS
  obtain ⟨g⟩ := VariableRatioOSCGeometry.exists hOSC
  obtain ⟨scale⟩ := VariableRatioOSCScaleGeometry.exists g hOSC
  let α : ℝ := d * Real.logb 2 (S.ratios.minRatio⁻¹) + 1
  have hα :
      d * Real.logb 2 (S.ratios.minRatio⁻¹) < α := by
    dsimp [α]
    linarith
  obtain ⟨m₀, hm₀⟩ :=
    exists_stoppingSafetyMargin S.ratios d α hd hα
  exact variableRatioCoding_strongPointDimension_eq_of_similarityDimension
    hn (∅ : Set ℕ) S A hA hS d α hd m₀ hm₀ g scale hOSC T

end

end Kolmogorov.PointToSet
