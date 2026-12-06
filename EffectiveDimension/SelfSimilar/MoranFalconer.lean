/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyFullDimension
import EffectiveDimension.SelfSimilar.SimilarityProbabilityRealPower
import EffectiveDimension.SelfSimilar.VariableRatioOracleRepresentation
import EffectiveDimension.SelfSimilar.VariableRatioRelativeIdentities
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-!
# Moran–Falconer dimensions of variable-ratio attractors

The classical point-to-set principles may be restricted to oracles of
the form `oracleJoin A B`.  A representing oracle for the similarity
system is fixed first, so every oracle in this family represents the
system.  The relative point-dimension identities and a full-dimensional
Billingsley sequence then identify both point suprema with the similarity
dimension.

Lutz–Mayordomo, *Dimensions of Points in Self-Similar Fractals*,
Corollary 6.7.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability ENNReal

noncomputable section

/-- The Hausdorff point-to-set infimum can be restricted to oracles
`oracleJoin A B` for an arbitrary fixed oracle `A`.  The reverse
inequality uses monotonicity from `B` to `oracleJoin A B` at a
Hausdorff-achieving oracle.
Lutz–Mayordomo (2008), Corollary 6.7. -/
private theorem dimH_eq_iInf_oracleJoin_pointSup
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (Z : Set X) (A : Set ℕ) :
    _root_.dimH Z =
      ⨅ B : Set ℕ, ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A B) x).1 := by
  apply le_antisymm
  · exact le_iInf fun B =>
      hausdorffLeSupPointDimension P Z (oracleJoin A B)
  · obtain ⟨B, hB⟩ := hausdorffAchievingOracle P Z
    have hJoined :
        (⨆ x ∈ Z,
          (staticPointDimensions P (oracleJoin A B) x).1) ≤
            _root_.dimH Z :=
      hausdorffAchievingOracle_stable P Z B (oracleJoin A B)
        hB (oracle_joins_right A B)
    exact
      (iInf_le
        (fun C : Set ℕ =>
          ⨆ x ∈ Z,
            (staticPointDimensions P (oracleJoin A C) x).1)
        B).trans hJoined

/-- The specified-radius packing point-to-set infimum can be restricted
to oracles `oracleJoin A B` for an arbitrary fixed oracle `A`.  The
reverse inequality uses monotonicity from `B` to `oracleJoin A B` at a
packing-achieving oracle.
Lutz–Mayordomo (2008), Corollary 6.7. -/
private theorem metricPackingDimension_eq_iInf_oracleJoin_pointSup
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (Z : Set X) (A : Set ℕ) :
    metricPackingDimension Z =
      ⨅ B : Set ℕ, ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A B) x).2 := by
  apply le_antisymm
  · exact le_iInf fun B =>
      packingLeSupPointDimension P Z (oracleJoin A B)
  · obtain ⟨B, hB⟩ := packingAchievingOracle P Z
    have hJoined :
        (⨆ x ∈ Z,
          (staticPointDimensions P (oracleJoin A B) x).2) ≤
            metricPackingDimension Z :=
      packingAchievingOracle_stable P Z B (oracleJoin A B)
        hB (oracle_joins_right A B)
    exact
      (iInf_le
        (fun C : Set ℕ =>
          ⨆ x ∈ Z,
            (staticPointDimensions P (oracleJoin A C) x).2)
        B).trans hJoined

/-- Relative to any oracle representing a variable-ratio IFS with the
open set condition, the supremum of lower point dimensions and the
supremum of strong point dimensions on its attractor both equal the
similarity dimension.
Lutz–Mayordomo (2008), Theorem 6.6 and Corollary 6.7. -/
private theorem variableRatioAttractor_relative_pointSuprema
    {n k : ℕ} (hn : 0 < n) (O : Set ℕ)
    (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d) :
    (⨆ x ∈ Set.range (variableCodingMap S),
      (staticPointDimensions (euclideanPresentation n) O x).1) =
        ENNReal.ofReal d ∧
    (⨆ x ∈ Set.range (variableCodingMap S),
      (staticPointDimensions (euclideanPresentation n) O x).2) =
        ENNReal.ofReal d := by
  let π : BillingsleyProbability k :=
    similarityBillingsleyProbability S.ratios d hd
  have hdComputable : IsComputableRealIn O d :=
    similarityDimension_computableIn O S.ratios
      (variableRatio_ratios_computableIn hn O S hS) d hd
  have hProbabilityComputable :
      IsComputableRealFamilyIn O
        (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hdComputable hd.1
  have hπc :
      IsComputableRealFamilyIn O (fun i => π.weight i) :=
    hProbabilityComputable
  have hStrongDimensionLeOne (T : KarySequence k) :
      billingsleyStrongDimension π O T ≤ 1 :=
    billingsleyStrongDimension_le_one
      π S.ratios.card_ge_two O T hπc
  have hDimensionLeOne (T : KarySequence k) :
      billingsleyDimension π O T ≤ 1 :=
    (billingsleyDimension_le_strongDimension π O T).trans
      (hStrongDimensionLeOne T)
  obtain ⟨T, hTDimension, hTStrongDimension⟩ :=
    exists_sequence_billingsleyDimension_eq_one
      π S.ratios.card_ge_two O hπc
  have hPointSupLe :
      (⨆ x ∈ Set.range (variableCodingMap S),
        (staticPointDimensions (euclideanPresentation n) O x).1) ≤
          ENNReal.ofReal d := by
    apply iSup₂_le
    intro x hx
    obtain ⟨U, rfl⟩ := hx
    rw [variableRatioCoding_pointDimension_eq_representedIFS_relative
      hn O S hS hOSC d hd U]
    change ENNReal.ofReal d * billingsleyDimension π O U ≤
      ENNReal.ofReal d
    calc
      _ ≤ ENNReal.ofReal d * 1 :=
        mul_le_mul_of_nonneg_left (hDimensionLeOne U) zero_le
      _ = ENNReal.ofReal d := mul_one _
  have hStrongPointSupLe :
      (⨆ x ∈ Set.range (variableCodingMap S),
        (staticPointDimensions (euclideanPresentation n) O x).2) ≤
          ENNReal.ofReal d := by
    apply iSup₂_le
    intro x hx
    obtain ⟨U, rfl⟩ := hx
    rw [variableRatioCoding_strongPointDimension_eq_representedIFS_relative
      hn O S hS hOSC d hd U]
    change ENNReal.ofReal d * billingsleyStrongDimension π O U ≤
      ENNReal.ofReal d
    calc
      _ ≤ ENNReal.ofReal d * 1 :=
        mul_le_mul_of_nonneg_left (hStrongDimensionLeOne U) zero_le
      _ = ENNReal.ofReal d := mul_one _
  have hTmem :
      variableCodingMap S T ∈ Set.range (variableCodingMap S) :=
    ⟨T, rfl⟩
  have hPointSupGe :
      ENNReal.ofReal d ≤
        ⨆ x ∈ Set.range (variableCodingMap S),
          (staticPointDimensions (euclideanPresentation n) O x).1 := by
    calc
      ENNReal.ofReal d =
          (staticPointDimensions (euclideanPresentation n) O
            (variableCodingMap S T)).1 := by
        rw [variableRatioCoding_pointDimension_eq_representedIFS_relative
          hn O S hS hOSC d hd T]
        change ENNReal.ofReal d =
          ENNReal.ofReal d * billingsleyDimension π O T
        rw [hTDimension, mul_one]
      _ ≤ ⨆ x ∈ Set.range (variableCodingMap S),
          (staticPointDimensions (euclideanPresentation n) O x).1 :=
        le_iSup_of_le (variableCodingMap S T)
          (le_iSup_of_le hTmem le_rfl)
  have hStrongPointSupGe :
      ENNReal.ofReal d ≤
        ⨆ x ∈ Set.range (variableCodingMap S),
          (staticPointDimensions (euclideanPresentation n) O x).2 := by
    calc
      ENNReal.ofReal d =
          (staticPointDimensions (euclideanPresentation n) O
            (variableCodingMap S T)).2 := by
        rw [variableRatioCoding_strongPointDimension_eq_representedIFS_relative
          hn O S hS hOSC d hd T]
        change ENNReal.ofReal d =
          ENNReal.ofReal d * billingsleyStrongDimension π O T
        rw [hTStrongDimension, mul_one]
      _ ≤ ⨆ x ∈ Set.range (variableCodingMap S),
          (staticPointDimensions (euclideanPresentation n) O x).2 :=
        le_iSup_of_le (variableCodingMap S T)
          (le_iSup_of_le hTmem le_rfl)
  exact ⟨le_antisymm hPointSupLe hPointSupGe,
    le_antisymm hStrongPointSupLe hStrongPointSupGe⟩

/-- The Hausdorff dimension and specified-radius packing dimension of
the attractor of a variable-ratio similarity system satisfying the
open set condition both equal its similarity dimension.
Lutz–Mayordomo (2008), Corollary 6.7, the Moran–Falconer theorem. -/
theorem variableRatioAttractor_moranFalconer
    {n k : ℕ} (hn : 0 < n)
    (S : VariableRatioIFS n k)
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d) :
    let F : Set (VariableRatioSpace n) :=
      Set.range (variableCodingMap S)
    _root_.dimH F = ENNReal.ofReal d ∧
      metricPackingDimension F = ENNReal.ofReal d := by
  dsimp only
  obtain ⟨A, _, hJoin⟩ := exists_oracle_representedIFS_join S
  have hPointSup (B : Set ℕ) :
      (⨆ x ∈ Set.range (variableCodingMap S),
        (staticPointDimensions (euclideanPresentation n)
          (oracleJoin A B) x).1) = ENNReal.ofReal d :=
    (variableRatioAttractor_relative_pointSuprema
      hn (oracleJoin A B) S (hJoin B) hOSC d hd).1
  have hStrongPointSup (B : Set ℕ) :
      (⨆ x ∈ Set.range (variableCodingMap S),
        (staticPointDimensions (euclideanPresentation n)
          (oracleJoin A B) x).2) = ENNReal.ofReal d :=
    (variableRatioAttractor_relative_pointSuprema
      hn (oracleJoin A B) S (hJoin B) hOSC d hd).2
  constructor
  · calc
      _root_.dimH (Set.range (variableCodingMap S)) =
          ⨅ B : Set ℕ, ⨆ x ∈ Set.range (variableCodingMap S),
            (staticPointDimensions (euclideanPresentation n)
              (oracleJoin A B) x).1 :=
        dimH_eq_iInf_oracleJoin_pointSup
          (euclideanPresentation n)
          (Set.range (variableCodingMap S)) A
      _ = ENNReal.ofReal d := by
        apply le_antisymm
        · calc
            _ ≤ ⨆ x ∈ Set.range (variableCodingMap S),
                (staticPointDimensions (euclideanPresentation n)
                  (oracleJoin A ∅) x).1 :=
              iInf_le _ ∅
            _ = ENNReal.ofReal d := hPointSup ∅
        · exact le_iInf fun B => (hPointSup B).ge
  · calc
      metricPackingDimension (Set.range (variableCodingMap S)) =
          ⨅ B : Set ℕ, ⨆ x ∈ Set.range (variableCodingMap S),
            (staticPointDimensions (euclideanPresentation n)
              (oracleJoin A B) x).2 :=
        metricPackingDimension_eq_iInf_oracleJoin_pointSup
          (euclideanPresentation n)
          (Set.range (variableCodingMap S)) A
      _ = ENNReal.ofReal d := by
        apply le_antisymm
        · calc
            _ ≤ ⨆ x ∈ Set.range (variableCodingMap S),
                (staticPointDimensions (euclideanPresentation n)
                  (oracleJoin A ∅) x).2 :=
              iInf_le _ ∅
            _ = ENNReal.ofReal d := hStrongPointSup ∅
        · exact le_iInf fun B => (hStrongPointSup B).ge

end

end Kolmogorov.PointToSet
