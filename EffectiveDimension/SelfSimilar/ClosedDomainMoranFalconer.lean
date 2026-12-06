/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.MoranFalconer
import EffectiveDimension.SelfSimilar.ClosedDomainPointDimension

/-!
# Moran–Falconer dimensions of closed-domain attractors

Lutz and Mayordomo state Corollary 6.7 for similarity systems whose
generators act on a nonempty closed Euclidean domain.  This file removes
the computability hypothesis from the closed-domain point-dimension
identities: every closed-domain system is represented relative to some
base oracle, and every oracle above it.  Restricting the classical
point-to-set principles to joins with that base oracle identifies the
Hausdorff and packing dimensions of the attractor with the similarity
dimension.

Lutz–Mayordomo, *Dimensions of Points in Self-Similar Fractals*,
Corollary 6.7, closed-domain form.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability ENNReal

noncomputable section

/-- A continuous map has a complete sound relation of rational basic
balls: every target ball around `f x` contains the image of a positive
rational ball around `x`. -/
private theorem closedDomain_soundBallPair_of_continuous
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y)
    (f : X → Y) (hf : Continuous f) (x : X) (c : ℕ × ℚ)
    (hx : f x ∈ basicBall Q c) :
    ∃ b : ℕ × ℚ,
      (0 < b.2 ∧ 0 < c.2 ∧ f '' basicBall P b ⊆ basicBall Q c) ∧
        x ∈ basicBall P b := by
  have hx' : dist (Q.ι c.1) (f x) < (c.2 : ℝ) := Metric.mem_ball'.mp hx
  have hc : (0 : ℚ) < c.2 := by exact_mod_cast dist_nonneg.trans_lt hx'
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.isOpen_iff.mp
      (hf.isOpen_preimage (basicBall Q c) Metric.isOpen_ball) x hx
  obtain ⟨b, hb⟩ :=
    Metric.denseRange_iff.mp P.dense x (ε / 4) (by positivity)
  obtain ⟨q, hq₁, hq₂⟩ :=
    exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  refine ⟨(b, q), ⟨?_, hc, ?_⟩, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ε / 4 by positivity).trans hq₁
  · rintro _ ⟨z, hz, rfl⟩
    refine hεsub (Metric.mem_ball'.mpr ?_)
    have hz' : dist (P.ι b) z < q := Metric.mem_ball'.mp hz
    calc dist x z ≤ dist x (P.ι b) + dist (P.ι b) z :=
          dist_triangle _ _ _
      _ < ε / 4 + ε / 2 := add_lt_add hb (hz'.trans hq₂)
      _ < ε := by linarith
  · exact Metric.mem_ball'.mpr (by rw [dist_comm]; exact hb.trans hq₁)

/-- One base oracle represents a closed-domain similarity system, and
every oracle computing that base also represents it.  No computability
of the domain or of the generators is assumed.
Lutz–Mayordomo, Corollary 6.7, the choice of a representing oracle. -/
theorem exists_oracle_closedDomainRepresentedIFS_base
    {n k : ℕ} (S : ClosedDomainIFS n k) :
    ∃ C : Set ℕ, ∀ A : Set ℕ,
      charOracle C ≤ᵀ charOracle A →
        Nonempty (ClosedDomainRepresentedIFSIn A S) := by
  classical
  have : CompleteSpace S.domain := S.domain_closed.completeSpace_coe
  have : Nonempty S.domain := S.domain_nonempty.to_subtype
  obtain ⟨ι, hι⟩ := TopologicalSpace.exists_dense_seq S.domain
  let P : Presentation S.domain := ⟨ι, hι, inferInstance⟩
  let Q : Presentation (VariableRatioSpace n) := euclideanPresentation n
  let incl : S.domain → VariableRatioSpace n := fun x => (x : _)
  let Rinc : (ℕ × ℚ) × (ℕ × ℚ) → Prop := fun bc =>
    0 < bc.1.2 ∧ 0 < bc.2.2 ∧ incl '' basicBall P bc.1 ⊆ basicBall Q bc.2
  obtain ⟨Cinc, hCinc⟩ := exists_oracle_isREIn Rinc
  let v : Fin 0 → S.domain → ℝ := fun _ _ => 0
  have hv : ∀ j : Fin 0, Continuous (v j) := fun j => Fin.elim0 j
  have hsteps : ∀ i : Fin k,
      ∃ C : Set ℕ, ∀ A : Set ℕ,
        charOracle C ≤ᵀ charOracle A →
          IsAdmissible P (S.step i) v A := fun i =>
    exists_admissible_base P (S.step i) (S.step_continuous i) v hv
  choose C hC using hsteps
  let D : ℕ → Set ℕ := fun j =>
    if j = 0 then Cinc else if hj : j - 1 < k then C ⟨j - 1, hj⟩ else ∅
  refine ⟨oracleCountableJoin D, fun A hA => ?_⟩
  have hcomp (i : Fin k) : charOracle (C i) ≤ᵀ charOracle A := by
    have h := (oracle_joins_countable D (i.val + 1)).trans hA
    have hD : D (i.val + 1) = C i := by simp [D, i.isLt]
    simpa only [hD] using h
  have hinc : charOracle Cinc ≤ᵀ charOracle A := by
    have h := (oracle_joins_countable D 0).trans hA
    simpa only [D, ite_true] using h
  let i₀ : Fin k :=
    ⟨0, lt_of_lt_of_le (by decide : 0 < 2) S.ratios.card_ge_two⟩
  exact ⟨{
    presentation := P
    presentation_computable := (hC i₀ A (hcomp i₀)).1
    inclusion_represented :=
      ⟨Rinc, hCinc A hinc, fun _ _ h => h, fun x c hx =>
        closedDomain_soundBallPair_of_continuous P Q incl
          continuous_subtype_val x c hx⟩
    generator_represented := fun i => (hC i A (hcomp i)).2.1 }⟩

/-- Hausdorff dimension as an infimum over joins with a fixed oracle.
Lutz–Mayordomo (2008), Corollary 6.7. -/
private theorem closedDomain_dimH_eq_iInf_oracleJoin_pointSup
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (Z : Set X) (A : Set ℕ) :
    _root_.dimH Z =
      ⨅ B : Set ℕ, ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A B) x).1 := by
  apply le_antisymm
  · exact le_iInf fun B =>
      hausdorffLeSupPointDimension P Z (oracleJoin A B)
  · obtain ⟨B, hB⟩ := hausdorffAchievingOracle P Z
    exact (iInf_le (fun C : Set ℕ => ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A C) x).1) B).trans
      (hausdorffAchievingOracle_stable P Z B (oracleJoin A B)
        hB (oracle_joins_right A B))

/-- Packing dimension as an infimum over joins with a fixed oracle.
Lutz–Mayordomo (2008), Corollary 6.7. -/
private theorem closedDomain_packing_eq_iInf_oracleJoin_pointSup
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (Z : Set X) (A : Set ℕ) :
    metricPackingDimension Z =
      ⨅ B : Set ℕ, ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A B) x).2 := by
  apply le_antisymm
  · exact le_iInf fun B =>
      packingLeSupPointDimension P Z (oracleJoin A B)
  · obtain ⟨B, hB⟩ := packingAchievingOracle P Z
    exact (iInf_le (fun C : Set ℕ => ⨆ x ∈ Z,
        (staticPointDimensions P (oracleJoin A C) x).2) B).trans
      (packingAchievingOracle_stable P Z B (oracleJoin A B)
        hB (oracle_joins_right A B))

/-- Relative to any oracle representing a closed-domain system with the
open set condition, both point suprema on the attractor equal the
similarity dimension.
Lutz–Mayordomo (2008), Theorem 6.6 and Corollary 6.7. -/
theorem closedDomainAttractor_relative_pointSuprema
    {n k : ℕ} (O : Set ℕ) (S : ClosedDomainIFS n k)
    (hS : ClosedDomainRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d) :
    (⨆ x ∈ closedDomainAttractorAmbient S,
      (staticPointDimensions (euclideanPresentation n) O x).1) =
        ENNReal.ofReal d ∧
    (⨆ x ∈ closedDomainAttractorAmbient S,
      (staticPointDimensions (euclideanPresentation n) O x).2) =
        ENNReal.ofReal d := by
  obtain ⟨a, b, hab⟩ :=
    hOSC.exists_separated_presentation_points hS.presentation
  have hRatios := hS.ratios_computableIn_of_separated a b hab
  have hdComp := similarityDimension_computableIn O S.ratios hRatios d hd
  have hπc0 := similarityProbability_computableIn
    O S.ratios d hRatios hdComp hd.1
  let π : BillingsleyProbability k :=
    similarityBillingsleyProbability S.ratios d hd
  have hπc : IsComputableRealFamilyIn O (fun i => π.weight i) := hπc0
  have hk := S.ratios.card_ge_two
  have hdims := closedDomainCoding_pointDimensions_eq_representedIFS_relative
    O S hS hOSC d hd
  have hStrongLe (T : KarySequence k) :
      billingsleyStrongDimension π O T ≤ 1 :=
    billingsleyStrongDimension_le_one π hk O T hπc
  have hLe (T : KarySequence k) : billingsleyDimension π O T ≤ 1 :=
    (billingsleyDimension_le_strongDimension π O T).trans (hStrongLe T)
  obtain ⟨T, hT1, hT2⟩ :=
    exists_sequence_billingsleyDimension_eq_one π hk O hπc
  have hTmem : S.ambientCodingMap T ∈ closedDomainAttractorAmbient S :=
    ⟨T, rfl⟩
  constructor
  · apply le_antisymm
    · apply iSup₂_le
      rintro x ⟨U, rfl⟩
      rw [(hdims U).1]
      calc ENNReal.ofReal d * billingsleyDimension π O U
          ≤ ENNReal.ofReal d * 1 := mul_le_mul_of_nonneg_left (hLe U) zero_le
        _ = ENNReal.ofReal d := mul_one _
    · calc ENNReal.ofReal d =
          (staticPointDimensions (euclideanPresentation n) O
            (S.ambientCodingMap T)).1 := by
            rw [(hdims T).1]
            change ENNReal.ofReal d =
              ENNReal.ofReal d * billingsleyDimension π O T
            rw [hT1, mul_one]
        _ ≤ _ := le_iSup₂_of_le (S.ambientCodingMap T) hTmem le_rfl
  · apply le_antisymm
    · apply iSup₂_le
      rintro x ⟨U, rfl⟩
      rw [(hdims U).2]
      calc ENNReal.ofReal d * billingsleyStrongDimension π O U
          ≤ ENNReal.ofReal d * 1 := mul_le_mul_of_nonneg_left (hStrongLe U) zero_le
        _ = ENNReal.ofReal d := mul_one _
    · calc ENNReal.ofReal d =
          (staticPointDimensions (euclideanPresentation n) O
            (S.ambientCodingMap T)).2 := by
            rw [(hdims T).2]
            change ENNReal.ofReal d =
              ENNReal.ofReal d * billingsleyStrongDimension π O T
            rw [hT2, mul_one]
        _ ≤ _ := le_iSup₂_of_le (S.ambientCodingMap T) hTmem le_rfl

/-- The Hausdorff dimension and packing dimension of the attractor of a
closed-domain similarity system satisfying the open set condition both
equal its similarity dimension.  No computability hypothesis is made.
Lutz–Mayordomo (2008), Corollary 6.7, closed-domain Moran–Falconer
theorem. -/
theorem closedDomainAttractor_moranFalconer
    {n k : ℕ} (S : ClosedDomainIFS n k)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d) :
    _root_.dimH (closedDomainAttractorAmbient S) = ENNReal.ofReal d ∧
      metricPackingDimension (closedDomainAttractorAmbient S) =
        ENNReal.ofReal d := by
  obtain ⟨A, hA⟩ := exists_oracle_closedDomainRepresentedIFS_base S
  have hSup (B : Set ℕ) :=
    closedDomainAttractor_relative_pointSuprema (oracleJoin A B) S
      (hA (oracleJoin A B) (oracle_joins A B)).some hOSC d hd
  constructor
  · rw [closedDomain_dimH_eq_iInf_oracleJoin_pointSup
      (euclideanPresentation n) _ A]
    exact le_antisymm ((iInf_le _ ∅).trans (hSup ∅).1.le)
      (le_iInf fun B => (hSup B).1.ge)
  · rw [closedDomain_packing_eq_iInf_oracleJoin_pointSup
      (euclideanPresentation n) _ A]
    exact le_antisymm ((iInf_le _ ∅).trans (hSup ∅).2.le)
      (le_iInf fun B => (hSup B).2.ge)

end

end Kolmogorov.PointToSet
