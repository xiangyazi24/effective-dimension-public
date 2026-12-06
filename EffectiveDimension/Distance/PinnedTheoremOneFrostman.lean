/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Distance.PinnedFrostmanWitness
import EffectiveDimension.Distance.PinnedPreimageCodesExist
import EffectiveDimension.Distance.PinnedTheorem28Projection
import EffectiveDimension.Distance.AnalyticCompactFrostman

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- For the numerical conclusion only, strict dimensional compact
approximation suffices. The exact finite-positive Hausdorff-measure
field of the native structure is not used in the limiting argument. -/
theorem pinnedTheoremOne_of_compactWitnesses
    (E : Set PlanePoint) (s : ℝ) (hs : 1 < s)
    (hw : ∀ n : ℕ, ∃ K : Set PlanePoint, K ⊆ E ∧
      PinnedCompactWitness (pinnedIntermediateExponent s n) K)
    (hproj : ∀ A x, StullProjectionUniform A x) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) ∧
        ENNReal.ofReal (3 / 4 : ℝ) ≤ dimH (pinnedDistanceSet x E) := by
  classical
  choose K hK hW using hw
  simp only [PinnedCompactWitness] at hW
  choose A B hA hB hW' using hW
  refine ⟨⋃ n : ℕ, B n, ?_, ?_⟩
  · rw [dimH_iUnion]
    exact iSup_le hB
  · intro x hx
    have hx' (n : ℕ) : x ∉ B n := fun hxn =>
      hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    have hstage (n : ℕ) :
        ENNReal.ofReal (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
          dimH (pinnedDistanceSet x E) := by
      obtain ⟨y, hy, hxy⟩ := hW' n x (hx' n)
      have hPinned := pinned28Lemma31_of_projection hxy (hproj (A n) x)
      calc
        _ ≤ (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin (A n) (pointOracle x)) (euclideanOne (dist x y))).1 :=
          stullTheorem28_of_projection _ (A n) x y
            (pinnedIntermediateExponent_between s hs n).1 hPinned (hproj (A n) x)
        _ ≤ dimH (pinnedDistanceSet x (K n)) := by
          rw [pinnedDistanceSet_pointToSet (A n) x (K n) (hA n)]
          exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
        _ ≤ _ := dimH_mono (pinnedDistanceSet_mono x (hK n))
    have hreal :
        Tendsto (fun n : ℕ => pinnedIntermediateExponent s n / 4 + 1 / 2)
          atTop (𝓝 (s / 4 + 1 / 2)) :=
      ((pinnedIntermediateExponent_tendsto s).div_const 4).add_const (1 / 2)
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hreal
    have hdist : ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) :=
      le_of_tendsto' hlim hstage
    refine ⟨hdist, ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith : (3 / 4 : ℝ) ≤ s / 4 + 1 / 2)).trans hdist

/-- The analytic-source form of Theorem 1 via compact Frostman measures
and the corrected fixed-before-pin oracle quantifier of Lemma 30. -/
theorem pinnedTheoremOne_of_frostmanRetention
    (E : Set PlanePoint) (s : ℝ) (hE : AnalyticSet E) (hs : 1 < s)
    (hdim : dimH E = ENNReal.ofReal s)
    (hret : PinnedFrostmanRetention)
    (hproj : ∀ A x, StullProjectionUniform A x) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) ∧
        ENNReal.ofReal (3 / 4 : ℝ) ≤ dimH (pinnedDistanceSet x E) := by
  apply pinnedTheoremOne_of_compactWitnesses E s hs ?_ hproj
  intro n
  let d := pinnedIntermediateExponent s n
  obtain ⟨hd₁, hds⟩ := pinnedIntermediateExponent_between s hs n
  have hdim₂ : dimH E ≤ (2 : ℝ≥0∞) := by
    calc
      _ ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ E)
      _ = _ := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hs₂ : s ≤ 2 := by
    rw [hdim, ← ENNReal.ofReal_ofNat] at hdim₂
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hdim₂
  let t : ℝ≥0 := ⟨(d + s) / 2, by linarith⟩
  have ht₁ : 1 < (t : ℝ) := by change 1 < (d + s) / 2; linarith
  have ht₂ : (t : ℝ) ≤ 2 := by change (d + s) / 2 ≤ 2; linarith
  have ht : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have htdef : (t : ℝ≥0∞) = ENNReal.ofReal ((d + s) / 2) := by
    exact (ENNReal.ofReal_coe_nnreal (p := t)).symm
  have hstrict : (t : ℝ≥0∞) < dimH E := by
    rw [htdef, hdim]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < s)).mpr (by linarith)
  have hdlt : ENNReal.ofReal d < (t : ℝ≥0∞) := by
    rw [htdef]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < (d + s) / 2)).mpr (by linarith)
  obtain ⟨K, hKE, hK, _, hμ⟩ := exists_compact_frostman_of_analytic hE ht hstrict
  exact ⟨K, hKE, pinnedCompactWitness_of_frostman hK hμ ht₁ ht₂ hdlt.le pinnedArcDirectionConull hret⟩

end

end Kolmogorov.PointToSet
