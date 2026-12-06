/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Projections.OptimalHausdorffClosure

/-!
# Optimal oracles of a union with a smaller piece

If a set `F` has strictly smaller dimension than a set `G` and an oracle is
optimal for `F ∪ G`, then it is optimal for `G`. The statements are for both the
Hausdorff and the packing notion. Stull, *Optimal Oracles for Point-to-Set
Principles*, proofs of Corollary 42 and Theorem 43, with the witness
tolerance chosen strictly below the dimension gap.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

variable {X : Type*} [MetricSpace X]

/-- Packing dimension of a binary union is the maximum of the two. -/
theorem packingDimension_union_eq_max (P : Presentation X) (F G : Set X) :
    metricPackingDimension (F ∪ G) =
      max (metricPackingDimension F) (metricPackingDimension G) := by
  apply le_antisymm _ (max_le (packingRet_set_mono P Set.subset_union_left)
    (packingRet_set_mono P Set.subset_union_right))
  obtain ⟨A, hA⟩ := packingAchievingOracle P F
  obtain ⟨B, hB⟩ := packingAchievingOracle P G
  let J := oracleJoin A B
  refine (packingLeSupPointDimension P (F ∪ G) J).trans (iSup₂_le fun x hx => ?_)
  rcases hx with hx | hx
  · have h1 : (staticPointDimensions P J x).2 ≤
        ⨆ y ∈ F, (staticPointDimensions P J y).2 :=
      le_iSup_of_le x (le_iSup_of_le
        (f := fun _ : x ∈ F => (staticPointDimensions P J x).2) hx le_rfl)
    exact (h1.trans (packingAchievingOracle_stable P F A J hA
      (oracle_joins A B))).trans (le_max_left _ _)
  · have h1 : (staticPointDimensions P J x).2 ≤
        ⨆ y ∈ G, (staticPointDimensions P J y).2 :=
      le_iSup_of_le x (le_iSup_of_le
        (f := fun _ : x ∈ G => (staticPointDimensions P J x).2) hx le_rfl)
    exact (h1.trans (packingAchievingOracle_stable P G B J hB
      (oracle_joins_right A B))).trans (le_max_right _ _)

/-- An optimal packing oracle of a union is optimal for the part of
strictly larger packing dimension. -/
theorem optimalPackingOracle_of_union_of_dim_lt (P : Presentation X)
    (F G : Set X) (A : Set ℕ)
    (hlt : metricPackingDimension F < metricPackingDimension G)
    (hfin : metricPackingDimension G ≠ ⊤)
    (hA : OptimalPackingOracle P (F ∪ G) A) :
    OptimalPackingOracle P G A := by
  have hU : metricPackingDimension (F ∪ G) = metricPackingDimension G := by
    rw [packingDimension_union_eq_max P]
    exact max_eq_right hlt.le
  refine ⟨le_antisymm ?_ (packingLeSupPointDimension P G A), ?_⟩
  · refine (iSup₂_le fun x hx => ?_).trans (hA.1.le.trans hU.le)
    exact le_iSup_of_le x (le_iSup_of_le
      (f := fun _ : x ∈ F ∪ G => (staticPointDimensions P A x).2) (Or.inr hx) le_rfl)
  · intro B ε hε
    have hqfin : metricPackingDimension F ≠ ⊤ := ne_top_of_lt hlt
    have hreal := (ENNReal.toReal_lt_toReal hqfin hfin).2 hlt
    obtain ⟨δ, hδ, hδε, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧
        δ ≤ ((metricPackingDimension G).toReal -
          (metricPackingDimension F).toReal) / 2 :=
      ⟨min (ε / 2) ((metricPackingDimension G).toReal -
          (metricPackingDimension F).toReal) / 2,
        half_pos (lt_min (by positivity) (by linarith)),
        by linarith [min_le_left (ε / 2) ((metricPackingDimension G).toReal -
          (metricPackingDimension F).toReal)],
        by linarith [min_le_right (ε / 2) ((metricPackingDimension G).toReal -
          (metricPackingDimension F).toReal)]⟩
    obtain ⟨C, hC⟩ := packingAchievingOracle P F
    let O := oracleJoin A (oracleJoin B C)
    have hBO : charOracle (oracleJoin A B) ≤ᵀ charOracle O :=
      oracle_joins_least A B O (oracle_joins A _)
        ((oracle_joins B C).trans (oracle_joins_right A _))
    have hCO : charOracle C ≤ᵀ charOracle O :=
      (oracle_joins_right B C).trans (oracle_joins_right A _)
    obtain ⟨x, ⟨hx, hret⟩, hdim⟩ := hA.2 (oracleJoin B C) δ hδ
    have hxG : x ∈ G := by
      rcases hx with hxF | hxG
      · exfalso
        have hdimC : (staticPointDimensions P C x).2 ≤ metricPackingDimension F :=
          (le_iSup_of_le x (le_iSup_of_le
            (f := fun _ : x ∈ F => (staticPointDimensions P C x).2) hxF le_rfl)).trans hC
        have hh : metricPackingDimension G ≤
            metricPackingDimension F + ENNReal.ofReal δ :=
          (hU.symm.le.trans hdim).trans
            (add_le_add ((packingRet_dim_mono P hCO x).trans hdimC) le_rfl)
        have h2 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hqfin, ENNReal.ofReal_ne_top⟩) hh
        rw [ENNReal.toReal_add hqfin ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at h2
        linarith
      · exact hxG
    refine ⟨x, ⟨hxG, ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := packingRet_precision_bound P hBO
      filter_upwards [hret, packingRet_eventually_cost (d := ε - δ)
        (by linarith) (c : ℝ)] with r hr hrc
      have hcr := hc x (dyadicRadius r) (dyadicRadius_pos r)
      have hcR : (precisionComplexityNat P O x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) + c := by
        exact_mod_cast hcr
      change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + δ * (r : ℝ) at hr
      linarith only [hr, hrc, hcR]
    · calc metricPackingDimension G = metricPackingDimension (F ∪ G) := hU.symm
        _ ≤ (staticPointDimensions P O x).2 + ENNReal.ofReal δ := hdim
        _ ≤ (staticPointDimensions P (oracleJoin A B) x).2 + ENNReal.ofReal ε :=
          add_le_add (packingRet_dim_mono P hBO x)
            (ENNReal.ofReal_le_ofReal (by linarith))

/-- An optimal Hausdorff oracle of a union is optimal for the part of
strictly larger Hausdorff dimension. -/
theorem optimalHausdorffOracle_of_union_of_dim_lt (P : Presentation X)
    (F G : Set X) (A : Set ℕ)
    (hlt : dimH F < dimH G) (hfin : dimH G ≠ ⊤)
    (hA : OptimalHausdorffOracle P (F ∪ G) A) :
    OptimalHausdorffOracle P G A := by
  have hU : dimH (F ∪ G) = dimH G := by
    rw [dimH_union]
    exact max_eq_right hlt.le
  refine ⟨le_antisymm ?_ (hausdorffLeSupPointDimension P G A), ?_⟩
  · refine (iSup₂_le fun x hx => ?_).trans (hA.1.le.trans hU.le)
    exact le_iSup_of_le x (le_iSup_of_le
      (f := fun _ : x ∈ F ∪ G => (staticPointDimensions P A x).1) (Or.inr hx) le_rfl)
  · intro B ε hε
    have hqfin : dimH F ≠ ⊤ := ne_top_of_lt hlt
    have hreal := (ENNReal.toReal_lt_toReal hqfin hfin).2 hlt
    obtain ⟨δ, hδ, hδε, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧
        δ ≤ ((dimH G).toReal - (dimH F).toReal) / 2 :=
      ⟨min (ε / 2) ((dimH G).toReal - (dimH F).toReal) / 2,
        half_pos (lt_min (by positivity) (by linarith)),
        by linarith [min_le_left (ε / 2) ((dimH G).toReal - (dimH F).toReal)],
        by linarith [min_le_right (ε / 2) ((dimH G).toReal - (dimH F).toReal)]⟩
    obtain ⟨C, hC⟩ := hausdorffAchievingOracle P F
    let O := oracleJoin A (oracleJoin B C)
    have hBO : charOracle (oracleJoin A B) ≤ᵀ charOracle O :=
      oracle_joins_least A B O (oracle_joins A _)
        ((oracle_joins B C).trans (oracle_joins_right A _))
    have hCO : charOracle C ≤ᵀ charOracle O :=
      (oracle_joins_right B C).trans (oracle_joins_right A _)
    obtain ⟨x, hx, hdim, hret⟩ := hA.2 (oracleJoin B C) δ hδ
    have hxG : x ∈ G := by
      rcases hx with hxF | hxG
      · exfalso
        have hdimC : (staticPointDimensions P C x).1 ≤ dimH F :=
          (le_iSup_of_le x (le_iSup_of_le
            (f := fun _ : x ∈ F => (staticPointDimensions P C x).1) hxF le_rfl)).trans hC
        have hh : dimH G ≤ dimH F + ENNReal.ofReal δ :=
          (hU.symm.le.trans hdim).trans
            (add_le_add ((hausdorffRet_dim_mono P hCO x).trans hdimC) le_rfl)
        have h2 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hqfin, ENNReal.ofReal_ne_top⟩) hh
        rw [ENNReal.toReal_add hqfin ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at h2
        linarith
      · exact hxG
    refine ⟨x, hxG, ?_, ?_⟩
    · calc dimH G = dimH (F ∪ G) := hU.symm
        _ ≤ (staticPointDimensions P O x).1 + ENNReal.ofReal δ := hdim
        _ ≤ (staticPointDimensions P (oracleJoin A B) x).1 + ENNReal.ofReal ε :=
          add_le_add (hausdorffRet_dim_mono P hBO x)
            (ENNReal.ofReal_le_ofReal (by linarith))
    · obtain ⟨c, hc⟩ := hausdorffRet_precision_bound P hBO
      filter_upwards [hret, hausdorffRet_eventually_cost (d := ε - δ)
        (by linarith) (c : ℝ)] with r hr hrc
      have hcr := hc x (dyadicRadius r) (dyadicRadius_pos r)
      have hcR : (precisionComplexityNat P O x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) + c := by
        exact_mod_cast hcr
      change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + δ * (r : ℝ) at hr
      linarith only [hr, hrc, hcR]

/-- A subset of full Hausdorff dimension with an optimal oracle transfers
existence to the ambient set. -/
theorem exists_optimalHausdorffOracle_of_subset_dim_eq (P : Presentation X)
    {F E : Set X} (hsub : F ⊆ E) (heq : dimH F = dimH E)
    (hopt : ∃ A, OptimalHausdorffOracle P F A) :
    ∃ A, OptimalHausdorffOracle P E A :=
  exists_optimalHausdorffOracle_of_cofinal_subsets P E (fun _ => F)
    (fun _ => hsub) (fun _ _ => ⟨0, heq ▸ le_add_right le_rfl⟩) (fun _ => hopt)

end Kolmogorov.PointToSet
