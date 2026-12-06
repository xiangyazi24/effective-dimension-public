/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullWeakSparse
import EffectiveDimension.Projections.FiedlerStullRegularFamilies

/-!
# Weakly regular source sets

Fiedler--Stull, Universal Sets for Projections, Theorem 21.
The Hausdorff and packing oracles are joined before selecting the
direction. The source tolerance is chosen before selecting a
near-maximal point. The direction does not depend on the desired
projection error or the projection test oracle.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

/-- A direction family realizing the slope-one profile with bounded
relative gaps is universal for weakly regular planar sets.
Fiedler--Stull, Theorem 21, conditional only on the direction family
and its information profile. -/
theorem fiedlerStullTheoremTwentyOne_of_profile
    (D : Set PlanePoint) (a b : ℕ → ℕ) (K : ℕ)
    (ha : StrictMono a) (ha0 : 1 ≤ a 0)
    (hb : ∀ n, b n ≤ K*a n)
    (hFamily : FiedlerStullProfileFamily D 1 a b)
    (E : Set PlanePoint) (hE : dimH E = metricPackingDimension E) :
    ∃ e ∈ D, ‖e‖ = 1 ∧ dimH (projectionImage e E) = min (dimH E) 1 := by
  have hdim : dimH E ≤ (2 : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hfin : dimH E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hdim
  let α := (dimH E).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hαE : ENNReal.ofReal α = dimH E := ENNReal.ofReal_toReal hfin
  by_cases hz : dimH E = 0
  · obtain ⟨e,he,heunit,_⟩ := hFamily ∅
    refine ⟨e,he,heunit,?_⟩
    rw [hz,min_eq_left (zero_le : (0 : ℝ≥0∞) ≤ 1)]
    exact le_antisymm ((projection_dimH_le e E heunit).trans_eq hz) zero_le
  have hα : 0 < α := by
    apply lt_of_le_of_ne hα0
    intro h
    rw [← h,ENNReal.ofReal_zero] at hαE
    exact hz hαE.symm
  have hne : E.Nonempty := by
    by_contra! h
    exact hz (by simp [h])
  obtain ⟨A₁,hA₁⟩ := hausdorffAchievingOracle (euclideanPresentation 2) E
  obtain ⟨A₂,hA₂⟩ := packingAchievingOracle (euclideanPresentation 2) E
  let A := oracleJoin A₁ A₂
  have hOpt : OptimalHausdorffOracle (euclideanPresentation 2) E A :=
    optimalHausdorffOracle_join_of_dimH_eq_packing (euclideanPresentation 2)
      E hne hfin hE A₁ A₂ hA₁ hA₂
  have hPacking : (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation 2) A x).2) ≤
      metricPackingDimension E :=
    packingAchievingOracle_stable (euclideanPresentation 2) E A₂ A hA₂ (oracle_joins_right A₁ A₂)
  obtain ⟨e,he,heunit,hprof⟩ := hFamily A
  refine ⟨e,he,heunit,le_antisymm ?_ ?_⟩
  · have hReal : dimH (projectionImage e E) ≤ 1 := by
      have h := dimH_mono (Set.subset_univ (projectionImage e E))
      simpa only [Real.dimH_univ] using h
    exact le_min (projection_dimH_le e E heunit) hReal
  · have hmin : min (dimH E) 1 = ENNReal.ofReal (min α 1) := by
      rw [← hαE,← ENNReal.ofReal_one]
      by_cases h : α ≤ 1
      · rw [min_eq_left h,min_eq_left (ENNReal.ofReal_le_ofReal h)]
      · have h' : 1 ≤ α := le_of_not_ge h
        rw [min_eq_right h',min_eq_right (ENNReal.ofReal_le_ofReal h')]
    rw [hmin]
    by_contra! hproj
    obtain ⟨β,hβ0,hβ,hβμ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hproj
    have hβμ' : β < min α 1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ0).mp hβμ
    obtain ⟨ℓ,hℓ,hℓα,hPoint⟩ := fiedlerStullPropositionTwenty_qualitative α β
      hα hβ0 hβμ' K
    obtain ⟨B,hB⟩ := hausdorffAchievingOracle realPresentation (projectionImage e E)
    let J := oracleJoin B (pointOracle e)
    let O := oracleJoin A J
    have hAO : charOracle A ≤ᵀ charOracle O := oracle_joins A J
    have hBO : charOracle B ≤ᵀ charOracle O :=
      (oracle_joins B (pointOracle e)).trans (oracle_joins_right A J)
    have heO : charOracle (pointOracle e) ≤ᵀ charOracle O :=
      (oracle_joins_right B (pointOracle e)).trans (oracle_joins_right A J)
    obtain ⟨x,hx,hxDim,hRet⟩ := hOpt.2 J (ℓ/4) (by positivity)
    have hxLower : ENNReal.ofReal (α-ℓ/2) <
        (staticPointDimensions (euclideanPresentation 2) O x).1 := by
      by_contra! h
      have hh := add_le_add h (le_refl (ENNReal.ofReal (ℓ/4)))
      have h' := hxDim.trans hh
      rw [← hαE,← ENNReal.ofReal_add (show 0 ≤ α-ℓ/2 by linarith)
        (show 0 ≤ ℓ/4 by positivity)] at h'
      exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by linarith : 0 ≤ α-ℓ/2+ℓ/4)).2
        (by linarith : α-ℓ/2+ℓ/4 < α)) h'
    obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
      O x hxLower
    have hxUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
        ENNReal.ofReal (α+ℓ) := by
      have h := (le_iSup₂ (f := fun z _ => (staticPointDimensions
        (euclideanPresentation 2) A z).2) x hx).trans hPacking
      rw [← hE,← hαE] at h
      exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα0).2 (by linarith))
    obtain ⟨c,hc⟩ := oracle_monotonicity A O hAO
    obtain ⟨M,hM⟩ := fiedlerStullSparseLogSmall (c : ℝ) (ℓ/2) (by positivity)
    have hSource : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ((α-ℓ)*(r : ℝ) ≤ finiteFibrePointCost A x r ∧
          finiteFibrePointCost A x r ≤ (α+ℓ)*(r : ℝ)) ∧
          finiteFibrePointCost A x r-ℓ*(r : ℝ) ≤ finiteFibrePointCost O x r := by
      apply eventually_atTop.mp
      filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,
        precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A x hxUpper,
        hRet] with r hrN hrM hu hret
      have hs : finiteFibrePointCost O x r ≤ finiteFibrePointCost A x r+(c : ℝ) := by
        exact_mod_cast (precisionComplexityNat_le_of_oracleNatComplexity_le
          (euclideanPresentation 2) A O c (fun i => hc (natBits i))
          x (dyadicRadius r) (dyadicRadius_pos r))
      have hU : 1 ≤ finiteFibreAllowance r := by
        unfold finiteFibreAllowance
        have h := finiteConditionedLog_one_le r
        linarith only [h]
      have hc1 : (c : ℝ)*1 ≤ (c : ℝ)*finiteFibreAllowance r :=
        mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) c)
      have hc' : (c : ℝ) ≤ (ℓ/2)*(r : ℝ) := by
        have hh := hM r hrM
        linarith only [hc1,hh]
      have hRet' : finiteFibrePointCost A x r ≤ finiteFibrePointCost O x r+(ℓ/4)*(r : ℝ) :=
        hret
      refine ⟨⟨?_,hu⟩,?_⟩
      · linarith only [hN r hrN,hs,hc']
      · linarith only [hRet',mul_nonneg hℓ.le (Nat.cast_nonneg (α := ℝ) r)]
    have hPoint' := hPoint A O hAO x e heunit heO a b ha ha0 hb hprof hSource
    have hB' := hausdorffAchievingOracle_stable realPresentation (projectionImage e E)
      B O hB hBO
    have hxProj : projectionScalar e x ∈ projectionImage e E := ⟨x,hx,rfl⟩
    exact hβ.not_ge (hPoint'.trans ((le_iSup₂
      (f := fun z _ => (staticPointDimensions realPresentation O z).1)
        (projectionScalar e x) hxProj).trans hB'))

end

end Kolmogorov.PointToSet
