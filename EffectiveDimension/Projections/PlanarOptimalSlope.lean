/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjection

/-! # Planar projection bounds from a finite directional information rate -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped Computability ENNReal Topology RealInnerProductSpace

private theorem optimalProjection_sourceRate_of_oracle {X : Type*} [MetricSpace X]
    (P : Presentation X) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O) (z : X)
    {η : ℝ} (hη : ENNReal.ofReal η < (staticPointDimensions P O z).1) :
    ENNReal.ofReal η < (staticPointDimensions P B z).1 := by
  obtain ⟨b,_,hb₀,hBOdim⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨a,_,ha,hab⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb₀
  have ha' : a < b := by
    by_contra! h
    exact (not_le_of_gt hab) (ENNReal.ofReal_le_ofReal h)
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt P O z hBOdim
  obtain ⟨c,hc⟩ := oracle_monotonicity B O hBO
  refine ha.trans_le (projectionScale_lower_dimension P B z ha' (C := 0) (D := (c : ℝ)) ?_)
  filter_upwards [eventually_ge_atTop N] with r hr
  have hk := precisionComplexityNat_le_of_oracleNatComplexity_le P B O c
    (fun j => hc (natBits j)) z (dyadicRadius r) (dyadicRadius_pos r)
  have hc' : (precisionComplexityNat P O z (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P B z (dyadicRadius r) : ℝ) + (c : ℝ) := by
    exact_mod_cast hk
  linarith only [hN r hr,hc']

/-- A planar direction with a coded slope strictly above the target gives the
target projection dimension for a set with an optimal Hausdorff oracle. -/
theorem projectionDimH_ge_of_optimalOracle_directionSlope
    (E : Set (EuclideanSpace ℝ (Fin 2))) (B : Set ℕ)
    (hB : OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) (hne : ∀ i, e i ≠ 0)
    (t b D : ℝ) (ht : 0 < t) (hts : t ≤ (dimH E).toReal)
    (htb : t < b) (hb1 : b ≤ 1) (hD : 0 ≤ D)
    (hSlope : ∀ (π : Equiv.Perm (Fin 2)) (u : ℕ),
      let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      b * (u : ℝ) - D ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair (n := 0) v) u))
          (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) v) u)) : ℝ)) :
    ENNReal.ofReal t ≤ dimH ((fun z => inner ℝ e z) '' E) := by
  let P := euclideanPresentation 2
  let s := (dimH E).toReal
  have hs : ENNReal.ofReal s = dimH E := ENNReal.ofReal_toReal (Real.dimH_ne_top E)
  let p := fun z : EuclideanSpace ℝ (Fin 2) => inner ℝ e z
  change ENNReal.ofReal t ≤ dimH (p '' E)
  apply projection_dimH_ge_of_oracles realPresentation E p
  intro A
  obtain ⟨T, _,hAT,heT,hpermT⟩ := projectionDirection_upperCone (n := 0) (∅ : Set ℕ) A e
  let O := oracleJoin B T
  have hBO : charOracle B ≤ᵀ charOracle O := oracle_joins B T
  have hTO : charOracle T ≤ᵀ charOracle O := oracle_joins_right B T
  have hAO : charOracle A ≤ᵀ charOracle O := hAT.trans hTO
  let S := ⨆ z ∈ E, (staticPointDimensions realPresentation A (p z)).1
  change ENNReal.ofReal t ≤ S
  by_contra! hbad
  have hSfinite : S ≠ ⊤ := ne_top_of_lt hbad
  have hS' : S.toReal < t := by
    have hh := (ENNReal.toReal_lt_toReal hSfinite ENNReal.ofReal_ne_top).2 hbad
    rwa [ENNReal.toReal_ofReal ht.le] at hh
  obtain ⟨η, hηS, hηm⟩ := exists_between hS'
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans hηS.le
  have hηs : η < s := hηm.trans_le hts
  let loss := 1 - b
  have hloss : 0 ≤ loss := sub_nonneg.mpr hb1
  have hgap : 0 < 1-loss-η := by dsimp [loss]; linarith only [hηm, htb]
  let M := 1 + (2 : ℝ) / (1-loss-η)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨ε,hε,hbudget⟩ := exists_between
    (show 0 < min (s-η) ((η-S.toReal)/M) from
      lt_min (sub_pos.mpr hηs) (div_pos (sub_pos.mpr hηS) hM))
  have hεs : η + ε < s := by
    have hh := hbudget.trans_le (min_le_left _ _)
    linarith
  have hεp : S.toReal < η - M*ε := by
    have hh := (lt_div_iff₀ hM).mp (hbudget.trans_le (min_le_right _ _))
    linarith [mul_comm M ε]
  obtain ⟨z,hz,hzdim,hNI⟩ := hB.2 T ε hε
  have hzO : ENNReal.ofReal η < (staticPointDimensions P O z).1 := by
    by_contra! heq
    have hh : dimH E ≤ ENNReal.ofReal η + ENNReal.ofReal ε :=
      hzdim.trans (add_le_add_left heq _)
    rw [← ENNReal.ofReal_add hη hε.le] at hh
    rw [← hs] at hh
    exact (not_lt_of_ge hh) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hη hε.le)).2 hεs)
  have hzB := optimalProjection_sourceRate_of_oracle P B O hBO z hzO
  obtain ⟨H,N,_,hH⟩ := lutzStull_projection_precision_lower (n := 0) B O hBO e z
    he hne (heT.trans hTO) (fun π => (hpermT π).trans hTO)
    η loss D hη hloss hgap hD hzB (by simpa only [loss, sub_sub_cancel] using hSlope)
  obtain ⟨c,hc⟩ := oracle_monotonicity A O hAO
  obtain ⟨β,hβS,hβ⟩ := exists_between hεp
  have hRate : ENNReal.ofReal β ≤ (staticPointDimensions realPresentation A (p z)).1 := by
    apply projectionScale_lower_dimension _ _ _ (C := H) (D := H + (c : ℝ)) hβ
    filter_upwards [eventually_ge_atTop N, hNI] with r hr hn
    have hh := hH ε r hε.le hr (by linarith)
    change _ ≤ (precisionComplexityNat realPresentation A (p z) (dyadicRadius r) : ℝ)
    change _ ≤ (precisionComplexityNat realPresentation O (p z) (dyadicRadius r) : ℝ) at hh
    have hk := precisionComplexityNat_le_of_oracleNatComplexity_le realPresentation A O c
      (fun j => hc (natBits j)) (p z) (dyadicRadius r) (dyadicRadius_pos r)
    have hk' : (precisionComplexityNat realPresentation O (p z) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat realPresentation A (p z) (dyadicRadius r) : ℝ) + (c : ℝ) := by
      exact_mod_cast hk
    dsimp [M]
    linarith only [hh,hk']
  have hle : (staticPointDimensions realPresentation A (p z)).1 ≤ S :=
    le_iSup₂ (f := fun z _ => (staticPointDimensions realPresentation A (p z)).1) z hz
  have hlt : S < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_toReal hSfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hβS
  exact (not_lt_of_ge (hRate.trans hle)) hlt

end Kolmogorov.PointToSet
