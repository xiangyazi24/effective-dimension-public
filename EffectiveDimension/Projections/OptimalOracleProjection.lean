/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionSetScaleEstimates
import EffectiveDimension.Projections.LutzStullPointwise
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-! # Orthogonal projection with an optimal Hausdorff oracle -/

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

/-- The tail witness clause of a Hausdorff optimal oracle suffices for
the scalar Marstrand conclusion. The direction is measured relative
to the base oracle before the test oracle is introduced. -/
theorem projectionDimH_ae_of_optimalWitness (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n)))) (B : Set ℕ)
    (hw : ∀ (T : Set ℕ) (ε : ℝ), 0 < ε → ∃ z ∈ E,
      dimH E ≤ (staticPointDimensions (euclideanPresentation (2+n))
        (oracleJoin B T) z).1 + ENNReal.ofReal ε ∧
      ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (2+n))
          (oracleJoin B T) z (dyadicRadius r) : ℝ) + ε * (r : ℝ)) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  let P := euclideanPresentation (2+n)
  let s := (dimH E).toReal
  have hs : ENNReal.ofReal s = dimH E := ENNReal.ofReal_toReal (Real.dimH_ne_top E)
  have hs₀ : 0 ≤ s := ENNReal.toReal_nonneg
  have htarget : ENNReal.ofReal (min s 1) = min (dimH E) 1 := by
    rw [ENNReal.ofReal_min, hs, ENNReal.ofReal_one]
  filter_upwards [projectionDirection_good_ae n B] with e he
  let p := fun z : EuclideanSpace ℝ (Fin (2+n)) => inner ℝ e z
  change dimH (p '' E) = _
  apply le_antisymm (lutzStullProjection_dimH_le e he.1 E)
  apply projection_dimH_ge_of_oracles realPresentation E p
  intro A
  obtain ⟨T, _,hAT,heT,hpermT⟩ := projectionDirection_upperCone (∅ : Set ℕ) A e
  let O := oracleJoin B T
  have hBO : charOracle B ≤ᵀ charOracle O := oracle_joins B T
  have hTO : charOracle T ≤ᵀ charOracle O := oracle_joins_right B T
  have hAO : charOracle A ≤ᵀ charOracle O := hAT.trans hTO
  let S := ⨆ z ∈ E, (staticPointDimensions realPresentation A (p z)).1
  change min (dimH E) 1 ≤ S
  by_contra! hbad
  rw [← htarget] at hbad
  have hSfinite : S ≠ ⊤ := ne_top_of_lt hbad
  have hS' : S.toReal < min s 1 := by
    have hh := (ENNReal.toReal_lt_toReal hSfinite ENNReal.ofReal_ne_top).2 hbad
    rwa [ENNReal.toReal_ofReal (le_min hs₀ (by norm_num))] at hh
  obtain ⟨η, hηS, hηm⟩ := exists_between hS'
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans hηS.le
  have hηs : η < s := hηm.trans_le (min_le_left _ _)
  have hη1 : η < 1 := hηm.trans_le (min_le_right _ _)
  let loss := (1-η)/2
  have hloss : 0 < loss := by dsimp [loss]; linarith
  have hloss1 : loss < 1 := by dsimp [loss]; linarith
  have hgap : 0 < 1-loss-η := by dsimp [loss]; linarith
  let M := 1 + ((2+n : ℕ) : ℝ) / (1-loss-η)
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
  obtain ⟨z,hz,hzdim,hNI⟩ := hw T ε hε
  have hzO : ENNReal.ofReal η < (staticPointDimensions P O z).1 := by
    by_contra! heq
    have hh : dimH E ≤ ENNReal.ofReal η + ENNReal.ofReal ε :=
      hzdim.trans (add_le_add_left heq _)
    rw [← ENNReal.ofReal_add hη hε.le] at hh
    rw [← hs] at hh
    exact (not_lt_of_ge hh) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hη hε.le)).2 hεs)
  have hzB := optimalProjection_sourceRate_of_oracle P B O hBO z hzO
  obtain ⟨D,hD,hSlope⟩ := he.2.2 loss hloss hloss1
  obtain ⟨H,N,_,hH⟩ := lutzStull_projection_precision_lower B O hBO e z
    he.1 he.2.1 (heT.trans hTO) (fun π => (hpermT π).trans hTO)
    η loss D hη hloss.le hgap hD hzB hSlope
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

/-- Stull's optimal-oracle Marstrand theorem (STACS 2022, Theorem 22),
in all Euclidean dimensions at least two. -/
theorem stullProjection_dimH_ae_of_optimalHausdorffOracle (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n)))) (B : Set ℕ)
    (hB : OptimalHausdorffOracle (euclideanPresentation (2+n)) E B) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  projectionDimH_ae_of_optimalWitness n E B hB.2

/-- The optimal-oracle projection equality also holds for the vector
orthogonal projection onto the line spanned by the direction. -/
theorem stullVectorProjection_dimH_ae_of_optimalHausdorffOracle (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n)))) (B : Set ℕ)
    (hB : OptimalHausdorffOracle (euclideanPresentation (2+n)) E B) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z • e) '' E) = min (dimH E) 1 := by
  filter_upwards [stullProjection_dimH_ae_of_optimalHausdorffOracle n E B hB,
    projectionDirection_good_ae n B] with e h he
  exact (lutzStullProjection_dimH_vector e he.1 E).trans h

end Kolmogorov.PointToSet
