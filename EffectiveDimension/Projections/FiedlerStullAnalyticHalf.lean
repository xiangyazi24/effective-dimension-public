/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Projections.FiedlerStullHalfSparse
import EffectiveDimension.Projections.AnalyticOptimalHausdorffOracle

/-!
# Half-dimensional projections of analytic planar sets

Fiedler--Stull, Theorem 26 (Theorem 5 of the introduction). A single
set of unit directions of lower box dimension zero contains, for every
analytic planar set `E`, a direction whose projection has Hausdorff
dimension at least `dimH E / 2`.

The base oracle is chosen from a countable mixture of Frostman cores of
`E`, so that every core retains its point information up to a
logarithmic loss against every later oracle. The direction is chosen
for that base oracle, and only afterwards is the test oracle for the
projection introduced.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal Computability

noncomputable section

/-- One base-extending oracle retains the point information of each
measure of a countable family up to logarithmic loss, almost everywhere
for that measure and for every auxiliary oracle. -/
theorem fiedlerStull_mixtureRetention
    {ι : Type*} [Encodable ι] (ν : ι → Measure PlanePoint)
    (hfinite : ∀ i, ν i Set.univ ≠ ⊤) (hpos : ∀ i, ν i Set.univ ≠ 0)
    (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ (J : Set ℕ) (i : ι), ∀ᵐ y ∂ν i, ∃ c : ℝ, 0 ≤ c ∧ ∃ R : ℕ,
        ∀ r : ℕ, R ≤ r →
          (precisionComplexityNat (euclideanPresentation 2) B y
            (dyadicRadius r) : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2)
              (oracleJoin B J) y (dyadicRadius r) : ℝ) +
              c * Real.logb 2 ((r : ℝ) + 2) + c := by
  let w (i : ι) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ (Encodable.encode i + 1)
  let coeff (i : ι) : ℝ≥0∞ := w i * (ν i Set.univ)⁻¹
  let μ : Measure PlanePoint := Measure.sum (fun i => coeff i • ν i)
  have hw : (∑' i, w i) ≤ 1 := by
    calc
      _ ≤ ∑' n : ℕ, (2:ℝ≥0∞)⁻¹ ^ (n + 1) :=
        ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective _
      _ = 1 := by
        simp only [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hμ : μ Set.univ ≤ 1 := by
    change Measure.sum (fun i => coeff i • ν i) Set.univ ≤ 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine le_trans (le_of_eq ?_) hw
    congr 1
    funext i
    simp only [Measure.smul_apply, smul_eq_mul, coeff, mul_assoc]
    rw [ENNReal.inv_mul_cancel (hpos i) (hfinite i), mul_one]
  obtain ⟨B,hAB,hB⟩ := euclideanProbabilityMeasure_precisionRetention 2 μ hμ A
  refine ⟨B,hAB,fun J i => ?_⟩
  have hc (i : ι) : coeff i ≠ 0 :=
    mul_ne_zero (by simp [w]) (ENNReal.inv_ne_zero.mpr (hfinite i))
  have hdom : ν i ≪ μ :=
    (Measure.AbsolutelyContinuous.rfl.smul_right (hc i)).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_sum (fun j => coeff j • ν j) i))
  exact hdom.ae_le (hB J)

/-- A direction family with the zero-density information profile
contains, for every analytic planar set, a direction whose projection
has at least half the Hausdorff dimension of the set.
Fiedler--Stull, Theorem 26, conditional only on the direction family. -/
theorem fiedlerStull_analyticHalfProjection_of_profile
    (D : Set PlanePoint)
    (hD : FiedlerStullProfileFamily D 1
      fiedlerStullSparsePrecision fiedlerStullSparseEnd)
    (E : Set PlanePoint) (hE : AnalyticSet E) :
    ∃ e ∈ D, ‖e‖ = 1 ∧ dimH E / 2 ≤ dimH (projectionImage e E) := by
  classical
  by_cases hz : dimH E = 0
  · obtain ⟨e,he,hu,_⟩ := hD ∅
    exact ⟨e,he,hu,by rw [hz]; simp⟩
  have hdim : dimH E ≤ (2 : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hfin : dimH E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hdim
  let d := (dimH E).toReal
  have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
  have hd0 : 0 < d := by
    rcases (ENNReal.toReal_nonneg (a := dimH E)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hz
      rw [← hd]
      change ENNReal.ofReal (dimH E).toReal = 0
      rw [← h]
      simp
  have hcores := analyticPlanar_hasCofinalPointDimensionMeasures E hE
  let T := {t : ℚ // 0 < (t:ℝ) ∧ ENNReal.ofReal (t:ℝ) < dimH E}
  have hs (q : T) : ∃ μ : Measure PlanePoint, IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      μ Eᶜ = 0 ∧ ∀ J : Set ℕ, ∀ᵐ y ∂μ,
        ENNReal.ofReal (q.1 : ℝ) ≤
          (staticPointDimensions (euclideanPresentation 2) J y).1 :=
    hcores q.1 q.2.1 q.2.2
  choose μ hμfin hμ0 hμsupp hμdim using hs
  have hνfin : ∀ q : T, μ q Set.univ ≠ ⊤ := by
    intro q
    let _ : IsFiniteMeasure (μ q) := hμfin q
    exact (measure_lt_top (μ q) Set.univ).ne
  have hνpos : ∀ q : T, μ q Set.univ ≠ 0 := fun q h =>
    hμ0 q (Measure.measure_univ_eq_zero.mp h)
  obtain ⟨B,-,hB⟩ := fiedlerStull_mixtureRetention μ hνfin hνpos (∅ : Set ℕ)
  obtain ⟨e,he,hunit,hprof⟩ := hD B
  refine ⟨e,he,hunit,?_⟩
  obtain ⟨B',hB'⟩ := hausdorffAchievingOracle realPresentation (projectionImage e E)
  let J := oracleJoin B' (pointOracle e)
  let O := oracleJoin B J
  have hBO : charOracle B ≤ᵀ charOracle O := oracle_joins B J
  have hB'O : charOracle B' ≤ᵀ charOracle O :=
    (oracle_joins B' (pointOracle e)).trans (oracle_joins_right B J)
  have heO : charOracle (pointOracle e) ≤ᵀ charOracle O :=
    (oracle_joins_right B' (pointOracle e)).trans (oracle_joins_right B J)
  have hstable := hausdorffAchievingOracle_stable realPresentation
    (projectionImage e E) B' O hB' hB'O
  have key : ∀ q : T, ENNReal.ofReal ((q.1 : ℝ) / 2) ≤
      dimH (projectionImage e E) := by
    intro q
    have hmem : ∀ᵐ y ∂μ q, y ∈ E := ae_iff.mpr (hμsupp q)
    have hev := (hmem.and (hμdim q B)).and (hB J q)
    let _ : NeZero (μ q) := ⟨hμ0 q⟩
    obtain ⟨y,⟨hyE,hyD⟩,c,hc,R,hR⟩ := hev.exists
    have hRet : ∀ᶠ r : ℕ in atTop,
        finiteFibrePointCost B y r - c * finiteFibreAllowance r ≤
          finiteFibrePointCost O y r := by
      filter_upwards [eventually_ge_atTop R] with r hr
      have h := hR r hr
      unfold finiteFibreAllowance finiteConditionedLog finiteFibrePointCost
      linarith only [h]
    have hP := fiedlerStullPropositionTwentyFive B O hBO y e hunit heO
      (q.1 : ℝ) c hc hyD hRet hprof
    have hmemP : projectionScalar e y ∈ projectionImage e E := ⟨y,hyE,rfl⟩
    exact hP.trans
      ((le_iSup₂ (f := fun z _ => (staticPointDimensions realPresentation O z).1)
        (projectionScalar e y) hmemP).trans hstable)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hdiv : dimH E / 2 = ENNReal.ofReal (d / 2) := by
    rw [← hd, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hdiv] at hlt
  have htfin : dimH (projectionImage e E) ≠ ⊤ := ne_top_of_lt hlt
  have ht : (dimH (projectionImage e E)).toReal < d / 2 := by
    have h := (ENNReal.toReal_lt_toReal htfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have ht0 : 0 ≤ (dimH (projectionImage e E)).toReal := ENNReal.toReal_nonneg
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn
    (show 2 * (dimH (projectionImage e E)).toReal < d by linarith)
  have hqpos : 0 < (q : ℝ) := by linarith
  let i : T := ⟨q,hqpos,by
    rw [← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hqpos.le).2 hq2⟩
  have h := key i
  have h2 : (q : ℝ) / 2 ≤ (dimH (projectionImage e E)).toReal := by
    have h' := ENNReal.toReal_mono htfin h
    rwa [ENNReal.toReal_ofReal (by positivity)] at h'
  linarith

/-- Theorem 26: some set of unit directions of lower box dimension zero
is Bourgain universal for all analytic planar sets. -/
theorem fiedlerStullTheoremTwentySix :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionZero D ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ E : Set PlanePoint, AnalyticSet E →
        ∃ e ∈ D, dimH E / 2 ≤ dimH (projectionImage e E) := by
  obtain ⟨D,hbox,hunit,hprofile⟩ := exists_fiedlerStull_zeroBlockDirections
  refine ⟨D,hbox,hunit,?_⟩
  intro E hE
  obtain ⟨e,he,_,h⟩ := fiedlerStull_analyticHalfProjection_of_profile D hprofile E hE
  exact ⟨e,he,h⟩

end

end Kolmogorov.PointToSet
