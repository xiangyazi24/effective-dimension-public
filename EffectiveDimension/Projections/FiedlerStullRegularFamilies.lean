/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullRegularSparse
import EffectiveDimension.Projections.FiedlerStullUniversal
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-!
# Regular source sets and sparse direction families

Fiedler--Stull, Universal Sets for Projections, Theorem 24 and
Proposition 4. For an AD-regular source, the logarithmic corridor
and its retention after joining an auxiliary oracle select a
point for every projection test oracle. The direction is chosen
before the test oracle.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability RealInnerProductSpace

noncomputable section

/-- An AD-regular set has Hausdorff dimension at most its regularity
exponent. Fiedler--Stull, Section 5.2, equation (18). -/
theorem fiedlerStull_adRegular_dimH_le {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hE : IsADRegular E α C) : dimH E ≤ ENNReal.ofReal α := by
  obtain ⟨A,hA⟩ := exists_adRegularUpperOracle_euclidean n E α C hE
  apply (hausdorffLeSupPointDimension (euclideanPresentation n) E A).trans
  refine iSup₂_le fun x hx => ?_
  obtain ⟨D,hD,hupper⟩ := hA x hx
  by_contra! h
  obtain ⟨β,_,hαβ,hβ⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hαβ' : α < β := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hE.2.1).mp hαβ
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation n) A x hβ
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (projectionScale_log_error_eventually D D (show 0 < (β-α)/2 by linarith))
  let r := max N M+1
  have hNr : N ≤ r := (le_max_left _ _).trans (Nat.le_succ _)
  have hMr : M ≤ r := (le_max_right _ _).trans (Nat.le_succ _)
  have hpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
  have hgap := mul_pos (sub_pos.mpr hαβ') hpos
  nlinarith only [hN r hNr,hM r hMr,hupper r,hgap]

/-- Positive-diameter AD-regular sets have dimension equal to the
regularity exponent, including in unbounded Euclidean space.
Fiedler--Stull, Section 5.2. -/
theorem fiedlerStull_adRegular_dimH {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hE : IsADRegular E α C) (hd : 0 < Metric.ediam E) :
    dimH E = ENNReal.ofReal α := by
  apply le_antisymm (fiedlerStull_adRegular_dimH_le E α C hE)
  obtain ⟨A,_,hWitness⟩ := exists_adRegularOracle_join_witness_euclidean n E α C hE
    (adRegularMeasure_ne_zero_of_positive_ediam E α C hE hd)
  obtain ⟨B,hB⟩ := hausdorffAchievingOracle (euclideanPresentation n) E
  obtain ⟨x,hx,_D₁,_D₂,_hx₁,_hx₂,hLower,_hUpper,_hRet⟩ := hWitness B
  have hJ : (⨆ z ∈ E, (staticPointDimensions (euclideanPresentation n)
      (oracleJoin A B) z).1) ≤ dimH E :=
    hausdorffAchievingOracle_stable (euclideanPresentation n) E B (oracleJoin A B)
      hB (oracle_joins_right A B)
  rw [← hLower]
  exact (le_iSup₂ (f := fun z _ => (staticPointDimensions (euclideanPresentation n)
    (oracleJoin A B) z).1) x hx).trans hJ

/-- A direction family realizes an ordinary sparse-information profile
at every oracle. Fiedler--Stull, the existence clause in Lemmas 18--19. -/
def FiedlerStullProfileFamily (D : Set PlanePoint) (s : ℝ)
    (a b : ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ, ∃ e ∈ D, ‖e‖ = 1 ∧
    FiedlerStullSparseDirectionProfile A e s a b

private theorem regularProjection_dimH_le_one (E : Set ℝ) : dimH E ≤ 1 := by
  have h := dimH_mono (Set.subset_univ E)
  simpa only [Real.dimH_univ] using h

private theorem regularProjection_dimH_zero_of_ediam
    (E : Set PlanePoint) (h : Metric.ediam E = 0) : dimH E = 0 := by
  apply le_antisymm _ bot_le
  rcases Set.eq_empty_or_nonempty E with he | ⟨x,hx⟩
  · simp [he]
  · have hsub := Metric.ediam_eq_zero_iff.mp h
    have hE : E ⊆ {x} := by
      intro y hy
      exact Set.mem_singleton_iff.mpr (hsub hy hx)
    exact (dimH_mono hE).trans_eq (Set.finite_singleton x).dimH_zero

/-- A family realizing the sparse information profile is universal
for AD-regular sets up to its retained slope. The direction is
chosen independently of the projection test oracle.
Fiedler--Stull, Theorem 24 and Proposition 4(i). -/
theorem fiedlerStull_regularProjectionFamily
    (D : Set PlanePoint) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (a b : ℕ → ℕ) (ha : StrictMono a)
    (hb : ∀ n, b n ≤ a n^2)
    (hFamily : FiedlerStullProfileFamily D s a b)
    (E : Set PlanePoint) (α C : ℝ) (hE : IsADRegular E α C) :
    ∃ e ∈ D, ‖e‖ = 1 ∧
      min (dimH E) (ENNReal.ofReal s) ≤ dimH (projectionImage e E) := by
  by_cases hd : Metric.ediam E = 0
  · obtain ⟨e,he,hunit,_⟩ := hFamily ∅
    refine ⟨e,he,hunit,?_⟩
    rw [regularProjection_dimH_zero_of_ediam E hd,
      min_eq_left (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s)]
    exact zero_le
  have hdpos : 0 < Metric.ediam E := pos_iff_ne_zero.mpr hd
  have hdim := fiedlerStull_adRegular_dimH E α C hE hdpos
  by_cases hα : 0 < α
  · obtain ⟨A,_,hWitness⟩ := exists_adRegularOracle_join_witness_euclidean 2 E α C hE
      (adRegularMeasure_ne_zero_of_positive_ediam E α C hE hdpos)
    obtain ⟨e,he,hunit,hprof⟩ := hFamily A
    refine ⟨e,he,hunit,?_⟩
    obtain ⟨B,hB⟩ := hausdorffAchievingOracle realPresentation (projectionImage e E)
    let J := oracleJoin B (pointOracle e)
    let O := oracleJoin A J
    have hAO : charOracle A ≤ᵀ charOracle O := oracle_joins A J
    have hBO : charOracle B ≤ᵀ charOracle O :=
      (oracle_joins B (pointOracle e)).trans (oracle_joins_right A J)
    have heO : charOracle (pointOracle e) ≤ᵀ charOracle O :=
      (oracle_joins_right B (pointOracle e)).trans (oracle_joins_right A J)
    obtain ⟨x,hx,D₁,D₂,hReg,hRegO,_hL,_hU,hRetention⟩ := hWitness J
    have hR : 0 ≤ D₁+D₂ := add_nonneg hReg.1 hRegO.1
    have hRet : ∀ r : ℕ, finiteFibrePointCost A x r-
        (D₁+D₂)*finiteFibreAllowance r ≤ finiteFibrePointCost O x r := by
      intro r
      have h := hRetention r
      change finiteFibrePointCost A x r ≤ finiteFibrePointCost O x r+
        (D₁+D₂)*finiteConditionedLog r+(D₁+D₂) at h
      unfold finiteFibreAllowance
      linarith only [h]
    have hProj := fiedlerStull_regularSparseProjection A O hAO x e hunit heO
      α D₁ (D₁+D₂) s hReg hα hR hs hs1 hRet a b ha hb hprof
    have hBO' := hausdorffAchievingOracle_stable realPresentation
      (projectionImage e E) B O hB hBO
    have hmem : projectionScalar e x ∈ projectionImage e E := ⟨x,hx,rfl⟩
    have hbound := hProj.trans
      ((le_iSup₂ (f := fun y _ => (staticPointDimensions realPresentation O y).1)
        (projectionScalar e x) hmem).trans hBO')
    rw [hdim]
    by_cases hαs : α ≤ s
    · rw [min_eq_left (ENNReal.ofReal_le_ofReal hαs)]
      rwa [min_eq_left hαs] at hbound
    · have hsα := le_of_not_ge hαs
      rw [min_eq_right (ENNReal.ofReal_le_ofReal hsα)]
      rwa [min_eq_right hsα] at hbound
  · have hα0 : α = 0 := le_antisymm (le_of_not_gt hα) hE.2.1
    obtain ⟨e,he,hunit,_⟩ := hFamily ∅
    refine ⟨e,he,hunit,?_⟩
    rw [hdim,hα0,ENNReal.ofReal_zero,
      min_eq_left (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s)]
    exact zero_le

/-- A family realizing the zero-density profile has the maximal
Hausdorff projection dimension on every AD-regular planar set.
Fiedler--Stull, Theorem 24. The geometric existence and lower box
dimension of the direction family are separate from this assertion. -/
theorem fiedlerStullTheoremTwentyFour_of_profile
    (D : Set PlanePoint)
    (hD : FiedlerStullProfileFamily D 1
      fiedlerStullSparsePrecision fiedlerStullSparseEnd)
    (E : Set PlanePoint) (α C : ℝ) (hE : IsADRegular E α C) :
    ∃ e ∈ D, ‖e‖ = 1 ∧
      dimH (projectionImage e E) = min (dimH E) 1 := by
  obtain ⟨e,he,hunit,hlo⟩ := fiedlerStull_regularProjectionFamily D 1
    zero_lt_one le_rfl fiedlerStullSparsePrecision fiedlerStullSparseEnd
    fiedlerStullSparsePrecision_strictMono
    fiedlerStullSparseEnd_le_square hD E α C hE
  refine ⟨e,he,hunit,le_antisymm ?_ ?_⟩
  · exact le_min (projection_dimH_le e E hunit)
      (regularProjection_dimH_le_one (projectionImage e E))
  · simpa only [ENNReal.ofReal_one] using hlo

/-- For restricted AD-regular sources of dimension at most s,
a sparse-profile family of retained slope s has maximal projections.
Fiedler--Stull, Proposition 4(i), universality assertion. -/
theorem fiedlerStull_restrictedADUniversal
    (D : Set PlanePoint) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (a b : ℕ → ℕ) (ha : StrictMono a)
    (hb : ∀ n, b n ≤ a n^2)
    (hD : FiedlerStullProfileFamily D s a b)
    (E : Set PlanePoint) (α C : ℝ) (hE : IsADRegular E α C)
    (hdim : dimH E ≤ ENNReal.ofReal s) :
    ∃ e ∈ D, ‖e‖ = 1 ∧ dimH (projectionImage e E) = dimH E := by
  obtain ⟨e,he,hunit,hlo⟩ := fiedlerStull_regularProjectionFamily
    D s hs hs1 a b ha hb hD E α C hE
  rw [min_eq_left hdim] at hlo
  exact ⟨e,he,hunit,le_antisymm (projection_dimH_le e E hunit) hlo⟩

/-- The unrestricted positive epsilon quantifier in Proposition 6
is impossible: dimension three cannot occur for any planar
direction set. Fiedler--Stull, Proposition 6. -/
theorem fiedlerStullPropositionSix_dimension_obstruction :
    ¬ ∃ D : Set PlanePoint, dimH D = (3 : ℝ≥0∞) := by
  rintro ⟨D,hD⟩
  have h := dimH_mono (Set.subset_univ D)
  have hdim : dimH (Set.univ : Set PlanePoint) = (2 : ℝ≥0∞) := by
    rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin]
    norm_num
  rw [hD,hdim] at h
  norm_num at h

end

end Kolmogorov.PointToSet
