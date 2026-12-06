/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-! Optimal Hausdorff oracles in the sense of Stull, arXiv:2101.11152. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

/-- A Hausdorff-achieving oracle is optimal if every auxiliary oracle
admits a near-maximal point retaining its precision complexity up to an
arbitrarily small linear loss on a tail. Stull, Definition 3. -/
def OptimalHausdorffOracle {X : Type*} [MetricSpace X]
    (P : Presentation X) (E : Set X) (A : Set ℕ) : Prop :=
  (⨆ x ∈ E, (staticPointDimensions P A x).1) = dimH E ∧
  ∀ (B : Set ℕ) (ε : ℝ), 0 < ε → ∃ x ∈ E,
    dimH E ≤ (staticPointDimensions P (oracleJoin A B) x).1 + ENNReal.ofReal ε ∧
    ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) + ε * (r : ℝ)

/-- When Hausdorff and packing dimension agree and are finite, joining
an achieving oracle for each gives an optimal Hausdorff oracle.
The nonempty hypothesis is needed for the literal witness clause in
Stull's definition, also at dimension zero. Stull, Lemma 17. -/
theorem optimalHausdorffOracle_join_of_dimH_eq_packing
    {X : Type*} [MetricSpace X] (P : Presentation X) (E : Set X)
    (hne : E.Nonempty) (hfin : dimH E ≠ ⊤) (heq : dimH E = metricPackingDimension E)
    (A B : Set ℕ)
    (hA : (⨆ x ∈ E, (staticPointDimensions P A x).1) ≤ dimH E)
    (hB : (⨆ x ∈ E, (staticPointDimensions P B x).2) ≤ metricPackingDimension E) :
    OptimalHausdorffOracle P E (oracleJoin A B) := by
  let J := oracleJoin A B
  change OptimalHausdorffOracle P E J
  refine ⟨le_antisymm
    (hausdorffAchievingOracle_stable P E A J hA (oracle_joins A B))
    (hausdorffLeSupPointDimension P E J), ?_⟩
  intro C ε hε
  let O := oracleJoin J C
  let d := (dimH E).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
  have hPack (x : X) (hx : x ∈ E) :
      (staticPointDimensions P J x).2 ≤ dimH E := by
    rw [heq]
    exact (le_iSup_of_le x (le_iSup_of_le (f := fun _ : x ∈ E =>
      (staticPointDimensions P J x).2) hx le_rfl)).trans
      (packingAchievingOracle_stable P E B J hB (oracle_joins_right A B))
  have hUpper (x : X) (hx : x ∈ E) :
      (staticPointDimensions P J x).2 < ENNReal.ofReal (d + ε/3) :=
    (hPack x hx).trans_lt (by
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  by_cases hc : d ≤ ε/3
  · obtain ⟨x,hx⟩ := hne
    refine ⟨x,hx,?_,?_⟩
    · rw [← hd]
      exact (ENNReal.ofReal_le_ofReal (by linarith : d ≤ ε)).trans
        (le_add_left le_rfl)
    · filter_upwards [precisionDyadic_eventually_le_of_upperDimension_lt P J x (hUpper x hx)]
        with r hr
      have hn : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      have hp : (d + ε/3) * (r : ℝ) ≤ ε * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn
      exact (hr.trans hp).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · have ha : 0 ≤ d - ε/3 := by linarith
    have hh : ENNReal.ofReal (d - ε/3) <
        ⨆ x ∈ E, (staticPointDimensions P O x).1 :=
      lt_of_lt_of_le (by
        rw [← hd]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
        (hausdorffLeSupPointDimension P E O)
    obtain ⟨x,hx'⟩ := lt_iSup_iff.mp hh
    obtain ⟨hx,hx'⟩ := lt_iSup_iff.mp hx'
    refine ⟨x,hx,?_,?_⟩
    · calc
        dimH E = ENNReal.ofReal (d - ε/3) + ENNReal.ofReal (ε/3) := by
          rw [← ENNReal.ofReal_add ha (by positivity), ← hd]
          congr 1
          ring
        _ ≤ (staticPointDimensions P O x).1 + ENNReal.ofReal ε :=
          add_le_add hx'.le (ENNReal.ofReal_le_ofReal (by linarith))
    · filter_upwards [precisionDyadic_noninterference_eventually P J O x hx' (hUpper x hx)]
        with r hr
      have hm : ((d + ε/3) - (d - ε/3)) * (r : ℝ) ≤ ε * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith


/-- A nonempty finite-dimensional set with equal Hausdorff and packing
dimensions admits an optimal Hausdorff oracle. Stull, Lemma 17. -/
theorem exists_optimalHausdorffOracle_of_dimH_eq_packing
    {X : Type*} [MetricSpace X] (P : Presentation X) (E : Set X)
    (hne : E.Nonempty) (hfin : dimH E ≠ ⊤)
    (heq : dimH E = metricPackingDimension E) :
    ∃ A, OptimalHausdorffOracle P E A := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle P E
  obtain ⟨B, hB⟩ := packingAchievingOracle P E
  exact ⟨oracleJoin A B,
    optimalHausdorffOracle_join_of_dimH_eq_packing P E hne hfin heq A B hA hB⟩


/-- In Euclidean dimension n the ambient Hausdorff bound supplies the
finiteness needed in Stull's equal-dimensions existence theorem. -/
theorem exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (heq : dimH E = metricPackingDimension E) :
    ∃ A, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  have hdim : dimH E ≤ (n : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    simpa only [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] using h
  exact exists_optimalHausdorffOracle_of_dimH_eq_packing (euclideanPresentation n)
    E hne (ne_top_of_le_ne_top (by simp) hdim) heq

/-- The empty set has no optimal Hausdorff oracle under the literal
definition: its witness clause still asks for a point of the set. -/
theorem not_optimalHausdorffOracle_empty {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) :
    ¬ OptimalHausdorffOracle P ∅ A := by
  intro h
  obtain ⟨x, hx, _⟩ := h.2 ∅ 1 zero_lt_one
  exact hx

end Kolmogorov.PointToSet
