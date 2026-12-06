/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetNonoptimal
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith

/-!
# Optimal Hausdorff oracles under the one-coordinate isometry

The rational real presentation and the one-coordinate Euclidean
presentation assign the same effective dimensions to corresponding
points. Their dyadic precision complexities differ by bounded
amounts, which disappear in the eventually linear retention
condition of an optimal Hausdorff oracle.

This transfers the real-line construction to the one-dimensional
Euclidean factor used in Stull's product theorem.

References: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Definition 3, Lemma 18, and Theorem 22; Lutz–Lutz (2018), Section 4.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability

private theorem euclideanOne_isometry : Isometry euclideanOne := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- Hausdorff dimension is preserved by the one-coordinate isometric
identification of the real line. Stull, Theorem 22. -/
theorem euclideanOne_dimH_image (E : Set ℝ) :
    dimH (euclideanOne '' E) = dimH E :=
  euclideanOne_isometry.dimH_image E

private theorem euclideanOne_sup_lower_pointDimensions
    (E : Set ℝ) (A : Set ℕ) :
    (⨆ y ∈ euclideanOne '' E,
      (staticPointDimensions (euclideanPresentation 1) A y).1) =
    (⨆ x ∈ E, (staticPointDimensions realPresentation A x).1) := by
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    rw [staticPointDimensions_real_euclideanOne]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · refine iSup_le fun x => iSup_le fun hx => ?_
    calc
      (staticPointDimensions realPresentation A x).1 =
          (staticPointDimensions (euclideanPresentation 1)
            A (euclideanOne x)).1 := by
          rw [staticPointDimensions_real_euclideanOne]
      _ ≤ (⨆ y ∈ euclideanOne '' E,
            (staticPointDimensions (euclideanPresentation 1) A y).1) :=
        le_iSup_of_le (euclideanOne x)
          (le_iSup_of_le
            (show euclideanOne x ∈ euclideanOne '' E from ⟨x, hx, rfl⟩)
            le_rfl)

private theorem precision_retention_of_bounded_translation
    {q p v w : ℕ → ℝ}
    (c d ε : ℝ) (hε : 0 < ε)
    (hqp : ∀ r, q r ≤ p r + c)
    (hvw : ∀ r, v r ≤ w r + d)
    (hret : ∀ᶠ r : ℕ in atTop,
      p r ≤ v r + (ε / 2) * (r : ℝ)) :
    ∀ᶠ r : ℕ in atTop,
      q r ≤ w r + ε * (r : ℝ) := by
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c + d) / (ε / 2))
  filter_upwards [hret, eventually_ge_atTop N] with r hr hNr
  have hNrReal : (N : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hNr
  have hproduct : c + d < (N : ℝ) * (ε / 2) :=
    (div_lt_iff₀ hhalf).mp hN
  have hscale :
      (ε / 2) * (N : ℝ) ≤ (ε / 2) * (r : ℝ) :=
    mul_le_mul_of_nonneg_left hNrReal hhalf.le
  have hcost : c + d ≤ (ε / 2) * (r : ℝ) := by
    nlinarith only [hproduct, hscale]
  linarith only [hqp r, hvw r, hr, hcost]

/-- Optimal Hausdorff oracles for a real set are exactly optimal
Hausdorff oracles for its one-coordinate Euclidean image. The
additive discrepancy between the two rational presentations is
absorbed using half of the requested eventual linear tolerance.
Stull, Definition 3, Lemma 18, and Theorem 22. -/
theorem optimalHausdorffOracle_real_iff_euclideanOne
    (E : Set ℝ) (A : Set ℕ) :
    OptimalHausdorffOracle realPresentation E A ↔
      OptimalHausdorffOracle (euclideanPresentation 1)
        (euclideanOne '' E) A := by
  constructor
  · rintro ⟨hDimension, hWitness⟩
    constructor
    · calc
        (⨆ y ∈ euclideanOne '' E,
          (staticPointDimensions (euclideanPresentation 1) A y).1) =
            (⨆ x ∈ E,
              (staticPointDimensions realPresentation A x).1) :=
          euclideanOne_sup_lower_pointDimensions E A
        _ = dimH E := hDimension
        _ = dimH (euclideanOne '' E) := (euclideanOne_dimH_image E).symm
    · intro B ε hε
      obtain ⟨x, hx, hdim, hret⟩ :=
        hWitness B (ε / 2) (by linarith)
      refine ⟨euclideanOne x, ⟨x, hx, rfl⟩, ?_, ?_⟩
      · calc
          dimH (euclideanOne '' E) = dimH E :=
            euclideanOne_dimH_image E
          _ ≤ (staticPointDimensions realPresentation
                (oracleJoin A B) x).1 + ENNReal.ofReal (ε / 2) := hdim
          _ ≤ (staticPointDimensions (euclideanPresentation 1)
                (oracleJoin A B) (euclideanOne x)).1 +
                ENNReal.ofReal ε := by
            rw [staticPointDimensions_real_euclideanOne]
            exact add_le_add le_rfl
              (ENNReal.ofReal_le_ofReal
                (by linarith : ε / 2 ≤ ε))
      · obtain ⟨cA, hcA⟩ :=
          precisionComplexityNat_real_euclideanOne_equiv A
        obtain ⟨cJ, hcJ⟩ :=
          precisionComplexityNat_real_euclideanOne_equiv (oracleJoin A B)
        have hleft : ∀ r : ℕ,
            (precisionComplexityNat (euclideanPresentation 1) A
              (euclideanOne x) (dyadicRadius r) : ℝ) ≤
              (precisionComplexityNat realPresentation A x
                (dyadicRadius r) : ℝ) + (cA : ℝ) := by
          intro r
          exact_mod_cast (hcA x r).2
        have hright : ∀ r : ℕ,
            (precisionComplexityNat realPresentation (oracleJoin A B)
              x (dyadicRadius r) : ℝ) ≤
              (precisionComplexityNat (euclideanPresentation 1)
                (oracleJoin A B) (euclideanOne x)
                (dyadicRadius r) : ℝ) + (cJ : ℝ) := by
          intro r
          exact_mod_cast (hcJ x r).1
        exact precision_retention_of_bounded_translation
          (cA : ℝ) (cJ : ℝ) ε hε hleft hright hret
  · rintro ⟨hDimension, hWitness⟩
    constructor
    · calc
        (⨆ x ∈ E,
          (staticPointDimensions realPresentation A x).1) =
            (⨆ y ∈ euclideanOne '' E,
              (staticPointDimensions (euclideanPresentation 1) A y).1) :=
          (euclideanOne_sup_lower_pointDimensions E A).symm
        _ = dimH (euclideanOne '' E) := hDimension
        _ = dimH E := euclideanOne_dimH_image E
    · intro B ε hε
      obtain ⟨y, hy, hdim, hret⟩ :=
        hWitness B (ε / 2) (by linarith)
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, hx, ?_, ?_⟩
      · calc
          dimH E = dimH (euclideanOne '' E) :=
            (euclideanOne_dimH_image E).symm
          _ ≤ (staticPointDimensions (euclideanPresentation 1)
                (oracleJoin A B) (euclideanOne x)).1 +
                ENNReal.ofReal (ε / 2) := hdim
          _ ≤ (staticPointDimensions realPresentation
                (oracleJoin A B) x).1 + ENNReal.ofReal ε := by
            rw [staticPointDimensions_real_euclideanOne]
            exact add_le_add le_rfl
              (ENNReal.ofReal_le_ofReal
                (by linarith : ε / 2 ≤ ε))
      · obtain ⟨cA, hcA⟩ :=
          precisionComplexityNat_real_euclideanOne_equiv A
        obtain ⟨cJ, hcJ⟩ :=
          precisionComplexityNat_real_euclideanOne_equiv (oracleJoin A B)
        have hleft : ∀ r : ℕ,
            (precisionComplexityNat realPresentation A x
              (dyadicRadius r) : ℝ) ≤
              (precisionComplexityNat (euclideanPresentation 1) A
                (euclideanOne x) (dyadicRadius r) : ℝ) + (cA : ℝ) := by
          intro r
          exact_mod_cast (hcA x r).1
        have hright : ∀ r : ℕ,
            (precisionComplexityNat (euclideanPresentation 1)
              (oracleJoin A B) (euclideanOne x)
              (dyadicRadius r) : ℝ) ≤
              (precisionComplexityNat realPresentation (oracleJoin A B)
                x (dyadicRadius r) : ℝ) + (cJ : ℝ) := by
          intro r
          exact_mod_cast (hcJ x r).2
        exact precision_retention_of_bounded_translation
          (cA : ℝ) (cJ : ℝ) ε hε hleft hright hret

/-- Under the continuum hypothesis, a nonempty Stull set of any
prescribed Hausdorff dimension strictly between zero and one has
no optimal Hausdorff oracle in the one-coordinate Euclidean
presentation. Stull, Lemma 18 and Theorem 22. -/
theorem exists_euclideanOne_set_withoutOptimalOracle_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    (s : ℝ) (hs : 0 < s) (hsone : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      E.Nonempty ∧ dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation 1) E A := by
  obtain ⟨F, hF, _hBounded, hdim, hNonoptimal⟩ :=
    exists_stullSet_withoutOptimalOracle_of_CH CH s hs hsone
  refine ⟨euclideanOne '' F, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hF
    exact ⟨euclideanOne x, ⟨x, hx, rfl⟩⟩
  · calc
      dimH (euclideanOne '' F) = dimH F := euclideanOne_dimH_image F
      _ = ENNReal.ofReal s := hdim
  · intro A hOptimal
    exact hNonoptimal A
      ((optimalHausdorffOracle_real_iff_euclideanOne F A).mpr hOptimal)

end Kolmogorov.PointToSet
