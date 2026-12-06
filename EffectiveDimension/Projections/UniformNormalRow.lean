/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.NormalRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Direction-uniform normal information on planar projection fibres

The finite-advice normal-information inequality of Lutz–Stull
(2018), MFCS Lemma 9, is formulated with one coefficient chosen
before the unit normal and all advice, precision, and fibre points.
Its four constituent comparisons are the conditional reconstruction,
condition transfer, lower two-scale symmetry, and nearby coarse
complexity comparisons.

The lower two-scale symmetry comparison is independently available
on a coordinate shell from Lutz–Stull (2020), Lemma 2.6(ii). For
competitors in the indicated dyadic annulus, a shell can be selected
from the fixed base point alone, without using the normal direction.

The reconstruction, transfer, and nearby comparisons remain explicit
premises of the four-row statement; no pointwise existential
coefficient is exchanged with a universal direction quantifier.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability Topology

noncomputable section

/-- A single finite-advice normal-information coefficient for every
unit planar normal, every finite condition, and every competitor on
its projection fibre. Lutz–Stull (2018), MFCS Lemma 9. -/
def PlanarNormalInformationRowUniform
    (B : Set ℕ) (z : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ e : PlanePoint, ‖e‖ = 1 →
      ∀ (σ : BitString) (r k : ℕ),
        1 ≤ k → k + 3 ≤ r →
        ∀ w : PlanePoint,
          projectionScalar e w = projectionScalar e z →
          dyadicRadius k ≤ dist z w →
          dist z w < dyadicRadius (k - 1) →
          (advisedPrecisionComplexityNat 2 B z k σ : ℝ) +
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B e z (r - k) r σ : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (advisedPrecisionComplexityNat 2 B w r σ : ℝ)

/-- Four direction-uniform conditional comparisons: normal recovery
from a fine centre (P1), coarse-condition transfer (P3),
lower two-scale symmetry (P4), and nearby coarse-point comparison
(P5). One coefficient precedes every unit direction and all
subsequent data. Lutz–Stull (2018), MFCS Lemma 9; Lutz–Stull
(2020), Lemma 2.6(ii). -/
def PlanarNormalConditionalBoundsUniform
    (B : Set ℕ) (z : PlanePoint) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧
    ∀ e : PlanePoint, ‖e‖ = 1 →
      ∀ (σ : BitString) (r k : ℕ),
        1 ≤ k → k + 3 ≤ r →
        ∀ w : PlanePoint,
          projectionScalar e w = projectionScalar e z →
          dyadicRadius k ≤ dist z w →
          dist z w < dyadicRadius (k - 1) →
          ((advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B e z (r - k) r σ : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w z r r σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w z r r σ : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w w r k σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w w r k σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D)

/-- The four uniform conditional comparisons imply the normal row
with one constant C=4D that does not depend on the unit direction.
This is the four-term arithmetic of Lutz–Stull (2018),
MFCS Lemma 9, and the per-direction normal-row theorem. -/
theorem planar_normal_row_uniform_of_conditional_bounds
    (B : Set ℕ) (z : PlanePoint)
    (hBounds : PlanarNormalConditionalBoundsUniform B z) :
    PlanarNormalInformationRowUniform B z := by
  obtain ⟨D, hD, hBounds⟩ := hBounds
  refine ⟨4 * D, by positivity, ?_⟩
  intro e he σ r k hk hkr w hprojection hlow hhigh
  obtain ⟨hDecode, hTransfer, hSymmetry, hNear⟩ :=
    hBounds e he σ r k hk hkr w hprojection hlow hhigh
  change
    (advisedPrecisionComplexityNat 2 B z k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        B e z (r - k) r σ : ℝ) -
      (4 * D) * Real.logb 2 ((r : ℝ) + 2) - 4 * D ≤
    (advisedPrecisionComplexityNat 2 B w r σ : ℝ)
  linarith only [hDecode, hTransfer, hSymmetry, hNear]

/-- A direction-uniform normal-information row specializes to the
previous normal-information proposition at any unit direction,
with exactly the same coefficient. Lutz–Stull (2018),
MFCS Lemma 9. -/
theorem planar_normal_row_of_uniform
    (B : Set ℕ) (z e : PlanePoint)
    (he : ‖e‖ = 1)
    (hrow : PlanarNormalInformationRowUniform B z) :
    PlanarNormalInformationRow B z e := by
  obtain ⟨C, hC, hrow⟩ := hrow
  exact ⟨C, hC, hrow e he⟩

/-- The four direction-uniform comparisons specialize to the
original direction-specific conditional comparison hypothesis,
preserving the common coefficient. Lutz–Stull (2018),
MFCS Lemma 9. -/
theorem planar_normal_row_of_uniform_conditional_bounds
    (B : Set ℕ) (z e : PlanePoint)
    (he : ‖e‖ = 1)
    (hBounds : PlanarNormalConditionalBoundsUniform B z) :
    PlanarNormalInformationRow B z e := by
  obtain ⟨D, hD, hBounds⟩ := hBounds
  exact planar_normal_row_of_conditional_bounds
    B z e D hD (hBounds e he)

/-- The shell form of lower two-scale symmetry already has a
coefficient chosen before every shell point, advice string,
and precision. It is consequently independent of the unit
direction, which does not occur in the complexity comparison.
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem planar_normal_coarse_symmetry_uniform_shell
    (B : Set ℕ) (R : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ e : PlanePoint, ‖e‖ = 1 →
        ∀ w : PlanePoint,
          (∀ j : Fin 2, |w j| ≤ (R : ℝ)) →
          ∀ (σ : BitString) (r k : ℕ), k ≤ r →
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              (advisedConditionalPrecisionComplexityNat
                2 2 (by decide) (by decide)
                B w w r k σ : ℝ) ≤
              (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
                D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨D, hD, hShell⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity_shell B R
  refine ⟨D, hD, ?_⟩
  intro e he w hw σ r k hkr
  exact hShell w hw σ r k hkr

/-- Every point in a dyadic annulus around a fixed planar point
belongs to one coordinate shell depending only on that point.
This is the bounded-shell geometry used in the lower two-scale
symmetry step of Lutz–Stull (2018), MFCS Lemma 9. -/
private theorem planar_normal_annular_shell
    (z : PlanePoint) :
    ∃ R : ℕ,
      ∀ (w : PlanePoint) (k : ℕ), 1 ≤ k →
        dist z w < dyadicRadius (k - 1) →
        ∀ j : Fin 2, |w j| ≤ (R : ℝ) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (‖z‖ + 1)
  refine ⟨R, ?_⟩
  intro w k hk hhigh j
  have hrad : dyadicRadius (k - 1) ≤ (1 : ℝ) := by
    have h := dyadicRadius_antitone (Nat.zero_le (k - 1))
    simpa [dyadicRadius] using h
  have hdist : dist z w < 1 := lt_of_lt_of_le hhigh hrad
  have hnorm : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (w - z) z)
  have heq : ‖w - z‖ = dist z w := by
    rw [dist_comm, dist_eq_norm]
  have hcoord : |w j| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le w j)
  rw [heq] at hnorm
  linarith only [hcoord, hnorm, hdist, hR]

/-- The lower two-scale symmetry (P4) holds for all annular
competitors with one coefficient chosen before every unit
direction, advice string, pair of precisions, and competitor.
The shell radius depends on the fixed point z, not on e.
Lutz–Stull (2020), Lemma 2.6(ii); Lutz–Stull (2018),
MFCS Lemma 9. -/
theorem planar_normal_coarse_symmetry_uniform_annular
    (B : Set ℕ) (z : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ e : PlanePoint, ‖e‖ = 1 →
        ∀ (σ : BitString) (r k : ℕ),
          1 ≤ k → k + 3 ≤ r →
          ∀ w : PlanePoint,
            projectionScalar e w = projectionScalar e z →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              (advisedConditionalPrecisionComplexityNat
                2 2 (by decide) (by decide)
                B w w r k σ : ℝ) ≤
              (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
                D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨R, hR⟩ := planar_normal_annular_shell z
  obtain ⟨D, hD, hShell⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity_shell B R
  refine ⟨D, hD, ?_⟩
  intro e he σ r k hk hkr w hprojection hlow hhigh
  have hkr' : k ≤ r := by omega
  exact hShell w (hR w k hk hhigh) σ r k hkr'

/-- Substitution of the prescribed cap advice into a uniform
normal-information row preserves the same coefficient for all
unit normals and all cap levels. Lutz–Stull (2018),
MFCS Lemma 9; Lutz–Stull (2020), Lemma 3.3. -/
theorem planar_normal_row_uniform_cap
    (B : Set ℕ) (z : PlanePoint)
    (hrow : PlanarNormalInformationRowUniform B z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ e : PlanePoint, ‖e‖ = 1 →
        ∀ (η : ℝ) (r k : ℕ),
          1 ≤ k → k + 3 ≤ r →
          ∀ w : PlanePoint,
            projectionScalar e w = projectionScalar e z →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            (advisedPrecisionComplexityNat 2 B z k
              (advisedCapAdvice 2 (by decide) B z η r) : ℝ) +
              (advisedConditionalPrecisionComplexityNat
                2 2 (by decide) (by decide)
                B e z (r - k) r
                (advisedCapAdvice 2 (by decide) B z η r) : ℝ) -
              C * Real.logb 2 ((r : ℝ) + 2) - C ≤
            (advisedPrecisionComplexityNat 2 B w r
              (advisedCapAdvice 2 (by decide) B z η r) : ℝ) := by
  obtain ⟨C, hC, hrow⟩ := hrow
  refine ⟨C, hC, ?_⟩
  intro e he η r k hk hkr w hprojection hlow hhigh
  exact hrow e he (advisedCapAdvice 2 (by decide) B z η r)
    r k hk hkr w hprojection hlow hhigh

end

end Kolmogorov.PointToSet
