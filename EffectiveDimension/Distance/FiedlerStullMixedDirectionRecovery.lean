/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Distance.PinnedLemma31Grid
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Projections.DirectionInformation

/-! # The mixed direction-condition estimate for Fiedler–Stull Lemma 34 -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Fiedler–Stull C4: a fractional information bound for the radial
direction with a finite target condition, simultaneous at t ≤ r. -/
def FiedlerStullMixedDirectionBound
    (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r t : ℕ, R ≤ r → t ≤ r →
    σ * (t : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A (pinnedRadialDirection x y) y t r : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C

/-- The coding input of Fiedler–Stull Lemma 34, before use of
target retention: a mixed finite reconstruction of the pin from
its radial direction and target, saving the indicated slope.
This is a premise, not the classical projection theorem. -/
def FiedlerStullMixedPinRecovery
    (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r t : ℕ, R ≤ r → t ≤ r →
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y t r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A (pinnedRadialDirection x y) y t r : ℝ) +
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ) -
      σ * (t : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C

/-- The mixed pin recovery inequality implies the fractional direction
bound when the target retains its information relative to the pin.
The proved step is the mixed finite-precision symmetry in Lemma 34;
the fractional projection recovery remains an explicit premise. -/
theorem fiedlerStullMixedDirectionBound_of_recovery
    (A : Set ℕ) (x y : PlanePoint) (σ : ℝ)
    (hretain : PinnedConditionC4 A x y)
    (hrecover : FiedlerStullMixedPinRecovery A x y σ) :
    FiedlerStullMixedDirectionBound A x y σ := by
  obtain ⟨c, hc, R, hret⟩ := hretain
  obtain ⟨d, hd, S, hrec⟩ := hrecover
  obtain ⟨b, hb, hsymm⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A (oracleJoin A (pointOracle x)) (oracle_joins A (pointOracle x)) x y
      (oracle_joins_right A (pointOracle x))
  refine ⟨b+c+d, by positivity, max R S, ?_⟩
  intro r t hr ht
  have H₁ := hsymm t r ht
  have H₂ := hret r ((le_max_left _ _).trans hr)
  have H₃ := hrec r t ((le_max_right _ _).trans hr) ht
  linarith only [H₁, H₂, H₃]


/-- The equal-scale orthogonal recovery saving needed for the
fractional direction estimate. The perpendicular direction is given
at finite precision, not by a point oracle. -/
def FiedlerStullOrthogonalRecovery
    (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ t : ℕ, R ≤ t →
    (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
      (euclideanAppend
        (euclideanOne (projectionScalar (planarRotation (pinnedRadialDirection x y)) x))
        (planarRotation (pinnedRadialDirection x y))) t t : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ) -
        σ * (t : ℝ) + C * Real.logb 2 ((t : ℝ) + 2) + C

/-- An eventual equal-scale orthogonal saving gives the full mixed finite
direction bound of Lemma 34 under target information retention. The
conditional complexity of the target uses the independent fine scale r. -/
theorem fiedlerStullMixedDirectionBound_of_orthogonalRecovery
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) (σ : ℝ)
    (hretain : PinnedConditionC4 A x y)
    (hrecover : FiedlerStullOrthogonalRecovery A x y σ) :
    FiedlerStullMixedDirectionBound A x y σ := by
  let e := pinnedRadialDirection x y
  let v := planarRotation e
  have hnonzero : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hdist : dist x y = ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hradial : y - x = dist x y • e := by
    rw [hdist]
    dsimp [e, pinnedRadialDirection]
    rw [smul_smul, mul_inv_cancel₀ hnonzero, one_smul]
  have hve : inner ℝ v e = 0 := by
    dsimp [v]
    rw [real_inner_comm]
    exact planarRotation_inner_self e
  have hprojection : projectionScalar v x = projectionScalar v y := by
    have h0 : inner ℝ v (y-x) = 0 := by
      rw [hradial, real_inner_smul_right, hve]
      simp
    unfold projectionScalar
    apply (sub_eq_zero.mp ?_).symm
    rw [← inner_sub_right]
    exact h0
  obtain ⟨a,ha,hchain⟩ := fiedlerStull_mixedConditionalChain A
  obtain ⟨b,hb,hmap⟩ := pinnedLemma31_projectionConditionMap A x y hxy hprojection
  obtain ⟨c,hc,R,hR⟩ := hrecover
  obtain ⟨d,hd,S,hS⟩ := hretain
  obtain ⟨b₀,hb₀,hsymm⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A (oracleJoin A (pointOracle x)) (oracle_joins A (pointOracle x)) x y
      (oracle_joins_right A (pointOracle x))
  refine ⟨a+b+c+d+b₀+max σ 0 * (R : ℝ), by positivity, S, ?_⟩
  intro r t hSr ht
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by
    have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hsmall : Real.logb 2 ((t : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right ht 2)
  have htail : 0 ≤ max σ 0 * (R : ℝ) := by positivity
  by_cases hRt : R ≤ t
  · have h₁ := hchain x y e t r ht
    have h₂ := hmap t
    have h₃ := hR t hRt
    have h₄ := hsymm t r ht
    have h₅ := hS r hSr
    have hscale := mul_le_mul_of_nonneg_left hsmall (add_nonneg hb hc)
    have htailL := mul_nonneg htail hL
    dsimp [e, v, L] at *
    linarith only [h₁, h₂, h₃, h₄, h₅, hscale, htail, htailL]
  · have htc : (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_not_ge hRt)
    have hpay : σ * (t : ℝ) ≤ max σ 0 * (R : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left σ 0) (Nat.cast_nonneg t)).trans
        (mul_le_mul_of_nonneg_left htc (le_max_right σ 0))
    have hC : 0 ≤ a+b+c+d+b₀+max σ 0 * (R : ℝ) := by positivity
    have hCL := mul_nonneg hC hL
    have hK : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A (pinnedRadialDirection x y) y t r : ℝ) := by positivity
    dsimp [L] at *
    linarith only [hpay, ha, hb, hc, hd, hb₀, hCL, hK]

end Kolmogorov.PointToSet
