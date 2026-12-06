/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.TransverseRecovery
import EffectiveDimension.Projections.RationalDisplacementNormalization

namespace Kolmogorov.PointToSet

open scoped BigOperators

/-- Coordinatewise rational-to-real embedding into Euclidean space. -/
def rationalEuclideanVector {n : ℕ} (x : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => (x k : ℝ))

private theorem rationalEuclideanVector_sub {n : ℕ} (x y : Fin n → ℚ) :
    rationalEuclideanVector (x-y) = rationalEuclideanVector x-rationalEuclideanVector y := by
  ext k
  exact Rat.cast_sub (x k) (y k)

/-- Rational endpoints at precision r+3 and retained direction at precision
u=r−t recover the omitted coordinates to C·2⁻ᵘ on a common branch, for
orthogonal displacements of length at least 2⁻ᵗ. The minimum accepted scale
and error constant are uniform over the competitor after choosing e. -/
theorem annular_direction_recovery {n : ℕ} (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n)) (hne : ∀ k, e k ≠ 0)
    (heu : ∑ k, (e k)^2 = 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (w' z' e' : Fin n → ℚ),
          ‖rationalEuclideanVector w'-w‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          ‖rationalEuclideanVector z'-z‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          (∀ k, k ≠ i → k ≠ j → |(e' k : ℝ)| ≤ 1) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          ∃ positive : Bool,
            let v' := rationalDisplacementNormalization (w'-z') (r+2)
            let p := rationalLineCirclePair (rationalLineCircleCoefficients i j v' e') positive (r-t)
            |e i-(p.1 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) ∧
            |e j-(p.2 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
  obtain ⟨ε₀,C,hε₀,hC,hrec⟩ := transverse_recovery_uniform hn (fun k => e k) hne heu
  refine ⟨ε₀,2*C,hε₀,by positivity,?_⟩
  intro w z t r htr horth hsep hu
  let d := w-z
  let v : Fin n → ℝ := fun k => d k/‖d‖
  let s := (2 : ℝ)^(-(t : ℤ))
  let ε := (2 : ℝ)^(-((r-t : ℕ) : ℤ))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1 := by
    dsimp only [ε]
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hdp : 0 < ‖d‖ := hs.trans_le hsep
  have hd := norm_pos_iff.mp hdp
  obtain ⟨hvu,hvo⟩ := transverseDisplacement_unit e d hd horth
  obtain ⟨i,j,hij,happly⟩ := hrec v hvu hvo
  refine ⟨i,j,hij,?_⟩
  intro w' z' e' hw hz he' hee
  have hstep₂ : (2 : ℝ)^(-((r+2 : ℕ) : ℤ)) = s*ε/4 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp only [s, ε]
    rw [← zpow_add₀ h2, show -(t : ℤ) + -((r-t : ℕ) : ℤ) = -(r : ℤ) by omega,
      show -((r+2 : ℕ) : ℤ) = -(r : ℤ) + -2 by omega, zpow_add₀ h2]
    norm_num
    ring
  have hstep₃ : (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) = s*ε/8 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp only [s, ε]
    rw [← zpow_add₀ h2, show -(t : ℤ) + -((r-t : ℕ) : ℤ) = -(r : ℤ) by omega,
      show -((r+3 : ℕ) : ℤ) = -(r : ℤ) + -3 by omega, zpow_add₀ h2]
    norm_num
    ring
  have he : ‖rationalEuclideanVector (w'-z')-d‖ ≤ s*ε/4 := by
    rw [rationalEuclideanVector_sub, show rationalEuclideanVector w'-rationalEuclideanVector z'-d =
      (rationalEuclideanVector w'-w)-(rationalEuclideanVector z'-z) by dsimp [d]; abel]
    exact (norm_sub_le _ _).trans (by rw [hstep₃] at hw hz; linarith)
  let b := rationalDisplacementNormalization (w'-z') (r+2)
  have hv : ‖rationalEuclideanVector b-‖d‖⁻¹ • d‖ ≤ ε :=
    rationalDisplacementNormalization_perturbation d (w'-z') (r+2)
      hs hsep hε hε₁ hstep₂.le he
  have hcoords (k : Fin n) : |v k-(b k : ℝ)| ≤ ε := by
    have H := (PiLp.norm_apply_le (rationalEuclideanVector b-‖d‖⁻¹ • d) k).trans hv
    change ‖(b k : ℝ)-‖d‖⁻¹ * d k‖ ≤ ε at H
    rw [Real.norm_eq_abs, abs_sub_comm, ← div_eq_inv_mul] at H
    exact H
  obtain ⟨branch,hx,hy⟩ := happly b e' ε (r-t) hε hu hcoords he' hee
  have hconst : C*(ε+ε) = (2*C)*ε := by ring
  rw [show (2 : ℝ)^(-((r-t : ℕ) : ℤ)) = ε from rfl, hconst] at hx hy
  exact ⟨branch,hx,hy⟩

/-- `annular_direction_recovery` for an arbitrary unit direction, with
constants depending only on `n`. -/
theorem annular_direction_recovery_general {n : ℕ} (hn : 0 < n) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (e : EuclideanSpace ℝ (Fin n)), (∑ k, (e k)^2) = 1 → ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (w' z' e' : Fin n → ℚ),
          ‖rationalEuclideanVector w'-w‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          ‖rationalEuclideanVector z'-z‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          (∀ k, k ≠ i → k ≠ j → |(e' k : ℝ)| ≤ 1) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          ∃ positive : Bool,
            let v' := rationalDisplacementNormalization (w'-z') (r+2)
            let p := rationalLineCirclePair (rationalLineCircleCoefficients i j v' e') positive (r-t)
            |e i-(p.1 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) ∧
            |e j-(p.2 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
  obtain ⟨ε₀,C,hε₀,hC,hrec⟩ := transverse_recovery_uniform_general hn
  refine ⟨ε₀,2*C,hε₀,by positivity,?_⟩
  intro e heu w z t r htr horth hsep hu
  let d := w-z
  let v : Fin n → ℝ := fun k => d k/‖d‖
  let s := (2 : ℝ)^(-(t : ℤ))
  let ε := (2 : ℝ)^(-((r-t : ℕ) : ℤ))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1 := by
    dsimp only [ε]
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hdp : 0 < ‖d‖ := hs.trans_le hsep
  have hd := norm_pos_iff.mp hdp
  obtain ⟨hvu,hvo⟩ := transverseDisplacement_unit e d hd horth
  obtain ⟨i,j,hij,happly⟩ := hrec (fun k => e k) heu v hvu hvo
  refine ⟨i,j,hij,?_⟩
  intro w' z' e' hw hz he' hee
  have hstep₂ : (2 : ℝ)^(-((r+2 : ℕ) : ℤ)) = s*ε/4 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp only [s, ε]
    rw [← zpow_add₀ h2, show -(t : ℤ) + -((r-t : ℕ) : ℤ) = -(r : ℤ) by omega,
      show -((r+2 : ℕ) : ℤ) = -(r : ℤ) + -2 by omega, zpow_add₀ h2]
    norm_num
    ring
  have hstep₃ : (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) = s*ε/8 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp only [s, ε]
    rw [← zpow_add₀ h2, show -(t : ℤ) + -((r-t : ℕ) : ℤ) = -(r : ℤ) by omega,
      show -((r+3 : ℕ) : ℤ) = -(r : ℤ) + -3 by omega, zpow_add₀ h2]
    norm_num
    ring
  have he : ‖rationalEuclideanVector (w'-z')-d‖ ≤ s*ε/4 := by
    rw [rationalEuclideanVector_sub, show rationalEuclideanVector w'-rationalEuclideanVector z'-d =
      (rationalEuclideanVector w'-w)-(rationalEuclideanVector z'-z) by dsimp [d]; abel]
    exact (norm_sub_le _ _).trans (by rw [hstep₃] at hw hz; linarith)
  let b := rationalDisplacementNormalization (w'-z') (r+2)
  have hv : ‖rationalEuclideanVector b-‖d‖⁻¹ • d‖ ≤ ε :=
    rationalDisplacementNormalization_perturbation d (w'-z') (r+2)
      hs hsep hε hε₁ hstep₂.le he
  have hcoords (k : Fin n) : |v k-(b k : ℝ)| ≤ ε := by
    have H := (PiLp.norm_apply_le (rationalEuclideanVector b-‖d‖⁻¹ • d) k).trans hv
    change ‖(b k : ℝ)-‖d‖⁻¹ * d k‖ ≤ ε at H
    rw [Real.norm_eq_abs, abs_sub_comm, ← div_eq_inv_mul] at H
    exact H
  obtain ⟨branch,hx,hy⟩ := happly b e' ε (r-t) hε hu hcoords he' hee
  have hconst : C*(ε+ε) = (2*C)*ε := by ring
  rw [show (2 : ℝ)^(-((r-t : ℕ) : ℤ)) = ε from rfl, hconst] at hx hy
  exact ⟨branch,hx,hy⟩


end Kolmogorov.PointToSet
