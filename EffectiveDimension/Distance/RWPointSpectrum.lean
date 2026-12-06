/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWLineSpectrumBound

/-!
# The Fourier mass of a weighted point set

Ren–Wang, arXiv:2308.08819v3, proof of Proposition 2.6, the bound `∫ |g^ℓ|² ≲ δ^{-2} Σ w²` (text l. 300–318). For the
weighted point measure `μ = Σ_p w_p δ_{δp}` on the grid `δℤ²` and `b = δ²/4`:

  `∫ e^{-b|ξ|²} |μ̂|² = (4π/δ²) Σ_{p,q} w_p w_q e^{-|p-q|²} ≤ (64π/δ²) Σ w²`  (`integral_gauss_rwPoints_le`),

by the Gaussian pair identity and Schur's test on `ℤ²` (`sum_exp_neg_dist_sq_le`).
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Complex Finset
open scoped ENNReal NNReal

noncomputable section

/-- The corner `δ p` of the cell `p`. -/
def rwCell (δ : ℝ) (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := rwPlane ((p.1 : ℝ) * δ, (p.2 : ℝ) * δ)

/-- The weighted point measure `Σ_p w_p δ_{δp}`. -/
def rwPoints (δ : ℝ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ p ∈ P, (w p).toNNReal • Measure.dirac (rwCell δ p)

instance (δ : ℝ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) : IsFiniteMeasure (rwPoints δ P w) := by
  unfold rwPoints; infer_instance

/-- The squared integer distance. -/
def rwDist2 (p q : ℤ × ℤ) : ℝ := (((p.1 - q.1 : ℤ)) : ℝ) ^ 2 + (((p.2 - q.2 : ℤ)) : ℝ) ^ 2

theorem norm_rwCell_sub_sq (δ : ℝ) (p q : ℤ × ℤ) :
    ‖rwCell δ p - rwCell δ q‖ ^ 2 = δ ^ 2 * rwDist2 p q := by
  rw [norm_sq_euclidean_two, rwDist2]
  simp only [rwCell, PiLp.sub_apply, rwPlane_zero, rwPlane_one]
  push_cast; ring

theorem sum_exp_neg_sub_sq_le (a : ℤ) (A : Finset ℤ) :
    ∑ b ∈ A, Real.exp (-((((a - b : ℤ)) : ℝ) ^ 2)) ≤ 4 := by
  have hinj : Set.InjOn (fun b : ℤ => a - b) A := fun x _ y _ h => by simp only at h; omega
  have h := sum_exp_neg_sq_int_le (A.image fun b => a - b)
  rwa [sum_image hinj] at h

/-- **Schur row sum on `ℤ²`.** -/
theorem sum_exp_neg_dist_sq_le (p : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    ∑ q ∈ Q, Real.exp (-rwDist2 p q) ≤ 16 := by
  calc ∑ q ∈ Q, Real.exp (-rwDist2 p q)
      ≤ ∑ q ∈ Q.image Prod.fst ×ˢ Q.image Prod.snd, Real.exp (-rwDist2 p q) := by
        refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => (Real.exp_pos _).le
        exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩
    _ = (∑ a ∈ Q.image Prod.fst, Real.exp (-((((p.1 - a : ℤ)) : ℝ) ^ 2))) *
          ∑ b ∈ Q.image Prod.snd, Real.exp (-((((p.2 - b : ℤ)) : ℝ) ^ 2)) := by
        rw [sum_product, sum_mul_sum]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [rwDist2, ← Real.exp_add]; congr 1; ring
    _ ≤ 4 * 4 := mul_le_mul (sum_exp_neg_sub_sq_le _ _) (sum_exp_neg_sub_sq_le _ _)
          (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)
    _ = 16 := by norm_num

/-- **Schur's test** for the Gaussian kernel on `ℤ²`. -/
theorem schur_exp_neg_dist_sq (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    ∑ p ∈ P, ∑ q ∈ P, w p * w q * Real.exp (-rwDist2 p q) ≤ 16 * ∑ p ∈ P, w p ^ 2 := by
  have hsym : ∀ p q, rwDist2 p q = rwDist2 q p := fun p q => by
    simp only [rwDist2]; push_cast; ring
  have h1 : ∀ p ∈ P, ∀ q ∈ P, w p * w q * Real.exp (-rwDist2 p q) ≤
      (w p ^ 2 / 2) * Real.exp (-rwDist2 p q) + (w q ^ 2 / 2) * Real.exp (-rwDist2 q p) := by
    intro p _ q _
    rw [hsym q p, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w p - w q)]) (Real.exp_pos _).le
  calc _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((w p ^ 2 / 2) * Real.exp (-rwDist2 p q) +
        (w q ^ 2 / 2) * Real.exp (-rwDist2 q p)) := sum_le_sum fun p hp => sum_le_sum fun q hq => h1 p hp q hq
    _ = ∑ p ∈ P, w p ^ 2 * ∑ q ∈ P, Real.exp (-rwDist2 p q) := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun p q => (w q ^ 2 / 2) * Real.exp (-rwDist2 q p)), ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ p ∈ P, w p ^ 2 * 16 :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_exp_neg_dist_sq_le p P) (sq_nonneg _)
    _ = 16 * ∑ p ∈ P, w p ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The pair integral of the point measure. -/
theorem lintegral_pair_rwPoints_le {δ : ℝ} (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / (4 * (δ ^ 2 / 4))))
        ∂((rwPoints δ P w).prod (rwPoints δ P w)) ≤ ENNReal.ofReal (16 * ∑ p ∈ P, w p ^ 2) := by
  rw [lintegral_prod _ (by fun_prop)]
  simp only [rwPoints, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac]
  have e : ∀ p, (w p).toNNReal • ∑ q' ∈ P, (w q').toNNReal •
      ENNReal.ofReal (Real.exp (-‖rwCell δ p - rwCell δ q'‖ ^ 2 / (4 * (δ ^ 2 / 4)))) =
      ∑ q' ∈ P, ENNReal.ofReal (w p * w q' * Real.exp (-rwDist2 p q')) := by
    intro p
    have hsm : ∀ (c : ℝ≥0) (x : ℝ≥0∞), c • x = (c : ℝ≥0∞) * x := fun c x => rfl
    simp only [hsm, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    change ENNReal.ofReal (w p) * (ENNReal.ofReal (w q) * _) = _
    have hx : -(δ ^ 2 * rwDist2 p q) / (4 * (δ ^ 2 / 4)) = -rwDist2 p q := by
      have : δ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [← ENNReal.ofReal_mul (hw q), ← ENNReal.ofReal_mul (hw p), norm_rwCell_sub_sq, hx, mul_assoc]
  rw [sum_congr rfl fun p _ => e p]
  rw [sum_congr rfl fun p _ => (ENNReal.ofReal_sum_of_nonneg fun q _ => by
      have := hw p; have := hw q; positivity).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => sum_nonneg fun q _ => by
      have := hw p; have := hw q; positivity]
  exact ENNReal.ofReal_le_ofReal (schur_exp_neg_dist_sq P w)

/-- **The Gaussian Fourier mass of the point measure**: `∫ e^{-δ²|ξ|²/4} |μ̂|² ≤ (64π/δ²) Σ w²`. -/
theorem lintegral_gauss_rwPoints_le {δ : ℝ} (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) *
        ‖charFun (rwPoints δ P w) ξ‖ ^ 2) ≤
      ENNReal.ofReal (4 * Real.pi / δ ^ 2 * (16 * ∑ p ∈ P, w p ^ 2)) := by
  have hb : 0 < δ ^ 2 / 4 := by positivity
  rw [← lintegral_gaussian_pair_energy (rwPoints δ P w) (δ ^ 2 / 4) hb, finrank_euclideanSpace_fin]
  have hc : (Real.pi / (δ ^ 2 / 4)) ^ (((2 : ℕ) : ℝ) / 2) = 4 * Real.pi / δ ^ 2 := by
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    field_simp
  rw [hc, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact lintegral_pair_rwPoints_le hδ P hw

/-- The high-frequency part of the point measure, as a real integral. -/
theorem integral_highweight_rwPoints_le {δ ρ : ℝ} (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)) *
          ‖charFun (rwPoints δ P w) ξ‖ ^ 2 ≤ 4 * Real.pi / δ ^ 2 * (16 * ∑ p ∈ P, w p ^ 2) := by
  have hW0 : ∀ ξ : EuclideanSpace ℝ (Fin 2), 0 ≤
      (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)) *
        ‖charFun (rwPoints δ P w) ξ‖ ^ 2 := fun ξ => by
    refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
    nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ρ]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW0) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ ∑ p ∈ P, w p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    positivity) ?_
  refine le_trans (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_)
    (lintegral_gauss_rwPoints_le hδ P hw)
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)])
    (sq_nonneg _)

end

end Kolmogorov.PointToSet
