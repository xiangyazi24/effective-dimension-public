/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalLineCircle
import EffectiveDimension.Projections.NormalizedDisplacement
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators

/-- Rational normalization with a positive dyadic approximation to the
Euclidean norm; no real-number oracle is used by the formula. -/
def rationalDisplacementNormalization {n : ℕ} (d : Fin n → ℚ) (r : ℕ) : Fin n → ℚ :=
  let R := rationalDyadicSqrtUpper (∑ k, (d k)^2) r
  fun k => d k * positiveRatRecip R

/-- Rational normalization is computable uniformly in the finite vector and
the precision, for each dimension. -/
theorem rationalDisplacementNormalization_computable (n : ℕ) :
    Computable (fun p : (Fin n → ℚ) × ℕ => rationalDisplacementNormalization p.1 p.2) := by
  let α := (Fin n → ℚ) × ℕ
  have hc (k : Fin n) : Computable (fun p : α => p.1 k) :=
    Computable.fin_app.comp Computable.fst (Computable.const k)
  have hsum (K : Finset (Fin n)) :
      Computable (fun p : α => ∑ k ∈ K, (p.1 k)^2) := by
    induction K using Finset.induction_on with
    | empty => simpa using (Computable.const (0 : ℚ) : Computable (fun _ : α => (0 : ℚ)))
    | insert k K hk ih =>
        simpa only [Finset.sum_insert hk, pow_two] using
          computable₂_ratAdd.comp (computable₂_ratMul.comp (hc k) (hc k)) ih
  have hQ : Computable (fun p : α => ∑ k, (p.1 k)^2) := hsum Finset.univ
  have hprec : Computable (fun p : α => p.2) := Computable.snd
  have hR := rationalDyadicSqrtUpper_computable.comp (hQ.pair hprec)
  have hi := positiveRatRecip_computable.comp hR
  have hcoord (k : Fin n) :
      Computable (fun p : α => rationalDisplacementNormalization p.1 p.2 k) :=
    (computable₂_ratMul.comp (hc k) hi).of_eq (fun _ => rfl)
  have hvec : Computable (fun p : α =>
      List.Vector.ofFn (rationalDisplacementNormalization p.1 p.2)) :=
    Computable.vector_ofFn hcoord
  exact (Primrec.vector_get'.to_comp.comp hvec).of_eq (fun _ => by
    funext k
    simp only [List.Vector.get_ofFn])

/-- The rational normalized vector differs from exact normalization of the
same rational displacement by at most one norm-grid error divided by the
original length. -/
theorem rationalDisplacementNormalization_error {n : ℕ}
    (d : Fin n → ℚ) (r : ℕ)
    (hd : (WithLp.toLp 2 (fun k => (d k : ℝ)) : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => (d k : ℝ))
    let w' : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k => (rationalDisplacementNormalization d r k : ℝ))
    ‖w'-‖w‖⁻¹ • w‖ ≤ (2 : ℝ)^(-(r : ℤ))/‖w‖ := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => (d k : ℝ))
  let Q : ℚ := ∑ k, (d k)^2
  let R : ℚ := rationalDyadicSqrtUpper Q r
  let W := ‖w‖
  have hW : 0 < W := norm_pos_iff.mpr hd
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun k _ => sq_nonneg (d k))
  have hshape : (Q : ℝ) = W^2 := by
    dsimp only [Q, W]
    rw [Rat.cast_sum, PiLp.norm_sq_eq_of_L2]
    change (∑ k, ((d k)^2 : ℚ).cast) = ∑ k, ‖(d k : ℝ)‖^2
    simp only [Rat.cast_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨hR,hlo,hhi⟩ := rationalDyadicSqrtUpper_bounds Q hQ r
  change 0 < (R : ℝ) at hR
  change Real.sqrt (Q : ℝ) ≤ (R : ℝ) at hlo
  change (R : ℝ) - Real.sqrt (Q : ℝ) ≤ ((2 : ℝ)^r)⁻¹ at hhi
  rw [hshape, Real.sqrt_sq hW.le] at hlo hhi
  have hRq : 0 < R := by exact_mod_cast hR
  have hcast : (WithLp.toLp 2
      (fun k => (rationalDisplacementNormalization d r k : ℝ)) : EuclideanSpace ℝ (Fin n))
      = (R : ℝ)⁻¹ • w := by
    ext k
    change ((d k * positiveRatRecip R : ℚ) : ℝ) = (R : ℝ)⁻¹ * (d k : ℝ)
    rw [positiveRatRecip_eq_inv hRq, Rat.cast_mul, Rat.cast_inv, mul_comm]
  change ‖(WithLp.toLp 2
      (fun k => (rationalDisplacementNormalization d r k : ℝ)) : EuclideanSpace ℝ (Fin n))
      - W⁻¹ • w‖ ≤ _
  rw [hcast, ← sub_smul, norm_smul, Real.norm_eq_abs]
  change |(R : ℝ)⁻¹-W⁻¹| * W ≤ _
  have hs : (R : ℝ)⁻¹ ≤ W⁻¹ := inv_anti₀ hW hlo
  rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
  have heq : (W⁻¹-(R : ℝ)⁻¹)*W = ((R : ℝ)-W)/(R : ℝ) := by
    field_simp
  rw [heq, zpow_neg, zpow_natCast]
  exact (div_le_div_of_nonneg_right hhi hR.le).trans
    (div_le_div_of_nonneg_left (by positivity) hW hlo)

/-- Combine rational rounding of the length with perturbation of the
displacement. The numerator and norm-grid budgets are measured relative
to a positive lower bound on the true displacement length. -/
theorem rationalDisplacementNormalization_perturbation {n : ℕ}
    (d : EuclideanSpace ℝ (Fin n)) (d' : Fin n → ℚ) (r : ℕ) {s δ : ℝ}
    (hs : 0 < s) (hsd : s ≤ ‖d‖) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hp : (2 : ℝ)^(-(r : ℤ)) ≤ s*δ/4)
    (he : ‖(WithLp.toLp 2 (fun k => (d' k : ℝ)) : EuclideanSpace ℝ (Fin n))-d‖ ≤ s*δ/4) :
    ‖(WithLp.toLp 2 (fun k => (rationalDisplacementNormalization d' r k : ℝ)) :
        EuclideanSpace ℝ (Fin n)) - ‖d‖⁻¹ • d‖ ≤ δ := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => (d' k : ℝ))
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k => (rationalDisplacementNormalization d' r k : ℝ))
  have hD : 0 < ‖d‖ := hs.trans_le hsd
  have hd : d ≠ 0 := norm_pos_iff.mp hD
  have hw : s/2 ≤ ‖w‖ := by
    have h4 := (mul_le_mul_of_nonneg_left hδ₁ hs.le)
    have htri : ‖d‖ ≤ ‖w-d‖+‖w‖ := by
      simpa only [sub_sub_cancel, norm_neg, add_comm] using norm_sub_le w (w-d)
    change ‖w-d‖ ≤ s*δ/4 at he
    linarith
  have hW : 0 < ‖w‖ := (by positivity : 0 < s/2).trans_le hw
  have hwne := norm_pos_iff.mp hW
  have hround : ‖u-‖w‖⁻¹ • w‖ ≤ δ/2 :=
    (rationalDisplacementNormalization_error d' r hwne).trans
      ((div_le_iff₀ hW).2 (hp.trans (by
        have H := mul_le_mul_of_nonneg_left hw (show 0 ≤ δ/2 by positivity)
        nlinarith only [H])))
  have hmove : ‖‖w‖⁻¹ • w-‖d‖⁻¹ • d‖ ≤ δ/2 :=
    (normalize_sub_le hwne hd).trans ((div_le_iff₀ hD).2 (by
      have H := mul_le_mul_of_nonneg_left hsd (show 0 ≤ δ/2 by positivity)
      change ‖w-d‖ ≤ s*δ/4 at he
      nlinarith only [H, he]))
  exact (norm_sub_le_norm_sub_add_norm_sub u (‖w‖⁻¹ • w) (‖d‖⁻¹ • d)).trans
    (by linarith only [hround, hmove])

end Kolmogorov.PointToSet
