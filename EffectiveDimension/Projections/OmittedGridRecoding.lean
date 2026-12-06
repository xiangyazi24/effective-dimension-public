/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison

namespace Kolmogorov.PointToSet

open Kolmogorov

/-- Recode an approximate two-coordinate word at the requested grid scale
and add one signed offset in each coordinate. -/
noncomputable def omittedGridRecode (D : ℕ) (b : Fin 2 → Fin (2*D+1)) (s : BitString) (u : ℕ) : BitString :=
  let q := rationalEuclideanVectorDecode 2 s
  rationalEuclideanVectorCode 2 (fun j =>
    rationalDyadicFloor (q j) u + ((b j).val-(D : ℚ))*(((2 : ℚ)^u)⁻¹))

/-- Recoding an approximate pair with prescribed signed offsets is computable. -/
theorem omittedGridRecode_computable (D : ℕ) (b : Fin 2 → Fin (2*D+1)) :
    Computable (fun p : BitString × ℕ => omittedGridRecode D b p.1 p.2) := by
  have hgrid := rationalDyadicFloor_computable
  have hd := (rationalEuclideanVectorDecode_computable 2).comp
    (Computable.fst : Computable (fun p : BitString × ℕ => p.1))
  have hu : Computable (fun p : BitString × ℕ => p.2) := Computable.snd
  have hpow := computable_rational_dyadic_unit.comp hu
  have hc (j : Fin 2) : Computable (fun p : BitString × ℕ =>
      rationalDyadicFloor (rationalEuclideanVectorDecode 2 p.1 j) p.2 +
        ((b j).val-(D : ℚ))*(((2 : ℚ)^p.2)⁻¹)) := by
    have hj := Computable.fin_app.comp hd (Computable.const j)
    have hg := hgrid.comp (hj.pair hu)
    exact computable₂_ratAdd.comp hg
      (computable₂_ratMul.comp (Computable.const ((b j).val-(D : ℚ))) hpow)
  exact (rationalEuclideanVectorCode_computable 2).comp
    (computable_rational_coordinates _ hc)

private theorem floor_abs_sub_le {x y C : ℝ} (h : |x-y| ≤ C) :
    |((⌊x⌋ : ℤ) : ℝ)-((⌊y⌋ : ℤ) : ℝ)| ≤ C+1 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.floor_le y
  have h₃ := Int.lt_floor_add_one x
  have h₄ := Int.lt_floor_add_one y
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Any rational approximation at error C·2⁻ᵘ can be recoded to the
exact omitted pair's grid word using a finite signed-offset choice
depending only on an integer upper bound for C+1. -/
theorem omittedGridRecode_exists (D : ℕ) {C : ℝ} (hD : C+1 ≤ D)
    (x : EuclideanSpace ℝ (Fin 2)) (s : BitString) (u : ℕ)
    (he : ∀ j, |x j-(rationalEuclideanVectorDecode 2 s j : ℝ)| ≤ C*(2 : ℝ)^(-(u : ℤ))) :
    ∃ b : Fin 2 → Fin (2*D+1),
      omittedGridRecode D b s u = rationalEuclideanVectorCode 2 (realDyadicGrid x u) := by
  let q := rationalEuclideanVectorDecode 2 s
  let P := (2 : ℝ)^u
  have hP : 0 < P := by dsimp [P]; positivity
  let a (j : Fin 2) : ℤ := ⌊x j*P⌋-⌊(q j : ℝ)*P⌋
  have habs (j : Fin 2) : |(a j : ℝ)| ≤ (D : ℝ) := by
    have H := he j
    rw [zpow_neg, zpow_natCast] at H
    have hh : |x j*P-(q j : ℝ)*P| ≤ C := by
      rw [← sub_mul, abs_mul, abs_of_pos hP]
      change |x j-(q j : ℝ)| ≤ C*P⁻¹ at H
      exact (le_div_iff₀ hP).1 (by simpa only [div_eq_mul_inv] using H)
    have hf := (floor_abs_sub_le hh).trans hD
    simpa only [a, Int.cast_sub] using hf
  have hlow (j : Fin 2) : 0 ≤ a j+(D : ℤ) := by
    exact_mod_cast (show 0 ≤ (a j : ℝ)+(D : ℝ) by linarith [(abs_le.mp (habs j)).1])
  have hhigh (j : Fin 2) : a j+(D : ℤ) ≤ (2 : ℤ)*D := by
    exact_mod_cast (show (a j : ℝ)+(D : ℝ) ≤ (2 : ℝ)*D by linarith [(abs_le.mp (habs j)).2])
  let b : Fin 2 → Fin (2*D+1) := fun j => ⟨(a j+(D : ℤ)).toNat, by
    have H := Int.toNat_of_nonneg (hlow j)
    have K := hhigh j
    omega⟩
  refine ⟨b,?_⟩
  dsimp only [omittedGridRecode]
  congr 1
  funext j
  have hb : ((b j).val : ℚ)-(D : ℚ) = (a j : ℚ) := by
    have H : (((b j).val : ℕ) : ℤ) = a j + (D : ℤ) :=
      Int.toNat_of_nonneg (hlow j)
    have K : ((b j).val : ℚ) = (a j : ℚ)+(D : ℚ) := by exact_mod_cast H
    linarith
  have hf : ⌊(q j : ℝ)*P⌋ = ⌊q j * (2 : ℚ)^u⌋ := by
    dsimp only [P]
    norm_cast
  have ha : (a j : ℚ) =
      (⌊x j*(2 : ℝ)^u⌋ : ℚ)-(⌊q j*(2 : ℚ)^u⌋ : ℚ) := by
    simp only [a, Int.cast_sub, hf, P]
  change rationalDyadicFloor (q j) u + _ = realDyadicFloor (x j) u
  rw [hb,ha]
  simp only [rationalDyadicFloor, realDyadicFloor]
  ring

end Kolmogorov.PointToSet
