/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison

namespace Kolmogorov.PointToSet

open Kolmogorov

/-- Add a finite dyadic offset at the requested endpoint precision. -/
def endpointGridRefine {n k : ℕ}
    (b : Fin n → Fin (2^k)) (s : BitString) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode n
    (fun j => rationalEuclideanVectorDecode n s j + (b j).val *
      (((2 : ℚ)^(r+k))⁻¹))

/-- Refining a dyadic grid code by k fixed extra digits is computable. -/
theorem endpointGridRefine_computable {n k : ℕ} (b : Fin n → Fin (2^k)) :
    Computable (fun p : BitString × ℕ => endpointGridRefine b p.1 p.2) := by
  have hp : Computable (fun p : BitString × ℕ => p.2+k) :=
    Primrec.nat_add.to_comp.comp Computable.snd (Computable.const k)
  have hu := computable_rational_dyadic_unit.comp hp
  have hv := (rationalEuclideanVectorDecode_computable n).comp
    (Computable.fst : Computable (fun p : BitString × ℕ => p.1))
  have hc (j : Fin n) : Computable (fun p : BitString × ℕ =>
      rationalEuclideanVectorDecode n p.1 j + (b j).val*(((2 : ℚ)^(p.2+k))⁻¹)) :=
    computable₂_ratAdd.comp (Computable.fin_app.comp hv (Computable.const j))
      (computable₂_ratMul.comp (Computable.const ((b j).val : ℚ)) hu)
  exact (rationalEuclideanVectorCode_computable n).comp
    (computable_rational_coordinates _ hc)

/-- Every finer dyadic grid point is obtained from the coarser grid code
by some choice of k extra digits per coordinate. -/
theorem endpointGridRefine_exists {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (r k : ℕ) :
    ∃ b : Fin n → Fin (2^k),
      endpointGridRefine b (rationalEuclideanVectorCode n (realDyadicGrid z r)) r =
        rationalEuclideanVectorCode n (realDyadicGrid z (r+k)) := by
  obtain ⟨δ,hδ,heq⟩ := realDyadicGrid_precision_refinement z r k
  let b : Fin n → Fin (2^k) := fun j => ⟨(δ j).toNat, by
    have H : (((2^k : ℕ) : ℤ)) = (2 : ℤ)^k := by norm_cast
    have hh : ((δ j).toNat : ℤ) = δ j := Int.toNat_of_nonneg (hδ j).1
    have h := (hδ j).2
    omega⟩
  refine ⟨b,?_⟩
  unfold endpointGridRefine
  rw [rationalEuclideanVectorDecode_code]
  congr 1
  funext j
  have hb : ((b j).val : ℚ) = (δ j : ℚ) := by
    have h : ((δ j).toNat : ℤ) = δ j := Int.toNat_of_nonneg (hδ j).1
    exact_mod_cast h
  have hf : (⌊z j * (2 : ℝ)^(r+k)⌋ : ℚ) =
      (⌊z j * (2 : ℝ)^r⌋ : ℚ)*(2 : ℚ)^k+(δ j : ℚ) := by
    exact_mod_cast heq j
  rw [hb]
  simp only [realDyadicGrid, realDyadicFloor]
  rw [hf, pow_add]
  have hr : (2 : ℚ)^r ≠ 0 := by positivity
  have hk : (2 : ℚ)^k ≠ 0 := by positivity
  field_simp [hr,hk]

/-- A prescribed extra grid precision costs a finite offset and the precision
parameter only. Set k = 3 plus the Euclidean grid's dimension-dependent
precision shift for the endpoint words of annular decoding. -/
theorem oracle_endpointGrid_refinement_le (A : Set ℕ) (n k : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (oracleComplexity A
        (rationalEuclideanVectorCode n (realDyadicGrid z (r+k))) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) +
        2*Real.logb 2 ((r : ℝ)+1)+c := by
  obtain ⟨c,hc⟩ := oracle_precision_parameter_finite_cost A
    (fun b : Fin n → Fin (2^k) => fun p => endpointGridRefine b p.1 p.2)
    endpointGridRefine_computable
  refine ⟨c,?_⟩
  intro z r
  obtain ⟨b,hb⟩ := endpointGridRefine_exists z r k
  rw [← hb]
  exact hc b _ r

end Kolmogorov.PointToSet
