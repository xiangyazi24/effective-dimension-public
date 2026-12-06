/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPerpendicularBlocks
import EffectiveDimension.Projections.PackingUniformCore

/-!
# Packing dimension of the delayed perpendicular family

Fiedler–Stull, arXiv:2411.16001v2, Proposition 20. A joint cover of the
point family encodes at most one angle-prefix bit for every 400 bits
used for the first coordinate.
-/

namespace Kolmogorov.PointToSet

open Filter Finset Metric Set
open scoped Topology ENNReal NNReal

noncomputable section

private def gridValue (r : ℕ) (i : Fin (2^r)) : ℝ := (i.val : ℝ) / (2 : ℝ)^r

private theorem blockSet_covering {a : ℕ → ℕ} (ha : StrictMono a)
    (ha₂ : ∀ n, 2 ≤ a n) (hsep : ∀ n, 10000 * a n ≤ 400 * a (n + 1)) :
    ∃ L : ℕ, ∀ k : ℕ,
      (externalCoveringNumber (dyadicRadius k).toNNReal (fiedlerStullBlockSet a) : ℝ≥0∞) ≤
        (2 : ℝ≥0∞)^((k + L) + (k + L) / 400) := by
  classical
  obtain ⟨M, hM, hcoeff⟩ := exists_fiedlerStullBlockSlope_bound
  obtain ⟨L, hL⟩ := exists_nat_gt (1 + M)
  have htwo : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hconst : (1 + M) * ((2 : ℝ)⁻¹)^L ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (hL.le.trans htwo)
  refine ⟨L, fun k => ?_⟩
  let r := k + L
  let S : Finset PlanePoint := (univ : Finset (Fin (2^r) × Fin (2^(r / 400)))).image
    (fun ij => fiedlerStullBlockPoint a (gridValue (r / 400) ij.2) (gridValue r ij.1))
  have hrad : (1 + M) * dyadicRadius r ≤ dyadicRadius k := by
    change (1 + M) * ((2 : ℝ)⁻¹)^(k + L) ≤ ((2 : ℝ)⁻¹)^k
    rw [pow_add, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hconst
  have hcov : Metric.IsCover (dyadicRadius k).toNNReal (fiedlerStullBlockSet a) (S : Set PlanePoint) := by
    intro z hz
    obtain ⟨φ, hz⟩ := mem_iUnion.mp hz
    obtain ⟨hφ, hz⟩ := mem_iUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hφ₀ : φ ∈ Ico (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hφ.1,
      hφ.2.trans_lt (by norm_num)⟩
    obtain ⟨i, hi⟩ := fiedlerStullBlockFloor_grid x hx r
    obtain ⟨j, hj⟩ := fiedlerStullBlockFloor_grid φ hφ₀ (r / 400)
    have hc :
        fiedlerStullBlockPoint a (fiedlerStullBlockFloor φ (r / 400))
          (fiedlerStullBlockFloor x r) =
        fiedlerStullBlockPoint a (gridValue (r / 400) j) (gridValue r i) := by
      simp only [hi, hj, gridValue]
    refine ⟨_, mem_coe.mpr (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩), ?_⟩
    rw [← hc, fiedlerStullBlockPoint_floor_angle]
    change edist (fiedlerStullBlockPoint a φ x)
      (fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x r)) ≤ _
    rw [edist_dist]
    have hdist := fiedlerStullBlockPoint_floor_dist ha hsep hM.le
      (fun n => hcoeff _ (fiedlerStullBlockFloor_mem_arc hφ (ha₂ n))) x r
    exact ENNReal.ofReal_le_ofReal (hdist.trans hrad)
  have hcard : S.card ≤ 2^(r + r / 400) := by
    have h := card_image_le (s := (univ : Finset (Fin (2^r) × Fin (2^(r / 400)))))
      (f := fun ij => fiedlerStullBlockPoint a (gridValue (r / 400) ij.2) (gridValue r ij.1))
    simpa only [S, card_univ, Fintype.card_prod, Fintype.card_fin, pow_add] using h
  have hnum : externalCoveringNumber (dyadicRadius k).toNNReal (fiedlerStullBlockSet a) ≤ S.card := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hcov.externalCoveringNumber_le_encard
  calc
    _ ≤ ((S.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hnum
    _ ≤ (2 : ℝ≥0∞)^((k + L) + (k + L) / 400) := by exact_mod_cast hcard

/-- The entire planar family has packing dimension at most `1 + 1/400`.
This family can be chosen before fixing any direction or oracle. -/
theorem fiedlerStullBlockSet_packing_le {a : ℕ → ℕ} (ha : StrictMono a)
    (ha₂ : ∀ n, 2 ≤ a n) (hsep : ∀ n, 10000 * a n ≤ 400 * a (n + 1)) :
    metricPackingDimension (fiedlerStullBlockSet a) ≤ ENNReal.ofReal (401/400 : ℝ) := by
  obtain ⟨L, hL⟩ := blockSet_covering ha ha₂ hsep
  refine (metricPackingDimension_le_upperBoxDimension _).trans ?_
  rw [packingEqModifiedUpperBox_coveringNumber]
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  by_cases hqt : q = ⊤
  · simp [hqt]
  let t := q.toNNReal
  have ht : (t : ℝ≥0∞) = q := ENNReal.coe_toNNReal hqt
  have hgap : (401/400 : ℝ) < (t : ℝ) := by
    rw [← ht, ← ENNReal.ofReal_coe_nnreal] at hq
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp hq
  rw [← ht]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (((401/400 : ℝ) * L) / ((t : ℝ) - 401/400))
  refine eventually_atTop.mpr ⟨N+1, fun k hk => ?_⟩
  have hk₀ : k ≠ 0 := by omega
  apply toENNReal_pressureRate_le_of_le_two_rpow hk₀
  refine (hL k).trans ?_
  rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
    ← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdiv : (((k + L) / 400 : ℕ) : ℝ) * 400 ≤ (k + L : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (k + L) 400
  have hN' : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have hbig := (div_lt_iff₀ (sub_pos.mpr hgap)).mp (hN.trans_le hN')
  push_cast at hdiv ⊢
  nlinarith

end

end Kolmogorov.PointToSet
