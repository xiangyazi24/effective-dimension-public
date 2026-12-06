/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeWeights
import EffectiveDimension.Oracle.LSCCalculus
import EffectiveDimension.Projections.OracleLSCCoding

/-!
# The cell weights are lower semicomputable and bound the complexity of the cell index

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

The candidate weight of the nodes near a cell index is a countable sum of computable nonnegative
rationals, so the cell weights are lower semicomputable. The coding theorem for lower
semicomputable summable weights then gives
`cellWeight q ≤ 2^(s(r) + C) 2^(-K(q))`, where `K(q)` is the prefix complexity of the binary code of
the index `q = (r, a)` and `s(r) = 2 ⌈log₂ (r + 2)⌉`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.LSCCalculus
open scoped Computability

noncomputable section

namespace MarkerTree

theorem cellWeight_lsc (A : Set ℕ) : IsLSCWeakIn A cellWeight := by
  have hf : IsLSCApproxIn A (fun p : List RawStage × CellIndex => (candF p : ℝ)) :=
    ⟨fun x => candF x.1, (computable_candF.comp Computable.fst).computableIn,
      fun _ _ => le_rfl, fun _ _ => le_rfl,
      fun _ q hq => ⟨0, by dsimp only at hq ⊢; exact_mod_cast hq⟩⟩
  exact IsLSCApproxIn.tsum (f := fun z q => (candF (z, q) : ℝ)) hf
    (fun z q => by exact_mod_cast candF_nonneg (z, q)) summable_candF

private theorem computable_scaleDyadic :
    Computable (fun r : ℕ => ratOfDyadic 1 (pinnedMeasureScale r)) := by
  have hscale : Computable pinnedMeasureScale :=
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_clogTwo.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))).to_comp
  exact computable_dyadic.comp hscale

theorem scaledWeight_lsc (A : Set ℕ) :
    IsLowerSemicomputableIn A
      (fun q : CellIndex => cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1) := by
  have ha : IsLSCApproxIn A cellWeight := (cellWeight_lsc A).approx
  have hb : IsLSCApproxIn A (fun q : CellIndex => (1 / 2 : ℝ) ^ pinnedMeasureScale q.1) := by
    refine ⟨fun z => ratOfDyadic 1 (pinnedMeasureScale z.1.1), ?_, fun _ _ => le_rfl,
      fun q t => ?_, fun q t ht => ⟨0, ?_⟩⟩
    · exact (computable_scaleDyadic.comp (Computable.fst.comp Computable.fst)).computableIn
    · simp [ratOfDyadic_one_cast]
    · dsimp only at ht ⊢
      have : (t : ℝ) < ((ratOfDyadic 1 (pinnedMeasureScale q.1) : ℚ) : ℝ) := by
        rw [ratOfDyadic_one_cast]; exact ht
      exact_mod_cast this
  exact (ha.mul hb cellWeight_nonneg (fun q => by positivity)).lsc

/-- The cell weight of an index is at most `2^(s(r) + C)` times `2^(-K)` of its code. -/
theorem cellWeight_le_complexity (A : Set ℕ) :
    ∃ C : ℕ, ∀ q : CellIndex,
      cellWeight q ≤ (2 : ℝ) ^ (pinnedMeasureScale q.1 + C) *
        (1 / 2 : ℝ) ^ oracleComplexity A (natBits (@Encodable.encode _ Primcodable.toEncodable q)) := by
  obtain ⟨C, hC⟩ := oracle_coding_of_lsc A
    (fun q : CellIndex => cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1)
    (fun q => mul_nonneg (cellWeight_nonneg q) (by positivity)) (scaledWeight_lsc A)
    summable_cellWeight_scale
  refine ⟨C, fun q => ?_⟩
  by_cases h0 : cellWeight q = 0
  · rw [h0]; positivity
  have hpos : 0 < cellWeight q := lt_of_le_of_ne (cellWeight_nonneg q) (Ne.symm h0)
  have hp : 0 < cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1 := by positivity
  have h1 := hC q hp
  obtain ⟨K, hK⟩ : ∃ K, K = oracleComplexity A (natBits (@Encodable.encode _ Primcodable.toEncodable q)) := ⟨_, rfl⟩
  rw [← hK] at h1 ⊢
  rw [Real.logb_inv] at h1
  have h2 : Real.logb 2 (cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1) ≤ (C : ℝ) - K := by
    linarith
  have h3 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hp).mp h2
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at h3
  have h4 : (2 : ℝ) ^ pinnedMeasureScale q.1 * ((1 / 2 : ℝ) ^ pinnedMeasureScale q.1) = 1 := by
    rw [← mul_pow]; norm_num
  calc cellWeight q = (cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1) *
        (2 : ℝ) ^ pinnedMeasureScale q.1 := by
        rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), h4, mul_one]
    _ ≤ ((2 : ℝ) ^ C / 2 ^ K) * (2 : ℝ) ^ pinnedMeasureScale q.1 := by gcongr
    _ = _ := by
        rw [pow_add, one_div, inv_pow]
        field_simp

end MarkerTree

end

end Kolmogorov.PointToSet
