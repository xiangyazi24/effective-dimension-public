/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropyRounding

/-!
# Feasible grid scores and certified errors

Fiedler–Stull, arXiv:2309.11701, Lemma 39. The interval differences of an
accepted code are the exact marginals of a feasible terminal CDF. Conversely
rounding any feasible CDF approximates its weighted entropy at all depths.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Finset

/-- The normalized cumulative distribution represented by an accepted code. -/
noncomputable def frostmanGridCDF {cap : ℕ × ℕ → ℚ} {N Q c : ℕ}
    (hc : frostmanGridAccept cap N Q c = true) : FrostmanCDFLevel N := by
  have hs := (frostmanGridAccept_spec cap N Q c).mp hc
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hs.1
  let d := frostmanGridDigit Q c
  let v (i : Fin (4^N+1)) : Set.Icc (0:ℝ) 1 := ⟨(d i : ℝ) / Q,
    div_nonneg (Nat.cast_nonneg _) hQ.le, (div_le_one hQ).mpr (by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos Q))))⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hij
    change (d i : ℝ) / Q ≤ (d j : ℝ) / Q
    apply div_le_div_of_nonneg_right _ hQ.le
    have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 4^N) : d i ≤ d j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (frostmanGridAccept_mono cap hc (by omega))
    exact_mod_cast hm _ _ hij (Nat.le_of_lt_succ j.isLt)
  · change (d 0 : ℝ) / Q = 0
    rw [show d 0 = 0 from hs.2.1, Nat.cast_zero, zero_div]
  · change (d (4^N) : ℝ) / Q = 1
    rw [show d (4^N) = Q from hs.2.2.1, div_self hQ.ne']

/-- Every prefix mass of the normalized distribution is the rational grid mass. -/
theorem frostmanGridCDF_mass {cap : ℕ × ℕ → ℚ} {N Q c k : ℕ}
    (hc : frostmanGridAccept cap N Q c = true) (hk : k ≤ N) (i : Fin (4^k)) :
    frostmanCDFMass (frostmanCDFPrefix hk (frostmanGridCDF hc)) i =
      (frostmanGridMass N Q c k i : ℝ) := by
  change _ / _ - _ / _ = _
  simp only [frostmanGridMass, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, sub_div]
  rfl

/-- The grid acceptance test enforces all ancestral caps. -/
theorem frostmanGridCDF_feasible {cap : ℕ × ℕ → ℚ} {N Q c : ℕ}
    (hc : frostmanGridAccept cap N Q c = true) :
    FrostmanCDFFeasible (fun k i => cap (k,i)) (frostmanGridCDF hc) := by
  intro k hk i
  rw [frostmanGridCDF_mass]
  have h := ((frostmanGridAccept_spec cap N Q c).mp hc).2.2.2 k hk i i.isLt
  exact_mod_cast h.2

/-- The entropy of a grid vector agrees with the score of its terminal CDF. -/
theorem frostmanGridCDF_score {cap : ℕ × ℕ → ℚ} {n Q c : ℕ}
    (hc : frostmanGridAccept cap (n+1) Q c = true) :
    frostmanCDFTerminalScore (frostmanGridCDF hc) = frostmanGridRealScore (n+1) Q c := by
  unfold frostmanCDFTerminalScore frostmanEntropyPartial frostmanGridRealScore
  apply sum_congr rfl
  intro j hj
  have hle := Nat.succ_le_of_lt (mem_range.mp hj)
  simp only [frostmanEntropyTerm, cylinderMarginalEntropy, frostmanCDFArrayMass,
    frostmanCDFExtended_of_le _ hle, entropyDist, frostmanGridCDF_mass, div_eq_mul_inv,
    Nat.cast_add, Nat.cast_one]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => negMulLog2 (frostmanGridMass (n+1) Q c (j+1) i : ℝ)) _

private theorem frostmanCDFMass_mem_unit {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4^k)) :
    frostmanCDFMass C i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨frostmanCDFMass_nonneg C i, ?_⟩
  rw [← frostmanCDFMass_sum C]
  exact Finset.single_le_sum (fun a _ => frostmanCDFMass_nonneg C a) (mem_univ i)

/-- Uniform coordinate error controls the full truncated score. -/
theorem frostmanCDFTerminalScore_error {n : ℕ} (C D : FrostmanCDFLevel (n+1)) {δ : ℝ}
    (_hδ : 0 ≤ δ)
    (h : ∀ k (hk : k ≤ n+1) (i : Fin (4^k)),
      |frostmanCDFMass (frostmanCDFPrefix hk C) i - frostmanCDFMass (frostmanCDFPrefix hk D) i| ≤ δ) :
    |frostmanCDFTerminalScore C - frostmanCDFTerminalScore D| ≤
      ((n+1 : ℕ) : ℝ) * (4:ℝ)^(n+1) * (4 * Real.sqrt δ) := by
  unfold frostmanCDFTerminalScore frostmanEntropyPartial
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n+1), (4:ℝ)^(n+1) * (4 * Real.sqrt δ) := by
      apply sum_le_sum
      intro j hj
      have hk := Nat.succ_le_of_lt (mem_range.mp hj)
      have He := entropyDist_abs_sub_le_of_coordinate_bound _ _
        (frostmanCDFMass_mem_unit (frostmanCDFPrefix hk C))
        (frostmanCDFMass_mem_unit (frostmanCDFPrefix hk D)) (h _ hk)
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at He
      simp only [frostmanEntropyTerm, cylinderMarginalEntropy, frostmanCDFArrayMass,
        frostmanCDFExtended_of_le _ hk, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ)+1)^4)]
      have hd : (1:ℝ) ≤ ((j : ℝ)+1)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      exact (div_le_self (abs_nonneg _) hd).trans (He.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity)))
    _ = _ := by simp [mul_assoc]

end Kolmogorov.PointToSet
