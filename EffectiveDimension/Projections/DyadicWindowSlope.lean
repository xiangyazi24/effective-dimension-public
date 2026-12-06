/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Finite, positive-precision complexity windows -/

namespace Kolmogorov.PointToSet

/-- Positive natural precisions in the prescribed fractional window. -/
noncomputable def dyadicComplexityWindow (θ : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈θ*(n:ℝ)⌉₊ n).filter fun m => 0 < m

/-- A precision lies in the window exactly when it is positive, at least `θ n`, and at most `n`. -/
theorem mem_dyadicComplexityWindow {θ : ℝ} {n m : ℕ} :
    m ∈ dyadicComplexityWindow θ n ↔ 0 < m ∧ θ*(n:ℝ) ≤ m ∧ m ≤ n := by
  simp only [dyadicComplexityWindow,Finset.mem_filter,Finset.mem_Icc,Nat.ceil_le]
  tauto

/-- For `θ ≤ 1` and `n > 0` the top precision `n` belongs to the window. -/
theorem dyadicComplexityWindow_top {θ : ℝ} {n : ℕ} (hθ : θ ≤ 1) (hn : 0 < n) :
    n ∈ dyadicComplexityWindow θ n :=
  mem_dyadicComplexityWindow.mpr
    ⟨hn, by simpa using mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α:=ℝ) n), le_rfl⟩

/-- The finite minimum of address complexity per bit of precision.
The default on empty input is only to totalize the helper. -/
noncomputable def dyadicWindowSlope (A : Set ℕ) (z : PlanePoint) (θ : ℝ) (n : ℕ) : ℝ := by
  classical
  let V := (dyadicComplexityWindow θ n).image (fun m =>
    (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ) / (m:ℝ))
  exact if h : V.Nonempty then V.min' h else 0

/-- The window slope is nonnegative. -/
theorem dyadicWindowSlope_nonneg (A : Set ℕ) (z : PlanePoint) (θ : ℝ) (n : ℕ) :
    0 ≤ dyadicWindowSlope A z θ n := by
  classical
  dsimp only [dyadicWindowSlope]
  split
  · rename_i h
    have he := Finset.min'_mem _ h
    obtain ⟨m,_,hm⟩ := Finset.mem_image.mp he
    rw [← hm]
    positivity
  · exact le_rfl

/-- The window slope times a precision `m` of the window is at most the address complexity at precision `m`. -/
theorem dyadicWindowSlope_mul_le_of_mem (A : Set ℕ) (z : PlanePoint)
    {θ : ℝ} {n m : ℕ} (hm : m ∈ dyadicComplexityWindow θ n) :
    dyadicWindowSlope A z θ n * (m:ℝ) ≤
      (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ) := by
  classical
  dsimp only [dyadicWindowSlope]
  have hV := Finset.mem_image_of_mem
    (f := fun m => (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ)/(m:ℝ)) hm
  rw [dite_eq_left (show _ from ⟨_,hV⟩)]
  exact (le_div_iff₀ (by exact_mod_cast (mem_dyadicComplexityWindow.mp hm).1)).mp
    (Finset.min'_le _ _ hV)

/-- For `θ ≤ 1` and `n > 0` the window slope is attained: it equals the address complexity per bit at some precision of the window. -/
theorem dyadicWindowSlope_eq_ratio (A : Set ℕ) (z : PlanePoint) {θ : ℝ} {n : ℕ}
    (hθ : θ ≤ 1) (hn : 0 < n) :
    ∃ m ∈ dyadicComplexityWindow θ n, dyadicWindowSlope A z θ n =
      (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ)/(m:ℝ) := by
  classical
  dsimp only [dyadicWindowSlope]
  have ht := dyadicComplexityWindow_top hθ hn
  have hh := Finset.mem_image_of_mem
    (f := fun m => (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ)/(m:ℝ)) ht
  have hV : ((dyadicComplexityWindow θ n).image (fun m =>
    (oracleComplexity A (dyadicCellWord m (FrostmanDyadic.coord m z)):ℝ)/(m:ℝ))).Nonempty :=
    ⟨_,hh⟩
  rw [dite_eq_left hV]
  obtain ⟨m,hm,he⟩ := Finset.mem_image.mp (Finset.min'_mem _ hV)
  exact ⟨m,hm,he.symm⟩

/-- The effect of the moving window cutoff is absorbed once the precision
threshold is large relative to the fixed fractional parameter. -/
theorem exists_scale_log_le_fraction (θ : ℝ) (hθ : 0 < θ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → Real.logb 2 ((n:ℝ)+2) ≤ θ*(n:ℝ) := by
  have h₁ := (Real.isLittleO_logb_id_atTop (b := 2)).def
    (show 0 < θ/3 by positivity)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp h₁
  obtain ⟨N,hN⟩ := exists_nat_ge a
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  intro n hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left 1 N).trans hn
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hb := ha ((n:ℝ)+2) (by linarith only [hN,hnN] : a ≤ (n:ℝ)+2)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ)+2)] at hb
  have hcap := mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 3*(n:ℝ) by linarith)
    (show 0 ≤ θ/3 by positivity)
  linarith only [le_abs_self (Real.logb 2 ((n:ℝ)+2)),hb,hcap]

end Kolmogorov.PointToSet
