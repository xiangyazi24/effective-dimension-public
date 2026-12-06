/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Kolmogorov.PointToSet

/-- If F starts at or below the level q and its value at r - 1 exceeds
q, then some index t with t + 1 < r satisfies F t ≤ q < F (t + 1). -/
theorem pinnedCrossing_exists (F : ℕ → ℝ) (q : ℝ) (r : ℕ)
    (hr : 1 ≤ r) (hzero : F 0 ≤ q) (hlast : q < F (r - 1)) :
    ∃ t : ℕ, t + 1 < r ∧ F t ≤ q ∧ q < F (t + 1) := by
  classical
  let S := (Finset.range r).filter (fun u => F u ≤ q)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hzero⟩⟩
  let t := S.max' hS
  have ht := Finset.mem_filter.mp (S.max'_mem hS)
  have htr := Finset.mem_range.mp ht.1
  have hne : t ≠ r - 1 := by
    intro h
    have hle : F t ≤ q := ht.2
    rw [h] at hle
    exact (not_le_of_gt hlast) hle
  have hsucc : t + 1 < r := by omega
  refine ⟨t, hsucc, ht.2, lt_of_not_ge ?_⟩
  intro h
  have hm : t + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, h⟩
  have := S.le_max' _ hm
  omega

/-- Under the crossing hypotheses, if F grows by at most b per step and
satisfies F u ≤ 2u + p below r, then a crossing index t of the level q
also has F t > q - b and t > (q - b - p) / 2. -/
theorem pinnedCrossing_overshoot (F : ℕ → ℝ) (q b p : ℝ) (r : ℕ)
    (hr : 1 ≤ r) (hzero : F 0 ≤ q) (hlast : q < F (r - 1))
    (hstep : ∀ u < r, F (u + 1) ≤ F u + b)
    (hprofile : ∀ u < r, F u ≤ 2 * (u : ℝ) + p) :
    ∃ t : ℕ, t + 1 < r ∧ F t ≤ q ∧ q < F (t + 1) ∧
      q - b < F t ∧ (q - b - p) / 2 < (t : ℝ) := by
  obtain ⟨t, ht, hle, hlt⟩ := pinnedCrossing_exists F q r hr hzero hlast
  have htr : t < r := by omega
  have hs := hstep t htr
  have hp := hprofile t htr
  exact ⟨t, ht, hle, hlt, by linarith, by linarith⟩

end Kolmogorov.PointToSet
