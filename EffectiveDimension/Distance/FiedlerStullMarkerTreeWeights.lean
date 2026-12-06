/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeComputable
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget

/-!
# The cell weights of the candidate tree

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

For a dyadic cell index `q = (r, a)` the cell weight `cellWeight q` is the total candidate weight
of the nodes of depth `nOf r` whose fine centre lies within three cells of the cell with index `a`
at precision `r`. For each `r` the weights over all `a` add up to at most `49`, so the weights
`cellWeight q · 2^(-s(r))` are summable.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

/-- The index set of dyadic cells: precision and integer corner. -/
abbrev CellIndex := ℕ × (Fin 2 → ℤ)

theorem candF_nonneg (p : List RawStage × CellIndex) : 0 ≤ candF p := by
  unfold candF
  cases candNearB p.1 p.2.1 p.2.2 <;> simp

/-- A node near a cell index is a candidate node of depth `nOf r`. -/
theorem mem_candNodes_of_near {z : List RawStage} {r : ℕ} {a : Fin 2 → ℤ}
    (h : candNearB z r a = true) : z ∈ candNodes (nOf r) := by
  unfold candNearB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_candNodes.mpr ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem candF_of_near {z : List RawStage} {r : ℕ} {a : Fin 2 → ℤ}
    (h : candNearB z r a = true) : (candF (z, (r, a)) : ℝ) = candWeight z := by
  unfold candF
  simp only [h, Bool.cond_true]
  unfold candWeight
  push_cast
  rw [one_div, inv_pow]

theorem candF_of_not_near {z : List RawStage} {r : ℕ} {a : Fin 2 → ℤ}
    (h : candNearB z r a = false) : candF (z, (r, a)) = 0 := by
  unfold candF
  simp [h]

/-- The weight of the nodes near the cell index `q`. -/
def cellWeight (q : CellIndex) : ℝ := ∑' z : List RawStage, (candF (z, q) : ℝ)

theorem candF_support (q : CellIndex) :
    ∀ z ∉ candNodes (nOf q.1), (candF (z, q) : ℝ) = 0 := by
  intro z hz
  have : candNearB z q.1 q.2 = false := by
    by_contra h
    exact hz (mem_candNodes_of_near (by simpa using h))
  simp [candF_of_not_near this]

theorem cellWeight_eq_sum (q : CellIndex) :
    cellWeight q = ∑ z ∈ candNodes (nOf q.1), (candF (z, q) : ℝ) :=
  tsum_eq_sum (candF_support q)

theorem summable_candF (q : CellIndex) : Summable (fun z : List RawStage => (candF (z, q) : ℝ)) :=
  summable_of_ne_finset_zero (candF_support q)

theorem cellWeight_nonneg (q : CellIndex) : 0 ≤ cellWeight q :=
  tsum_nonneg fun z => by exact_mod_cast candF_nonneg (z, q)

/-- At most `49` cell indices are near a given node at a given precision. -/
theorem card_near_le (z : List RawStage) (r : ℕ) (T : Finset (Fin 2 → ℤ)) :
    (T.filter fun a => candNearB z r a = true).card ≤ 49 := by
  classical
  let c : Fin 2 → ℤ := ![(cell0 z r : ℤ), (cell1 z r : ℤ)]
  have hsub : T.filter (fun a => candNearB z r a = true) ⊆
      Fintype.piFinset (fun j : Fin 2 => Finset.Icc (c j - 3) (c j + 3)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h := ha.2
    unfold candNearB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have e1 : ((a 0 : ℤ) : ℚ) - 3 ≤ (cell0 z r : ℚ) := by simpa using h1
    have e2 : (cell0 z r : ℚ) ≤ ((a 0 : ℤ) : ℚ) + 3 := h2
    have e3 : ((a 1 : ℤ) : ℚ) - 3 ≤ (cell1 z r : ℚ) := by simpa using h3
    have e4 : (cell1 z r : ℚ) ≤ ((a 1 : ℤ) : ℚ) + 3 := h4
    have i1 : (a 0) - 3 ≤ (cell0 z r : ℤ) := by exact_mod_cast e1
    have i2 : (cell0 z r : ℤ) ≤ (a 0) + 3 := by exact_mod_cast e2
    have i3 : (a 1) - 3 ≤ (cell1 z r : ℤ) := by exact_mod_cast e3
    have i4 : (cell1 z r : ℤ) ≤ (a 1) + 3 := by exact_mod_cast e4
    fin_cases j
    · simp only [c]
      constructor <;> simp <;> omega
    · simp only [c]
      constructor <;> simp <;> omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have h7 : ∀ m : ℤ, (Finset.Icc (m - 3) (m + 3)).card = 7 := by
    intro m
    rw [Int.card_Icc]
    omega
  simp [h7]

theorem candWeight_nonneg (z : List RawStage) : 0 ≤ candWeight z := by
  unfold candWeight; positivity

/-- For each precision the cell weights over any finite set of corners add up to at most `49`. -/
theorem sum_cellWeight_le (r : ℕ) (T : Finset (Fin 2 → ℤ)) :
    ∑ a ∈ T, cellWeight (r, a) ≤ 49 := by
  classical
  have hC : ∀ a, cellWeight (r, a) = ∑ z ∈ candNodes (nOf r), (candF (z, (r, a)) : ℝ) :=
    fun a => cellWeight_eq_sum (r, a)
  rw [Finset.sum_congr rfl fun a _ => hC a, Finset.sum_comm]
  have key : ∀ z : List RawStage, ∑ a ∈ T, (candF (z, (r, a)) : ℝ) ≤ 49 * candWeight z := by
    intro z
    have hz : ∀ a ∈ T, (candF (z, (r, a)) : ℝ) =
        if candNearB z r a = true then candWeight z else 0 := by
      intro a _
      by_cases h : candNearB z r a = true
      · simp [h, candF_of_near h]
      · have h' : candNearB z r a = false := by simpa using h
        simp [h', candF_of_not_near h']
    rw [Finset.sum_congr rfl hz, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_le z r T)
      (candWeight_nonneg z)
  calc ∑ z ∈ candNodes (nOf r), ∑ a ∈ T, (candF (z, (r, a)) : ℝ)
      ≤ ∑ z ∈ candNodes (nOf r), 49 * candWeight z := Finset.sum_le_sum fun z _ => key z
    _ = 49 := by rw [← Finset.mul_sum, sum_candNodes, mul_one]

theorem summable_scale : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ pinnedMeasureScale r) := by
  have h := ENNReal.summable_toReal pinnedMeasureScale_mass.ne
  refine h.congr fun r => ?_
  simp [ENNReal.toReal_pow, ENNReal.toReal_inv, one_div]

/-- The cell weights, scaled by `2^(-s(r))`, are summable over all cell indices. -/
theorem summable_cellWeight_scale :
    Summable (fun q : CellIndex => cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1) := by
  have hnn : 0 ≤ fun q : CellIndex => cellWeight q * (1 / 2 : ℝ) ^ pinnedMeasureScale q.1 :=
    fun q => mul_nonneg (cellWeight_nonneg q) (by positivity)
  have hrow : ∀ r : ℕ, Summable (fun a : Fin 2 → ℤ =>
      cellWeight (r, a) * (1 / 2 : ℝ) ^ pinnedMeasureScale r) := by
    intro r
    refine summable_of_sum_le (c := 49 * (1 / 2 : ℝ) ^ pinnedMeasureScale r)
      (fun a => mul_nonneg (cellWeight_nonneg _) (by positivity)) fun u => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_cellWeight_le r u) (by positivity)
  refine (summable_prod_of_nonneg hnn).mpr ⟨hrow, ?_⟩
  refine Summable.of_nonneg_of_le (fun r => tsum_nonneg fun a =>
    mul_nonneg (cellWeight_nonneg _) (by positivity)) (fun r => ?_)
    (summable_scale.mul_left 49)
  exact (hrow r).tsum_le_of_sum_le fun u => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_cellWeight_le r u) (by positivity)

end MarkerTree

end

end Kolmogorov.PointToSet
