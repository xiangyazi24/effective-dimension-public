/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.Cylinders
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range

/-!
# Exact dyadic covering counts of Cantor space

The metric is the first-difference metric on Cantor space. A closed ball of
radius `2^(-n)` fixes `n` bits, and an open ball of radius `2^(-n)` fixes
`n + 1` bits; hence the covering numbers at dyadic radii equal the number of
prefixes of the corresponding length. ENat cardinalities are primary, and finiteness is established
separately before reading them as natural counts. Empty sets need no exception.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric Set
open scoped NNReal

local instance coveringNumbersMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-- The upstream cylinder bridge at the exact closed-ball radius. -/
theorem dist_le_dyadic_iff_prefix_eq {x y : CantorSeq} {n : ℕ} :
    dist x y ≤ (1 / 2 : ℝ) ^ n ↔ cantorPrefix x n = cantorPrefix y n := by
  rw [← PiNat.mem_cylinder_iff_dist_le, piNat_cylinder_eq_cantorCylinder]
  change IsCantorPrefix (cantorPrefix y n) x ↔ _
  simpa only [cantorPrefix_length] using
    isCantorPrefix_iff_cantorPrefix_eq (cantorPrefix y n) x

/-- The strict dyadic boundary fixes one more bit than the closed boundary. -/
theorem dist_lt_dyadic_iff_prefix_eq_succ {x y : CantorSeq} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔
      cantorPrefix x (n + 1) = cantorPrefix y (n + 1) := by
  constructor
  · intro h
    apply dist_le_dyadic_iff_prefix_eq.mp
    apply PiNat.mem_cylinder_iff_dist_le.mp
    intro i hi
    exact PiNat.apply_eq_of_dist_lt h (Nat.lt_succ_iff.mp hi)
  · intro h
    apply (dist_le_dyadic_iff_prefix_eq.mpr h).trans_lt
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos one_half_pos n) one_half_lt_one

theorem mem_closedBall_dyadic_iff_prefix_eq {x y : CantorSeq} {n : ℕ} :
    x ∈ closedBall y (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ↔
      cantorPrefix x n = cantorPrefix y n := by
  rw [Metric.mem_closedBall]
  simpa only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    (dist_le_dyadic_iff_prefix_eq (x := x) (y := y) (n := n))

/-- A dyadic metric cover is exactly coverage of every realized prefix. -/
theorem isCover_dyadic_iff_prefix_image_subset (A C : Set CantorSeq) (n : ℕ) :
    IsCover ((1 / 2 : ℝ≥0) ^ n) A C ↔
      (fun x => cantorPrefix x n) '' A ⊆ (fun x => cantorPrefix x n) '' C := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  constructor
  · intro h w hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (h hx)
    exact ⟨y, hy, (mem_closedBall_dyadic_iff_prefix_eq.mp hxy).symm⟩
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := h (Set.mem_image_of_mem (fun x => cantorPrefix x n) hx)
    exact Set.mem_iUnion₂.mpr
      ⟨y, hy, mem_closedBall_dyadic_iff_prefix_eq.mpr hxy.symm⟩

/-- Every cover needs at least one center for each realized prefix. -/
theorem prefix_encard_le_externalCoveringNumber_dyadic (A : Set CantorSeq) (n : ℕ) :
    ((fun x => cantorPrefix x n) '' A).encard ≤
      externalCoveringNumber ((1 / 2 : ℝ≥0) ^ n) A := by
  unfold externalCoveringNumber
  refine le_iInf fun C => le_iInf fun hC => ?_
  exact (Set.encard_le_encard
    ((isCover_dyadic_iff_prefix_image_subset A C n).mp hC)).trans
    (Set.encard_image_le (fun x => cantorPrefix x n) C)

/-- Mathlib's generic representative selection supplies actual centers in A. -/
theorem coveringNumber_dyadic_eq_prefix_encard (A : Set CantorSeq) (n : ℕ) :
    coveringNumber ((1 / 2 : ℝ≥0) ^ n) A =
      ((fun x => cantorPrefix x n) '' A).encard := by
  apply le_antisymm
  · obtain ⟨C, hCA, hinj, himage⟩ :=
      (Set.surjOn_image (fun x => cantorPrefix x n) A).exists_subset_injOn_image_eq
    have hcover : IsCover ((1 / 2 : ℝ≥0) ^ n) A C :=
      (isCover_dyadic_iff_prefix_image_subset A C n).mpr (by rw [himage])
    have hcard : C.encard = ((fun x => cantorPrefix x n) '' A).encard := by
      rw [← hinj.encard_image, himage]
    exact (hcover.coveringNumber_le_encard hCA).trans_eq hcard
  · exact (prefix_encard_le_externalCoveringNumber_dyadic A n).trans
      (externalCoveringNumber_le_coveringNumber _ _)

theorem externalCoveringNumber_dyadic_eq_prefix_encard (A : Set CantorSeq) (n : ℕ) :
    externalCoveringNumber ((1 / 2 : ℝ≥0) ^ n) A =
      ((fun x => cantorPrefix x n) '' A).encard := by
  apply le_antisymm
  · exact (externalCoveringNumber_le_coveringNumber _ _).trans_eq
      (coveringNumber_dyadic_eq_prefix_encard A n)
  · exact prefix_encard_le_externalCoveringNumber_dyadic A n

/-- The prefix image is finite even when A itself is infinite. -/
theorem finite_prefix_image (A : Set CantorSeq) (n : ℕ) :
    ((fun x => cantorPrefix x n) '' A).Finite := by
  apply (Set.finite_range (fun u : Fin n → Bool => List.ofFn u)).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun i => x i, rfl⟩

theorem coveringNumber_dyadic_ne_top (A : Set CantorSeq) (n : ℕ) :
    coveringNumber ((1 / 2 : ℝ≥0) ^ n) A ≠ ⊤ := by
  rw [coveringNumber_dyadic_eq_prefix_encard]
  exact (finite_prefix_image A n).encard_lt_top.ne

theorem externalCoveringNumber_dyadic_ne_top (A : Set CantorSeq) (n : ℕ) :
    externalCoveringNumber ((1 / 2 : ℝ≥0) ^ n) A ≠ ⊤ := by
  rw [externalCoveringNumber_dyadic_eq_prefix_encard]
  exact (finite_prefix_image A n).encard_lt_top.ne

/-- The preceding non-top theorem makes this natural count unambiguous. -/
theorem coveringNumber_dyadic_toNat_eq_prefix_ncard (A : Set CantorSeq) (n : ℕ) :
    (coveringNumber ((1 / 2 : ℝ≥0) ^ n) A).toNat =
      ((fun x => cantorPrefix x n) '' A).ncard := by
  rw [coveringNumber_dyadic_eq_prefix_encard]
  rfl

-- Edge cases: the empty set and a singleton.
example (n : ℕ) : coveringNumber ((1 / 2 : ℝ≥0) ^ n) (∅ : Set CantorSeq) = 0 := by
  rw [coveringNumber_dyadic_eq_prefix_encard]
  simp

example (x : CantorSeq) (n : ℕ) :
    coveringNumber ((1 / 2 : ℝ≥0) ^ n) ({x} : Set CantorSeq) = 1 := by
  rw [coveringNumber_dyadic_eq_prefix_encard]
  simp

end

end EffectiveDimension.CantorMetric
