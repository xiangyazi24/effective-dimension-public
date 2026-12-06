/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.MonotoneComplexity.Dimension.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Exact metric cost of binary cylinders

The metric is explicitly Mathlib's first-difference metric, with distance
`(1 / 2)^n` at first disagreement `n`. The instance is local to this file;
importing this module does not silently change the metric on Cantor space.

The library already identifies its bitstring cylinders with `PiNat` cylinders;
this identification is reused here, and the exact diameter of a cylinder is
proved.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric
open scoped ENNReal

local instance : MetricSpace CantorSeq := PiNat.metricSpace

/-- Flipping exactly bit `n` realizes the scale of a cylinder of length `n`. -/
theorem dist_flip (x : CantorSeq) (n : ℕ) :
    dist x (Function.update x n (!x n)) = (1 / 2 : ℝ) ^ n := by
  classical
  let y := Function.update x n (!x n)
  have hbit : x n ≠ y n := by
    simp only [y, Function.update_self]
    cases x n <;> decide
  have hne : x ≠ y := fun h => hbit (congrFun h n)
  have hfirst : PiNat.firstDiff x y = n := by
    apply le_antisymm
    · by_contra h
      exact hbit (PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_not_ge h))
    · apply (PiNat.mem_cylinder_iff_le_firstDiff hne n).mp
      intro i hi
      simp [y, Function.update_of_ne hi.ne]
  change dist x y = _
  rw [PiNat.dist_eq_of_ne hne, hfirst]

/-- Binary cylinders have exactly the expected extended metric diameter. -/
theorem ediam_piNat_cylinder (x : CantorSeq) (n : ℕ) :
    Metric.ediam (PiNat.cylinder x n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  apply le_antisymm
  · apply Metric.ediam_le_of_forall_dist_le
    intro u hu v hv
    apply PiNat.mem_cylinder_iff_dist_le.mp
    intro i hi
    exact (hu i hi).trans (hv i hi).symm
  · have h := Metric.edist_le_ediam_of_mem
      (PiNat.self_mem_cylinder x n)
      (PiNat.update_mem_cylinder x n (!x n))
    rw [edist_dist, dist_flip] at h
    exact h

/-- Exact diameter for the already imported finite-bitstring cylinder. -/
theorem ediam_cantorCylinder (w : BitString) :
    Metric.ediam (cantorCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  rw [cantorCylinder_eq_piNat_cylinder, ediam_piNat_cylinder]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The probability-derived upstream cover weight equals the metric
Hausdorff cost for a nonempty cylinder, with no normalization factor. -/
theorem intervalAlphaMass_eq_ediam_rpow (α : ℝ) (w : BitString) :
    intervalAlphaMass α w = Metric.ediam (cantorCylinder w) ^ α := by
  rw [intervalAlphaMass_eq_inv_two_pow, ediam_cantorCylinder]

/-- Optional covers use zero cost for a missing interval. Positive exponents
are necessary for this formulation because the empty-set diameter is zero. -/
theorem coverAlphaMass_eq_ediam_rpow {α : ℝ} (hα : 0 < α)
    (w : Option BitString) :
    coverAlphaMass α w = Metric.ediam (w.elim ∅ cantorCylinder) ^ α := by
  cases w with
  | none => simp [ENNReal.zero_rpow_of_pos hα]
  | some w => exact intervalAlphaMass_eq_ediam_rpow α w

end

end EffectiveDimension.CantorMetric
