/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.HamelBasis
import EffectiveDimension.Hamel.SparseBinarySpan
import EffectiveDimension.Hamel.CantorSliceDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension bounds for Hamel bases

Spanning carriers, maximal independent subsets, and the mass-distribution
criterion in Lutz–Qi–Yu (2024), Theorem 1, with the alternating
binary masks with endpoint schedule `m_k = 2^(k^2)-1`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The union of one alternating binary image and the free-digit set
has Hausdorff dimension at most the retained-digit density.
Lutz–Qi–Yu (2024), Theorem 1, upper bound. -/
theorem dimH_union_carrier {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dimH (binaryImage (hamelMask 0) ∪ hamelCantorSet s) ≤
      ENNReal.ofReal s := by
  rw [dimH_union, dimH_binaryImage_mask_eq_zero,
    dimH_hamelCantorSet hs0 hs1]
  exact max_le bot_le le_rfl

private theorem binaryImage_subset_hamelCantorSet_of_one_le
    {s : ℝ} (hs : 1 ≤ s) (M : Set ℕ) :
    binaryImage M ⊆ hamelCantorSet s := by
  classical
  have hmask (i : ℕ) : i ∈ hamelCantorMask s := by
    change ⌊s * (i : ℝ)⌋ < ⌊s * ((i + 1 : ℕ) : ℝ)⌋
    have hle :
        ⌊s * (i : ℝ)⌋ + 1 ≤
          ⌊s * ((i + 1 : ℕ) : ℝ)⌋ := by
      rw [← Int.floor_add_one]
      apply Int.floor_mono
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith only [hs]
    omega
  intro x hx
  obtain ⟨b, hb⟩ := (mem_binaryImage_iff M x).mp hx
  change x ∈ binaryImage (hamelCantorMask s)
  apply (mem_binaryImage_iff (hamelCantorMask s) x).mpr
  refine ⟨fun i => if i ∈ M then b i else false, ?_⟩
  calc
    binaryReal (fun i => if i ∈ hamelCantorMask s then
        (if i ∈ M then b i else false) else false) =
        binaryReal (fun i => if i ∈ M then b i else false) := by
      apply congrArg binaryReal
      funext i
      simp only [ite_eq_left (hmask i)]
    _ = x := hb

/-- If the free-digit parameter is at least one, its union with
one alternating binary image spans the reals over the rationals.
Lutz–Qi–Yu (2024), Theorem 1, spanning step. -/
theorem span_carrier_eq_top {s : ℝ} (hs : 1 ≤ s) :
    Submodule.span ℚ
      (binaryImage (hamelMask 0) ∪ hamelCantorSet s) = ⊤ := by
  apply top_unique
  rw [← span_binaryImage_masks_eq_top]
  apply span_mono_of_subset
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr
      (binaryImage_subset_hamelCantorSet_of_one_le hs (hamelMask 1) hx)

/-- Both alternating binary images together with the free-digit set
form a rationally spanning carrier for the prescribed-dimension construction.
Lutz–Qi–Yu (2024), Theorem 1, carrier construction. -/
def hamelSpanningCarrier (s : ℝ) : Set ℝ :=
  (binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1)) ∪
    hamelCantorSet s

/-- The union of the two alternating binary images has Hausdorff
dimension zero. Lutz–Qi–Yu (2024), Theorem 1. -/
theorem dimH_binaryImage_masks_eq_zero :
    dimH (binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1)) = 0 := by
  rw [dimH_union, dimH_binaryImage_mask_eq_zero,
    dimH_binaryImage_mask_eq_zero, max_self]

/-- The spanning carrier has Hausdorff dimension equal to the
retained-digit density. Lutz–Qi–Yu (2024), Theorem 1. -/
theorem dimH_hamelSpanningCarrier {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dimH (hamelSpanningCarrier s) = ENNReal.ofReal s := by
  rw [hamelSpanningCarrier, dimH_union,
    dimH_binaryImage_masks_eq_zero, dimH_hamelCantorSet hs0 hs1]
  exact max_eq_right bot_le

/-- Adjoining the free-digit set to the two alternating binary images
preserves their rational spanning property.
Lutz–Qi–Yu (2024), Theorem 1, spanning step. -/
theorem span_hamelSpanningCarrier_eq_top (s : ℝ) :
    Submodule.span ℚ (hamelSpanningCarrier s) = ⊤ := by
  apply top_unique
  rw [← span_binaryImage_masks_eq_top]
  exact span_mono_of_subset
    (show binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1) ⊆
      hamelSpanningCarrier s from fun _ hx => Or.inl hx)

/-- Every rationally spanning set of reals contains a Hamel basis,
by the maximal independent subset theorem.
Lutz–Qi–Yu (2024), Theorem 1, basis extraction. -/
theorem exists_hamelBasis_subset_of_span_eq_top
    {C : Set ℝ} (hC : Submodule.span ℚ C = ⊤) :
    ∃ B : Set ℝ, B ⊆ C ∧ IsHamelBasis B := by
  obtain ⟨B, hBC, hspan, hli⟩ := exists_linearIndependent ℚ C
  refine ⟨B, hBC, ?_⟩
  exact ⟨hli, hspan.trans hC⟩

/-- The spanning carrier contains a Hamel basis whose Hausdorff
dimension is at most the retained-digit density.
Lutz–Qi–Yu (2024), Theorem 1, upper bound. -/
theorem exists_hamelBasis_subset_spanningCarrier {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ B : Set ℝ, B ⊆ hamelSpanningCarrier s ∧
      IsHamelBasis B ∧ dimH B ≤ ENNReal.ofReal s := by
  obtain ⟨B, hBC, hB⟩ :=
    exists_hamelBasis_subset_of_span_eq_top
      (span_hamelSpanningCarrier_eq_top s)
  refine ⟨B, hBC, hB, ?_⟩
  calc
    dimH B ≤ dimH (hamelSpanningCarrier s) := dimH_mono hBC
    _ = ENNReal.ofReal s := dimH_hamelSpanningCarrier hs0 hs1

/-- For each parameter in the unit interval there is a Hamel basis
whose Hausdorff dimension is at most that parameter.
Lutz–Qi–Yu (2024), Theorem 1, upper-bound existence assertion. -/
theorem exists_hamelBasis_dimension {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ B : Set ℝ, IsHamelBasis B ∧ dimH B ≤ ENNReal.ofReal s := by
  obtain ⟨B, _, hB, hdim⟩ :=
    exists_hamelBasis_subset_spanningCarrier hs0 hs1
  exact ⟨B, hB, hdim⟩

/-- The two alternating binary images contain a Hamel basis of
Hausdorff dimension exactly zero.
Lutz–Qi–Yu (2024), Theorem 1, zero-dimensional case. -/
theorem exists_hamelBasis_dimension_zero :
    ∃ B : Set ℝ,
      B ⊆ binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1) ∧
      IsHamelBasis B ∧ dimH B = 0 := by
  obtain ⟨B, hBC, hB⟩ :=
    exists_hamelBasis_subset_of_span_eq_top span_binaryImage_masks_eq_top
  refine ⟨B, hBC, hB, le_antisymm ?_ bot_le⟩
  calc
    dimH B ≤
        dimH (binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1)) :=
      dimH_mono hBC
    _ = 0 := dimH_binaryImage_masks_eq_zero

/-- At positive retained-digit density the Cantor probability measure
obeys a Frostman ball bound with constant six times two to that density.
Lutz–Qi–Yu (2024), Theorem 1, mass-distribution estimate. -/
theorem hamelCantorMeasure_frostman {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    MetricFrostmanBallBound (hamelCantorMeasure s)
      ⟨s, hs0.le⟩ (6 * (2 : ℝ) ^ s) := by
  refine ⟨hs0, by positivity, ?_⟩
  intro x r hr
  change hamelCantorMeasure s (Metric.ball x r) ≤
    ENNReal.ofReal ((6 * (2 : ℝ) ^ s) * r ^ s)
  have heq : (6 * (2 : ℝ) ^ s) * r ^ s = 6 * (2 * r) ^ s := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    ring
  rw [heq]
  by_cases hsmall : 2 * r < 1
  · have he : (x + r) - (x - r) = 2 * r := by ring
    calc
      hamelCantorMeasure s (Metric.ball x r) ≤
          hamelCantorMeasure s (Set.Icc (x - r) (x + r)) :=
        measure_mono (by
          rw [Real.ball_eq_Ioo]
          exact Set.Ioo_subset_Icc_self)
      _ ≤ ENNReal.ofReal (6 * ((x + r) - (x - r)) ^ s) :=
        hamelCantorMeasure_Icc hs0.le hs1 (by linarith) (by linarith)
      _ = ENNReal.ofReal (6 * (2 * r) ^ s) := by rw [he]
  · have hp : (1 : ℝ) ≤ (2 * r) ^ s := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (le_of_not_gt hsmall) hs0.le
    calc
      hamelCantorMeasure s (Metric.ball x r) ≤
          hamelCantorMeasure s Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := hamelCantorMeasure_univ s
      _ = ENNReal.ofReal (1 : ℝ) := by simp
      _ ≤ ENNReal.ofReal (6 * (2 * r) ^ s) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- A set below the retained-digit density has zero Cantor measure.
Lutz–Qi–Yu (2024), Theorem 1, mass-distribution criterion. -/
theorem hamelCantorMeasure_eq_zero_of_dimH_lt
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {B : Set ℝ} (hB : dimH B < ENNReal.ofReal s) :
    hamelCantorMeasure s B = 0 := by
  apply (hamelCantorMeasure_frostman hs0 hs1).measure_zero_of_dimH_lt
  convert hB using 2
  exact (ENNReal.ofReal_eq_coe_nnreal hs0.le).symm

/-- Nonzero retained-digit mass forces Hausdorff dimension at least
the retained-digit density. The free-digit set itself has mass one.
Lutz–Qi–Yu (2024), Theorem 1, mass-distribution lower bound. -/
theorem le_dimH_of_hamelCantorMeasure_ne_zero
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {B : Set ℝ} (hB : hamelCantorMeasure s B ≠ 0) :
    ENNReal.ofReal s ≤ dimH B := by
  rcases hs0.eq_or_lt with hzero | hpos
  · subst s
    simp
  · apply le_of_not_gt
    intro hdim
    exact hB (hamelCantorMeasure_eq_zero_of_dimH_lt hpos hs1 hdim)

/-- At each positive parameter the spanning carrier contains a
zero-dimensional Hamel basis with zero retained-digit mass.
Lutz–Qi–Yu (2024), Theorem 1, distinction between basis extraction
and the Hausdorff-dimension lower bound. -/
theorem exists_hamelBasis_zero_mass {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ B : Set ℝ, IsHamelBasis B ∧ B ⊆ hamelSpanningCarrier s ∧
      dimH B = 0 ∧ hamelCantorMeasure s B = 0 := by
  obtain ⟨B, hBC, hB, hdim⟩ := exists_hamelBasis_dimension_zero
  refine ⟨B, hB, ?_, hdim, ?_⟩
  · intro x hx
    exact Or.inl (hBC hx)
  · apply hamelCantorMeasure_eq_zero_of_dimH_lt hs0 hs1
    rw [hdim]
    exact ENNReal.ofReal_pos.mpr hs0

end

end Kolmogorov.PointToSet

