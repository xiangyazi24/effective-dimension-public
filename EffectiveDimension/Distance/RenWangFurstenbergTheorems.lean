/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangFurstenbergLines
import EffectiveDimension.Projections.OrthogonalExceptional

/-!
# Ren–Wang, Theorems 1.1 and 1.2

K. Ren and H. Wang, *Furstenberg sets estimate in the plane* (arXiv:2308.08819v3).

* Theorem 1.1. For `s ∈ (0, 1]` and `t ∈ (0, 2]`, every `(s, t)`-Furstenberg set `F ⊆ ℝ²` has
  `dim_H F ≥ min{s + t, (3s + t)/2, s + 1}`. A `(s, t)`-Furstenberg set is a set `F` for which some
  family `ℒ` of lines with `dim_H ℒ ≥ t` has `dim_H (F ∩ ℓ) ≥ s` for every `ℓ ∈ ℒ`; the dimension
  of `ℒ` is taken in the space `A(2,1)` of affine lines. The set `F` is arbitrary.
* Theorem 1.2. For a Borel set `K ⊆ ℝ²` and `0 ≤ u ≤ min{dim_H K, 1}`,
  `dim_H {θ ∈ S¹ : dim_H π_θ(K) < u} ≤ max{2u - dim_H K, 0}`, where `π_θ(x) = ⟨θ, x⟩`.

Theorem 1.1 is proved from the incidence estimate (Theorem 4.1) through the point-to-set principle
(`renWang_graph_dimH_lower`). Theorem 1.2 follows from the exceptional set estimate for orthogonal
projections already proved from the same incidence estimate.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The incidence exponent plus the section exponent is the minimum of the three Furstenberg
bounds: `s + min{t, (s + t)/2, 1} = min{s + t, (3s + t)/2, s + 1}`. -/
theorem add_phi_eq_min (s t : ℝ) :
    s + phi t s = min (s + t) (min ((3 * s + t) / 2) (s + 1)) := by
  unfold phi
  simp only [min_def]
  split_ifs <;> linarith

/-- Ren–Wang, Section 1: `F` is an `(s, t)`-Furstenberg set when a family `ℒ` of lines with
`dim_H ℒ ≥ t` has `dim_H (F ∩ ℓ) ≥ s` for every `ℓ ∈ ℒ`. -/
def IsRenWangFurstenbergSet (s t : ℝ) (F : Set PlanePoint) : Prop :=
  ∃ L : Set (Set PlanePoint), (∀ ℓ ∈ L, IsPlaneLine ℓ) ∧
    ENNReal.ofReal t ≤ dimH (lineFamilyParameters L) ∧
    ∀ ℓ ∈ L, ENNReal.ofReal s ≤ dimH (F ∩ ℓ)

/-- Ren–Wang, Theorem 1.1, as printed: for `s ∈ (0, 1]` and `t ∈ (0, 2]` every `(s, t)`-Furstenberg
set `F ⊆ ℝ²` has `dim_H F ≥ min{s + t, (3s + t)/2, s + 1}`. -/
def RenWangTheorem11Printed : Prop :=
  ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 2 → ∀ F : Set PlanePoint,
    IsRenWangFurstenbergSet s t F →
      ENNReal.ofReal (min (s + t) (min ((3 * s + t) / 2) (s + 1))) ≤ dimH F

/-- **Ren–Wang, Theorem 1.1** (the Furstenberg set conjecture in the plane). -/
theorem renWang_theorem11 : RenWangTheorem11Printed := by
  intro s t hs _ ht _ F hF
  obtain ⟨L, _, hdim, hsec⟩ := hF
  rw [← add_phi_eq_min]
  rcases graph_or_vertical_of_dimH_lineFamily hdim with h | h
  · exact renWang_graph_dimH_lower hs ht h
      (fun q hq => hsec {z : PlanePoint | z 1 = -(q 0) * z 0 + q 1} hq)
  · exact renWang_vertical_dimH_lower hs ht h
      (fun c hc => hsec {z : PlanePoint | z 0 = c} hc)

/-- Ren–Wang, Theorem 1.2, as printed: for a Borel set `K ⊆ ℝ²` and `0 ≤ u ≤ min{dim_H K, 1}`,
the set of directions `θ ∈ S¹` with `dim_H π_θ(K) < u` has Hausdorff dimension at most
`max{2u - dim_H K, 0}`. Here `π_θ(x) = ⟨θ, x⟩`. -/
def RenWangTheorem12Printed : Prop :=
  ∀ K : Set PlanePoint, MeasurableSet K → ∀ u : ℝ, 0 ≤ u →
    ENNReal.ofReal u ≤ min (dimH K) 1 →
      dimH {θ : PlanePoint | θ ∈ Metric.sphere (0 : PlanePoint) 1 ∧
          dimH ((fun z : PlanePoint => inner ℝ θ z) '' K) < ENNReal.ofReal u} ≤
        ENNReal.ofReal (max (2 * u - (dimH K).toReal) 0)

/-- **Ren–Wang, Theorem 1.2** (Oberlin's exceptional set conjecture for orthogonal projections). -/
theorem renWang_theorem12 : RenWangTheorem12Printed := by
  intro K hK u hu huK
  have hu1 : u ≤ 1 := ENNReal.ofReal_le_one.mp (le_min_iff.mp huK).2
  have huK' : u ≤ (dimH K).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (Real.dimH_ne_top K)).mp (le_min_iff.mp huK).1
  exact (csornyeiStull_orthogonal_exceptional hK hu huK' hu1).trans
    (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end

end Kolmogorov.PointToSet
