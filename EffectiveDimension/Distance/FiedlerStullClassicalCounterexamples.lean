/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem5

/-!
# Classical counterexamples to the uncapped Fiedler–Stull bounds

Fiedler–Stull (arXiv:2309.11701v1), Theorems 1 and 5 and Corollary 2.
The whole plane realizes Hausdorff and packing dimension two. With
the lower cutoff 3/2, the printed expressions equal 15/14, whereas
every pinned distance set is a subset of the real line.

For Theorem 5 the two sets are both the whole plane, so the
identification of the target in the displayed bound is immaterial.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The uncapped expression printed in Fiedler–Stull (2309.11701),
Theorems 1 and 5, without the saturation at dimension one. -/
def fs2309PrintedClassicalBound (d D : ℝ) : ℝ :=
  d * (1 - (D-1)*(D-d)/(2*D^2+(2-4*d)*D+d^2+d-2))

private theorem plane_univ_analytic : AnalyticSet (Set.univ : Set PlanePoint) :=
  isClosed_univ.analyticSet

private theorem plane_univ_dimH : dimH (Set.univ : Set PlanePoint) = 2 := by
  rw [Real.dimH_univ_eq_finrank]
  simp [PlanePoint]

private theorem plane_univ_packing :
    metricPackingDimension (Set.univ : Set PlanePoint) = 2 := by
  apply le_antisymm (plane_packing_le_two _)
  exact plane_univ_dimH.ge.trans (plane_dimH_le_packing (Set.univ : Set PlanePoint))

private theorem plane_three_halves_lt_dimH :
    ENNReal.ofReal (3/2 : ℝ) < dimH (Set.univ : Set PlanePoint) := by
  rw [plane_univ_dimH, ← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

private theorem printed_classical_bound_value :
    fs2309PrintedClassicalBound (3/2) 2 = (15/14 : ℝ) := by
  norm_num [fs2309PrintedClassicalBound]

private theorem printed_corollary_bound_value :
    (3/2 : ℝ) * ((3/2 : ℝ)-4) / ((3/2 : ℝ)-5) = (15/14 : ℝ) := by
  norm_num

private theorem one_lt_printed_bound : (1 : ℝ≥0∞) < ENNReal.ofReal (15/14 : ℝ) := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

private theorem no_full_dimension_pins_above_one {c : ℝ≥0∞} (hc : 1 < c) :
    ¬ ∃ F ⊆ (Set.univ : Set PlanePoint),
      dimH F = dimH (Set.univ : Set PlanePoint) ∧ ∀ x ∈ F,
        c ≤ dimH (pinnedDistanceSet x Set.univ) := by
  rintro ⟨F, -, hdim, hpins⟩
  have hne : F.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, dimH_empty, plane_univ_dimH] at hdim
    exact (by norm_num : (0 : ℝ≥0∞) ≠ 2) hdim
  obtain ⟨x, hx⟩ := hne
  exact (not_le_of_gt hc) ((hpins x hx).trans (pinnedDistanceSet_dimH_le_one x _))

/-- Fiedler–Stull (2309.11701v1), Theorem 1: for the whole plane the
Hausdorff and packing dimensions are two, and the uncapped bound at
cutoff 3/2 is 15/14. No full-Hausdorff-dimensional subset of pins can
satisfy the claimed lower bound at every pin. -/
theorem fs2309_theorem1_counterexample :
    let E : Set PlanePoint := Set.univ
    let d : ℝ := 3/2
    AnalyticSet E ∧ 1 < d ∧ ENNReal.ofReal d < dimH E ∧
    metricPackingDimension E = 2 ∧
    ¬ ∃ F ⊆ E, dimH F = dimH E ∧ ∀ x ∈ F,
      ENNReal.ofReal (fs2309PrintedClassicalBound d
        (metricPackingDimension E).toReal) ≤ dimH (pinnedDistanceSet x E) := by
  dsimp only
  refine ⟨plane_univ_analytic, by norm_num, plane_three_halves_lt_dimH,
    plane_univ_packing, ?_⟩
  rw [plane_univ_packing, ENNReal.toReal_ofNat, printed_classical_bound_value]
  exact no_full_dimension_pins_above_one one_lt_printed_bound

/-- Fiedler–Stull (2309.11701v1), Corollary 2, is false without capping
its expression at one: at cutoff 3/2 the plane satisfies the hypotheses,
and the claimed lower bound is 15/14 at every selected pin. -/
theorem fs2309_corollary2_counterexample :
    let E : Set PlanePoint := Set.univ
    let d : ℝ := 3/2
    AnalyticSet E ∧ 1 < d ∧ ENNReal.ofReal d < dimH E ∧
    ¬ ∃ F ⊆ E, dimH F = dimH E ∧ ∀ x ∈ F,
      ENNReal.ofReal (d*(d-4)/(d-5)) ≤ dimH (pinnedDistanceSet x E) := by
  dsimp only
  refine ⟨plane_univ_analytic, by norm_num, plane_three_halves_lt_dimH, ?_⟩
  rw [printed_corollary_bound_value]
  exact no_full_dimension_pins_above_one one_lt_printed_bound

/-- Fiedler–Stull (2309.11701v1), Theorem 5: when both sets are the
whole plane, the pin cutoff is 3/2, the target dimension is two, and
the printed bound is 15/14. No full-Hausdorff-dimensional subset of
pins can satisfy that lower bound at every pin. -/
theorem fs2309_theorem5_counterexample :
    let X : Set PlanePoint := Set.univ
    let Y : Set PlanePoint := Set.univ
    let dx : ℝ := 3/2
    let dy : ℝ := 2
    let D := max (metricPackingDimension X).toReal
                 (metricPackingDimension Y).toReal
    AnalyticSet Y ∧ 1 < dy ∧ dimH Y = ENNReal.ofReal dy ∧
    1 < dx ∧ ENNReal.ofReal dx < dimH X ∧
    metricPackingDimension X = 2 ∧ metricPackingDimension Y = 2 ∧
    ¬ ∃ F ⊆ X, dimH F = dimH X ∧ ∀ x ∈ F,
      ENNReal.ofReal (fs2309PrintedClassicalBound (min dx dy) D) ≤
        dimH (pinnedDistanceSet x Y) := by
  dsimp only
  refine ⟨plane_univ_analytic, by norm_num, ?_, by norm_num,
    plane_three_halves_lt_dimH, plane_univ_packing, plane_univ_packing, ?_⟩
  · rw [plane_univ_dimH, ENNReal.ofReal_ofNat]
  · rw [plane_univ_packing, ENNReal.toReal_ofNat, max_self,
      min_eq_left (show (3/2 : ℝ) ≤ 2 by norm_num), printed_classical_bound_value]
    exact no_full_dimension_pins_above_one one_lt_printed_bound

end

end Kolmogorov.PointToSet
