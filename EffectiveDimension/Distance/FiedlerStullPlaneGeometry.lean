/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageUpper
import EffectiveDimension.Distance.FiedlerStullGridKraft

/-!
# Rational centres in the plane

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. The centre with index `q` of the
Euclidean presentation of the plane has coordinates `stageVec q`; coordinate differences are
bounded by the Euclidean distance, and the Euclidean distance by the sum of the coordinate
differences. Grid points with rational translation are centres.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- Coordinates of the centre with index `q`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem euclideanPresentation_ι_apply (q : ℕ) (t : Fin 2) :
    (euclideanPresentation 2).ι q t = (stageVec q t : ℝ) := by
  simp [euclideanPresentation, stageVec]

/-- Coordinates of the centre coded by a rational vector. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem ι_ratVecCode_apply (v : Fin 2 → ℚ) (t : Fin 2) :
    (euclideanPresentation 2).ι (ratVecCode v) t = (v t : ℝ) := by
  rw [euclideanPresentation_ι_apply, stageVec_ratVecCode]

/-- A coordinate difference is at most the Euclidean distance. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem abs_coord_sub_le_dist (x y : PlanePoint) (t : Fin 2) : |x t - y t| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  apply Real.abs_le_sqrt
  fin_cases t <;> simp <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- The Euclidean distance is at most the sum of the coordinate differences. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem dist_le_abs_add_abs (x y : PlanePoint) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), sq_abs (x 0 - y 0),
    sq_abs (x 1 - y 1)]

/-- A centre within a rational distance of a rational point has coordinates within that
distance. -/
theorem abs_stageVec_sub_lt (q : ℕ) (v : Fin 2 → ℚ) (t : Fin 2) {r : ℚ}
    (h : dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode v)) <
      (r : ℝ)) : |stageVec q t - v t| < r := by
  have h1 := abs_coord_sub_le_dist ((euclideanPresentation 2).ι q)
    ((euclideanPresentation 2).ι (ratVecCode v)) t
  rw [euclideanPresentation_ι_apply, ι_ratVecCode_apply] at h1
  have h2 : |(stageVec q t : ℝ) - (v t : ℝ)| < (r : ℝ) := lt_of_le_of_lt h1 h
  exact_mod_cast h2

/-- Grid points with rational translation and integer offsets are centres. -/
theorem gridPoint_eq_ι (P : Fin 2 → ℚ) (Q0 Q1 : ℝ) (H i j : ℕ)
    (h0 : (P 0 : ℝ) = Q0 + (i : ℝ) * dyadicRadius H)
    (h1 : (P 1 : ℝ) = Q1 + (j : ℝ) * dyadicRadius H) :
    (euclideanPresentation 2).ι (ratVecCode P) = gridPoint Q0 Q1 H i j := by
  ext t
  rw [ι_ratVecCode_apply]
  fin_cases t
  · simpa using h0
  · simpa using h1

end

end Kolmogorov.PointToSet
