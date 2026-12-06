/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.BiLipschitzInvariance
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Dimension along rational affine segments

For Stull, arXiv:2102.00134v3, Theorem 1 (Turetsky), rational segments
give low-dimensional points near every point of the separator. Their
nondegenerate parametrizations also give points of dimension exactly one.
-/

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory
open scoped Computability ENNReal

private noncomputable def rationalLineMap {n : ℕ} (p q : Fin n → ℚ) (t : RealPoint) :=
  AffineMap.lineMap (rationalEuclideanPoint p) (rationalEuclideanPoint q) (t 0)

private theorem rationalLineMap_computable {n : ℕ} (p q : Fin n → ℚ) :
    RationallyComputableMap 1 n (rationalLineMap p q) := by
  refine ⟨fun v i => v.1 0 * (q i - p i) + p i, ?_, ?_⟩
  · apply computable_rational_coordinates
    intro i
    have h : Computable (fun v : (Fin 1 → ℚ) × ℕ => v.1 0) :=
      Computable.fin_app.comp Computable.fst (Computable.const 0)
    exact computable₂_ratAdd.comp (computable₂_ratMul.comp h (Computable.const _)) (Computable.const _)
  · intro v k
    have he : rationalEuclideanPoint (fun i => v 0 * (q i - p i) + p i) =
        rationalLineMap p q (rationalEuclideanPoint v) := by
      apply PiLp.ext
      intro i
      simp only [rationalLineMap, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, rationalEuclideanPoint_apply, Rat.cast_add,
        Rat.cast_mul, Rat.cast_sub]
      ring
    rw [he, dist_self]
    exact dyadicRadius_pos k

private theorem isometry_oneCoordinate : Isometry (fun z : RealPoint => z 0) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [← euclideanOne_dist]
  have h (x : RealPoint) : euclideanOne (x 0) = x := by
    apply PiLp.ext
    exact fun i => congrArg x (Subsingleton.elim (0 : Fin 1) i)
  rw [h z, h w]

/-- A rational segment is parametrized by a computable Lipschitz map
from the real line, so each of its points has dimension at most one. -/
theorem turetsky_rationalSegment_dimension_le {n : ℕ} (p q : Fin n → ℚ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ segment ℝ (rationalEuclideanPoint p) (rationalEuclideanPoint q)) :
    (staticPointDimensions (euclideanPresentation n) ∅ z).1 ≤ 1 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  have hL := (lipschitzWith_lineMap (𝕜 := ℝ) (rationalEuclideanPoint p)
    (rationalEuclideanPoint q)).comp isometry_oneCoordinate.lipschitzWith
  have h := ((rationalLineMap_computable p q).pointDimensions_le_of_lipschitz hL ∅ (euclideanOne t)).1
  exact h.trans ((euclidean_lower_relative_dimension_le_upper 1 ∅ _).trans
    (by simpa using euclidean_upper_relative_dimension_le_ambient 1 ∅ (euclideanOne t)))

/-- A nondegenerate rational segment contains a point of dimension one. -/
theorem turetsky_rationalSegment_dimension_one {n : ℕ} (p q : Fin n → ℚ)
    (hne : rationalEuclideanPoint p ≠ rationalEuclideanPoint q) :
    ∃ z ∈ segment ℝ (rationalEuclideanPoint p) (rationalEuclideanPoint q),
      (staticPointDimensions (euclideanPresentation n) ∅ z).1 = 1 := by
  obtain ⟨t, ht, hdim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show (volume : Measure ℝ) (Icc 0 1) ≠ 0 by simp)
    (euclidean_one_full_dimension_interval ∅)
  refine ⟨_, lineMap_mem_segment ℝ (rationalEuclideanPoint p) (rationalEuclideanPoint q) ht, ?_⟩
  have hL := (lipschitzWith_lineMap (𝕜 := ℝ) (rationalEuclideanPoint p)
    (rationalEuclideanPoint q)).comp isometry_oneCoordinate.lipschitzWith
  have hK := (antilipschitzWith_lineMap (𝕜 := ℝ) hne).comp isometry_oneCoordinate.antilipschitzWith
  exact ((rationalLineMap_computable p q).pointDimensions_eq_of_biLipschitz hL hK ∅
    (euclideanOne t)).1.trans hdim

/-- Rational Euclidean vectors meet every nonempty open set. -/
theorem turetsky_exists_rationalPoint_mem_open {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) (hne : s.Nonempty) : ∃ p : Fin n → ℚ, rationalEuclideanPoint p ∈ s := by
  obtain ⟨i, hi⟩ := (euclideanPresentation n).dense.exists_mem_open hs hne
  exact ⟨(@Encodable.decode (Fin n → ℚ) (@Primcodable.toEncodable _ _) i).getD 0, hi⟩

/-- The exact dimension-one level set is dense in every positive-dimensional
Euclidean space. Each open ball contains a nondegenerate rational segment. -/
theorem turetsky_dimensionOne_dense {n : ℕ} (hn : 0 < n) :
    Dense {z : EuclideanSpace ℝ (Fin n) |
      (staticPointDimensions (euclideanPresentation n) ∅ z).1 = 1} := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Metric.dense_iff.mpr
  intro z ε hε
  obtain ⟨p, hp⟩ := turetsky_exists_rationalPoint_mem_open (n := n) (s := ball z ε)
    isOpen_ball (nonempty_ball.mpr hε)
  let P := rationalEuclideanPoint p
  have hd : Dense (Set.univ \ {P}) := dense_univ.sdiff_singleton P
  obtain ⟨v, hv, hv'⟩ := hd.exists_mem_open (U := ball z ε)
    isOpen_ball (nonempty_ball.mpr hε)
  obtain ⟨q, hq, hneq⟩ := turetsky_exists_rationalPoint_mem_open (s := ball z ε ∩ {P}ᶜ)
    (isOpen_ball.inter isOpen_compl_singleton) ⟨v, hv', hv.2⟩
  have hne : P ≠ rationalEuclideanPoint q := fun he => hneq (Set.mem_singleton_iff.mpr he.symm)
  obtain ⟨w, hw, hw'⟩ := turetsky_rationalSegment_dimension_one p q hne
  exact ⟨w, (convex_ball z ε).segment_subset hp hq hw, hw'⟩

end Kolmogorov.PointToSet
