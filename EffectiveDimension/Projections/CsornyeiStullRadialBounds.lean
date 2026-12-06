/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Intersections.TranslationTheorem

/-!
# Orponen–Shmerkin–Wang's planar radial projection bounds

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
arXiv:2508.18228v4, Theorems 1.1 and 1.2 and Remark 1.5. In the positive
dimensional case the bounds follow from Theorem 1.3. A nonempty pin set of
dimension zero in Theorem 1.2 uses the dimension bound for polar coordinates
at any one of its pins.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

private theorem dimH_plane_affine_line_le_one {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    dimH L ≤ 1 := by
  obtain ⟨p, e, -, rfl⟩ := hL
  have hrange : lineCarrier p e = Set.range (fun t : ℝ => p + t • e) := by
    ext z
    simp only [lineCarrier, mem_ofPred_eq, mem_range]
    exact exists_congr fun _ => eq_comm
  have hd : Differentiable ℝ (fun t : ℝ => p + t • e) := by fun_prop
  rw [hrange]
  simpa using hd.dimH_range_le

private theorem dimH_split_diff_inter (Y F : Set PlanePoint) :
    dimH Y = max (dimH (Y \ F)) (dimH (Y ∩ F)) := by
  have hsplit : (Y \ F) ∪ (Y ∩ F) = Y := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact hy.1
      · exact hy.1
    · intro hy
      by_cases hF : y ∈ F
      · exact Or.inr ⟨hy, hF⟩
      · exact Or.inl ⟨hy, hF⟩
  rw [← dimH_union, hsplit]

/-- On a bounded radial piece, the target dimension is at most the dimension
of the directions plus the one available radius coordinate. -/
private theorem dimH_radial_polar_piece_le (x : PlanePoint) (Y : Set PlanePoint) (R : ℝ≥0) :
    dimH ((Y \ {x}) ∩ Metric.closedBall x (R : ℝ)) ≤
      dimH (pinnedRadialDirection x '' (Y \ {x})) + 1 := by
  let A : Set PlanePoint := pinnedRadialDirection x '' (Y \ {x})
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {r | r 0 ∈ Icc (0 : ℝ) (R : ℝ)}
  let f : EuclideanSpace ℝ (Fin (2 + 1)) → PlanePoint :=
    fun z => x + z (Fin.natAdd 2 (0 : Fin 1)) •
      WithLp.toLp 2 (fun i : Fin 2 => z (Fin.castAdd 1 i))
  have happly (u : PlanePoint) (r : EuclideanSpace ℝ (Fin 1)) :
      f (euclideanAppend u r) = x + r 0 • u := by
    have hu : (WithLp.toLp 2
        (fun i : Fin 2 => euclideanAppend u r (Fin.castAdd 1 i)) : PlanePoint) = u := by
      ext i
      exact euclideanAppend_castAdd u r i
    simp only [f, euclideanAppend_natAdd, hu]
  have hLip : LipschitzOnWith (R + 1) f (euclideanProductSet 2 1 A B) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, -, r, hr, rfl⟩ _ ⟨v, hv, s, -, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hv
    have hyx : y ≠ x := by simpa only [mem_singleton_iff] using hy.2
    have hunit := pinnedRadialDirection_unit x y hyx.symm
    let v := pinnedRadialDirection x y
    change ‖v‖ = 1 at hunit
    change r 0 ∈ Icc (0 : ℝ) (R : ℝ) at hr
    let D := dist (euclideanAppend u r) (euclideanAppend v s)
    have hleft : dist u v ≤ D := euclideanAppend_dist_left_le u v r s
    have hright : |r 0 - s 0| ≤ D := by
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le r s 0).trans (euclideanAppend_dist_right_le u v r s)
    change dist (f (euclideanAppend u r)) (f (euclideanAppend v s)) ≤ (↑(R + 1) : ℝ) * D
    rw [happly, happly, dist_add_left, dist_eq_norm]
    calc
      ‖r 0 • u - s 0 • v‖ ≤ ‖r 0 • u - r 0 • v‖ + ‖r 0 • v - s 0 • v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = r 0 * dist u v + |r 0 - s 0| := by
        rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hr.1, hunit, mul_one, dist_eq_norm]
      _ ≤ (R : ℝ) * D + D :=
        add_le_add (mul_le_mul hr.2 hleft dist_nonneg R.2) hright
      _ = (↑(R + 1) : ℝ) * D := by
        rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  have hsubset : (Y \ {x}) ∩ Metric.closedBall x (R : ℝ) ⊆
      f '' euclideanProductSet 2 1 A B := by
    intro y hy
    refine ⟨euclideanAppend (pinnedRadialDirection x y) (euclideanOne ‖y - x‖),
      euclideanAppend_mem_productSet ⟨y, hy.1, rfl⟩ ?_, ?_⟩
    · change ‖y - x‖ ∈ Icc (0 : ℝ) (R : ℝ)
      exact ⟨norm_nonneg _, by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy.2⟩
    · rw [happly]
      change x + ‖y - x‖ • pinnedRadialDirection x y = y
      have hyx : y ≠ x := by simpa only [mem_singleton_iff] using hy.1.2
      have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
      rw [pinnedRadialDirection, smul_smul, mul_inv_cancel₀ hn, one_smul]
      abel
  calc
    _ ≤ dimH (f '' euclideanProductSet 2 1 A B) := dimH_mono hsubset
    _ ≤ dimH (euclideanProductSet 2 1 A B) := hLip.dimH_image_le
    _ ≤ dimH A + metricPackingDimension B :=
      euclideanProduct_dimension_hausdorff_upper 2 1 (by decide) (by decide) A B
    _ ≤ _ := add_le_add le_rfl (by
      simpa only [Nat.cast_one] using euclideanPackingDimension_le_ambient 1 B)

/-- A fixed pin loses at most one dimension under radial projection. -/
theorem dimH_sub_one_le_pinnedRadialDirection (x : PlanePoint) (Y : Set PlanePoint) :
    dimH Y - 1 ≤ dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  have hcover : (⋃ n : ℕ, (Y \ {x}) ∩ Metric.closedBall x (n : ℝ)) = Y \ {x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact hn.1
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
      exact mem_iUnion.mpr ⟨n, hy, Metric.mem_closedBall.mpr hn.le⟩
  have hpunctured : dimH (Y \ {x}) ≤ dimH (pinnedRadialDirection x '' (Y \ {x})) + 1 := by
    calc
      dimH (Y \ {x}) = ⨆ n : ℕ, dimH ((Y \ {x}) ∩ Metric.closedBall x (n : ℝ)) := by
        rw [← dimH_iUnion, hcover]
      _ ≤ _ := iSup_le fun n => by
        simpa only [NNReal.coe_natCast] using dimH_radial_polar_piece_le x Y (n : ℝ≥0)
  have hpoint : dimH (Y ∩ {x}) = 0 := by
    have hle := dimH_mono (inter_subset_right : Y ∩ {x} ⊆ {x})
    rw [dimH_singleton] at hle
    exact le_antisymm hle bot_le
  apply tsub_le_iff_right.mpr
  rw [dimH_split_diff_inter Y {x}, hpoint, max_eq_left (zero_le : 0 ≤ dimH (Y \ {x}))]
  exact hpunctured

/-- **Csörnyei–Stull, Theorem 1.1 (Orponen–Shmerkin–Wang).** For Borel sets
`X, Y` in the plane with `X` noncollinear, the supremum of the dimensions of
the radial projections of `Y` from `X` is at least `min {dimH X, dimH Y, 1}`. -/
theorem csornyeiStull_radial_noncollinear_lower_bound
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXL : ∀ L, IsPlaneAffineLine L → ¬ X ⊆ L) :
    min (min (dimH X) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  by_cases hXpos : 0 < dimH X
  · have hmid : min (dimH X) (dimH Y) ≤ (dimH Y + dimH X) / 2 := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
      rw [mul_two]
      exact add_le_add (min_le_right _ _) (min_le_left _ _)
    exact (min_le_min_right 1 (le_min hmid (min_le_right _ _))).trans
      (csornyeiStull_radial_noncollinear_of_thm61
        (fun _ hs0 hs1 _ hε => rw_thm_61 hs0 hs1 hε) hX hY hXpos hXL)
  · have hXzero : dimH X = 0 := le_antisymm (le_of_not_gt hXpos) bot_le
    rw [hXzero, min_eq_left (zero_le : 0 ≤ dimH Y), min_eq_left (zero_le : (0 : ℝ≥0∞) ≤ 1)]
    exact bot_le

/-- When the target dimension exceeds one, the lower bound in Theorem 1.3
dominates the lower bound in Theorem 1.2. -/
private theorem radial_high_dimension_bound_le {a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hb1 : 1 < b) :
    min (a + b - 1) 1 ≤ min (min ((b + a) / 2) b) 1 := by
  let u := a.toReal
  let v := b.toReal
  have hu : ENNReal.ofReal u = a := ENNReal.ofReal_toReal ha
  have hv : ENNReal.ofReal v = b := ENNReal.ofReal_toReal hb
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hv1 : 1 < v := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hb).mpr hb1
  have hreal : min (u + v - 1) 1 ≤ min (min ((v + u) / 2) v) 1 := by
    refine le_min (le_min ?_ ((min_le_right _ _).trans hv1.le)) (min_le_right _ _)
    rcases le_total (u + v) 2 with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hhalf : ENNReal.ofReal ((v + u) / 2) = (b + a) / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add hv0 hu0,
      hu, hv, ENNReal.ofReal_ofNat]
  calc
    min (a + b - 1) 1 = ENNReal.ofReal (min (u + v - 1) 1) := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.ofReal_add hu0 hv0, hu, hv, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (min (min ((v + u) / 2) v) 1) := ENNReal.ofReal_le_ofReal hreal
    _ = min (min ((b + a) / 2) b) 1 := by
      simp only [ENNReal.ofReal_min, hhalf, hv, ENNReal.ofReal_one]

/-- **Csörnyei–Stull, Theorem 1.2 (Orponen–Shmerkin–Wang).** For a nonempty
Borel pin set `X` and Borel target `Y` of dimension above one, the supremum of
the radial projection dimensions is at least `min {dimH X + dimH Y - 1, 1}`. -/
theorem csornyeiStull_radial_high_dimensional_target
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXne : X.Nonempty) (hYgt : 1 < dimH Y) :
    min (dimH X + dimH Y - 1) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  by_cases hXpos : 0 < dimH X
  · refine (radial_high_dimension_bound_le (Real.dimH_ne_top X) (Real.dimH_ne_top Y) hYgt).trans ?_
    by_cases hXL : ∃ L, IsPlaneAffineLine L ∧ X ⊆ L
    · obtain ⟨L, hL, hsub⟩ := hXL
      have hline : dimH (Y ∩ L) ≤ 1 :=
        (dimH_mono inter_subset_right).trans (dimH_plane_affine_line_le_one hL)
      have hdiff : 1 < dimH (Y \ L) := by
        apply lt_of_not_ge
        intro h
        exact (not_le_of_gt hYgt) ((dimH_split_diff_inter Y L).trans_le (max_le h hline))
      have hdim : dimH (Y \ L) = dimH Y := by
        rw [dimH_split_diff_inter Y L, max_eq_left (hline.trans hdiff.le)]
      simpa only [hdim] using csornyeiStull_radial_collinear_of_thm61
        (fun _ hs0 hs1 _ hε => rw_thm_61 hs0 hs1 hε) hX hY hXpos hL hsub
    · exact csornyeiStull_radial_noncollinear_of_thm61
        (fun _ hs0 hs1 _ hε => rw_thm_61 hs0 hs1 hε) hX hY hXpos fun L hL hsub =>
          hXL ⟨L, hL, hsub⟩
  · have hXzero : dimH X = 0 := le_antisymm (le_of_not_gt hXpos) bot_le
    obtain ⟨x, hx⟩ := hXne
    rw [hXzero, zero_add]
    exact (min_le_left _ _).trans
      (le_iSup₂_of_le x hx (dimH_sub_one_le_pinnedRadialDirection x Y))

end Kolmogorov.PointToSet
