/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialLineCharts
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hausdorff dimension of the radial image of a line

Radial projection away from a pin is bi-Lipschitz on each bounded
piece of a line not containing the pin. Countable stability then
preserves Hausdorff dimension for an arbitrary subset of the line.

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
the collinear reduction in the proof of Theorem 1.3.
-/

namespace Kolmogorov.PointToSet

open scoped NNReal

noncomputable section

private theorem radialLevel_ne_pin (p n : PlanePoint) (c : ℝ)
    (hp : inner ℝ (n) (p) ≠ c) {y : PlanePoint}
    (hy : inner ℝ (n) (y) = c) : y ≠ p := by
  intro h
  subst y
  exact hp hy

private theorem radialDirection_norm_smul (p y : PlanePoint)
    (hpy : y ≠ p) :
    ‖y - p‖ • pinnedRadialDirection p y = y - p := by
  have hv : y - p ≠ 0 := sub_ne_zero.mpr hpy
  have hn : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [pinnedRadialDirection, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

private theorem radialDirection_inner_norm (p n y : PlanePoint)
    (hpy : y ≠ p) :
    ‖y - p‖ * inner ℝ (n) (pinnedRadialDirection p y) =
      inner ℝ (n) (y - p) := by
  have hv : y - p ≠ 0 := sub_ne_zero.mpr hpy
  have hn : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [pinnedRadialDirection, real_inner_smul_right]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private theorem radialLevel_forward_dist_le (p n : PlanePoint)
    (c : ℝ) (hp : inner ℝ (n) (p) ≠ c)
    (y z : PlanePoint) (hy : inner ℝ (n) (y) = c)
    (hz : inner ℝ (n) (z) = c) :
    dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) ≤
      (2 * ‖n‖ / |c - inner ℝ (n) (p)|) * dist y z := by
  have hpy : y ≠ p := radialLevel_ne_pin p n c hp hy
  have hpz : z ≠ p := radialLevel_ne_pin p n c hp hz
  have hzpos : 0 < ‖z - p‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hpz)
  have hdpos : 0 < |c - inner ℝ (n) (p)| :=
    abs_pos.mpr (sub_ne_zero.mpr hp.symm)
  have hnorm :
      dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) ≤
        2 * dist y z / ‖z - p‖ := by
    have h := normalize_sub_le
      (sub_ne_zero.mpr hpy) (sub_ne_zero.mpr hpz)
    have heq : (y - p) - (z - p) = y - z := by abel
    rw [heq] at h
    simpa only [pinnedRadialDirection, dist_eq_norm] using h
  have hinner : |c - inner ℝ (n) (p)| ≤ ‖n‖ * ‖z - p‖ := by
    have heq : inner ℝ (n) (z - p) = c - inner ℝ (n) (p) := by
      rw [inner_sub_right, hz]
    rw [← heq]
    exact abs_real_inner_le_norm n (z - p)
  have hscaled :
      dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) *
          |c - inner ℝ (n) (p)| ≤
        (2 * ‖n‖) * dist y z := by
    have hmul := (le_div_iff₀ hzpos).mp hnorm
    calc
      dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) *
          |c - inner ℝ (n) (p)| ≤
        dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) *
          (‖n‖ * ‖z - p‖) :=
        mul_le_mul_of_nonneg_left hinner dist_nonneg
      _ = ‖n‖ *
          (dist (pinnedRadialDirection p y)
            (pinnedRadialDirection p z) * ‖z - p‖) := by ring
      _ ≤ ‖n‖ * (2 * dist y z) :=
        mul_le_mul_of_nonneg_left hmul (norm_nonneg n)
      _ = (2 * ‖n‖) * dist y z := by ring
  calc
    dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) ≤
        ((2 * ‖n‖) * dist y z) / |c - inner ℝ (n) (p)| :=
      (le_div_iff₀ hdpos).mpr hscaled
    _ = (2 * ‖n‖ / |c - inner ℝ (n) (p)|) * dist y z := by ring

private theorem radialLevel_reverse_dist_le (p n : PlanePoint)
    (c : ℝ) (hp : inner ℝ (n) (p) ≠ c)
    (R : ℝ) (hR : 0 ≤ R) (y z : PlanePoint)
    (hy : inner ℝ (n) (y) = c) (hz : inner ℝ (n) (z) = c)
    (hyR : ‖y - p‖ ≤ R) (hzR : ‖z - p‖ ≤ R) :
    dist y z ≤
      (R + R * R * ‖n‖ / |c - inner ℝ (n) (p)|) *
        dist (pinnedRadialDirection p y) (pinnedRadialDirection p z) := by
  let r : ℝ := ‖y - p‖
  let s : ℝ := ‖z - p‖
  let u : PlanePoint := pinnedRadialDirection p y
  let v : PlanePoint := pinnedRadialDirection p z
  let d : ℝ := c - inner ℝ (n) (p)
  have hpy : y ≠ p := radialLevel_ne_pin p n c hp hy
  have hpz : z ≠ p := radialLevel_ne_pin p n c hp hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hrR : r ≤ R := hyR
  have hsR : s ≤ R := hzR
  have hdpos : 0 < |d| :=
    abs_pos.mpr (sub_ne_zero.mpr hp.symm)
  have hru : r • u = y - p := radialDirection_norm_smul p y hpy
  have hsv : s • v = z - p := radialDirection_norm_smul p z hpz
  have hunit : ‖v‖ = 1 := pinnedRadialDirection_unit p z hpz.symm
  have hri : r * inner ℝ (n) (u) = d := by
    calc
      r * inner ℝ (n) (u) = inner ℝ (n) (y - p) :=
        radialDirection_inner_norm p n y hpy
      _ = d := by dsimp only [d]; rw [inner_sub_right, hy]
  have hsi : s * inner ℝ (n) (v) = d := by
    calc
      s * inner ℝ (n) (v) = inner ℝ (n) (z - p) :=
        radialDirection_inner_norm p n z hpz
      _ = d := by dsimp only [d]; rw [inner_sub_right, hz]
  have hid : d * (r - s) = (r * s) * inner ℝ (n) (v - u) := by
    calc
      d * (r - s) = r * d - s * d := by ring
      _ = r * (s * inner ℝ (n) (v)) - s * (r * inner ℝ (n) (u)) := by
        rw [hsi, hri]
      _ = (r * s) * inner ℝ (n) (v - u) := by
        rw [inner_sub_right]
        ring
  have hrs : r * s ≤ R * R := by
    calc
      r * s ≤ R * s := mul_le_mul_of_nonneg_right hrR hs0
      _ ≤ R * R := mul_le_mul_of_nonneg_left hsR hR
  have hinner :
      |inner ℝ (n) (v - u)| ≤ ‖n‖ * dist u v := by
    calc
      |inner ℝ (n) (v - u)| ≤ ‖n‖ * ‖v - u‖ :=
        abs_real_inner_le_norm n (v - u)
      _ = ‖n‖ * dist u v := by
        rw [← dist_eq_norm, dist_comm]
  have hradius :
      |d| * |r - s| ≤ (R * R * ‖n‖) * dist u v := by
    calc
      |d| * |r - s| = |d * (r - s)| := (abs_mul _ _).symm
      _ = |(r * s) * inner ℝ (n) (v - u)| := congrArg abs hid
      _ = (r * s) * |inner ℝ (n) (v - u)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hr0 hs0)]
      _ ≤ (r * s) * (‖n‖ * dist u v) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hr0 hs0)
      _ ≤ (R * R) * (‖n‖ * dist u v) :=
        mul_le_mul_of_nonneg_right hrs
          (mul_nonneg (norm_nonneg n) dist_nonneg)
      _ = (R * R * ‖n‖) * dist u v := by ring
  have hsub : y - z = r • u - s • v := by
    rw [hru, hsv]
    abel
  have htriangle : dist y z ≤ r * dist u v + |r - s| := by
    rw [dist_eq_norm, hsub]
    calc
      ‖r • u - s • v‖ ≤
          ‖r • u - r • v‖ + ‖r • v - s • v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = r * dist u v + |r - s| := by
        rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0, hunit]
        simp only [mul_one, dist_eq_norm]
  have hscaled :
      |d| * dist y z ≤
        (|d| * R + R * R * ‖n‖) * dist u v := by
    calc
      |d| * dist y z ≤ |d| * (r * dist u v + |r - s|) :=
        mul_le_mul_of_nonneg_left htriangle (abs_nonneg d)
      _ = (|d| * r) * dist u v + |d| * |r - s| := by ring
      _ ≤ (|d| * R) * dist u v +
          (R * R * ‖n‖) * dist u v :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrR (abs_nonneg d))
            dist_nonneg) hradius
      _ = (|d| * R + R * R * ‖n‖) * dist u v := by ring
  have hquot :
      dist y z ≤
        ((|d| * R + R * R * ‖n‖) * dist u v) / |d| := by
    apply (le_div_iff₀ hdpos).mpr
    calc
      dist y z * |d| = |d| * dist y z := by ring
      _ ≤ (|d| * R + R * R * ‖n‖) * dist u v := hscaled
  calc
    dist y z ≤
        ((|d| * R + R * R * ‖n‖) * dist u v) / |d| := hquot
    _ = (R + R * R * ‖n‖ / |d|) * dist u v := by
      field_simp [hdpos.ne']

open Classical in
private noncomputable def radialSetPreimage
    (f : PlanePoint → PlanePoint) (S : Set PlanePoint)
    (u : PlanePoint) : PlanePoint :=
  if h : ∃ y ∈ S, f y = u then Classical.choose h else 0

private theorem radialSetPreimage_spec
    (f : PlanePoint → PlanePoint) (S : Set PlanePoint)
    {u : PlanePoint} (hu : u ∈ f '' S) :
    radialSetPreimage f S u ∈ S ∧
      f (radialSetPreimage f S u) = u := by
  classical
  have hex : ∃ y ∈ S, f y = u := hu
  simp only [radialSetPreimage, dite_eq_left hex]
  exact Classical.choose_spec hex

private theorem dimH_image_eq_of_lipschitzOnWith_and_reverse
    {f : PlanePoint → PlanePoint} {S : Set PlanePoint}
    {C D : ℝ≥0}
    (hf : LipschitzOnWith C f S)
    (hr : ∀ y ∈ S, ∀ z ∈ S,
      dist y z ≤ (D : ℝ) * dist (f y) (f z)) :
    dimH (f '' S) = dimH S := by
  classical
  have hleft (y : PlanePoint) (hy : y ∈ S) :
      radialSetPreimage f S (f y) = y := by
    have hmem : f y ∈ f '' S := ⟨y, hy, rfl⟩
    obtain ⟨hz, heq⟩ := radialSetPreimage_spec f S hmem
    have hdist := hr _ hz y hy
    rw [heq, dist_self, mul_zero] at hdist
    exact dist_le_zero.mp hdist
  have hinverse :
      LipschitzOnWith D (radialSetPreimage f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    obtain ⟨huS, huEq⟩ := radialSetPreimage_spec f S hu
    obtain ⟨hvS, hvEq⟩ := radialSetPreimage_spec f S hv
    have h := hr _ huS _ hvS
    simpa only [huEq, hvEq] using h
  have himage : radialSetPreimage f S '' (f '' S) = S := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (radialSetPreimage_spec f S hu).1
    · intro hy
      exact ⟨f y, ⟨y, hy, rfl⟩, hleft y hy⟩
  apply le_antisymm hf.dimH_image_le
  simpa only [himage] using hinverse.dimH_image_le

private theorem dimH_radialLevel_bounded (p n : PlanePoint)
    (c : ℝ) (hp : inner ℝ (n) (p) ≠ c)
    (S : Set PlanePoint) (R : ℝ) (hR : 0 ≤ R)
    (hS : ∀ y ∈ S, inner ℝ (n) (y) = c ∧ ‖y - p‖ ≤ R) :
    dimH (pinnedRadialDirection p '' S) = dimH S := by
  let C : ℝ≥0 :=
    ⟨2 * ‖n‖ / |c - inner ℝ (n) (p)|, by positivity⟩
  let D : ℝ≥0 :=
    ⟨R + R * R * ‖n‖ / |c - inner ℝ (n) (p)|, by positivity⟩
  apply dimH_image_eq_of_lipschitzOnWith_and_reverse
    (C := C) (D := D)
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have h := radialLevel_forward_dist_le p n c hp y z
      (hS y hy).1 (hS z hz).1
    exact h
  · intro y hy z hz
    have h := radialLevel_reverse_dist_le p n c hp
      R hR y z (hS y hy).1 (hS z hz).1
      (hS y hy).2 (hS z hz).2
    exact h

/-- Radial projection from a point outside an affine line preserves the
Hausdorff dimension of every subset of that line. The line is specified
as an inner-product level set, and the pin satisfies the strict
transversality condition. No boundedness assumption on the subset is needed.

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
Theorem 1.3, collinear case and its radial-line reduction. -/
theorem dimH_pinnedRadialDirection_image_of_inner_level
    (p n : PlanePoint) (c : ℝ)
    (hp : inner ℝ (n) (p) ≠ c)
    (Y : Set PlanePoint)
    (hY : Y ⊆ {y : PlanePoint | inner ℝ (n) (y) = c}) :
    dimH (pinnedRadialDirection p '' Y) = dimH Y := by
  let S : ℕ → Set PlanePoint :=
    fun k => Y ∩ Metric.closedBall p ((k : ℝ) + 1)
  have hcover : Y = ⋃ k, S k := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_gt (dist p y)
      apply Set.mem_iUnion.mpr
      refine ⟨k, ?_⟩
      change y ∈ Y ∩ Metric.closedBall p ((k : ℝ) + 1)
      refine ⟨hy, ?_⟩
      apply Metric.mem_closedBall.mpr
      have hb : dist p y ≤ (k : ℝ) + 1 := by
        linarith only [hk]
      simpa only [dist_comm] using hb
    · intro hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      exact hk.1
  have hpiece (k : ℕ) :
      dimH (pinnedRadialDirection p '' S k) = dimH (S k) := by
    apply dimH_radialLevel_bounded p n c hp (S k)
      ((k : ℝ) + 1) (by positivity)
    intro y hy
    constructor
    · exact hY hy.1
    · have hb := Metric.mem_closedBall.mp hy.2
      simpa only [dist_eq_norm, norm_sub_rev] using hb
  rw [hcover, Set.image_iUnion, dimH_iUnion, dimH_iUnion]
  exact iSup_congr hpiece

end

end Kolmogorov.PointToSet
