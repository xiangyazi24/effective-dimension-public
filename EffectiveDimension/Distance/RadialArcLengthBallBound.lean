/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialArcLengthFinite

/-! # Uniform arc-length bounds for angular balls -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private theorem angularBall_half (x : PlanePoint) {r : ℝ} (_hr : 0 < r)
    {I : Set ℝ} (hI : ∀ a ∈ I, ∀ b ∈ I, |a-b| ≤ Real.pi) :
    Measure.hausdorffMeasure 1
      (angularDirection '' (I ∩ angularDirection ⁻¹' ball x r)) ≤
        ENNReal.ofReal (2 * Real.pi * r) := by
  let A := I ∩ angularDirection ⁻¹' ball x r
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hA
    have hsub : A ⊆ Icc (a - Real.pi*r) (a + Real.pi*r) := by
      intro b hb
      have hnear := dist_triangle (angularDirection b) x (angularDirection a)
      rw [dist_comm x] at hnear
      have hd : dist (angularDirection b) (angularDirection a) < 2*r := by
        exact hnear.trans_lt (by linarith [mem_ball.mp ha.2,mem_ball.mp hb.2])
      have hab : |b-a| ≤ Real.pi * r := by
        have h := (angularDist_lower (hI b hb.1 a ha.1)).trans
          (mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ Real.pi/2))
        rw [Real.dist_eq] at h
        convert h using 1
        ring
      obtain ⟨h₁,h₂⟩ := abs_le.mp hab
      exact ⟨by linarith,by linarith⟩
    change Measure.hausdorffMeasure 1 (angularDirection '' A) ≤ _
    refine (measure_mono (image_mono hsub)).trans ?_
    refine (lipschitzWith_angularDirection.hausdorffMeasure_image_le (d := 1) (by norm_num) _).trans ?_
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
  · change Measure.hausdorffMeasure 1 (angularDirection '' A) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hA, image_empty, measure_empty]
    exact bot_le

/-- A ball of radius r in the ambient plane cuts out at most 4πr of
one-dimensional Hausdorff measure on the unit circle, uniformly in its
centre. This bound uses the two half-circle angular charts. -/
theorem planarArcLength_ball_le (x : PlanePoint) {r : ℝ} (hr : 0 < r) :
    planarArcLength (ball x r) ≤ ENNReal.ofReal (4*Real.pi*r) := by
  let I₁ := Icc (-Real.pi) 0
  let I₂ := Icc 0 Real.pi
  let A₁ := angularDirection '' (I₁ ∩ angularDirection ⁻¹' ball x r)
  let A₂ := angularDirection '' (I₂ ∩ angularDirection ⁻¹' ball x r)
  rw [planarArcLength, Measure.restrict_apply isOpen_ball.measurableSet]
  have hsub : ball x r ∩ sphere (0 : PlanePoint) 1 ⊆ A₁ ∪ A₂ := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := sphere_subset_angularDirection_image_Icc hz.2
    rcases le_or_gt a 0 with hn | hp
    · exact Or.inl ⟨a,⟨⟨ha.1,hn⟩,hz.1⟩,rfl⟩
    · exact Or.inr ⟨a,⟨⟨hp.le,ha.2⟩,hz.1⟩,rfl⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  have h₁ : ∀ a ∈ I₁, ∀ b ∈ I₁, |a-b| ≤ Real.pi := by
    intro a ha b hb
    change a ∈ Icc (-Real.pi) 0 at ha
    change b ∈ Icc (-Real.pi) 0 at hb
    exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have h₂ : ∀ a ∈ I₂, ∀ b ∈ I₂, |a-b| ≤ Real.pi := by
    intro a ha b hb
    change a ∈ Icc 0 Real.pi at ha
    change b ∈ Icc 0 Real.pi at hb
    exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  refine (add_le_add (angularBall_half x hr h₁) (angularBall_half x hr h₂)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Kolmogorov.PointToSet
