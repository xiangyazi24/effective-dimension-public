/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialIncidenceScales

/-!
# Initial separation and strip losses

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. Fixed constants in
the ball and strip comparisons are absorbed before the point sets or
the scale are chosen.
-/

namespace Kolmogorov.PointToSet

/-- The near-diagonal, retained-mass and initial-strip bounds hold together. -/
theorem exists_radial_input_loss {γ κ t c : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1/100)
    (hκ : 32*γ < κ) (ht : 0 < t) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η ≤ γ ∧ ∀ (B R K : ℝ), 1 ≤ R →
      ∀ᶠ N : ℕ in Filter.atTop,
      let δ := FrostmanDyadic.side N
      let d := δ^γ
      (δ ≤ R*d ∧ R*d ≤ 1) ∧ B*δ^(-η)*(R*d)^t ≤ c/2 ∧
      2*δ^(5*γ) ≤ c*d^4/4096 ∧ K*δ^(-η) ≤ δ^(-κ) := by
  let η := min γ (γ*t/2)
  have hη : 0 < η := lt_min hγ (by positivity)
  have hη₁ : η ≤ γ := min_le_left ..
  have hηt : η < γ*t := (min_le_right ..).trans_lt (by nlinarith only [mul_pos hγ ht])
  have hηκ : η < κ := by linarith only [hη₁,hγ,hκ]
  refine ⟨η,hη,hη₁,?_⟩
  intro B R K hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  filter_upwards [eventually_radial_side_power_le R hγ,
    eventually_radial_side_power_le (2*B*R^t/c) (sub_pos.mpr hηt),
    eventually_radial_side_power_le (8192/c) (show 4*γ < 5*γ by linarith),
    eventually_radial_side_power_le K (neg_lt_neg hηκ)] with N hsmall hnear hkeep hseed
  let δ := FrostmanDyadic.side N
  have hδ := FrostmanDyadic.side_pos N
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hd : 0 < δ^γ := Real.rpow_pos_of_pos hδ _
  have hdδ : δ ≤ δ^γ := by
    calc
      δ = δ^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ δ^γ := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith only [hγ₁])
  rw [Real.rpow_zero] at hsmall hnear
  change (δ ≤ R*δ^γ ∧ R*δ^γ ≤ 1) ∧ B*δ^(-η)*(R*δ^γ)^t ≤ c/2 ∧
    2*δ^(5*γ) ≤ c*(δ^γ)^4/4096 ∧ K*δ^(-η) ≤ δ^(-κ)
  refine ⟨⟨hdδ.trans (le_mul_of_one_le_left hd.le hR),hsmall⟩,?_,?_,hseed⟩
  · have he : δ^(-η)*(δ^γ)^t = δ^(γ*t-η) := by
      rw [← Real.rpow_mul hδ.le,← Real.rpow_add hδ]
      congr 1
      ring
    rw [Real.mul_rpow hR₀ hd.le]
    have h := (div_le_iff₀ hc).mp (show 2*B*R^t*δ^(γ*t-η)/c ≤ 1 by
      simpa only [div_mul_eq_mul_div] using hnear)
    rw [← he] at h
    linarith only [h]
  · have h := (div_le_iff₀ hc).mp (show 8192*δ^(5*γ)/c ≤ δ^(4*γ) by
      simpa only [div_mul_eq_mul_div] using hkeep)
    have he : (δ^γ)^(4:ℕ) = δ^(4*γ) := by
      rw [← Real.rpow_mul_natCast hδ.le]
      norm_num [δ, mul_comm]
    rw [he]
    linarith only [h]

end Kolmogorov.PointToSet
