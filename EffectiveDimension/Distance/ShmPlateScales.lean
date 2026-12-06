/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmPropB2

/-! # Shmerkin, Proposition B.2: scale inequalities

The admissible exponent depends only on the two decay exponents. In the
supercritical case the mass of every plate is small at sufficiently fine
scales. In the other case the heavy-family intersection estimate controls
the exceptional pins.
-/

namespace Kolmogorov.PointToSet

/-- An admissible exponent bound in Shmerkin's Proposition B.2, independent
of the dimension and decay constants. -/
noncomputable def shmPlateEta (κ α : ℝ) : ℝ :=
  if κ ≤ 1 then min (κ / 10) (κ * α / (20 * (α + 1))) else (κ - 1) / 2

/-- The exponent bound for Shmerkin's Proposition B.2 is positive. -/
theorem shmPlateEta_pos {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    0 < shmPlateEta κ α := by
  unfold shmPlateEta
  split
  · exact lt_min (by positivity) (by positivity)
  · rename_i h
    push Not at h
    linarith

/-- The quantitative scale inequalities in Shmerkin's Proposition B.2
when the single-scale decay exponent is at most one. -/
theorem shm_plate_scales {α κ η D Cμ Cν : ℝ}
    (hα : 0 < α) (_hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hη : 0 < η) (hηs : η ≤ shmPlateEta κ α) (hD : 1 ≤ D)
    (hCμ : 0 < Cμ) (hCν : 0 < Cν) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      δ ≤ 1 ∧
      (let a := δ ^ η
       let t := 4 * D * Cν * δ ^ (κ - 2 * η)
       let r := 3 * δ + 4 * t
       0 < a ∧ a ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧
         3 * r + 4 * a ≤ δ ^ (η / 2) ∧
         t * a ^ 2 = 4 * D * (Cν * δ ^ κ) ∧
         (2 / a) ^ 2 * (D / a * (Cμ * r ^ α)) ≤ δ ^ (κ * α / 2) / 2) := by
  have hD0 : 0 < D := by linarith
  rw [shmPlateEta, ite_eq_left hκ1] at hηs
  have hηκ := hηs.trans (min_le_left _ _)
  have hηα := hηs.trans (min_le_right _ _)
  have hηκα : η * (20 * (α + 1)) ≤ κ * α :=
    (le_div_iff₀ (by positivity : 0 < 20 * (α + 1))).1 hηα
  set W := 3 + 16 * D * Cν with hW
  have hW0 : 0 < W := by positivity
  set m := κ * α / 2 - 2 * η * α - 3 * η with hm
  have hm0 : 0 < m := by nlinarith [mul_pos hη hα]
  have hL : 0 < κ - 5 * η / 2 := by linarith
  obtain ⟨δa, hδa, ha⟩ := exists_mul_rpow_le_one 8 (by positivity : 0 < η / 2)
  obtain ⟨δb, hδb, hb⟩ := exists_mul_rpow_le_one (6 * W) hL
  obtain ⟨δc, hδc, hc⟩ := exists_mul_rpow_le_one (8 * D * Cμ * W ^ α) hm0
  refine ⟨min 1 (min δa (min δb δc)), by positivity, fun δ hδ hle => ?_⟩
  have hδ1 : δ ≤ 1 := hle.trans (min_le_left _ _)
  have hδa' : δ ≤ δa := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb' : δ ≤ δb := hle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδc' : δ ≤ δc := hle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hua8 := ha δ hδ hδa'
  have hwb6 := hb δ hδ hδb'
  have hmb := hc δ hδ hδc'
  dsimp only
  set u := δ ^ (η / 2) with hu
  set a := δ ^ η with hadef
  set v := δ ^ (κ - 2 * η) with hv
  set t := 4 * D * Cν * v with ht
  set r := 3 * δ + 4 * t with hr
  have hu0 : 0 < u := Real.rpow_pos_of_pos hδ _
  have hu1 : u ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hδ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hδ.le hδ1 hη.le
  have hv0 : 0 < v := Real.rpow_pos_of_pos hδ _
  have ht0 : 0 < t := by positivity
  have hr0 : 0 < r := by positivity
  have hδv : δ ≤ v := by
    have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (by linarith : κ - 2 * η ≤ 1)
    rwa [Real.rpow_one] at this
  have hrW : r ≤ W * v := by
    rw [hr, ht, hW]
    nlinarith
  have huua : a = u * u := by
    rw [hadef, hu, ← Real.rpow_add hδ]
    congr 1
    ring
  have hvsplit : v = δ ^ (κ - 5 * η / 2) * u := by
    rw [hv, hu, ← Real.rpow_add hδ]
    congr 1
    ring
  have hrhalf : 3 * r ≤ u / 2 := by
    have hWv : 6 * (W * v) ≤ u := by
      rw [hvsplit]
      have h := mul_le_mul_of_nonneg_right hwb6 hu0.le
      nlinarith
    linarith
  have hahalf : 4 * a ≤ u / 2 := by
    rw [huua]
    have h := mul_le_mul_of_nonneg_right hua8 hu0.le
    nlinarith
  have hr1 : r ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith [show r = 3 * δ + 4 * t from hr]
  have hva : v * a ^ 2 = δ ^ κ := by
    rw [hv, hadef, sq, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hta : t * a ^ 2 = 4 * D * (Cν * δ ^ κ) := by
    rw [ht, ← hva]
    ring
  have hrpow : r ^ α ≤ W ^ α * δ ^ ((κ - 2 * η) * α) := by
    calc
      r ^ α ≤ (W * v) ^ α := Real.rpow_le_rpow hr0.le hrW hα.le
      _ = W ^ α * v ^ α := Real.mul_rpow hW0.le hv0.le
      _ = _ := by rw [hv, ← Real.rpow_mul hδ.le]
  have ha3 : a ^ 3 = δ ^ (3 * η) := by
    rw [hadef, ← Real.rpow_mul_natCast hδ.le]
    congr 1
    push_cast
    ring
  have hsplit : δ ^ ((κ - 2 * η) * α) = δ ^ (κ * α / 2) * δ ^ m * a ^ 3 := by
    rw [ha3, ← Real.rpow_add hδ, ← Real.rpow_add hδ, hm]
    congr 1
    ring
  refine ⟨hδ1, ha0, ha1, ht0, ht1, hr0, hr1, by linarith, hta, ?_⟩
  calc
    _ ≤ (2 / a) ^ 2 * (D / a * (Cμ * (W ^ α * δ ^ ((κ - 2 * η) * α)))) := by
      gcongr
    _ = (8 * D * Cμ * W ^ α * δ ^ m) * (δ ^ (κ * α / 2) / 2) := by
      rw [hsplit]
      field_simp
      ring
    _ ≤ 1 * (δ ^ (κ * α / 2) / 2) :=
      mul_le_mul_of_nonneg_right hmb (by positivity)
    _ = _ := one_mul _

/-- For the supercritical exponent in Shmerkin's Proposition B.2, the
single-scale estimate makes every plate light at sufficiently small scales. -/
theorem shm_plate_scales_high {κ α η D Cν : ℝ}
    (hκ : 1 < κ) (_hη : 0 < η) (hηs : η ≤ shmPlateEta κ α)
    (_hD : 1 ≤ D) (_hCν : 0 < Cν) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      δ ≤ 1 ∧ D / δ * (Cν * δ ^ κ) ≤ δ ^ η := by
  rw [shmPlateEta, ite_eq_right (not_le_of_gt hκ)] at hηs
  have hp : 0 < κ - 1 - η := by linarith
  obtain ⟨δb, hδb, hb⟩ := exists_mul_rpow_le_one (D * Cν) hp
  refine ⟨min 1 δb, by positivity, fun δ hδ hδle => ⟨?_, ?_⟩⟩
  · exact hδle.trans (min_le_left _ _)
  · have h := hb δ hδ (hδle.trans (min_le_right _ _))
    have hpow : δ ^ κ = δ ^ (κ - 1 - η) * δ ^ η * δ := by
      calc
        _ = δ ^ ((κ - 1 - η) + η + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hδ, Real.rpow_add hδ, Real.rpow_one]
    calc
      _ = (D * Cν * δ ^ (κ - 1 - η)) * δ ^ η := by
        rw [hpow]
        field_simp
      _ ≤ 1 * δ ^ η := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδ.le _)
      _ = _ := one_mul _

end Kolmogorov.PointToSet
