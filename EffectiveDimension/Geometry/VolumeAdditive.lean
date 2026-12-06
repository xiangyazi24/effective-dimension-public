/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaThick

/-!
# Additive inequalities for Lebesgue measure of thick compact sets

For compact sets in which every point lies in an interval of a fixed positive length inside the
set, the Ruzsa triangle inequality, the Plünnecke–Ruzsa inequality (uniform form) and
Corollary 2.3 of O'Regan–Shmerkin–Wang (arXiv:2511.21656) hold for Lebesgue measure with
absolute constants. Proof: count cells at a scale equal to the thickness (`DeltaThick`), where the
finite inequalities of `DeltaAdditive` and `DeltaPluennecke` apply. The constants do not depend on
the thickness, so Lebesgue measure can be used with exact dilation scaling.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {ℓ : ℝ}

theorem isCompact_sub' {X Y : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y) : IsCompact (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

theorem ofReal_deltaCount_le_of_thick (hℓ : 0 < ℓ) {U : Set ℝ} (hU : IsCompact U)
    (hth : IsThick ℓ U) : ENNReal.ofReal (ℓ * deltaCount ℓ U) ≤ 6 * volume U :=
  deltaCount_mul_le_volume hℓ hℓ le_rfl hU.measurableSet
    (deltaCells_finite_of_bounded hℓ hU.isBounded) hth

theorem volume_le_ofReal_deltaCount (hℓ : 0 < ℓ) {U : Set ℝ} (hU : IsCompact U) :
    volume U ≤ ENNReal.ofReal (ℓ * deltaCount ℓ U) :=
  volume_le_deltaCount hℓ (deltaCells_finite_of_bounded hℓ hU.isBounded)

/-- **Ruzsa triangle inequality for Lebesgue measure.** -/
theorem volume_sub_mul_le (hℓ : 0 < ℓ) {X Y Z : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y)
    (hZ : IsCompact Z) (hth : IsThick ℓ Y) :
    volume (X - Z) * volume Y ≤ 288 * (volume (X - Y) * volume (Y - Z)) := by
  have hR := deltaCount_ruzsa_triangle hℓ hX.isBounded hY.isBounded hZ.isBounded
  have t1 : IsThick ℓ (X - Y) := by rw [sub_eq_add_neg]; exact hth.neg.add_left X
  have t2 : IsThick ℓ (Y - Z) := by rw [sub_eq_add_neg]; exact hth.add_right _
  have e1 := ofReal_deltaCount_le_of_thick hℓ (isCompact_sub' hX hY) t1
  have e2 := ofReal_deltaCount_le_of_thick hℓ (isCompact_sub' hY hZ) t2
  calc volume (X - Z) * volume Y
      ≤ ENNReal.ofReal (ℓ * deltaCount ℓ (X - Z)) * ENNReal.ofReal (ℓ * deltaCount ℓ Y) :=
        mul_le_mul' (volume_le_ofReal_deltaCount hℓ (isCompact_sub' hX hZ))
          (volume_le_ofReal_deltaCount hℓ hY)
    _ = ENNReal.ofReal (ℓ ^ 2 * (deltaCount ℓ (X - Z) * deltaCount ℓ Y : ℕ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (ℓ ^ 2 * (8 * (deltaCount ℓ (X - Y) * deltaCount ℓ (Y - Z)) : ℕ)) := by
        gcongr
    _ = 8 * (ENNReal.ofReal (ℓ * deltaCount ℓ (X - Y)) *
          ENNReal.ofReal (ℓ * deltaCount ℓ (Y - Z))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 8,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; push_cast; ring
    _ ≤ 8 * ((6 * volume (X - Y)) * (6 * volume (Y - Z))) := by gcongr
    _ = 288 * (volume (X - Y) * volume (Y - Z)) := by ring

/-- **Corollary 2.3 for Lebesgue measure.** `|X + X| |Y| ≤ 288 |Y + X|²`. -/
theorem volume_add_self_mul_le (hℓ : 0 < ℓ) {X Y : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y)
    (hth : IsThick ℓ X) : volume (X + X) * volume Y ≤ 288 * volume (Y + X) ^ 2 := by
  have hC := deltaCount_add_self_le hℓ hX.isBounded hY.isBounded
  have e1 := ofReal_deltaCount_le_of_thick hℓ (hY.add hX) (hth.add_left Y)
  calc volume (X + X) * volume Y
      ≤ ENNReal.ofReal (ℓ * deltaCount ℓ (X + X)) * ENNReal.ofReal (ℓ * deltaCount ℓ Y) :=
        mul_le_mul' (volume_le_ofReal_deltaCount hℓ (hX.add hX))
          (volume_le_ofReal_deltaCount hℓ hY)
    _ = ENNReal.ofReal (ℓ ^ 2 * (deltaCount ℓ (X + X) * deltaCount ℓ Y : ℕ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (ℓ ^ 2 * (8 * deltaCount ℓ (Y + X) ^ 2 : ℕ)) := by gcongr
    _ = 8 * ENNReal.ofReal (ℓ * deltaCount ℓ (Y + X)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 8,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; push_cast; ring
    _ ≤ 8 * (6 * volume (Y + X)) ^ 2 := by gcongr
    _ = 288 * volume (Y + X) ^ 2 := by ring

/-- **Plünnecke–Ruzsa for Lebesgue measure, uniform form.** If `X` is thick and
`|X + Yᵢ| ≤ γ|X|` for every `i < k`, then `|Y₀ + ⋯ + Y_{k−1}| ≤ 6(k+1)(12kγ)^k |X|`. -/
theorem volume_sum_le (hℓ : 0 < ℓ) {k : ℕ} {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hth : IsThick ℓ X) (Y : Fin k → Set ℝ) (hY : ∀ i, IsCompact (Y i)) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ i, (volume (X + Y i)).toReal ≤ γ * (volume X).toReal) :
    (volume (∑ i, Y i)).toReal ≤ 6 * (k + 1) * (12 * k * γ) ^ k * (volume X).toReal := by
  have hfin : ∀ {U : Set ℝ}, IsCompact U → volume U ≠ ⊤ := fun hU => hU.measure_lt_top.ne
  have hsumc : IsCompact (∑ i, Y i) := by
    have : ∀ s : Finset (Fin k), IsCompact (∑ i ∈ s, Y i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hY a).add ih
    exact this _
  -- real forms of the two conversions
  have up : ∀ {U : Set ℝ}, IsCompact U → (volume U).toReal ≤ ℓ * deltaCount ℓ U := by
    intro U hU
    have := volume_le_ofReal_deltaCount hℓ hU
    exact (ENNReal.toReal_le_toReal (hfin hU) ENNReal.ofReal_ne_top).2 this |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have down : ∀ {U : Set ℝ}, IsCompact U → IsThick ℓ U →
      ℓ * deltaCount ℓ U ≤ 6 * (volume U).toReal := by
    intro U hU htU
    have := ofReal_deltaCount_le_of_thick hℓ hU htU
    have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (hfin hU))).2 this
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul] at h2
  have hcount : ∀ i, (deltaCount ℓ (X + Y i) : ℝ) ≤ (6 * γ) * deltaCount ℓ X := by
    intro i
    have a1 := down (hX.add (hY i)) (hth.add_right _)
    have a2 := up hX
    have := h i
    have : ℓ * deltaCount ℓ (X + Y i) ≤ ℓ * ((6 * γ) * deltaCount ℓ X) := by nlinarith
    exact le_of_mul_le_mul_left this hℓ
  have hP := deltaCount_sum_le hℓ hX.isBounded hXne Y (fun i => (hY i).isBounded)
    (by positivity) hcount
  have hXd := down hX hth
  calc (volume (∑ i, Y i)).toReal ≤ ℓ * deltaCount ℓ (∑ i, Y i) := up hsumc
    _ ≤ ℓ * ((k + 1) * (2 * k * (6 * γ)) ^ k * deltaCount ℓ X) := by gcongr
    _ = (k + 1) * (12 * k * γ) ^ k * (ℓ * deltaCount ℓ X) := by ring
    _ ≤ (k + 1) * (12 * k * γ) ^ k * (6 * (volume X).toReal) := by gcongr
    _ = 6 * (k + 1) * (12 * k * γ) ^ k * (volume X).toReal := by ring

end Kolmogorov.PointToSet
