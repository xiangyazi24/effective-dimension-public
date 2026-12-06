/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.PlaneCells
import EffectiveDimension.Geometry.DeltaRingExpansion
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: coordinates from three directions

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. The
source normalises three directions by a projective map. With the linear parametrisation
`p_t(x,y) = x + ty` no such map is needed: for distinct `t₁, t₂, t₃` put

`U = λ₁ p_{t₁}`, `V = λ₂ p_{t₂}`, `λ₁ = (t₃ − t₂)/(t₁ − t₂)`, `λ₂ = (t₃ − t₁)/(t₂ − t₁)`.

Then `p_{t₃} = U + V`, and for `t ≠ t₂`

`p_t = m(t) (U + x(t) V)`, `m(t) = (t − t₂)/(t₃ − t₂)`, `x(t) = k (t − t₁)/(t − t₂)`, `k = (t₃ − t₂)/(t₃ − t₁)`.

`x` is a Möbius map with `x(t₁) = 0`, `x(t₃) = 1`, `x(t₂) = ∞`, and
`x(t) − x(s) = k (t₁ − t₂)(t − s)/((t − t₂)(s − t₂))`, so on `[−1,1]` it expands distances by at least
`|k||t₁ − t₂|/4`. On the closed region `|k||t − t₁| ≤ |t − t₂|` one has `|x(t)| ≤ 1`; the complementary region is
the same with `t₁, t₂` (and `U, V`) exchanged.

The last section turns a Frostman measure `ν` on a compact set of directions into a `(κ,C)`-measure on
`[0,1]` (the input of Theorem 1.2) by pushing forward under a map with Lipschitz inverse.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- `λ₁ = (t₃ − t₂)/(t₁ − t₂)`. -/
noncomputable def coordLam (t₁ t₂ t₃ : ℝ) : ℝ := (t₃ - t₂) / (t₁ - t₂)

/-- The first coordinate `U = λ₁ p_{t₁}`. -/
noncomputable def coordU (t₁ t₂ t₃ : ℝ) : ℝ × ℝ → ℝ :=
  linForm (coordLam t₁ t₂ t₃, coordLam t₁ t₂ t₃ * t₁)

/-- `k = (t₃ − t₂)/(t₃ − t₁)`. -/
noncomputable def mobK (t₁ t₂ t₃ : ℝ) : ℝ := (t₃ - t₂) / (t₃ - t₁)

/-- The Möbius parameter `x(t) = k (t − t₁)/(t − t₂)`. -/
noncomputable def mobX (t₁ t₂ t₃ t : ℝ) : ℝ := mobK t₁ t₂ t₃ * (t - t₁) / (t - t₂)

/-- The factor `m(t) = (t − t₂)/(t₃ − t₂)`. -/
noncomputable def mobM (t₂ t₃ t : ℝ) : ℝ := (t - t₂) / (t₃ - t₂)

variable {t₁ t₂ t₃ : ℝ}

theorem proj_third_eq (h12 : t₁ ≠ t₂) (z : ℝ × ℝ) :
    bourgainProj t₃ z = coordU t₁ t₂ t₃ z + coordU t₂ t₁ t₃ z := by
  have h1 : t₁ - t₂ ≠ 0 := sub_ne_zero.2 h12
  have h2 : t₂ - t₁ ≠ 0 := sub_ne_zero.2 h12.symm
  simp only [bourgainProj, coordU, coordLam, linForm]
  field_simp
  ring

theorem proj_eq_mob (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ} (ht : t ≠ t₂)
    (z : ℝ × ℝ) :
    bourgainProj t z =
      mobM t₂ t₃ t * (coordU t₁ t₂ t₃ z + mobX t₁ t₂ t₃ t * coordU t₂ t₁ t₃ z) := by
  have h1 : t₁ - t₂ ≠ 0 := sub_ne_zero.2 h12
  have h2 : t₂ - t₁ ≠ 0 := sub_ne_zero.2 h12.symm
  have h3 : t₃ - t₁ ≠ 0 := sub_ne_zero.2 h13
  have h4 : t₃ - t₂ ≠ 0 := sub_ne_zero.2 h23
  have h5 : t - t₂ ≠ 0 := sub_ne_zero.2 ht
  simp only [bourgainProj, coordU, coordLam, linForm, mobM, mobX, mobK]
  field_simp
  ring

theorem mobK_swap : mobK t₂ t₁ t₃ = (mobK t₁ t₂ t₃)⁻¹ := by
  simp only [mobK, inv_div]

theorem mobX_sub {t s : ℝ} (ht : t ≠ t₂) (hs : s ≠ t₂) :
    mobX t₁ t₂ t₃ t - mobX t₁ t₂ t₃ s =
      mobK t₁ t₂ t₃ * (t₁ - t₂) * (t - s) / ((t - t₂) * (s - t₂)) := by
  have h5 : t - t₂ ≠ 0 := sub_ne_zero.2 ht
  have h6 : s - t₂ ≠ 0 := sub_ne_zero.2 hs
  simp only [mobX]
  field_simp
  ring

/-- `x(t)` expands distances on `[−1,1]`. -/
theorem le_abs_mobX_sub (h12 : t₁ ≠ t₂) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) {t s : ℝ}
    (htI : t ∈ Icc (-1 : ℝ) 1) (hsI : s ∈ Icc (-1 : ℝ) 1) (ht : t ≠ t₂) (hs : s ≠ t₂) :
    |mobK t₁ t₂ t₃| * |t₁ - t₂| / 4 * |t - s| ≤ |mobX t₁ t₂ t₃ t - mobX t₁ t₂ t₃ s| := by
  rw [mobX_sub ht hs, abs_div, abs_mul, abs_mul, abs_mul]
  have h1 : 0 < |t - t₂| := abs_pos.2 (sub_ne_zero.2 ht)
  have h2 : 0 < |s - t₂| := abs_pos.2 (sub_ne_zero.2 hs)
  have h3 : |t - t₂| ≤ 2 := by rw [abs_le]; constructor <;> linarith [htI.1, htI.2, ht₂.1, ht₂.2]
  have h4 : |s - t₂| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hsI.1, hsI.2, ht₂.1, ht₂.2]
  rw [le_div_iff₀ (mul_pos h1 h2)]
  have h5 : |t - t₂| * |s - t₂| ≤ 4 := by nlinarith
  have h6 : 0 ≤ |mobK t₁ t₂ t₃| * |t₁ - t₂| * |t - s| := by positivity
  calc |mobK t₁ t₂ t₃| * |t₁ - t₂| / 4 * |t - s| * (|t - t₂| * |s - t₂|)
      = |mobK t₁ t₂ t₃| * |t₁ - t₂| * |t - s| * (|t - t₂| * |s - t₂| / 4) := by ring
    _ ≤ |mobK t₁ t₂ t₃| * |t₁ - t₂| * |t - s| * 1 := by
        gcongr; linarith
    _ = _ := by ring

/-- The first region: `|k||t − t₁| ≤ |t − t₂|` inside `[−1,1]`. -/
def regionA (t₁ t₂ t₃ : ℝ) : Set ℝ :=
  {t | t ∈ Icc (-1 : ℝ) 1 ∧ |mobK t₁ t₂ t₃| * |t - t₁| ≤ |t - t₂|}

theorem isClosed_regionA (t₁ t₂ t₃ : ℝ) : IsClosed (regionA t₁ t₂ t₃) :=
  isClosed_Icc.inter (isClosed_le (continuous_const.mul (continuous_abs.comp
    (continuous_id.sub continuous_const))) (continuous_abs.comp (continuous_id.sub continuous_const)))

theorem isCompact_regionA (t₁ t₂ t₃ : ℝ) : IsCompact (regionA t₁ t₂ t₃) :=
  isCompact_Icc.of_isClosed_subset (isClosed_regionA t₁ t₂ t₃) fun _ ht => ht.1

theorem mobK_ne_zero (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) : mobK t₁ t₂ t₃ ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 h23) (sub_ne_zero.2 h13)

/-- On the first region, `t` stays away from `t₂`. -/
theorem le_abs_sub_of_mem_regionA (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ}
    (ht : t ∈ regionA t₁ t₂ t₃) :
    |mobK t₁ t₂ t₃| * |t₁ - t₂| / (1 + |mobK t₁ t₂ t₃|) ≤ |t - t₂| := by
  have hk : 0 < |mobK t₁ t₂ t₃| := abs_pos.2 (mobK_ne_zero h13 h23)
  rw [div_le_iff₀ (by positivity)]
  have htri : |t₁ - t₂| ≤ |t - t₁| + |t - t₂| := by
    calc |t₁ - t₂| = |(t - t₂) - (t - t₁)| := by ring_nf
      _ ≤ |t - t₂| + |t - t₁| := abs_sub _ _
      _ = _ := add_comm _ _
  nlinarith [ht.2]

theorem ne_of_mem_regionA (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ}
    (ht : t ∈ regionA t₁ t₂ t₃) : t ≠ t₂ := by
  intro h
  have := le_abs_sub_of_mem_regionA h13 h23 ht
  rw [h, sub_self, abs_zero] at this
  have hk : 0 < |mobK t₁ t₂ t₃| := abs_pos.2 (mobK_ne_zero h13 h23)
  have h12' : 0 < |t₁ - t₂| := abs_pos.2 (sub_ne_zero.2 h12)
  have : 0 < |mobK t₁ t₂ t₃| * |t₁ - t₂| / (1 + |mobK t₁ t₂ t₃|) := by positivity
  linarith

theorem abs_mobX_le_one (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ}
    (ht : t ∈ regionA t₁ t₂ t₃) : |mobX t₁ t₂ t₃ t| ≤ 1 := by
  have hne := ne_of_mem_regionA h12 h13 h23 ht
  have hpos : 0 < |t - t₂| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [mobX, mul_div_assoc, abs_mul, abs_div, ← mul_div_assoc, div_le_one hpos]
  exact ht.2

theorem regionA_union (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) :
    regionA t₁ t₂ t₃ ∪ regionA t₂ t₁ t₃ = Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro t (ht | ht) <;> exact ht.1
  intro t ht
  have hk : 0 < |mobK t₁ t₂ t₃| := abs_pos.2 (mobK_ne_zero h13 h23)
  rcases le_total (|mobK t₁ t₂ t₃| * |t - t₁|) |t - t₂| with h | h
  · exact Or.inl ⟨ht, h⟩
  · refine Or.inr ⟨ht, ?_⟩
    rw [mobK_swap, abs_inv]
    rw [inv_mul_le_iff₀ hk]
    exact h

theorem continuousOn_mobX (t₁ t₂ t₃ : ℝ) : ContinuousOn (mobX t₁ t₂ t₃) {t | t ≠ t₂} := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold mobX
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 ht)

/-! ### Pushing a Frostman measure forward -/

/-- Pushing a Frostman measure on a compact set of directions forward under a map whose inverse is
Lipschitz gives a `(κ', C')`-measure on `[0,1]` (for `κ' ≤ κ`), with support in the image. -/
theorem isKappaMeasure_map {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set ℝ} (hS : IsCompact S)
    (hνS : ν S ≠ 0) {f : ℝ → ℝ} (hf : ContinuousOn f S) (hfS : f '' S ⊆ Icc 0 1) {L : ℝ}
    (hL : 0 < L) (hlip : ∀ t ∈ S, ∀ s ∈ S, L * |t - s| ≤ |f t - f s|) {Cν κ κ' : ℝ} (hCν : 0 ≤ Cν)
    (hκ' : 0 < κ') (hκκ' : κ' ≤ κ)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (Cν * r ^ κ)) :
    IsKappaMeasure κ' ((ν S).toReal⁻¹ * Cν * (2 / L) ^ κ + 1)
        ((ν S)⁻¹ • (ν.restrict S).map f) ∧
      ((ν S)⁻¹ • (ν.restrict S).map f) (Icc 0 1)ᶜ = 0 ∧
      ((ν S)⁻¹ • (ν.restrict S).map f).support ⊆ f '' S := by
  set ν' := (ν S)⁻¹ • (ν.restrict S).map f
  have hSm : MeasurableSet S := hS.measurableSet
  have hfm : AEMeasurable f (ν.restrict S) := ContinuousOn.aemeasurable hf hSm
  have hνSfin : ν S ≠ ⊤ := measure_ne_top ν S
  have happ : ∀ A : Set ℝ, MeasurableSet A → ν' A = (ν S)⁻¹ * ν (f ⁻¹' A ∩ S) := by
    intro A hA
    simp only [ν', Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply_of_aemeasurable hfm hA, Measure.restrict_apply' hSm]
  have hclosed : IsClosed (f '' S) := (hS.image_of_continuousOn hf).isClosed
  have hcompl : ν' (f '' S)ᶜ = 0 := by
    rw [happ _ hclosed.measurableSet.compl]
    have : f ⁻¹' (f '' S)ᶜ ∩ S = ∅ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_empty_iff_false,
        iff_false, not_and]
      intro h ht; exact h ⟨t, ht, rfl⟩
    rw [this, measure_empty, mul_zero]
  have hsupp : ν'.support ⊆ f '' S :=
    Measure.support_subset_of_isClosed hclosed (by rw [mem_ae_iff]; exact hcompl)
  refine ⟨⟨⟨?_⟩, ?_⟩, measure_mono_null (compl_subset_compl.2 hfS) hcompl, hsupp⟩
  · rw [happ _ MeasurableSet.univ, preimage_univ, univ_inter]
    exact ENNReal.inv_mul_cancel hνS hνSfin
  · intro x _ r hr
    have hle1 : ν' (ball x r) ≤ 1 := by
      rw [happ _ measurableSet_ball]
      calc (ν S)⁻¹ * ν (f ⁻¹' ball x r ∩ S) ≤ (ν S)⁻¹ * ν S := by
            gcongr; exact inter_subset_right
        _ = 1 := ENNReal.inv_mul_cancel hνS hνSfin
    have hνSr : 0 < (ν S).toReal := ENNReal.toReal_pos hνS hνSfin
    set C' := (ν S).toReal⁻¹ * Cν * (2 / L) ^ κ + 1
    have hC'1 : 1 ≤ C' := by
      have : 0 ≤ (ν S).toReal⁻¹ * Cν * (2 / L) ^ κ := by positivity
      linarith
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [happ _ measurableSet_ball]
      by_cases hne : (f ⁻¹' ball x r ∩ S).Nonempty
      · obtain ⟨t₀, ht₀, ht₀S⟩ := hne
        have hsub : f ⁻¹' ball x r ∩ S ⊆ ball t₀ (2 * r / L) := by
          rintro t ⟨ht, htS⟩
          rw [mem_ball, Real.dist_eq, lt_div_iff₀ hL, mul_comm]
          have h1 := hlip t htS t₀ ht₀S
          have h2 : |f t - f t₀| < 2 * r := by
            rw [mem_preimage, mem_ball, Real.dist_eq] at ht ht₀
            calc |f t - f t₀| = |(f t - x) - (f t₀ - x)| := by ring_nf
              _ ≤ |f t - x| + |f t₀ - x| := abs_sub _ _
              _ < r + r := add_lt_add ht ht₀
              _ = 2 * r := by ring
          linarith
        calc (ν S)⁻¹ * ν (f ⁻¹' ball x r ∩ S) ≤ (ν S)⁻¹ * ν (ball t₀ (2 * r / L)) := by
              gcongr
          _ ≤ (ν S)⁻¹ * ENNReal.ofReal (Cν * (2 * r / L) ^ κ) := by
              gcongr; exact hν t₀ _ (by positivity)
          _ = ENNReal.ofReal ((ν S).toReal⁻¹ * (Cν * (2 * r / L) ^ κ)) := by
              have e : (ν S)⁻¹ = ENNReal.ofReal ((ν S).toReal⁻¹) := by
                rw [ENNReal.ofReal_inv_of_pos hνSr, ENNReal.ofReal_toReal hνSfin]
              rw [e, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (C' * r ^ κ') := by
              apply ENNReal.ofReal_le_ofReal
              have hrκ : r ^ κ ≤ r ^ κ' := Real.rpow_le_rpow_of_exponent_ge hr hr1 hκκ'
              have e : (2 * r / L) ^ κ = (2 / L) ^ κ * r ^ κ := by
                rw [← Real.mul_rpow (by positivity) hr.le]; ring_nf
              rw [e]
              have h0 : 0 ≤ (ν S).toReal⁻¹ * Cν * (2 / L) ^ κ := by positivity
              have h1 : 0 ≤ r ^ κ' := Real.rpow_nonneg hr.le _
              calc (ν S).toReal⁻¹ * (Cν * ((2 / L) ^ κ * r ^ κ))
                  = ((ν S).toReal⁻¹ * Cν * (2 / L) ^ κ) * r ^ κ := by ring
                _ ≤ ((ν S).toReal⁻¹ * Cν * (2 / L) ^ κ) * r ^ κ' := by gcongr
                _ ≤ C' * r ^ κ' := by gcongr; linarith
      · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty, mul_zero]; exact zero_le
    · refine hle1.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have : 1 ≤ r ^ κ' := Real.one_le_rpow hr1.le hκ'.le
      nlinarith

end Kolmogorov.PointToSet
