/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Line.Basic

/-!
# Fiedler–Stull, Lemma 15 as printed is false

Fiedler–Stull, *Universal sets for projections*, Lemma 15, prints:
for an oracle `A`, points `x, w ∈ ℝ²`, a direction `e ∈ S¹` and a
precision `b` such that `p_e x = p_e w` up to precision `b`,
`K_b^A(w) ≥ K_b^A(x) + K^A_{b-a,b}(e | x) + O(log b)`, with
`a = -log |x - w|`.

The fine-scale source term `K_b^A(x)` makes this false.  Take the
oracle `A` that encodes the origin, so that `K_b^A(0) = O(log b)`;
take any `x` of effective dimension two relative to `A`, `w = 0`, and
`e` the unit vector orthogonal to `x`.  Then `p_e x = p_e w` exactly,
the separation scale `a` is fixed, the conditional term is
nonnegative, and `K_b^A(x) ≥ (2 - ε) b` eventually.  We refute even
the per-instance form in which the constant of the `O(log b)` term is
allowed to depend on every datum.

The valid repair (coarse source term `K_a^A(x)`) is
`planar_normal_row_uniform`.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Kolmogorov.PointToSet

private theorem fsl15_tendsto_log_succ_div_zero :
    Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 2) / (r : ℝ))
      atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto
        (fun r : ℕ => Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtwo : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem fsl15_tendsto_overhead (D c : ℝ) :
    Tendsto (fun r : ℕ => (D * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have h :
      Tendsto
        (fun r : ℕ =>
          (D / Real.log 2) * (Real.log ((r : ℝ) + 2) / (r : ℝ)) +
            c / (r : ℝ))
        atTop (𝓝 ((D / Real.log 2) * 0 + 0)) :=
    (fsl15_tendsto_log_succ_div_zero.const_mul (D / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

/-- A logarithmic precision-complexity bound along dyadic radii
forces upper effective dimension zero. Lutz–Lutz (2018),
point-dimension normalization. -/
theorem staticPointDimensions_upper_eq_zero_of_log_bound {d : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) (D c : ℝ)
    (h : ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation d) A x
        (dyadicRadius r) : ℝ) ≤ D * Real.logb 2 ((r : ℝ) + 2) + c) :
    (staticPointDimensions (euclideanPresentation d) A x).2 = 0 := by
  let P := euclideanPresentation d
  have heq :
      (staticPointDimensions P A x).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r)) atTop :=
    dimension_along_scales_upper P A x dyadicRadius
      (fun m => by unfold dyadicRadius; positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hbound :
      ∀ᶠ r : ℕ in atTop,
        normalizedPrecisionComplexity P A x (dyadicRadius r) ≤
          ENNReal.ofReal
            ((D * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, h] with r hr hr'
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hr' hrpos.le)
  have htend :
      Tendsto
        (fun r : ℕ =>
          ENNReal.ofReal
            ((D * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal (fsl15_tendsto_overhead D c)
  change (staticPointDimensions P A x).2 = 0
  rw [heq]
  exact le_antisymm
    ((limsup_le_limsup hbound).trans htend.limsup_eq.le) bot_le

/-- The unit vector orthogonal to a nonzero planar vector. -/
noncomputable def fsl15Normal (x : PlanePoint) : PlanePoint :=
  ‖x‖⁻¹ • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 1, x 0]

theorem fsl15Normal_projection (x : PlanePoint) :
    projectionScalar (fsl15Normal x) x = 0 := by
  unfold projectionScalar fsl15Normal
  rw [inner_smul_left]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  right; ring

theorem fsl15Normal_norm {x : PlanePoint} (hx : x ≠ 0) :
    ‖fsl15Normal x‖ = 1 := by
  unfold fsl15Normal
  have hv : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 1, x 0]‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two]
    ring
  rw [norm_smul, hv, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- **Fiedler–Stull, Lemma 15, printed version, is false.**
There are an oracle `A`, distinct points `x ≠ w` and a unit
direction `e` with `p_e x = p_e w` exactly, such that for every
nonnegative conditional term and every constant `C`, the printed
inequality `K_b^A(x) + cond b ≤ K_b^A(w) + C log b + C` fails for
infinitely many precisions `b`. -/
theorem fiedlerStull_lemma15_printed_false :
    ∃ (A : Set ℕ) (x w e : PlanePoint),
      ‖e‖ = 1 ∧ x ≠ w ∧ projectionScalar e x = projectionScalar e w ∧
      ∀ (cond : ℕ → ℝ), (∀ b, 0 ≤ cond b) → ∀ C : ℝ,
        ¬ ∀ᶠ b : ℕ in atTop,
          (precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius b) : ℝ) + cond b ≤
            (precisionComplexityNat (euclideanPresentation 2) A w
              (dyadicRadius b) : ℝ) +
              C * Real.logb 2 ((b : ℝ) + 2) + C := by
  let A : Set ℕ := pointOracle (0 : PlanePoint)
  have hae := euclidean_ae_full_relative_dimension 2 A
  have hne : ∀ᵐ z ∂(volume : Measure PlanePoint), z ≠ 0 := by
    have : (volume : Measure PlanePoint) {0} = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.mp this
  obtain ⟨x, hx, hx0⟩ := (hae.and hne).exists
  refine ⟨A, x, 0, fsl15Normal x, fsl15Normal_norm hx0, hx0, ?_, ?_⟩
  · rw [fsl15Normal_projection]
    simp [projectionScalar]
  · intro cond hcond C hev
    obtain ⟨c, hc⟩ := pointOracle_precision_log (0 : PlanePoint)
    have hlog : ∀ b : ℕ, Real.logb 2 ((b : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := fun b =>
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hlog0 : ∀ b : ℕ, 0 ≤ Real.logb 2 ((b : ℝ) + 2) := fun b =>
      Real.logb_nonneg (by norm_num) (by linarith [(b.cast_nonneg : (0:ℝ) ≤ b)])
    have hbound : ∀ᶠ b : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) ≤
          (2 + |C|) * Real.logb 2 ((b : ℝ) + 2) + (c + |C|) := by
      filter_upwards [hev] with b hb
      have h1 := hc b
      have h2 := hcond b
      have h3 := hlog b
      have h4 := hlog0 b
      have h5 : C * Real.logb 2 ((b : ℝ) + 2) ≤
          |C| * Real.logb 2 ((b : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h4
      have h6 := le_abs_self C
      nlinarith
    have hup := staticPointDimensions_upper_eq_zero_of_log_bound A x _ _ hbound
    have hle := euclidean_lower_relative_dimension_le_upper 2 A x
    rw [hx, hup] at hle
    norm_num at hle

end Kolmogorov.PointToSet
