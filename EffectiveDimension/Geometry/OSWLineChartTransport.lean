/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWLineSlopeChart

/-!
# The two charts of the line space of Orponen–Shmerkin–Wang, Definition 2.6

Orponen–Shmerkin–Wang, arXiv:2209.00348, Definition 2.6 and the deduction of Theorem 2.7. Every
affine line has a direction spanned by `(1, m)` or by `(m, 1)` with `|m| ≤ 1`. The second chart is
the first one after the isometry `oswSwap` exchanging the two coordinates, which preserves the
distance `oswLineDist` and the closed neighbourhoods `oswMetricTube`.

* `OSWAffineLine.map`, `oswLineDist_map`, `map_mem_oswMetricTube`: transport of lines along a
  linear isometry;
* `oswLineChart`, `oswLineSlope`, `oswLineIntercept`: the chart of a line and its slope and intercept
  in that chart (`oswLineChart_spec`: the transported line is of bounded slope).
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- The isometry exchanging the two coordinates of the plane. -/
def oswSwap : PlanePoint ≃ₗᵢ[ℝ] PlanePoint where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    show ‖(!₂[x 1, x 0] : PlanePoint)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, add_comm]

/-- The isometry of chart `c`: the identity for `false`, the coordinate exchange for `true`. -/
def oswChartIso : Bool → PlanePoint ≃ₗᵢ[ℝ] PlanePoint
  | false => LinearIsometryEquiv.refl ℝ PlanePoint
  | true => oswSwap

@[simp] theorem oswChartIso_false (x : PlanePoint) : oswChartIso false x = x := rfl

@[simp] theorem oswChartIso_true_zero (x : PlanePoint) : oswChartIso true x 0 = x 1 := by
  simp [oswChartIso, oswSwap]

@[simp] theorem oswChartIso_true_one (x : PlanePoint) : oswChartIso true x 1 = x 0 := by
  simp [oswChartIso, oswSwap]

/-- The line `σ L` for a linear isometry `σ` of the plane. -/
def OSWAffineLine.map (σ : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) (L : OSWAffineLine) : OSWAffineLine where
  direction := L.direction.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)
  dim_direction := by
    rw [LinearEquiv.finrank_map_eq]
    exact L.dim_direction
  offset := σ L.offset
  offset_perp := by
    rw [Submodule.mem_orthogonal]
    rintro u ⟨w, hw, rfl⟩
    have h := (Submodule.mem_orthogonal _ _).mp L.offset_perp w hw
    show inner ℝ (σ w) (σ L.offset) = 0
    rw [σ.inner_map_map]
    exact h

theorem norm_starProjection_sub_map (σ : PlanePoint ≃ₗᵢ[ℝ] PlanePoint)
    (D D' : Submodule ℝ PlanePoint) :
    ‖(D.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection -
        (D'.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection‖ =
      ‖D.starProjection - D'.starProjection‖ := by
  have hp : ∀ (E : Submodule ℝ PlanePoint) (x : PlanePoint),
      (E.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection x =
        σ (E.starProjection (σ.symm x)) :=
    fun E x => Submodule.starProjection_map_apply σ E x
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [sub_apply, hp, hp, ← map_sub, σ.norm_map, ← sub_apply]
    calc _ ≤ ‖D.starProjection - D'.starProjection‖ * ‖σ.symm x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [σ.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    have h1 := hp D (σ y)
    have h2 := hp D' (σ y)
    rw [σ.symm_apply_apply] at h1 h2
    calc ‖(D.starProjection - D'.starProjection) y‖
        = ‖σ ((D.starProjection - D'.starProjection) y)‖ := (σ.norm_map _).symm
      _ = ‖((D.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection -
            (D'.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection) (σ y)‖ := by
          rw [sub_apply, sub_apply, h1, h2, map_sub]
      _ ≤ _ * ‖σ y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [σ.norm_map]

/-- A linear isometry preserves the distance of Definition 2.6. -/
theorem oswLineDist_map (σ : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) (L M : OSWAffineLine) :
    oswLineDist (L.map σ) (M.map σ) = oswLineDist L M := by
  show ‖(L.direction.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection -
      (M.direction.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection‖ +
        ‖σ L.offset - σ M.offset‖ = _
  rw [norm_starProjection_sub_map, ← map_sub, σ.norm_map]
  rfl

/-- A linear isometry carries the closed neighbourhood of a line to that of the image line. -/
theorem map_mem_oswMetricTube (σ : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) {δ : ℝ} {L : OSWAffineLine}
    {x : PlanePoint} (h : x ∈ oswMetricTube δ L) : σ x ∈ oswMetricTube δ (L.map σ) := by
  have h' : ‖x - L.offset - L.direction.starProjection (x - L.offset)‖ ≤ δ := h
  show ‖σ x - σ L.offset - (L.direction.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint)).starProjection
      (σ x - σ L.offset)‖ ≤ δ
  have e : σ x - σ L.offset = σ (x - L.offset) := (map_sub σ x L.offset).symm
  rw [e, Submodule.starProjection_map_apply σ, σ.symm_apply_apply, ← map_sub, σ.norm_map]
  exact h'

/-! ### Every line has a chart of bounded slope -/

theorem OSWChart0.of_vec {L : OSWAffineLine} {σ : PlanePoint ≃ₗᵢ[ℝ] PlanePoint} {v : PlanePoint}
    (hD : L.direction = ℝ ∙ v) (h0 : σ v 0 ≠ 0) (h : |σ v 1| ≤ |σ v 0|) :
    OSWChart0 (L.map σ) (σ v 1 / σ v 0) := by
  refine ⟨?_, ?_⟩
  · rw [abs_div]; exact (div_le_one (abs_pos.mpr h0)).mpr h
  · have e : (L.map σ).direction = ℝ ∙ σ v := by
      show L.direction.map (σ.toLinearEquiv : PlanePoint →ₗ[ℝ] PlanePoint) = _
      rw [hD, Submodule.map_span, Set.image_singleton]
      rfl
    rw [e]
    have e2 : oswDirVec (σ v 1 / σ v 0) = (σ v 0)⁻¹ • σ v := by
      ext i
      fin_cases i
      · simp [h0]
      · simp [div_eq_inv_mul]
    rw [e2]
    exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero h0)) _).symm

theorem exists_oswChart0 (L : OSWAffineLine) :
    ∃ c : Bool, ∃ m : ℝ, OSWChart0 (L.map (oswChartIso c)) m := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp L.dim_direction
  have hD : L.direction = ℝ ∙ (v : PlanePoint) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      have : w = c • (v : PlanePoint) := by
        have := congrArg Subtype.val hc
        simpa using this.symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)
  have hv0' : (v : PlanePoint) ≠ 0 := fun h => hv0 (Subtype.ext h)
  rcases le_total |(v : PlanePoint) 1| |(v : PlanePoint) 0| with h | h
  · have h0 : (v : PlanePoint) 0 ≠ 0 := by
      intro h0
      have h1 : (v : PlanePoint) 1 = 0 := by
        have : |(v : PlanePoint) 1| ≤ 0 := by simpa [h0] using h
        exact abs_nonpos_iff.mp this
      apply hv0'
      ext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨false, _, OSWChart0.of_vec (σ := oswChartIso false) hD h0 h⟩
  · have h1 : (v : PlanePoint) 1 ≠ 0 := by
      intro h1
      have h0 : (v : PlanePoint) 0 = 0 := by
        have : |(v : PlanePoint) 0| ≤ 0 := by simpa [h1] using h
        exact abs_nonpos_iff.mp this
      apply hv0'
      ext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨true, _, OSWChart0.of_vec (σ := oswChartIso true) hD (by simpa using h1) (by simpa using h)⟩

open Classical in
/-- The chart of a line: `false` if its direction is spanned by `(1, m)`, `|m| ≤ 1`, else `true`. -/
def oswLineChart (L : OSWAffineLine) : Bool :=
  if ∃ m : ℝ, OSWChart0 (L.map (oswChartIso false)) m then false else true

theorem oswLineChart_spec (L : OSWAffineLine) :
    ∃ m : ℝ, OSWChart0 (L.map (oswChartIso (oswLineChart L))) m := by
  obtain ⟨c, m, hm⟩ := exists_oswChart0 L
  unfold oswLineChart
  split_ifs with h
  · exact h
  · cases c
    · exact absurd ⟨m, hm⟩ h
    · exact ⟨m, hm⟩

open Classical in
/-- The slope of a line in its chart. -/
def oswLineSlope (L : OSWAffineLine) : ℝ :=
  if h : ∃ m : ℝ, OSWChart0 (L.map (oswChartIso (oswLineChart L))) m then h.choose else 0

theorem oswLineSlope_spec (L : OSWAffineLine) :
    OSWChart0 (L.map (oswChartIso (oswLineChart L))) (oswLineSlope L) := by
  unfold oswLineSlope
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (oswLineChart_spec L) h

/-- The intercept of a line in its chart. -/
def oswLineIntercept (L : OSWAffineLine) : ℝ :=
  oswIntercept (L.map (oswChartIso (oswLineChart L))) (oswLineSlope L)

end

end Kolmogorov.PointToSet
