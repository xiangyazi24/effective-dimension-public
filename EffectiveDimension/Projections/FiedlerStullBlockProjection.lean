/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPerpendicularBlocks
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Metric.DimHZeroOfCovers

/-!
# Hausdorff dimension of a delayed perpendicular slice

Fiedler–Stull, arXiv:2411.16001v2, Proposition 20. At the end of each erased
angle block, the projection of the slice is determined, up to an error
of order `2^(-10000*a n)`, by the first `400*a n` digits of its first
coordinate.
-/

namespace Kolmogorov.PointToSet

open Filter Finset Metric Set MeasureTheory
open scoped Topology ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

private theorem blockProjection_coordinates (φ : ℝ) (x : PlanePoint) :
    projectionScalar (stullProjectionAngle φ) x = Real.cos φ * x 0 + Real.sin φ * x 1 := by
  simp [projectionScalar, stullProjectionAngle, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem abs_stullProjectionAngle_coord_sub (φ θ : ℝ) (j : Fin 2) :
    |stullProjectionAngle φ j - stullProjectionAngle θ j| ≤ |φ - θ| := by
  have h : |stullProjectionAngle φ j - stullProjectionAngle θ j| ≤
      dist (stullProjectionAngle φ) (stullProjectionAngle θ) := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (stullProjectionAngle φ - stullProjectionAngle θ) j)
  exact h.trans (by rw [← Real.dist_eq]; exact fsAngle_forward φ θ)

private theorem blockProjection_erased_dist {a : ℕ → ℕ} (ha : StrictMono a)
    (ha₂ : ∀ n, 2 ≤ a n) (hsep : ∀ n, 10000 * a n ≤ 400 * a (n + 1))
    {φ : ℝ} (hφ : φ ∈ Icc (1/2 : ℝ) (3/4))
    (herase : ∀ n, |φ - fiedlerStullBlockFloor φ (a n)| ≤ dyadicRadius (10000 * a n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (n : ℕ),
      dist (projectionScalar (stullProjectionAngle φ) (fiedlerStullBlockPoint a φ x))
        (projectionScalar (stullProjectionAngle φ)
          (fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x (400 * a n)))) ≤
          C * dyadicRadius (10000 * a n) := by
  obtain ⟨M, hM, hm⟩ := exists_fiedlerStullBlockSlope_bound
  have hc (n : ℕ) : |fiedlerStullBlockSlope a φ n| ≤ M :=
    hm _ (fiedlerStullBlockFloor_mem_arc hφ (ha₂ n))
  refine ⟨2*(1+M), by positivity, fun u n => ?_⟩
  let θ := fiedlerStullBlockFloor φ (a n)
  let c := fiedlerStullBlockSlope a φ n
  let d := fiedlerStullBlockMass a u n
  let B := fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor u (10000 * a n))
  let Q := fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor u (400 * a n))
  let P := projectionScalar (stullProjectionAngle φ)
  have hv := fiedlerStullBlockPoint_endpoint_sub ha hsep hc u n
  have hd₀ : 0 ≤ d :=
    sub_nonneg.mpr (fiedlerStullBlockFloor_mono u (by omega : 400 * a n ≤ 10000 * a n))
  have hd₁ : d ≤ 1 := by
    have h := (fiedlerStullBlockFloor_error u (400 * a n)).2
    have h₂ := (fiedlerStullBlockFloor_error u (10000 * a n)).1
    have h₃ : dyadicRadius (400 * a n) ≤ 1 := by
      unfold dyadicRadius
      exact pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [d, fiedlerStullBlockMass]
    linarith
  have hθ := fiedlerStullBlockFloor_mem_arc hφ (ha₂ n)
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_gt_three])
  have hcancel : Real.sin θ * c = Real.cos θ := by
    change Real.sin θ * (Real.cos θ / Real.sin θ) = Real.cos θ
    field_simp [hsin.ne']
  have hcos : |Real.cos φ - Real.cos θ| ≤ dyadicRadius (10000 * a n) :=
    (abs_stullProjectionAngle_coord_sub φ θ 0).trans (herase n)
  have hsin' : |Real.sin φ - Real.sin θ| ≤ dyadicRadius (10000 * a n) :=
    (abs_stullProjectionAngle_coord_sub φ θ 1).trans (herase n)
  have hcoef : |Real.cos φ - Real.sin φ * c| ≤ (1+M) * dyadicRadius (10000 * a n) := by
    have he : Real.cos φ - Real.sin φ * c =
        (Real.cos φ - Real.cos θ) - (Real.sin φ - Real.sin θ) * c := by
      rw [sub_mul, hcancel]
      ring
    rw [he]
    have habs : |(Real.cos φ - Real.cos θ) - (Real.sin φ - Real.sin θ) * c| ≤
        |Real.cos φ - Real.cos θ| + |(Real.sin φ - Real.sin θ) * c| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Real.cos φ - Real.cos θ) 0 ((Real.sin φ - Real.sin θ) * c)
    refine habs.trans ?_
    rw [abs_mul]
    have hprod : |Real.sin φ - Real.sin θ| * |c| ≤ dyadicRadius (10000 * a n) * M :=
      mul_le_mul hsin' (hc n) (abs_nonneg _) (dyadicRadius_pos _).le
    linarith
  have hBQ : dist (P B) (P Q) ≤ (1+M) * dyadicRadius (10000 * a n) := by
    change ((B - Q) 0 = d ∧ (B - Q) 1 = -c * d) at hv
    have h₀ : B 0 - Q 0 = d := by simpa only [PiLp.sub_apply] using hv.1
    have h₁ : B 1 - Q 1 = -c * d := by simpa only [PiLp.sub_apply] using hv.2
    rw [Real.dist_eq]
    have he : P B - P Q = (Real.cos φ - Real.sin φ * c) * d := by
      calc
        _ = Real.cos φ * (B 0 - Q 0) + Real.sin φ * (B 1 - Q 1) := by
          simp only [P, blockProjection_coordinates]
          ring
        _ = _ := by rw [h₀, h₁]; ring
    rw [he, abs_mul, abs_of_nonneg hd₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd₁).trans hcoef
  have hPB : dist (P (fiedlerStullBlockPoint a φ u)) (P B) ≤
      (1+M) * dyadicRadius (10000 * a n) := by
    have hLip : LipschitzWith 1 P := projectionScalar_lipschitz _ (fsAngle_norm _)
    refine ((hLip.dist_le_mul _ _).trans ?_)
    simpa only [NNReal.coe_one, one_mul] using
      fiedlerStullBlockPoint_floor_dist ha hsep hM.le hc u (10000 * a n)
  calc
    _ ≤ dist (P (fiedlerStullBlockPoint a φ u)) (P B) + dist (P B) (P Q) :=
      dist_triangle _ _ _
    _ ≤ _ := by linarith

/-- The erased blocks make the projected slice have Hausdorff dimension
at most `400/10000 = 1/25`. -/
theorem fiedlerStullBlockSlice_projection_dimH_le {a : ℕ → ℕ} (ha : StrictMono a)
    (ha₂ : ∀ n, 2 ≤ a n) (hsep : ∀ n, 10000 * a n ≤ 400 * a (n+1))
    {φ : ℝ} (hφ : φ ∈ Icc (1/2 : ℝ) (3/4))
    (herase : ∀ n, |φ - fiedlerStullBlockFloor φ (a n)| ≤ dyadicRadius (10000 * a n)) :
    dimH (projectionImage (stullProjectionAngle φ) (fiedlerStullBlockSlice a φ)) ≤
      ENNReal.ofReal (1/25 : ℝ) := by
  obtain ⟨C, hC, hcov⟩ := blockProjection_erased_dist ha ha₂ hsep hφ herase
  let E := projectionImage (stullProjectionAngle φ) (fiedlerStullBlockSlice a φ)
  let m (n : ℕ) := 400 * a n
  let b (n : ℕ) := 10000 * a n
  let ρ (n : ℕ) := C * dyadicRadius (b n)
  let U (n : ℕ) (i : Fin (2^(m n))) : Set ℝ :=
    closedBall (projectionScalar (stullProjectionAngle φ)
      (fiedlerStullBlockPoint a φ ((i.val : ℝ) / (2 : ℝ)^(m n)))) (ρ n)
  have hsub (n : ℕ) : E ⊆ ⋃ i, U n i := by
    rintro _ ⟨p, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := fiedlerStullBlockFloor_grid x hx (m n)
    refine mem_iUnion.mpr ⟨i, mem_closedBall.mpr ?_⟩
    rw [← hi]
    exact hcov x n
  have hdiam (n : ℕ) (i : Fin (2^(m n))) :
      ediam (U n i) ≤ ENNReal.ofReal (2 * ρ n) := by
    refine ediam_le fun p hp q hq => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact (dist_triangle _ _ _).trans (add_le_add (mem_closedBall.mp hp)
      (by simpa only [dist_comm] using mem_closedBall.mp hq)) |>.trans_eq (by ring)
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact (ha.id_le n).trans (by change a n ≤ 10000 * a n; omega)
  have hr : Tendsto (fun n => ENNReal.ofReal (2 * ρ n)) atTop (𝓝 0) := by
    have hdy : Tendsto (fun n => dyadicRadius (b n)) atTop (𝓝 0) := by
      unfold dyadicRadius
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hb
    have hr' : Tendsto (fun n => 2 * ρ n) atTop (𝓝 0) := by
      simpa only [ρ, mul_zero] using (hdy.const_mul C).const_mul (2 : ℝ)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr'
  have hsum (n : ℕ) :
      (∑ i : Fin (2^(m n)), ediam (U n i) ^ (1/25 : ℝ)) ≤
        ENNReal.ofReal (2*C) ^ (1/25 : ℝ) := by
    have he :
        ENNReal.ofReal (2 * ρ n) =
          ENNReal.ofReal (2*C) * ((2 : ℝ≥0∞)⁻¹) ^ b n := by
      dsimp only [ρ, dyadicRadius]
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpow : ((2 : ℝ≥0∞)⁻¹ ^ b n) ^ (1/25 : ℝ) = ((2 : ℝ≥0∞)^(m n))⁻¹ := by
      have hExp : (b n : ℝ) * (1/25 : ℝ) = (m n : ℝ) := by
        simp only [m, b, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [← ENNReal.inv_pow, ENNReal.inv_rpow, ← ENNReal.rpow_natCast_mul,
        hExp, ENNReal.rpow_natCast]
    calc
      _ ≤ ∑ _i : Fin (2^(m n)), ENNReal.ofReal (2 * ρ n) ^ (1/25 : ℝ) :=
        sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam n i) (by norm_num)
      _ = (2 : ℝ≥0∞)^(m n) * (ENNReal.ofReal (2 * ρ n) ^ (1/25 : ℝ)) := by simp
      _ = ENNReal.ofReal (2*C) ^ (1/25 : ℝ) := by
        rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow, mul_comm
          (ENNReal.ofReal (2*C) ^ (1/25 : ℝ)), ← mul_assoc]
        rw [ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
  have hH := Measure.hausdorffMeasure_le_liminf_sum (1/25 : ℝ) E
    (fun n => ENNReal.ofReal (2*ρ n)) hr U
    (Eventually.of_forall hdiam) (Eventually.of_forall hsub)
  have hlim : liminf (fun n => ∑ i : Fin (2^(m n)), ediam (U n i) ^ (1/25 : ℝ)) atTop ≤
      ENNReal.ofReal (2*C) ^ (1/25 : ℝ) := by
    calc
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (2*C) ^ (1/25 : ℝ)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum) (by isBoundedDefault)
      _ = _ := by rw [liminf_const]
  have hfinite : Measure.hausdorffMeasure (1/25 : ℝ) E < ⊤ :=
    (hH.trans hlim).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  let q : ℝ≥0 := ⟨1/25, by norm_num⟩
  have hdim : dimH E ≤ (q : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hfinite.ne
  exact hdim.trans_eq ENNReal.ofReal_coe_nnreal.symm

end

end Kolmogorov.PointToSet
