/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import Mathlib.MeasureTheory.Integral.Prod

/-! # Euclidean pin energy from a Frostman ball bound -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped ENNReal NNReal

private theorem dyadic_invs_cover {d : ℝ} (hd : 0 < d) (h1 : d < 1) :
    ∃ n : ℕ, ((2:ℝ)^(n+1))⁻¹ < d ∧ d ≤ ((2:ℝ)^n)⁻¹ := by
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near (show 1 ≤ d⁻¹ by
    simpa using inv_anti₀ hd h1.le) (by norm_num : (1:ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hd) hu
  · simpa only [inv_inv] using inv_anti₀ (show 0 < (2:ℝ)^n by positivity) hl

/-- A Frostman ball bound controls the Riesz potential at every center
strictly below the Frostman exponent, with a common finite bound. -/
theorem FrostmanBallBound.exists_lintegral_dist_rpow_le
    {μ : Measure PlanePoint} [IsFiniteMeasure μ] {q : ℝ≥0} {C a : ℝ}
    (hf : FrostmanBallBound μ q C) (ha : 0 ≤ a) (haq : a < (q:ℝ)) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x : PlanePoint,
      (∫⁻ y, ENNReal.ofReal ((dist x y)^(-a)) ∂μ) ≤ B := by
  let p := ENNReal.ofReal ((2:ℝ)^(a-(q:ℝ)))
  let M := ENNReal.ofReal (C * (2:ℝ)^(a+(q:ℝ)))
  have hp : p < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr haq))
  have hpfin : (∑' n : ℕ, p^n) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hp)
  refine ⟨μ univ + M * (∑' n : ℕ, p^n),
    ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpfin⟩,
    ?_⟩
  intro x
  let F : PlanePoint → ℝ≥0∞ := fun y => ENNReal.ofReal ((dist x y)^(-a))
  let S : ℕ → Set PlanePoint := fun n => {y | ((2:ℝ)^(n+1))⁻¹ < dist x y ∧ dist x y ≤ ((2:ℝ)^n)⁻¹}
  let O : Set PlanePoint := {y | 1 ≤ dist x y}
  have hO : MeasurableSet O := measurableSet_le measurable_const (by fun_prop)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
  have hcover : ∀ᵐ y ∂μ, y ∈ O ∪ ⋃ n, S n := by
    have hne : ∀ᵐ y ∂μ, y ≠ x := by
      apply ae_iff.mpr
      simpa using hf.measure_singleton_eq_zero x
    filter_upwards [hne] with y hy
    by_cases h : 1 ≤ dist x y
    · exact Or.inl h
    · obtain ⟨n, hn⟩ := dyadic_invs_cover (dist_pos.mpr (Ne.symm hy)) (lt_of_not_ge h)
      exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  have hout : (∫⁻ y in O, F y ∂μ) ≤ μ univ := by
    calc
      _ ≤ ∫⁻ _ in O, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hO] with y hy
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr ha))
      _ ≤ _ := by simpa using measure_mono (subset_univ O)
  have hshell (n : ℕ) : (∫⁻ y in S n, F y ∂μ) ≤ M*p^n := by
    let b : ℝ := (2:ℝ)^n
    have hb : 0 < b := by dsimp [b]; positivity
    have hb2 : 0 < b*2 := by positivity
    have hpow : ((2:ℝ)^(n+1))⁻¹ ^ (-a) = (b*2)^a := by
      rw [pow_succ, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    have hm : μ (S n) ≤ ENNReal.ofReal (C * (2/b)^(q:ℝ)) := by
      refine (measure_mono (t := ball x (2/b)) ?_).trans (hf.bound x _ (by positivity))
      intro y hy
      have hyy : dist x y ≤ b⁻¹ := hy.2
      rw [mem_ball, dist_comm]
      exact hyy.trans_lt (by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hb)
    calc
      _ ≤ ∫⁻ _ in S n, ENNReal.ofReal ((b*2)^a) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hS n)] with y hy
        have hdist : ((2:ℝ)^(n+1))⁻¹ < dist x y := hy.1
        rw [← hpow]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr (pow_pos (by norm_num) _)) hdist.le (neg_nonpos.mpr ha))
      _ ≤ ENNReal.ofReal ((b*2)^a) * ENNReal.ofReal (C * (2/b)^(q:ℝ)) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul' le_rfl hm
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb2.le _)]
        have hpow' : ENNReal.ofReal (((2:ℝ)^(a-(q:ℝ)))^n) = p^n :=
          ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _) _
        have hC : 0 ≤ C * (2:ℝ)^(a+(q:ℝ)) :=
          mul_nonneg hf.constant_pos.le (Real.rpow_nonneg (by norm_num) _)
        change _ = ENNReal.ofReal (C * (2:ℝ)^(a+(q:ℝ))) * (p^n)
        rw [← hpow', ← ENNReal.ofReal_mul hC]
        congr 1
        have hbp : b^(a-(q:ℝ)) = ((2:ℝ)^(a-(q:ℝ)))^n := by
          dsimp [b]
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
            show (n:ℝ)*(a-(q:ℝ)) = (a-(q:ℝ))*(n:ℝ) by ring,
            Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        rw [← hbp, Real.mul_rpow hb.le (by norm_num), Real.div_rpow (by norm_num) hb.le,
          Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_sub hb]
        field_simp [Real.rpow_pos_of_pos hb (q:ℝ) |>.ne']
  calc
    _ = ∫⁻ y in O ∪ ⋃ n, S n, F y ∂μ := by
      rw [← lintegral_indicator (hO.union (MeasurableSet.iUnion hS))]
      apply lintegral_congr_ae
      filter_upwards [hcover] with y hy
      rw [indicator_of_mem hy]
    _ ≤ (∫⁻ y in O, F y ∂μ) + ∫⁻ y in ⋃ n, S n, F y ∂μ :=
      lintegral_union_le _ _ _
    _ ≤ μ univ + (∑' n, M*p^n) :=
      add_le_add hout ((lintegral_iUnion_le S F).trans (ENNReal.tsum_le_tsum hshell))
    _ = _ := by rw [ENNReal.tsum_mul_left]

/-- The Euclidean pin self-product has finite Riesz energy below the
Frostman exponent. For positive exponents the diagonal can be ignored
by the same Frostman singleton estimate. -/
theorem FrostmanBallBound.lintegral_pair_dist_rpow_lt_top
    {μ : Measure PlanePoint} [IsFiniteMeasure μ] {q : ℝ≥0} {C a : ℝ}
    (hf : FrostmanBallBound μ q C) (ha : 0 ≤ a) (haq : a < (q:ℝ)) :
    (∫⁻ xy : PlanePoint × PlanePoint,
      ENNReal.ofReal ((dist xy.1 xy.2)^(-a)) ∂(μ.prod μ)) < ⊤ := by
  obtain ⟨B, hB, hbound⟩ := hf.exists_lintegral_dist_rpow_le ha haq
  have hmeas : Measurable (fun xy : PlanePoint × PlanePoint =>
      ENNReal.ofReal ((dist xy.1 xy.2)^(-a))) :=
    ((continuous_fst.dist continuous_snd).measurable.pow_const _).ennreal_ofReal
  rw [lintegral_prod _ hmeas.aemeasurable]
  exact (lintegral_mono hbound).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hB (measure_lt_top _ _))

end Kolmogorov.PointToSet
