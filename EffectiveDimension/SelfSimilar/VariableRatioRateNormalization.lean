/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of precision and information rates

Finite shifts with logarithmic additive errors preserve lower and upper
complexity rates. A positive linear information band converts the
precision denominator to the information denominator. These are the
rate-normalization steps in Lutz–Mayordomo (2008), Theorem 4.6,
equations (4.3)–(4.4).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

private theorem tendsto_log_succ_div_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto
        (fun r : ℕ =>
          Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrone : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem tendsto_log_overhead_div (C : ℝ) :
    Tendsto
      (fun r : ℕ =>
        (C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ))
      atTop (𝓝 0) := by
  have h :
      Tendsto
        (fun r : ℕ =>
          (2 / Real.log 2) *
            (Real.log ((r : ℝ) + 1) / (r : ℝ)) +
              C / (r : ℝ))
        atTop (𝓝 ((2 / Real.log 2) * 0 + 0)) :=
    (tendsto_log_succ_div_zero.const_mul (2 / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem tendsto_nat_shift_ratio (l : ℕ) :
    Tendsto
      (fun r : ℕ => ((r + l : ℕ) : ℝ) / (r : ℝ))
      atTop (𝓝 1) := by
  have h :
      Tendsto (fun r : ℕ => 1 + (l : ℝ) / (r : ℝ))
        atTop (𝓝 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (l : ℝ)).const_add 1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [Nat.cast_add]
  field_simp [ne_of_gt hrpos]

/-- If one ENNReal factor tends to a finite positive constant, it
can be pulled through a lower limit, including when the other
factor has lower limit top. Lutz–Mayordomo (2008), Theorem 4.6. -/
private theorem ennreal_liminf_mul_tendsto
    {u v : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 c))
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    liminf (fun r => u r * v r) atTop =
      c * liminf u atTop := by
  refine le_antisymm ?_ ?_
  · have h := ENNReal.liminf_mul_le
      (u := v) (v := u) (f := atTop)
      (Or.inl (by rw [hv.limsup_eq]; exact hc0))
      (Or.inl (by rw [hv.limsup_eq]; exact hctop))
    simpa only [Pi.mul_def, mul_comm, hv.limsup_eq] using h
  · have h := ENNReal.le_liminf_mul
      (u := u) (v := v) (f := atTop)
    rw [hv.liminf_eq] at h
    simpa only [Pi.mul_def, mul_comm] using h

/-- If one ENNReal factor tends to a finite positive constant, it
can be pulled through an upper limit, including when the other
factor has upper limit top. Lutz–Mayordomo (2008), Theorem 4.6. -/
private theorem ennreal_limsup_mul_tendsto
    {u v : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 c))
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    limsup (fun r => u r * v r) atTop =
      c * limsup u atTop := by
  refine le_antisymm ?_ ?_
  · have h := ENNReal.limsup_mul_le'
      (u := u) (v := v) (f := atTop)
      (Or.inr (by rw [hv.limsup_eq]; exact hctop))
      (Or.inr (by rw [hv.limsup_eq]; exact hc0))
    simpa only [Pi.mul_def, mul_comm, hv.limsup_eq] using h
  · have h := ENNReal.le_limsup_mul
      (u := u) (v := v) (f := atTop)
    rw [hv.liminf_eq] at h
    simpa only [Pi.mul_def, mul_comm] using h

/-- A finite shift and logarithmic additive error do not change either
the lower or upper rate after division by the precision. The linear
growth and nonnegativity assumptions sometimes used for this step
are unnecessary: the ENNReal product inequalities handle infinite
lower and upper limits directly.
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4). -/
theorem rate_shift_log_liminf_limsup
    (a b : ℕ → ℝ) (l : ℕ) (C : ℝ)
    (h₁ : ∀ r, a r ≤
      b (r + l) + C + 2 * Real.logb 2 ((r : ℝ) + 1))
    (h₂ : ∀ r, b (r + l) ≤
      a r + C + 2 * Real.logb 2 ((r : ℝ) + 1)) :
    liminf (fun r : ℕ =>
        ENNReal.ofReal (a r / (r : ℝ))) atTop =
        liminf (fun r : ℕ =>
          ENNReal.ofReal (b r / (r : ℝ))) atTop ∧
      limsup (fun r : ℕ =>
        ENNReal.ofReal (a r / (r : ℝ))) atTop =
        limsup (fun r : ℕ =>
          ENNReal.ofReal (b r / (r : ℝ))) atTop := by
  let A : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal (a r / (r : ℝ))
  let B : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal (b (r + l) / (r : ℝ))
  let e : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal
      ((C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ))
  have he : Tendsto e atTop (𝓝 0) := by
    dsimp [e]
    simpa using ENNReal.tendsto_ofReal (tendsto_log_overhead_div C)
  have hAB : ∀ᶠ r : ℕ in atTop, A r ≤ B r + e r := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hreal :
        a r / (r : ℝ) ≤
          b (r + l) / (r : ℝ) +
            (C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ) := by
      calc
        a r / (r : ℝ) ≤
            (b (r + l) + C +
              2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (h₁ r) hrpos.le
        _ = _ := by ring
    change ENNReal.ofReal (a r / (r : ℝ)) ≤
      ENNReal.ofReal (b (r + l) / (r : ℝ)) +
        ENNReal.ofReal
          ((C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ))
    exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le
  have hBA : ∀ᶠ r : ℕ in atTop, B r ≤ A r + e r := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hreal :
        b (r + l) / (r : ℝ) ≤
          a r / (r : ℝ) +
            (C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ) := by
      calc
        b (r + l) / (r : ℝ) ≤
            (a r + C +
              2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (h₂ r) hrpos.le
        _ = _ := by ring
    change ENNReal.ofReal (b (r + l) / (r : ℝ)) ≤
      ENNReal.ofReal (a r / (r : ℝ)) +
        ENNReal.ofReal
          ((C + 2 * Real.logb 2 ((r : ℝ) + 1)) / (r : ℝ))
    exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le
  have hLowAB : liminf A atTop ≤ liminf B atTop := by
    calc
      liminf A atTop ≤ liminf (fun r => B r + e r) atTop :=
        liminf_le_liminf hAB (by isBoundedDefault) (by isBoundedDefault)
      _ = liminf B atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero he B
  have hLowBA : liminf B atTop ≤ liminf A atTop := by
    calc
      liminf B atTop ≤ liminf (fun r => A r + e r) atTop :=
        liminf_le_liminf hBA (by isBoundedDefault) (by isBoundedDefault)
      _ = liminf A atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero he A
  have hUpAB : limsup A atTop ≤ limsup B atTop := by
    calc
      limsup A atTop ≤ limsup (fun r => B r + e r) atTop :=
        limsup_le_limsup hAB (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup B atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero he B
  have hUpBA : limsup B atTop ≤ limsup A atTop := by
    calc
      limsup B atTop ≤ limsup (fun r => A r + e r) atTop :=
        limsup_le_limsup hBA (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup A atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero he A
  let U : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal
      (b (r + l) / ((r + l : ℕ) : ℝ))
  let V : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal
      (((r + l : ℕ) : ℝ) / (r : ℝ))
  have hV : Tendsto V atTop (𝓝 1) := by
    dsimp [V]
    simpa using ENNReal.tendsto_ofReal (tendsto_nat_shift_ratio l)
  have hprod :
      (fun r : ℕ => ENNReal.ofReal (b (r + l) / (r : ℝ))) =ᶠ[atTop]
        (fun r => U r * V r) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrlpos : (0 : ℝ) < ((r + l : ℕ) : ℝ) := by positivity
    have hfactor :
        0 ≤ ((r + l : ℕ) : ℝ) / (r : ℝ) :=
      div_nonneg (by positivity) hrpos.le
    have hreal :
        b (r + l) / (r : ℝ) =
          (((r + l : ℕ) : ℝ) / (r : ℝ)) *
            (b (r + l) / ((r + l : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hrpos, ne_of_gt hrlpos]
    calc
      ENNReal.ofReal (b (r + l) / (r : ℝ)) =
          ENNReal.ofReal
            ((((r + l : ℕ) : ℝ) / (r : ℝ)) *
              (b (r + l) / ((r + l : ℕ) : ℝ))) := by rw [hreal]
      _ = ENNReal.ofReal (((r + l : ℕ) : ℝ) / (r : ℝ)) *
            ENNReal.ofReal (b (r + l) / ((r + l : ℕ) : ℝ)) :=
        ENNReal.ofReal_mul hfactor
      _ = U r * V r := by
        dsimp [U, V]
        exact mul_comm _ _
  have hLowShift :
      liminf B atTop = liminf U atTop := by
    calc
      liminf B atTop = liminf (fun r => U r * V r) atTop :=
        liminf_congr hprod
      _ = liminf U atTop := by
        simpa using
          (ennreal_liminf_mul_tendsto
            (u := U) (v := V) (c := (1 : ℝ≥0∞))
            hV one_ne_zero ENNReal.one_ne_top)
  have hUpShift :
      limsup B atTop = limsup U atTop := by
    calc
      limsup B atTop = limsup (fun r => U r * V r) atTop :=
        limsup_congr hprod
      _ = limsup U atTop := by
        simpa using
          (ennreal_limsup_mul_tendsto
            (u := U) (v := V) (c := (1 : ℝ≥0∞))
            hV one_ne_zero ENNReal.one_ne_top)
  have hLowReindex :
      liminf U atTop =
        liminf (fun r : ℕ => ENNReal.ofReal (b r / (r : ℝ))) atTop := by
    simpa [U] using
      (liminf_nat_add
        (fun m : ℕ => ENNReal.ofReal (b m / (m : ℝ))) l)
  have hUpReindex :
      limsup U atTop =
        limsup (fun r : ℕ => ENNReal.ofReal (b r / (r : ℝ))) atTop := by
    simpa [U] using
      (limsup_nat_add
        (fun m : ℕ => ENNReal.ofReal (b m / (m : ℝ))) l)
  have hLowEq : liminf A atTop = liminf B atTop :=
    le_antisymm hLowAB hLowBA
  have hUpEq : limsup A atTop = limsup B atTop :=
    le_antisymm hUpAB hUpBA
  constructor
  · simpa [A, B] using hLowEq.trans (hLowShift.trans hLowReindex)
  · simpa [A, B] using hUpEq.trans (hUpShift.trans hUpReindex)

/-- A positive linear information band changes the normalized
complexity rate by the factor d. The statement does not require
separate nonnegativity assumptions on K or α: the positive factor
I(r)/r is sufficient for the ENNReal product identity.
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4). -/
theorem rate_band_liminf_limsup
    (K I : ℕ → ℝ) (d α : ℝ) (hd : 0 < d)
    (hband : ∀ r : ℕ, (r : ℝ) * d < I r ∧
      I r < (r : ℝ) * d + α) :
    liminf (fun r : ℕ =>
        ENNReal.ofReal (K r / (r : ℝ))) atTop =
        ENNReal.ofReal d *
          liminf (fun r : ℕ =>
            ENNReal.ofReal (K r / I r)) atTop ∧
      limsup (fun r : ℕ =>
        ENNReal.ofReal (K r / (r : ℝ))) atTop =
        ENNReal.ofReal d *
          limsup (fun r : ℕ =>
            ENNReal.ofReal (K r / I r)) atTop := by
  have hIpos : ∀ r, 0 < I r := by
    intro r
    have hnonneg : 0 ≤ (r : ℝ) * d :=
      mul_nonneg (Nat.cast_nonneg r) hd.le
    exact lt_of_le_of_lt hnonneg (hband r).1
  have hIratio :
      Tendsto (fun r : ℕ => I r / (r : ℝ)) atTop (𝓝 d) := by
    have hlow : Tendsto (fun _ : ℕ => d) atTop (𝓝 d) :=
      tendsto_const_nhds
    have hup :
        Tendsto (fun r : ℕ => d + α / (r : ℝ)) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hdiv :
          ((r : ℝ) * d) / (r : ℝ) ≤ I r / (r : ℝ) :=
        div_le_div_of_nonneg_right (hband r).1.le hrpos.le
      have heq : ((r : ℝ) * d) / (r : ℝ) = d := by
        field_simp [ne_of_gt hrpos]
      calc
        d = ((r : ℝ) * d) / (r : ℝ) := heq.symm
        _ ≤ I r / (r : ℝ) := hdiv
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      calc
        I r / (r : ℝ) ≤
            ((r : ℝ) * d + α) / (r : ℝ) :=
          div_le_div_of_nonneg_right (hband r).2.le hrpos.le
        _ = d + α / (r : ℝ) := by
          field_simp [ne_of_gt hrpos]
  let U : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal (K r / I r)
  let V : ℕ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal (I r / (r : ℝ))
  have hV : Tendsto V atTop (𝓝 (ENNReal.ofReal d)) := by
    dsimp [V]
    exact ENNReal.tendsto_ofReal hIratio
  have hc0 : ENNReal.ofReal d ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hd).ne'
  have hctop : ENNReal.ofReal d ≠ ⊤ := by simp
  have hprod :
      (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) =ᶠ[atTop]
        (fun r => U r * V r) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hfactor : 0 ≤ I r / (r : ℝ) :=
      (div_pos (hIpos r) hrpos).le
    have hreal :
        K r / (r : ℝ) =
          (I r / (r : ℝ)) * (K r / I r) := by
      field_simp [ne_of_gt hrpos, ne_of_gt (hIpos r)]
    calc
      ENNReal.ofReal (K r / (r : ℝ)) =
          ENNReal.ofReal ((I r / (r : ℝ)) * (K r / I r)) := by
            rw [hreal]
      _ = ENNReal.ofReal (I r / (r : ℝ)) *
            ENNReal.ofReal (K r / I r) :=
        ENNReal.ofReal_mul hfactor
      _ = U r * V r := by
        dsimp [U, V]
        exact mul_comm _ _
  have hLow :
      liminf (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop =
        ENNReal.ofReal d * liminf U atTop := by
    calc
      _ = liminf (fun r => U r * V r) atTop :=
        liminf_congr hprod
      _ = ENNReal.ofReal d * liminf U atTop :=
        ennreal_liminf_mul_tendsto hV hc0 hctop
  have hUp :
      limsup (fun r : ℕ => ENNReal.ofReal (K r / (r : ℝ))) atTop =
        ENNReal.ofReal d * limsup U atTop := by
    calc
      _ = limsup (fun r => U r * V r) atTop :=
        limsup_congr hprod
      _ = ENNReal.ofReal d * limsup U atTop :=
        ennreal_limsup_mul_tendsto hV hc0 hctop
  constructor
  · simpa [U] using hLow
  · simpa [U] using hUp

/-- The negative binary logarithm of the dyadic radius 2⁻ʳ is r,
so precision normalized by the dyadic scale is exactly division
by r at positive indices. Lutz–Mayordomo (2008), Theorem 4.6,
equations (4.3)–(4.4). -/
theorem dyadic_normalized_eq (K r : ℕ) (hr : 0 < r) :
    (K : ℝ≥0∞) /
        ENNReal.ofReal (-Real.logb 2 ((1 / 2 : ℝ) ^ r)) =
      ENNReal.ofReal ((K : ℝ) / (r : ℝ)) := by
  have hbase : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hlog :
      -Real.logb 2 ((1 / 2 : ℝ) ^ r) = (r : ℝ) := by
    rw [Real.logb_pow, hbase]
    ring
  rw [hlog, ← ENNReal.ofReal_natCast K,
    ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hr)]

end Kolmogorov.PointToSet
