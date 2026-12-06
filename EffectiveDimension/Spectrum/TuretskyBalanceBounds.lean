/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.TuretskyBalanceSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounds for the alternating precision sequence

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Theorem 1, citing Turetsky. Paired stages force quadratic precision growth.
The precision deficit is at most the accumulated logarithmic allowance,
and the points converge with a quantitative distance bound.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology

namespace TuretskyBalanceSequence

variable {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin n))} {M Cg Cs : ℝ}

/-- The stage precisions strictly increase. -/
theorem strictMono_precision (t : TuretskyBalanceSequence Z M Cg Cs) : StrictMono t.precision :=
  strictMono_nat_of_lt_succ fun i => (t.step i).increasing

/-- A stage below the target at its own precision occurs at `i` or `i+1`. -/
theorem low_at_or_after (t : TuretskyBalanceSequence Z M Cg Cs) (i : ℕ) :
    ∃ j, i ≤ j ∧ j ≤ i + 1 ∧ turetskyPrecision (t.point j) (t.precision j) ≤ t.precision j := by
  by_cases h : turetskyPrecision (t.point i) (t.precision i) ≤ t.precision i
  · exact ⟨i, le_rfl, Nat.le_succ i, h⟩
  · exact ⟨i + 1, Nat.le_succ i, le_rfl, ((t.step i).crossing (lt_of_not_ge h)).1⟩

private theorem precision_pair_gap (t : TuretskyBalanceSequence Z M Cg Cs) (j : ℕ) :
    t.precision (2 * j) + (2 * j + 1) ≤ t.precision (2 * (j + 1)) := by
  obtain ⟨i, hji, hij, hlow⟩ := t.low_at_or_after (2 * j)
  have hrise := ((t.step i).rise hlow).1
  have hlower := t.strictMono_precision.monotone hji
  have hupper := t.strictMono_precision.monotone (show i + 1 ≤ 2 * (j + 1) by omega)
  omega

private theorem precision_quadratic (t : TuretskyBalanceSequence Z M Cg Cs) (j : ℕ) :
    t.precision 0 + j ^ 2 ≤ t.precision (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hgap := t.precision_pair_gap j
      have hsq : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
      rw [hsq]
      omega

/-- Any precision past stage `i` dominates the square of a fixed fraction
of `i+1`. -/
theorem index_le_sqrt (t : TuretskyBalanceSequence Z M Cg Cs) (i r : ℕ)
    (hi : t.precision i ≤ r) (hr : 1 ≤ r) : (i : ℝ) + 1 ≤ 4 * Real.sqrt (r : ℝ) := by
  let j := i / 2
  have hj : 2 * j ≤ i := by dsimp [j]; omega
  have hsq := t.precision_quadratic j
  have hmono := (t.strictMono_precision.monotone hj).trans hi
  have hjr : (j : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast (show j ^ 2 ≤ r by omega)
  have hroot : (j : ℝ) ≤ Real.sqrt (r : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg j) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (Nat.cast_nonneg r)]
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hroot1 : 1 ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hr'
  have hidx : (i : ℝ) + 1 ≤ 2 * (j : ℝ) + 2 := by
    exact_mod_cast (show i + 1 ≤ 2 * j + 2 by dsimp [j]; omega)
  linarith only [hidx, hroot, hroot1]

/-- The accumulated deficit is bounded by the initial precision and one
logarithmic allowance for each elapsed stage. -/
theorem precision_deficit (t : TuretskyBalanceSequence Z M Cg Cs)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (i : ℕ) :
    (t.precision i : ℝ) - (turetskyPrecision (t.point i) (t.precision i) : ℝ) ≤
      (t.precision 0 : ℝ) + (Cg + Cs + 1) * (i : ℝ) * turetskyLog (t.precision i) := by
  let C := Cg + Cs + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  change _ ≤ _ + C * (i : ℝ) * _
  induction i with
  | zero =>
      have hK : (0 : ℝ) ≤ (turetskyPrecision (t.point 0) (t.precision 0) : ℝ) := by positivity
      simp only [Nat.cast_zero, mul_zero]
      linarith only [hK]
  | succ i ih =>
      by_cases hlow : turetskyPrecision (t.point i) (t.precision i) ≤ t.precision i
      · obtain ⟨hprecision, hrise⟩ := (t.step i).rise hlow
        have hs : (t.precision (i + 1) : ℝ) = (t.precision i : ℝ) + ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast hprecision
        have hlog := mul_le_mul_of_nonneg_left (turetskyLog_mono (t.step i).increasing.le)
          (mul_nonneg hC (Nat.cast_nonneg i))
        have hCgC : Cg ≤ C := by dsimp [C]; linarith
        have hcost := mul_le_mul_of_nonneg_right hCgC
          ((by norm_num : (0 : ℝ) ≤ 1).trans (turetskyLog_one_le (t.precision (i + 1))))
        push_cast at hs hrise ⊢
        linarith only [hs, hrise, ih, hlog, hcost]
      · have hcross := ((t.step i).crossing (lt_of_not_ge hlow)).2.1
        have hL := turetskyLog_one_le (t.precision (i + 1))
        have hCn : C ≤ C * ((i + 1 : ℕ) : ℝ) := by
          have hi : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hC
        have hcomp : Cs + 1 ≤ C * ((i + 1 : ℕ) : ℝ) := by dsimp [C] at hCn ⊢; linarith
        have hcost := mul_le_mul_of_nonneg_right hcomp ((by norm_num : (0 : ℝ) ≤ 1).trans hL)
        have hinit : (0 : ℝ) ≤ (t.precision 0 : ℝ) := by positivity
        linarith only [hcross, hL, hcost, hinit]

private theorem dist_stage_le (t : TuretskyBalanceSequence Z M Cg Cs) (hM : 0 ≤ M)
    (i j : ℕ) (hij : i ≤ j) :
    dist (t.point j) (t.point i) ≤ 2 * M * (dyadicRadius (t.precision i) - dyadicRadius (t.precision j)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
      have hrad : dyadicRadius (t.precision (j + 1)) ≤ dyadicRadius (t.precision j) / 2 := by
        rw [← turetskyRadius_succ]
        exact dyadicRadius_antitone (t.step j).increasing
      have hhalf := mul_le_mul_of_nonneg_left hrad (show 0 ≤ 2 * M by positivity)
      linarith only [dist_triangle (t.point (j + 1)) (t.point j) (t.point i),
        (t.step j).nearby, ih, hhalf]

/-- The sequence converges to a point of the closed set. Its entire future
motion after a stage costs at most twice the radius of that stage. -/
theorem exists_limit (t : TuretskyBalanceSequence Z M Cg Cs) (hM : 0 ≤ M) (hclosed : IsClosed Z) :
    ∃ x ∈ Z, Tendsto t.point atTop (𝓝 x) ∧
      ∀ i, dist x (t.point i) ≤ 2 * M * dyadicRadius (t.precision i) := by
  have hrad : Tendsto (fun i => dyadicRadius (t.precision i)) atTop (𝓝 0) := by
    have h : Tendsto dyadicRadius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h.comp t.strictMono_precision.tendsto_atTop
  have hbound (i j : ℕ) (hij : i ≤ j) : dist (t.point j) (t.point i) ≤ 2 * M * dyadicRadius (t.precision i) := by
    apply (t.dist_stage_le hM i j hij).trans
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (dyadicRadius_pos _).le) (by positivity)
  have hcauchy : CauchySeq t.point := by
    refine cauchySeq_of_le_tendsto_0 (fun i => 4 * M * dyadicRadius (t.precision i)) ?_ ?_
    · intro i j N hNi hNj
      linarith only [dist_triangle_right (t.point i) (t.point j) (t.point N),
        hbound N i hNi, hbound N j hNj]
    · simpa only [mul_zero] using hrad.const_mul (4 * M)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, hclosed.mem_of_tendsto hx (Eventually.of_forall t.mem), hx, fun i => ?_⟩
  apply le_of_tendsto (hx.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact hbound i j hj

end TuretskyBalanceSequence

/-- For every positive factor, the logarithmic coding allowance is eventually
bounded by that factor times the square root of precision. -/
theorem turetskyLog_eventually_le_sqrt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, turetskyLog r ≤ ε * Real.sqrt (r : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show 0 < ε * Real.log 2 / 4 by positivity))
  filter_upwards [harg.eventually hsmall, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  have hlog : (1 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hroot : Real.sqrt ((r : ℝ) + 2) ≤ 2 * Real.sqrt (r : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ (r : ℝ) + 2 by positivity)
    have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
    nlinarith only [h₁, h₂, hr1']
  have hpos : 0 ≤ Real.log ((r : ℝ) + 2) := Real.log_nonneg (by linarith)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hpos,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hr
  have hmul := mul_le_mul_of_nonneg_left hroot (show 0 ≤ ε * Real.log 2 / 4 by positivity)
  have hdiv : Real.logb 2 ((r : ℝ) + 2) ≤ ε * Real.sqrt (r : ℝ) / 2 := by
    rw [Real.logb, div_le_iff₀ hlog2]
    linarith only [hr, hmul]
  unfold turetskyLog
  linarith only [hlog, hdiv]

end Kolmogorov.PointToSet
