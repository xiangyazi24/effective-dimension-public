/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullTheoremTenGrowth
import EffectiveDimension.Projections.FiedlerStullTheoremTenCounterexample

/-!
# Fiedler–Stull, Theorem 10: scope of the growth hypothesis

Fiedler and Stull (arXiv:2411.16001v2), Section 3, Theorem 10. The repaired statement
`fiedlerStullTheoremTen_ofGrowth` assumes `u + K^A_1(x) < K^A_u(x)` for `u ≥ s₀`. This module shows:

* the point of the refutation of the printed statement (complexity profile twice the epoch mask
  count) has `K^∅_u(x) ≤ u` for arbitrarily large `u`, so it satisfies no growth hypothesis;
* the hypothesis holds for every point with `dim^A(x) > 1`, hence for almost every point of the
  plane, so the repaired theorem applies to almost every point and every oracle;
* the direction hypothesis of Theorem 10 is satisfiable at a point of any dimension.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal

/-- The point of the refutation of the printed Theorem 10 has `K^∅_u(x) ≤ u` for arbitrarily
large `u`: at the start `T` of an odd epoch the mask count is at most the square root of `T`. -/
theorem fiedlerStullTheoremTen_refutationPoint_not_growth (x : PlanePoint) (Cx : ℝ)
    (hX : ∀ r : ℕ, (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ) ≤
      2 * (maskOnCount (epochMask 0 1) r : ℝ) + Cx * Real.logb 2 ((r : ℝ) + 2) + Cx)
    (s₀ : ℕ) :
    ∃ u : ℕ, s₀ ≤ u ∧ finiteFibrePointCost ∅ x u ≤ u := by
  obtain ⟨Cm, hCm, hMask⟩ := fsTen_mask_counts
  obtain ⟨R₀, hR₀⟩ := eventually_logarithmic_precision_bound Cx (1 / 4) (by norm_num)
  set i := s₀ + R₀ + 4 with hi
  set T := epochStart (2 * i + 1) with hTdef
  set S := epochStart (2 * i) with hSdef
  have hTi : 2 * i + 1 < T := lt_epochStart (2 * i + 1)
  have hSi : 2 * i < S := lt_epochStart (2 * i)
  have hT2 : 2 ≤ T := by omega
  have hTS : T = S ^ 2 := epochStart_succ (2 * i)
  have hTR : R₀ ≤ T := by omega
  have hs₀T : s₀ ≤ T := by omega
  obtain ⟨hM, -, -⟩ := hMask i hT2
  have hXT := hX T
  have hErr := hR₀ T hTR
  have hS8 : (8 : ℝ) ≤ S := by
    have : 8 ≤ S := by omega
    exact_mod_cast this
  have hTR' : (T : ℝ) = (S : ℝ) ^ 2 := by exact_mod_cast hTS
  have hSq : 2 * (S : ℝ) ≤ (T : ℝ) / 2 := by rw [hTR']; nlinarith only [hS8]
  have hTpos : (0 : ℝ) < T := by rw [hTR']; nlinarith only [hS8]
  refine ⟨T, hs₀T, ?_⟩
  change (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius T) : ℝ) ≤ T
  have hM2 : 2 * (maskOnCount (epochMask 0 1) T : ℝ) ≤ 2 * S := by linarith only [hM]
  linarith only [hXT, hM2, hSq, hErr, hTpos]

/-- No growth threshold works for the point of the refutation: for every `s₀` the point has some
`u ≥ s₀` with `K^∅_u(x) ≤ u + K^∅_1(x)`. -/
theorem fiedlerStullTheoremTen_refutationPoint_no_growth (B : Set ℕ) :
    ∃ x : PlanePoint, ‖x‖ ≤ 2 ∧ ∀ s₀ : ℕ, ¬ ∀ u : ℕ, s₀ ≤ u →
      (u : ℝ) + finiteFibrePointCost ∅ x 1 < finiteFibrePointCost ∅ x u := by
  obtain ⟨x, hx, Cx, -, hX⟩ := fsTen_point B
  refine ⟨x, hx, fun s₀ hgrow => ?_⟩
  obtain ⟨u, hu, hle⟩ := fiedlerStullTheoremTen_refutationPoint_not_growth x Cx
    (fun r => (hX r).1) s₀
  have h := hgrow u hu
  have h0 : 0 ≤ finiteFibrePointCost ∅ x 1 := by
    simp only [finiteFibrePointCost]; positivity
  linarith only [h, hle, h0]

/-- Almost every point of the plane has lower dimension two relative to `A`, hence satisfies the
hypothesis of `fiedlerStullTheoremTen_ofDimension`. -/
theorem fiedlerStullTheoremTen_ae (A : Set ℕ) (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure PlanePoint), ∃ N : ℕ, FiedlerStullTheoremTenBound A x C ε N := by
  filter_upwards [euclidean_ae_full_relative_dimension 2 A] with x hx
  refine fiedlerStullTheoremTen_ofDimension A x ?_ C ε hC hε
  rw [hx, ENNReal.ofReal_one]
  norm_num

private theorem tenScope_angle_norm (θ : ℝ) : ‖stullProjectionAngle θ‖ = 1 := by
  have hs : ‖stullProjectionAngle θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs, norm_nonneg (stullProjectionAngle θ)]

/-- The direction hypothesis of Theorem 10 is satisfiable at every point: a direction that is
random relative to `A` and `x` satisfies `K^A_{s,r}(e | x) ≥ s - ε r` for all `s ≤ r` once `r`
is large. -/
theorem exists_fiedlerStullTheoremTen_direction (A : Set ℕ) (x : PlanePoint) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ e : PlanePoint, ‖e‖ = 1 ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ s : ℕ, s ≤ r →
      (s : ℝ) - ε * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x s r : ℝ) := by
  obtain ⟨θ, -, hθ⟩ := exists_fiedlerStull_maskedDirection ∅
    (oracleJoin A (euclideanPointOracle 2 x))
  obtain ⟨C', c', hC', hc', hOr⟩ :=
    euclideanPointOracle_le_conditionalPrecision 2 2 (by norm_num) (by norm_num) A x
  obtain ⟨R₀, hR₀⟩ := eventually_logarithmic_precision_bound (C' + c' + 5) ε hε
  refine ⟨stullProjectionAngle θ, tenScope_angle_norm θ, R₀, fun r hr s hs => ?_⟩
  have h1 := hθ s
  have hret : fiedlerStullRetainedCount ∅ s = s := by
    simp [fiedlerStullRetainedCount, fiedlerStullErasedCount]
  rw [hret] at h1
  have h1' : (s : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (euclideanPointOracle 2 x)) (stullProjectionAngle θ) (dyadicRadius s) : ℝ)
        + 5 := by exact_mod_cast h1
  have h2 := hOr (stullProjectionAngle θ) s r hs
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hb := hR₀ r hr
  nlinarith only [h1', h2, hb, hC', hc', hL, mul_nonneg hc' hL]

end Kolmogorov.PointToSet
