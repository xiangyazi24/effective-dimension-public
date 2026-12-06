/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreQuantitative

/-!
# Fiedler–Stull, Lemma 17 with a finite direction condition

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Lemma 17.

The printed direction hypothesis is `K^A_s(e | x) ≥ σ s - c log b` for `s ≤ b - a`. The
paper's single-subscript convention `K_r(x | y) := K_{r,r}(x | y)` makes this a condition on
`x` at precision `s` only. Lemma 16, the proof, and the use of Lemma 17 inside Lemma 11 all
condition on `x` at precision `b`, `K^A_{s,b}(e | x)`. We prove that reading here, with the
printed constants. It strengthens `fiedlerStullTealInterval`, whose direction condition is the
full point oracle. The literal `K_{s,s}` reading is a stronger claim that is not proved here.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability Topology

noncomputable section

private theorem fsl17_log_le (b : ℕ) (hb : 1 ≤ b) :
    finiteFibreAllowance b ≤ Real.logb 2 (b : ℝ) + 3 := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hstep : Real.logb 2 ((b : ℝ) + 2) ≤ Real.logb 2 (b : ℝ) + 2 := by
    have h4 : (b : ℝ) + 2 ≤ 4 * b := by linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h4
    rw [Real.logb_mul (by norm_num) (by linarith),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
  unfold finiteFibreAllowance finiteConditionedLog
  linarith

private theorem fsl17_square_budget (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      D * finiteFibreAllowance b ≤ 3 * (Real.logb 2 (b : ℝ)) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (D + 3)
  have hk1 := Nat.one_le_two_pow (n := k)
  refine ⟨2 ^ k + 2, by omega, fun b hb => ?_⟩
  have hbk : (2 : ℝ) ^ k ≤ b := by exact_mod_cast (show 2 ^ k ≤ b by omega)
  have hL : (k : ℝ) ≤ Real.logb 2 (b : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hbk
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hA := fsl17_log_le b (by omega)
  set L := Real.logb 2 (b : ℝ)
  have hDL : D + 3 ≤ L := by linarith
  have h1 := mul_le_mul_of_nonneg_left hA hD
  nlinarith

/-- **Fiedler–Stull, Lemma 17** (direction conditioned on `x` at precision `b`). If
`K^A_{s,b}(e | x) ≥ σ s - c log b` for `s ≤ b - a` and `[a,b]` is `(σ,c)`-teal, i.e.
`K^A_{b,s}(x | x) ≤ σ(b-s) + c log b` for `a ≤ s ≤ b`, then for all large `b`,
`K^A_{b,b,b,a}(x | p_e x, e, x) ≤ (4c/σ) log b + 3 (log b)^2`. The threshold does not depend on
`e` or `c`. -/
theorem fiedlerStull_lemma17_finite (A : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧
      ∀ (e : PlanePoint) (a b c : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b → B ≤ b →
        (∀ s : ℕ, s ≤ b - a → σ * (s : ℝ) - (c : ℝ) * Real.logb 2 (b : ℝ) ≤
          finiteFibreConditionCost A e x s b) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤
            σ * ((b - s : ℕ) : ℝ) + (c : ℝ) * Real.logb 2 (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          (4 * (c : ℝ) / σ) * Real.logb 2 (b : ℝ) + 3 * (Real.logb 2 (b : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hColour⟩ := finiteFibre_colour_error_uniform A x σ hσ hσ1
  obtain ⟨B, hB, hBudget⟩ := fsl17_square_budget D hD
  refine ⟨B, hB, ?_⟩
  intro e a b c he ha hab hb hDir hTeal
  have hlog : 0 ≤ Real.logb 2 (b : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ b by omega))
  have h := (hColour e a b ((c : ℝ) * Real.logb 2 (b : ℝ))
    he ha hab (mul_nonneg (Nat.cast_nonneg c) hlog) hDir).2 hTeal
  have heq : 4 / σ * ((c : ℝ) * Real.logb 2 (b : ℝ)) =
      (4 * (c : ℝ) / σ) * Real.logb 2 (b : ℝ) := by ring
  rw [heq] at h
  linarith only [h, hBudget b hb]

end

end Kolmogorov.PointToSet
