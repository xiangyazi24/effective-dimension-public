/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreYellowTeal
import EffectiveDimension.Projections.FiniteFibreSquareRoot
import EffectiveDimension.Projections.FiniteFibreSeparateCentres

/-!
# Fiedler–Stull, Lemmas 11, 12 and 13 in the printed form

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), §3.

The printed conclusions bound `K^A_{b,b,b,a}(x | p_e x, e, x)`, the complexity of `x` at
precision `b` given independent finite conditions on `p_e x` and `e` at precision `b` and on
`x` at precision `a`. This is `finiteFibreSeparateComplexityNat A x e b a`. The colour and
direction hypotheses use `c · log₂ b`, as printed.

The joint-centre estimates `finiteFibre_yellow_teal_log`, `finiteFibre_yellow_teal_sqrt` and
`finiteFibre_almost_yellow_teal` are moved to separate centres with
`finiteFibre_separate_le_joint`, at logarithmic cost.

Differences from the printed text, all in the direction of a stronger statement except the
last one:
* `σ` is any positive real (printed: `σ ∈ ℚ ∩ (0,1]`);
* the threshold on `b` and the hidden constant do not depend on the direction `e`;
* Lemma 11's error is `O((log b)^2)` as printed (the proof gives `O(log b)`);
* endpoints are positive integers, `1 ≤ a` (scope restriction).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability Topology

noncomputable section

private theorem fsl11_logb_le_allowance (b : ℕ) :
    Real.logb 2 (b : ℝ) ≤ finiteFibreAllowance b := by
  unfold finiteFibreAllowance finiteConditionedLog
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := Real.logb_nonneg (b := 2) (x := ((0 : ℕ) : ℝ) + 2) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, Real.logb_zero] at this ⊢
    linarith
  · have hle : Real.logb 2 (b : ℝ) ≤ Real.logb 2 ((b : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hb) (by linarith)
    linarith

private theorem fsl11_allowance_le_sq (b : ℕ) (hb : 2 ≤ b) :
    finiteFibreAllowance b ≤ 3 * (Real.logb 2 (b : ℝ)) ^ 2 := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL1 : 1 ≤ Real.logb 2 (b : ℝ) := by
    rw [show (1 : ℝ) = Real.logb 2 2 by rw [Real.logb_self_eq_one (by norm_num)]]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hbR
  have hstep : Real.logb 2 ((b : ℝ) + 2) ≤ Real.logb 2 (b : ℝ) + 1 := by
    have h2b : (b : ℝ) + 2 ≤ 2 * b := by linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h2b
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  unfold finiteFibreAllowance finiteConditionedLog
  nlinarith

/-- **Fiedler–Stull, Lemma 11.** If `K^A_{s,b}(e | x) ≥ σ s - c log b` for `s ≤ b - a`, then
for all large `b`: (1) on a `(σ,c)`-yellow interval `[a,b]`,
`K^A_{b,b,b,a}(x | p_e x, e, x) ≤ K^A_{b,a}(x | x) - σ(b-a) + O((log b)^2)`; (2) on a
`(σ,c)`-teal interval the same complexity is `O((log b)^2)`. -/
theorem fiedlerStull_lemma11 (A : Set ℕ) (x : PlanePoint) (σ c : ℝ) (hσ : 0 < σ)
    (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ B : ℕ, ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
      B ≤ b →
      (∀ s : ℕ, s ≤ b - a →
        σ * (s : ℝ) - c * Real.logb 2 (b : ℝ) ≤ finiteFibreConditionCost A e x s b) →
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          σ * ((s - a : ℕ) : ℝ) - c * Real.logb 2 (b : ℝ) ≤ finiteFibreConditionCost A x x s a) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          finiteFibreConditionCost A x x b a - σ * ((b - a : ℕ) : ℝ) +
            D * (Real.logb 2 (b : ℝ)) ^ 2) ∧
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤ σ * ((b - s : ℕ) : ℝ) + c * Real.logb 2 (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤ D * (Real.logb 2 (b : ℝ)) ^ 2) := by
  obtain ⟨D, hD, hLog⟩ := finiteFibre_yellow_teal_log A x σ c hσ hc
  obtain ⟨S, hS, hSep⟩ := finiteFibre_separate_le_joint A
  refine ⟨3 * (D + S), by positivity, 2, ?_⟩
  intro e a b he ha hab hb hDir
  have hLU := fsl11_logb_le_allowance b
  have hUsq := fsl11_allowance_le_sq b hb
  have hcL := mul_le_mul_of_nonneg_left hLU hc
  have hDir' : ∀ u : ℕ, u ≤ b - a →
      σ * (u : ℝ) - c * finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b :=
    fun u hu => by linarith [hDir u hu]
  obtain ⟨hY, hT⟩ := hLog e a b he ha hab hDir'
  have hsep := hSep x e b a
  have hDS : (D + S) * finiteFibreAllowance b ≤ 3 * (D + S) * (Real.logb 2 (b : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hUsq (add_nonneg hD hS)
    linarith
  constructor
  · intro hYellow
    have h := hY (fun s has hsb => by linarith [hYellow s has hsb])
    nlinarith
  · intro hTeal
    have h := hT (fun s has hsb => by linarith [hTeal s has hsb])
    nlinarith

/-- **Fiedler–Stull, Lemma 12.** As Lemma 11, with the direction hypothesis weakened to
`K^A_{s,b}(e | x) ≥ σ s - c √b`; the conclusions then hold with error `O(√b)`. -/
theorem fiedlerStull_lemma12 (A : Set ℕ) (x : PlanePoint) (σ c : ℝ) (hσ : 0 < σ)
    (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
      (∀ s : ℕ, s ≤ b - a →
        σ * (s : ℝ) - c * Real.sqrt (b : ℝ) ≤ finiteFibreConditionCost A e x s b) →
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          σ * ((s - a : ℕ) : ℝ) - c * Real.logb 2 (b : ℝ) ≤ finiteFibreConditionCost A x x s a) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          finiteFibreConditionCost A x x b a - σ * ((b - a : ℕ) : ℝ) + D * Real.sqrt (b : ℝ)) ∧
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤ σ * ((b - s : ℕ) : ℝ) + c * Real.logb 2 (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤ D * Real.sqrt (b : ℝ)) := by
  obtain ⟨D, hD, hSq⟩ := finiteFibre_yellow_teal_sqrt A x σ c hσ hc
  obtain ⟨S, hS, hSep⟩ := finiteFibre_separate_le_joint A
  let k : ℝ := 4 / Real.log 2 + 1
  have hk : 0 ≤ k := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp only [k]; positivity
  refine ⟨D + S * k, by positivity, ?_⟩
  intro e a b he ha hab hDir
  have hLU := fsl11_logb_le_allowance b
  have hcL := mul_le_mul_of_nonneg_left hLU hc
  obtain ⟨hY, hT⟩ := hSq e a b he ha hab hDir
  have hsep := hSep x e b a
  have hUk : S * finiteFibreAllowance b ≤ S * k * Real.sqrt (b : ℝ) := by
    have := mul_le_mul_of_nonneg_left (finiteFibre_allowance_le_sqrt b (ha.trans hab)) hS
    linarith
  constructor
  · intro hYellow
    have h := hY (fun s has hsb => by linarith [hYellow s has hsb])
    nlinarith
  · intro hTeal
    have h := hT (fun s has hsb => by linarith [hTeal s has hsb])
    nlinarith

/-- **Fiedler–Stull, Lemma 13.** As Lemma 11, for almost-yellow and almost-teal intervals:
for every `ε > 0` and all large `b`, (1) on a `(σ,ε)`-almost yellow interval,
`K^A_{b,b,b,a}(x | p_e x, e, x) ≤ K^A_{b,a}(x | x) - σ(b-a) + 4εb`; (2) on a
`(σ,ε)`-almost teal interval, `K^A_{b,b,b,a}(x | p_e x, e, x) ≤ 4εb`. -/
theorem fiedlerStull_lemma13 (A : Set ℕ) (x : PlanePoint) (σ c ε : ℝ) (hσ : 0 < σ)
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b → N ≤ b →
      (∀ s : ℕ, s ≤ b - a →
        σ * (s : ℝ) - c * Real.logb 2 (b : ℝ) ≤ finiteFibreConditionCost A e x s b) →
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          σ * ((s - a : ℕ) : ℝ) - ε * (b : ℝ) ≤ finiteFibreConditionCost A x x s a) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          finiteFibreConditionCost A x x b a - σ * ((b - a : ℕ) : ℝ) + 4 * ε * (b : ℝ)) ∧
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤ σ * ((b - s : ℕ) : ℝ) + ε * (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤ 4 * ε * (b : ℝ)) := by
  obtain ⟨D, hD, hBudget⟩ := finiteFibre_yellow_teal_budget A x σ c hσ hc
  obtain ⟨S, hS, hSep⟩ := finiteFibre_separate_le_joint A
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (projectionScale_log_error_eventually (D + S) (D + S) hε)
  refine ⟨N, ?_⟩
  intro e a b he ha hab hb hDir
  have hLU := fsl11_logb_le_allowance b
  have hcL := mul_le_mul_of_nonneg_left hLU hc
  have hDir' : ∀ u : ℕ, u ≤ b - a →
      σ * (u : ℝ) - c * finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b :=
    fun u hu => by linarith [hDir u hu]
  have hNonneg := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) b)
  obtain ⟨hY, hT⟩ := hBudget e a b (finiteFibreAllowance b) (ε * (b : ℝ))
    he ha hab le_rfl hNonneg hDir'
  have hsep := hSep x e b a
  have hLoss : (D + S) * finiteFibreAllowance b ≤ ε * (b : ℝ) := by
    have hh := hN b hb
    unfold finiteFibreAllowance finiteConditionedLog
    linarith only [hh]
  constructor
  · intro hy
    have h := hY hy
    nlinarith
  · intro ht
    have h := hT ht
    nlinarith

end

end Kolmogorov.PointToSet
