/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreBudget
import EffectiveDimension.Projections.ProjectionScaleConsequences

/-!
# Square-root and linear finite-conditioned interval estimates

Fiedler--Stull, Universal Sets for Projections, Lemmas 12 and 13.
Scales are natural endpoints, and the conditional fibre has the
same joint Euclidean condition ball as Lemma 11.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability Topology

noncomputable section

/-- A uniform bound for the logarithmic allowance by the square
root of the positive integer precision. Fiedler--Stull, Lemma 12. -/
theorem finiteFibre_allowance_le_sqrt (b : ℕ) (hb : 1 ≤ b) :
    finiteFibreAllowance b ≤ (4 / Real.log 2 + 1) * Real.sqrt (b : ℝ) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < (b : ℝ) + 2 := by linarith only [hbR]
  have hroot : Real.sqrt ((b : ℝ) + 2) ≤ 2 * Real.sqrt (b : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ b by positivity)
      nlinarith only [hs,hbR]
  have hlog := Real.log_le_self (Real.sqrt_nonneg ((b : ℝ) + 2))
  rw [Real.log_sqrt hpos.le] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : finiteConditionedLog b ≤
      (4 / Real.log 2) * Real.sqrt (b : ℝ) := by
    unfold finiteConditionedLog Real.logb
    apply (div_le_iff₀ hlog2).2
    have hEq : (4 / Real.log 2 * Real.sqrt (b : ℝ)) * Real.log 2 =
        4 * Real.sqrt (b : ℝ) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hlog2.ne']
    rw [hEq]
    linarith only [hlog,hroot]
  have hOne : 1 ≤ Real.sqrt (b : ℝ) := by
    have h := Real.sqrt_le_sqrt hbR
    simpa only [Real.sqrt_one] using h
  change finiteConditionedLog b+1 ≤ _
  rw [add_mul,one_mul]
  linarith only [hL,hOne]

/-- Fiedler--Stull, Lemma 12, at integer endpoints: a direction
deficiency of c sqrt(b) with logarithmic yellow or teal source
deficiency gives square-root fibre loss. The coefficient is
uniform in both endpoints and direction. -/
theorem finiteFibre_yellow_teal_sqrt (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*Real.sqrt (b : ℝ) ≤ finiteFibreConditionCost A e x u b) →
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            σ*((s-a : ℕ) : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A x x s a) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤
            finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+D*Real.sqrt (b : ℝ)) ∧
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            finiteFibreConditionCost A x x b s ≤ σ*((b-s : ℕ) : ℝ)+c*finiteFibreAllowance b) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤ D*Real.sqrt (b : ℝ)) := by
  obtain ⟨D,hD,hBudget⟩ := finiteFibre_yellow_teal_budget A x σ c hσ hc
  let k : ℝ := 4 / Real.log 2 + 1
  have hk : 1 ≤ k := by
    dsimp only [k]
    have h := div_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith only [h]
  refine ⟨(2*c+D)*k,mul_nonneg (by positivity) (by linarith only [hk]),?_⟩
  intro e a b he ha hab hDir
  let U := k*Real.sqrt (b : ℝ)
  have hU : finiteFibreAllowance b ≤ U :=
    finiteFibre_allowance_le_sqrt b (ha.trans hab)
  have hU' : Real.sqrt (b : ℝ) ≤ U := by
    dsimp only [U]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
  have hAllowance : 0 ≤ finiteFibreAllowance b := by
    have hh := finiteConditionedLog_one_le b
    change 0 ≤ finiteConditionedLog b+1
    linarith only [hh]
  have hDir' : ∀ u : ℕ, u ≤ b-a →
      σ*(u : ℝ)-c*U ≤ finiteFibreConditionCost A e x u b := by
    intro u hu
    linarith only [hDir u hu,mul_le_mul_of_nonneg_left hU' hc]
  obtain ⟨hY,hT⟩ := hBudget e a b U (c*finiteFibreAllowance b)
    he ha hab hU (mul_nonneg hc hAllowance) hDir'
  have hColor := mul_le_mul_of_nonneg_left hU hc
  have hExtra : 0 ≤ c*U := (mul_nonneg hc hAllowance).trans hColor
  constructor
  · intro hy
    have h := hY hy
    dsimp only [U] at h hColor ⊢
    nlinarith only [h,hColor]
  · intro ht
    have h := hT ht
    dsimp only [U] at h hColor hExtra ⊢
    nlinarith only [h,hColor,hExtra]

/-- Fiedler--Stull, Lemma 13, at integer endpoints: for any
positive epsilon the two colour bounds have the printed
coefficient 4 epsilon on a tail. Direction loss stays logarithmic. -/
theorem finiteFibre_almost_yellow_teal (A : Set ℕ) (x : PlanePoint)
    (σ c ε : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 →
      1 ≤ a → a ≤ b → N ≤ b →
      (∀ u : ℕ, u ≤ b-a →
        σ*(u : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b) →
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          σ*((s-a : ℕ) : ℝ)-ε*(b : ℝ) ≤ finiteFibreConditionCost A x x s a) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+4*ε*(b : ℝ)) ∧
      ((∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤ σ*((b-s : ℕ) : ℝ)+ε*(b : ℝ)) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤ 4*ε*(b : ℝ)) := by
  obtain ⟨D,_,hBudget⟩ := finiteFibre_yellow_teal_budget A x σ c hσ hc
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (projectionScale_log_error_eventually D D hε)
  refine ⟨N,?_⟩
  intro e a b he ha hab hb hDir
  obtain ⟨hY,hT⟩ := hBudget e a b (finiteFibreAllowance b) (ε*(b : ℝ))
    he ha hab le_rfl (mul_nonneg hε.le (Nat.cast_nonneg _)) hDir
  have hLoss : D*finiteFibreAllowance b ≤ ε*(b : ℝ) := by
    have hh := hN b hb
    unfold finiteFibreAllowance finiteConditionedLog
    linarith only [hh]
  have hNonneg := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) b)
  constructor
  · intro hy
    linarith only [hY hy,hLoss,hNonneg]
  · intro ht
    linarith only [hT ht,hLoss,hNonneg]

/-- The coefficient of the printed squared-logarithmic preliminary
bounds in Lemmas 16 and 17 follows on a sufficiently large tail
from a single-logarithmic estimate. -/
theorem finiteFibre_log_le_three_square_tail (D : ℝ) (hD : 0 ≤ D) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b →
      D*finiteFibreAllowance b ≤ 3*(finiteConditionedLog b)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 : ℝ) ^ (2*D))
  refine ⟨N,?_⟩
  intro b hb
  have hbR : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ^ (2*D) ≤ (b : ℝ)+2 := by
    linarith only [hN,hbR]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hh
  change 2*D ≤ finiteConditionedLog b at hh
  have hL := finiteConditionedLog_one_le b
  have hNonneg : 0 ≤ finiteConditionedLog b := by linarith only [hL]
  have h₁ := mul_le_mul_of_nonneg_left hL hD
  have h₂ := mul_le_mul_of_nonneg_right hh hNonneg
  change D*(finiteConditionedLog b+1) ≤ _
  nlinarith only [h₁,h₂,sq_nonneg (finiteConditionedLog b)]

end

end Kolmogorov.PointToSet
