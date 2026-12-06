/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullDistanceLemmas
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Distance.PinnedDistanceConditionalChain
import EffectiveDimension.Line.CompetingLines

/-!
# Fiedler–Stull (arXiv:2309.11701), equation (9)

For a good partition `a₀ = 1 < a₁ < ⋯ < a_k = r` of `[1, r]`, Lemma 22 bounds the
conditional complexity `K^{A,x}_r(y | |x - y|)` by `εr` plus the sum over the non-teal
pieces of `K^A_{a_{i+1}, a_i}(y | y) - (a_{i+1} - a_i)`. Together with the retention
condition `K^{A,x}_r(y) ≥ K^A_r(y) - O(log r)` and symmetry of information this gives
equation (9) of the paper:

`K^{A,x}_r(|x - y|) ≥ K^A_r(y) - ∑_{i ∈ Bad} (K^A_{a_{i+1}, a_i}(y | y) - (a_{i+1} - a_i)) - εr`.

The threshold depends on the oracle, the pin, the target and `ε`, and is uniform over all
good partitions of `[1, r]`.
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

open Classical in
/-- **Fiedler–Stull (arXiv:2309.11701), equation (9).** Let `x ≠ y`, let the direction
condition `PinnedDistanceD3` and the retention condition `PinnedConditionC4` hold, and let
`ε > 0`. For every sufficiently large `r` and every good partition of `[1, r]` into yellow
and teal pieces (real endpoints, each of ratio at most two, no three consecutive endpoints
within a factor two), `K^{A,x}_r(|x - y|)` is at least `K^A_r(y)` minus the sum over the
non-teal pieces of `K^A_{a_{i+1}, a_i}(y | y) - (a_{i+1} - a_i)`, minus `ε r`. -/
theorem fiedlerStull2309_equation9 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hdir : PinnedDistanceD3 A x y) (hret : PinnedConditionC4 A x y) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (r k : ℕ) (a : ℕ → ℝ), R ≤ r →
      a 0 = 1 → a k = r → Monotone a →
      (∀ i < k, Yellow f (a i) (a (i + 1)) ∨ Teal f (a i) (a (i + 1))) →
      (∀ i < k, a (i + 1) ≤ 2 * a i) →
      (∀ i, i + 2 ≤ k → 2 * a i < a (i + 2)) →
      (pinnedDistancePrecisionProfile A y r : ℝ) -
          ∑ i ∈ (Finset.range k).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
            ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
              ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) -
          ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro f ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨R₁, h22⟩ := fiedlerStull2309_lemma22 A x y hxy hdir q (by exact_mod_cast hq0)
  obtain ⟨C, hC, Rret, hRet⟩ := hret
  obtain ⟨c, hc, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide)
      (oracleJoin A (pointOracle x))
  obtain ⟨Rlog, hLog⟩ := eventually_logarithmic_precision_bound (C + c) (ε / 2) (by positivity)
  refine ⟨max R₁ (max Rret Rlog), ?_⟩
  intro r k a hr hfirst hlast hmono hcol hG₂ hG₃
  have hcond := h22 r k a (by omega) hfirst hlast hmono hcol hG₂ hG₃
  have hretain := hRet r (by omega)
  have hlog := hLog r (by omega)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ c * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hc hl
  have hqr : (q : ℝ) * r ≤ ε / 2 * r :=
    mul_le_mul_of_nonneg_right hqε.le (Nat.cast_nonneg r)
  dsimp only [pinnedDistancePrecisionProfile]
  linarith only [hcond, hretain, hlog, hpay, hextra, hqr]

end

end Kolmogorov.PointToSet
