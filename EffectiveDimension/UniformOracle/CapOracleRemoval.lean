/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Projections.UniformFibreCapRemoval
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Capping oracle, clause (iv) (removal), in the uniform model

`K^A_{r,t}(u | w) ≤ K^{A,D}_{r,t}(u | w) + K^A_r(x) − ηr + O(log r)` for the capping oracle
`D = capOracle n hn A x η r` (Fiedler–Stull, arXiv:2411.16001v2, Lemma 7(4); Stull,
arXiv:2207.12501v2, Lemma 11(iv)).

As printed the clause is false when `ηr` exceeds `K^A_r(x)` by more than `O(log r)`; it is proved with the positive part
`max{0, K^A_r(x) − ηr}`, which agrees with the print whenever `ηr ≤ K^A_r(x)`. The output
precision may be any `s` (the print has `s = r`).
-/

namespace Kolmogorov.PointToSet

/-- `log₂ x ≤ 2x` for `x ≥ 1`. -/
theorem capLogb_two_le_two_mul {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hpos]
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
  nlinarith

/-- Every point of `ℝⁿ` has a natural coordinate bound. -/
theorem capExists_nat_coordinate_bound (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℕ, ∀ j : Fin n, |p j| ≤ (R : ℝ) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ j : Fin n, |p j|)
  refine ⟨R, fun j => ?_⟩
  have hsum : |p j| ≤ ∑ i : Fin n, |p i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (p i)) (Finset.mem_univ j)
  exact hsum.trans hR.le

/-- **Cap advice length and its logarithm.** There are constants `C` and `M > 0`, depending only
on `n`, `A` and `x`, such that for every `η ≥ 0` and every `r`, the cap advice `σ` satisfies
`|σ| ≤ max{0, K^A_r(x) − ηr} + C log₂(r+2) + C` (uniform-model `K^A_r`) and
`|σ| + 1 ≤ M (r+2)`. -/
theorem capAdvice_length_bounds (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ η : ℝ, 0 ≤ η → ∀ r : ℕ,
      ((advisedCapAdvice n hn A x η r).length : ℝ) ≤
          max 0 ((uPrecisionComplexityNat n A x r : ℝ) - η * r) +
            C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      ((advisedCapAdvice n hn A x η r).length : ℝ) + 1 ≤ M * ((r : ℝ) + 2) := by
  obtain ⟨Cp, hCp0, hProf⟩ := advisedCapAdvice_profile_uniform n hn A x
  obtain ⟨c₂, hc₂⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison n A
  obtain ⟨R, hR⟩ := capExists_nat_coordinate_bound n x
  obtain ⟨M₀, hM₀, hShell⟩ := euclideanPrecisionComplexity_linear_shell A n R
  refine ⟨Cp + c₂, M₀ + 3 * Cp + 1, by positivity, by positivity, fun η hη r => ?_⟩
  have hlen := (hProf η hη r).1
  set ℓ : ℝ := ((advisedCapAdvice n hn A x η r).length : ℝ)
  set P : ℝ := (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ)
  set U : ℝ := (uPrecisionComplexityNat n A x r : ℝ)
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hPU : P ≤ U + c₂ := by
    simp only [P, U]; exact_mod_cast (hc₂ x r).2
  have hηr : 0 ≤ η * r := mul_nonneg hη (Nat.cast_nonneg r)
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hmax : max 0 (P - η * r) ≤ max 0 (U - η * r) + c₂ :=
    max_le (by linarith [le_max_left 0 (U - η * r), (Nat.cast_nonneg c₂ : (0 : ℝ) ≤ c₂)])
      (by linarith [le_max_right 0 (U - η * r)])
  have hmaxP : max 0 (P - η * r) ≤ P := max_le hP0 (by linarith)
  have hcoef : (0 : ℝ) ≤ c₂ * L := by positivity
  refine ⟨by nlinarith, ?_⟩
  have hshell : P + 1 ≤ M₀ * ((r : ℝ) + 2) := hShell x hR r
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have hLle : L ≤ 2 * ((r : ℝ) + 2) := capLogb_two_le_two_mul hr1
  have h1 : Cp * L ≤ Cp * (2 * ((r : ℝ) + 2)) := mul_le_mul_of_nonneg_left hLle hCp0
  have h2 : Cp ≤ Cp * ((r : ℝ) + 2) := le_mul_of_one_le_right hCp0 hr1
  have h3 : (0 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  nlinarith

/-- **Capping oracle, clause (iv), uniform model (positive-part reading).** There is a constant
`C`, depending only on `k`, `m`, `n`, `A` and `x`, such that for every `η ≥ 0`, every `r`, all
points `u ∈ ℝ^k`, `w ∈ ℝ^m` and all precisions `s`, `t`,
`K^A_{s,t}(u | w) ≤ K^{A,D}_{s,t}(u | w) + max{0, K^A_r(x) − ηr} + C log₂(r+2) + C` with
`D = capOracle n hn A x η r`. -/
theorem capOracle_removal (k m n : ℕ) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ (r : ℕ) (u : EuclideanSpace ℝ (Fin k))
      (w : EuclideanSpace ℝ (Fin m)) (s t : ℕ),
        (uConditionalPrecisionComplexityNat k m A u w s t : ℝ) ≤
          uConditionalPrecisionComplexityNat k m (oracleJoin A (capOracle n hn A x η r))
              u w s t +
            max 0 ((uPrecisionComplexityNat n A x r : ℝ) - η * r) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cl, M, hCl0, hM, hLen⟩ := capAdvice_length_bounds n hn A x
  obtain ⟨Cs, hCs0, hStr⟩ := fibreCapWordRemoval_string A
  obtain ⟨c₄, hc₄⟩ := exists_uConditionalPrecisionComplexityNat_advised_comparison k m hk hm A
  obtain ⟨c₅, hc₅⟩ := exists_uConditionalPrecisionComplexityNat_comparison k m hk hm A
  refine ⟨Cl + 2 + 2 * |Real.logb 2 M| + Cs + 1 + c₄ + c₅, by positivity,
    fun η hη r u w s t => ?_⟩
  set σ := advisedCapAdvice n hn A x η r with hσ
  have hD : capOracle n hn A x η r = finiteAdviceOracle σ := rfl
  rw [hD]
  obtain ⟨hl1, hl2⟩ := hLen η hη r
  rw [← hσ] at hl1 hl2
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  set ℓ : ℝ := (σ.length : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  -- the logarithm of the advice length
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hlog : Real.logb 2 (ℓ + 1) ≤ Real.logb 2 M + L := by
    rw [hLdef, ← Real.logb_mul hM.ne' hr2.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hl2
  have hlog0 : 0 ≤ Real.logb 2 (ℓ + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  -- a natural budget for the string bound
  set E : ℝ := ℓ + 2 * Real.logb 2 (ℓ + 1) + Cs with hE
  have hE0 : 0 ≤ E := by positivity
  set N : ℕ := ⌈E⌉₊ with hN
  have hEN : E ≤ N := Nat.le_ceil E
  have hNE : (N : ℝ) < E + 1 := Nat.ceil_lt_add_one hE0
  have hterm : ∀ a b : BitString,
      oraclePrefixComplexityNat A a b ≤ oraclePrefixComplexityNat A a (pairCode b σ) + N := by
    intro a b
    have h := hStr a b σ
    have hR : (oraclePrefixComplexityNat A a b : ℝ) ≤
        (oraclePrefixComplexityNat A a (pairCode b σ) : ℝ) + N := by
      rw [← hℓ] at h; linarith
    exact_mod_cast hR
  have hcondE : conditionalPrecisionComplexity k m hk hm A u w s t ≤
      advisedConditionalPrecisionComplexity k m hk hm A u w s t σ + N :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast hterm _ _
  have hcond : conditionalPrecisionComplexityNat k m hk hm A u w s t ≤
      advisedConditionalPrecisionComplexityNat k m hk hm A u w s t σ + N :=
    toNat_le_toNat_add_of_le_add_of_ne_top hcondE
      (advisedConditionalPrecisionComplexity_finite k m hk hm A u w s t σ)
  have h4 := (hc₄ σ u w s t).2
  have h5 := (hc₅ u w s t).1
  have htot : uConditionalPrecisionComplexityNat k m A u w s t ≤
      uConditionalPrecisionComplexityNat k m (oracleJoin A (finiteAdviceOracle σ)) u w s t +
        (N + c₄ + c₅) := by omega
  have htotR : (uConditionalPrecisionComplexityNat k m A u w s t : ℝ) ≤
      uConditionalPrecisionComplexityNat k m (oracleJoin A (finiteAdviceOracle σ)) u w s t +
        ((N : ℝ) + c₄ + c₅) := by exact_mod_cast htot
  have hcoef : (0 : ℝ) ≤ (2 * |Real.logb 2 M| + Cs + 1 + c₄ + c₅ : ℝ) * L := by positivity
  have habs := le_abs_self (Real.logb 2 M)
  nlinarith

end Kolmogorov.PointToSet
