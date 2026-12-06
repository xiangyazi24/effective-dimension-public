/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OmittedGridTransfer
import EffectiveDimension.Projections.FibreChain
import EffectiveDimension.Euclidean.PointChainUniform
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Lutz–Stull, arXiv 1711.02124v2, Lemma 7 (expanded Lemma 3.3)

Printed statement: for `z ∈ ℝⁿ`, `e ∈ Sⁿ⁻¹`,
`r ∈ ℕ` and `w` with `e·z = e·w`, there are `i, j ∈ {1,…,n}` with

  `K_r(w) ≥ K_t(z) + K^{e-{e_i,e_j}}_{r-t,r}(e | z) - O(log r)`,
  `t = -log ‖z - w‖` (rounded up).

Domain repair: `0 < ‖z-w‖` and `t ∈ ℕ`, `t ≤ r` (the printed formula is
meaningless for `w = z`, gives a negative precision when `‖z-w‖ > 2`, and a
negative precision `r-t` when `t > r`). Rounding up `-log ‖z-w‖` is
`2^{-t} ≤ ‖z-w‖ < 2^{1-t}`.

Repository reading: `K^{e-{e_i,e_j}}_{r-t,r}(e | z)` is the conditional
prefix complexity of the dyadic grid of the omitted pair `(e_i, e_j)` at
precision `r-t`, given the retained block (the grid of `e` at precision
`r-t` with entries `i, j` replaced by `0`) and the grid of `z` at precision
`r`; this is the library's formalization of complexity relative to the
retained block, as in `lutzStull_theorem9_singleScale`. The statement is
proved relative to an arbitrary oracle `B` (the printed one is `B = ∅`).
The constant depends on `n`, `B` and `z` only: it is uniform in the
direction `e`, in `w`, `t` and `r`. No hypothesis on the coordinates of
`e` is needed: the pair is chosen with transverse margin `1/n`
(`transverseCoordinates_margin_general`).

-/

namespace Kolmogorov.PointToSet

open scoped Computability BigOperators

/-- The omitted pair `(e_i, e_j)` as a vector of `ℝ²`. -/
noncomputable def omittedPairVector {n : ℕ} (i j : Fin n)
    (e : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k => if k = 0 then e i else e j)

/-- The retained block at precision `u`: the dyadic grid of `e` with the
entries `i` and `j` replaced by `0`. -/
noncomputable def retainedBlockGrid {n : ℕ} (i j : Fin n)
    (e : EuclideanSpace ℝ (Fin n)) (u : ℕ) : Fin n → ℚ :=
  fun k => if k = i ∨ k = j then 0 else realDyadicGrid e u k

private theorem lemma7_dyadicRadius_zpow (t : ℕ) :
    dyadicRadius t = (2 : ℝ) ^ (-(t : ℤ)) := by
  rw [zpow_neg, zpow_natCast, dyadicRadius, inv_pow]

private theorem lemma7_retained_error {n : ℕ} (i j : Fin n)
    (e : EuclideanSpace ℝ (Fin n)) (u : ℕ) (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
    |e k - (retainedBlockGrid i j e u k : ℝ)| ≤ (2 : ℝ) ^ (-(u : ℤ)) := by
  have hk : ¬ (k = i ∨ k = j) := by tauto
  simp only [retainedBlockGrid, hk, ite_false]
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (e k) u
  change |e k - (realDyadicFloor (e k) u : ℝ)| ≤ _
  rw [abs_of_nonneg hlo, ← lemma7_dyadicRadius_zpow]
  exact hhi.le

private theorem lemma7_coord_le_one {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (heu : ∑ k, (e k)^2 = 1) (k : Fin n) : (e k)^2 ≤ 1 := by
  have h := Finset.single_le_sum (f := fun l => (e l)^2)
    (fun l _ => sq_nonneg (e l)) (Finset.mem_univ k)
  rw [heu] at h
  exact h

private theorem lemma7_pair_norm_le {n : ℕ} (i j : Fin n)
    (e : EuclideanSpace ℝ (Fin n)) (heu : ∑ k, (e k)^2 = 1) :
    ‖omittedPairVector i j e‖ ≤ 2 := by
  have hsq : ‖omittedPairVector i j e‖^2 = (e i)^2 + (e j)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [omittedPairVector, Fin.sum_univ_two]
  have hi := lemma7_coord_le_one e heu i
  have hj := lemma7_coord_le_one e heu j
  nlinarith [norm_nonneg (omittedPairVector i j e)]

private theorem lemma7_sum_sq_of_norm {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) : ∑ k, (e k)^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq e
  rw [he] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- **Lutz–Stull (arXiv 1711.02124v2), Lemma 7**, with the domain repair
`0 < t ≤ r` and no hypothesis on the coordinates of `e`. -/
theorem lutzStull_lemma7 {n : ℕ} (hn : 2 ≤ n) (B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (e w : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      ‖e‖ = 1 → inner ℝ e z = inner ℝ e w →
      dyadicRadius t ≤ dist w z → dist w z < 2 * dyadicRadius t → t ≤ r →
      ∃ i j : Fin n, i ≠ j ∧
        (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius t) : ℝ) +
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (realDyadicGrid (omittedPairVector i j e) (r - t)))
            (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t)))
              (rationalEuclideanVectorCode n (realDyadicGrid z r))) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  have hn0 : 0 < n := by omega
  obtain ⟨Cch, hCch, hchain⟩ := advisedCoarse_add_conditional_le_nearby_precision hn0 B z
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n B
  obtain ⟨g, hg⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv n n hn0 hn0 B
  obtain ⟨ε₀, Ctr, hε₀, htr⟩ := oracle_annular_omitted_grid_le_general hn0 B
  obtain ⟨M, hM, hlin⟩ := advisedGridCode_complexity_linear_norm 2 (by norm_num) B
  obtain ⟨u₀, hu₀⟩ := exists_pow_lt_of_lt_one hε₀ (show (1 / 2 : ℝ) < 1 by norm_num)
  -- removing the empty cap from the condition
  let f : BitString → BitString := fun y =>
    pairCode (decodeFirst y) (pairCode (decodeSecond y) [])
  have hf : Computable f := by
    have h1 : Computable fun y : BitString => (decodeSecond y, ([] : BitString)) :=
      decodeSecond_computable.pair (Computable.const ([] : BitString))
    have h2 : Computable fun y : BitString => pairCode (decodeSecond y) [] := by
      have h := pairCode_computable.comp h1
      exact h
    have h3 : Computable fun y : BitString => (decodeFirst y, pairCode (decodeSecond y) []) :=
      decodeFirst_computable.pair h2
    have h := pairCode_computable.comp h3
    exact h
  obtain ⟨cf, hcf⟩ := oracle_condition_map_le B f hf
  let K : ℝ := Cch + (a : ℝ) + |g| + 4 + |Ctr| + (cf : ℝ) + M * (((u₀ : ℝ) + 2) * 3)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro e w t r he heq hlo hhi htr'
  have heu := lemma7_sum_sq_of_norm e he
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hlogmax : Real.logb 2 (((max r r : ℕ) : ℝ) + 2) = L := by rw [max_self]
  -- chain rule with empty advice
  have hch := hchain w [] t r htr' hhi
  have hzlow : (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius t) : ℝ) ≤
      advisedPrecisionComplexityNat n B z t [] := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n B z t
  have hwup : (advisedPrecisionComplexityNat n B w r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast ha [] w r
  have hcond := (hg [] w z r r).2
  rw [hlogmax] at hcond
  let zCode := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let wCode := rationalEuclideanVectorCode n (realDyadicGrid w r)
  -- the conditional complexity of `w` given `z` is nonnegative, so in any case
  have hzw : (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius t) : ℝ) +
      (oraclePrefixComplexityNat B wCode (pairCode zCode []) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) +
          (Cch + |g|) * L + (Cch + (a : ℝ) + |g|) := by
    have hg1 : g * L ≤ |g| * L := mul_le_mul_of_nonneg_right (le_abs_self g) hL
    linarith only [hch, hzlow, hwup, hcond, hg1, le_abs_self g]
  by_cases hsmall : r - t < u₀
  · -- bounded precision: the omitted pair has bounded complexity
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    refine ⟨i, j, hij, ?_⟩
    have hb := hlin (omittedPairVector i j e)
      (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t))) zCode) (r - t)
    have hnorm := lemma7_pair_norm_le i j e heu
    have hlog : Real.logb 2 (‖omittedPairVector i j e‖ + 2) ≤ 2 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      norm_num
      linarith
    have hu : ((r - t : ℕ) : ℝ) + 2 ≤ (u₀ : ℝ) + 2 := by
      have : ((r - t : ℕ) : ℝ) ≤ u₀ := by exact_mod_cast hsmall.le
      linarith
    have hprod : M * ((((r - t : ℕ) : ℝ) + 2) *
        (Real.logb 2 (‖omittedPairVector i j e‖ + 2) + 1)) ≤ M * (((u₀ : ℝ) + 2) * 3) := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      apply mul_le_mul hu (by linarith) (by
        have := Real.logb_nonneg (b := 2) (by norm_num)
          (show (1 : ℝ) ≤ ‖omittedPairVector i j e‖ + 2 by linarith [norm_nonneg (omittedPairVector i j e)])
        linarith) (by positivity)
    have hwnn : (0 : ℝ) ≤ oraclePrefixComplexityNat B wCode (pairCode zCode []) :=
      Nat.cast_nonneg _
    have hKL : 0 ≤ K * L := mul_nonneg (by dsimp only [K]; positivity) hL
    have hCL : (Cch + |g|) * L ≤ K * L := by
      apply mul_le_mul_of_nonneg_right _ hL
      dsimp only [K]
      have : 0 ≤ M * (((u₀ : ℝ) + 2) * 3) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) cf, abs_nonneg Ctr]
    change _ ≤ _ + K * L + K
    dsimp only [K]
    linarith only [hzw, hb, hprod, hwnn, hCL, abs_nonneg Ctr, Nat.cast_nonneg (α := ℝ) cf]
  · -- large precision gap: transverse recovery of the omitted pair
    push Not at hsmall
    have horth : inner ℝ (w - z) e = 0 := by
      rw [inner_sub_left, real_inner_comm, ← heq, real_inner_comm, sub_self]
    have hsep : (2 : ℝ) ^ (-(t : ℤ)) ≤ ‖w - z‖ := by
      rw [← lemma7_dyadicRadius_zpow, ← dist_eq_norm]
      exact hlo
    have hscale : (2 : ℝ) ^ (-((r - t : ℕ) : ℤ)) ≤ ε₀ := by
      rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall).trans hu₀.le
    obtain ⟨i, j, hij, hrec⟩ := htr e heu w z t r htr' horth hsep hscale
    refine ⟨i, j, hij, ?_⟩
    have hT := hrec (retainedBlockGrid i j e (r - t)) []
      (fun k hi hj => lemma7_retained_error i j e (r - t) k hi hj)
    have hT' : (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode 2 (realDyadicGrid (omittedPairVector i j e) (r - t)))
        (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t)))
          (pairCode zCode [])) : ℝ) ≤
        (oraclePrefixComplexityNat B wCode (pairCode zCode []) : ℝ) + 4 * L + Ctr := hT
    have hF := hcf
      (rationalEuclideanVectorCode 2 (realDyadicGrid (omittedPairVector i j e) (r - t)))
      (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t))) zCode)
    simp only [f, decodeFirst_pairCode, decodeSecond_pairCode] at hF
    have hF' : (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode 2 (realDyadicGrid (omittedPairVector i j e) (r - t)))
        (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t))) zCode) : ℝ) ≤
        (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode 2 (realDyadicGrid (omittedPairVector i j e) (r - t)))
        (pairCode (rationalEuclideanVectorCode n (retainedBlockGrid i j e (r - t)))
          (pairCode zCode [])) : ℝ) + cf := by exact_mod_cast hF
    have hCL : (Cch + |g| + 4) * L ≤ K * L := by
      apply mul_le_mul_of_nonneg_right _ hL
      dsimp only [K]
      have : 0 ≤ M * (((u₀ : ℝ) + 2) * 3) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) cf, abs_nonneg Ctr]
    change _ ≤ _ + K * L + K
    have hM3 : 0 ≤ M * (((u₀ : ℝ) + 2) * 3) := by positivity
    dsimp only [K]
    linarith only [hzw, hT', hF', hCL, le_abs_self Ctr, hM3]

end Kolmogorov.PointToSet
