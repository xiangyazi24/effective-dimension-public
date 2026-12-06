/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialOracleRetention
import EffectiveDimension.Projections.RadialComplexityWindow
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Euclidean.MutualDataProcessing
import EffectiveDimension.Euclidean.MutualLemmaEight
import EffectiveDimension.Euclidean.JoinConditionalComparison
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Line.LocalizedEnumerationInformation

/-!
# The two line-information inequalities

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
Theorem 4.3 and (15). For a pin `x`, a target `y` and the joining line `ℓ`
(here any third point of the plane), relative to a base oracle `B`:

* (LI1) `K_m(ℓ) ≤ K_m(ℓ | x) + K_{m,n}(ℓ | y) + O(log m + log n)` for
  `m ≤ n`, provided the target is independent of the pin at every
  precision, `K_n(y) ≤ K_{n,n}(y | x) + O(log n)`;
* (LI2) `K_n(ℓ) ≤ K_n(ℓ | y) + K^J_n(ℓ) + O(log n)` for an oracle `J`
  computing `B`, provided `J` retains the information of `y` (condition
  C3 of the paper).

Neither inequality uses that `ℓ` is the joining line: both are
consequences of symmetry of information for the grid codes.

The paper's proof of (LI1) derives `K_m(x) ≈ K_{m,n}(x | y)` from C3,
which is stated for the target, not the pin. Here (LI1) is obtained
from the independence of the target from the pin at the fine precision,
which is what C3 provides (see `oracleRetention_conditional`).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The dyadic grid code of a planar point at precision `r`. -/
noncomputable def planeGridCode (z : PlanePoint) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (realDyadicGrid z r)

/-! ### String inequalities -/

/-- Mutual information with two conditions: for strings `L, X, X', Y`,
`K(L) ≤ K(L | Y) + K(L | X) + [K(Y) - K(Y | X')] + K(X | X')`, up to
`2 log K(L)` and a constant. -/
theorem oracle_string_two_condition_information (A : Set ℕ) :
    ∃ c : ℝ, ∀ L X X' Y : BitString,
      (oracleComplexity A L : ℝ) ≤
        (oraclePrefixComplexityNat A L Y : ℝ) +
        (oraclePrefixComplexityNat A L X : ℝ) +
        ((oracleComplexity A Y : ℝ) - (oraclePrefixComplexityNat A Y X' : ℝ)) +
        (oraclePrefixComplexityNat A X X' : ℝ) +
        2 * Real.logb 2 ((oracleComplexity A L : ℝ) + 1) + c := by
  obtain ⟨C, hC⟩ := oracle_mutual_swap_quantitative A
  obtain ⟨c₁, hc₁⟩ := oracle_condition_compose_le A
  refine ⟨C + 2 * c₁, fun L X X' Y => ?_⟩
  have hs : (oracleComplexity A L : ℝ) - (oraclePrefixComplexityNat A L Y : ℝ) ≤
      (oracleComplexity A Y : ℝ) - (oraclePrefixComplexityNat A Y L : ℝ) +
        2 * Real.logb 2 ((oracleComplexity A L : ℝ) + 1) + C := (hC Y L).1
  have h₁ : (oraclePrefixComplexityNat A Y X' : ℝ) ≤
      (oraclePrefixComplexityNat A X X' : ℝ) +
        (oraclePrefixComplexityNat A Y X : ℝ) + c₁ := by
    exact_mod_cast hc₁ X' X Y
  have h₂ : (oraclePrefixComplexityNat A Y X : ℝ) ≤
      (oraclePrefixComplexityNat A L X : ℝ) +
        (oraclePrefixComplexityNat A Y L : ℝ) + c₁ := by
    exact_mod_cast hc₁ X L Y
  linarith only [hs, h₁, h₂]

/-- Mutual information against a stronger oracle: if `A ≤ᵀ J`, then
`K^A(L) ≤ K^A(L | Y) + K^J(L) + [K^A(Y) - K^J(Y)]`, up to `2 log K^A(L)`
and a constant. Csörnyei–Stull, proof of (15). -/
theorem oracle_string_extra_oracle_information (A J : Set ℕ)
    (hAJ : charOracle A ≤ᵀ charOracle J) :
    ∃ c : ℝ, ∀ L Y : BitString,
      (oracleComplexity A L : ℝ) ≤
        (oraclePrefixComplexityNat A L Y : ℝ) +
        (oracleComplexity J L : ℝ) +
        ((oracleComplexity A Y : ℝ) - (oracleComplexity J Y : ℝ)) +
        2 * Real.logb 2 ((oracleComplexity A L : ℝ) + 1) + c := by
  obtain ⟨C, hC⟩ := oracle_mutual_swap_quantitative A
  obtain ⟨c₁, hc₁⟩ := oracle_condition_compose_le J
  obtain ⟨c₂, hc₂⟩ := oraclePrefixComplexityNat_mono_oracle_conditional A J hAJ
  refine ⟨C + c₁ + c₂, fun L Y => ?_⟩
  have hs : (oracleComplexity A L : ℝ) - (oraclePrefixComplexityNat A L Y : ℝ) ≤
      (oracleComplexity A Y : ℝ) - (oraclePrefixComplexityNat A Y L : ℝ) +
        2 * Real.logb 2 ((oracleComplexity A L : ℝ) + 1) + C := (hC Y L).1
  have h₁ : (oracleComplexity J Y : ℝ) ≤
      (oracleComplexity J L : ℝ) + (oraclePrefixComplexityNat J Y L : ℝ) + c₁ := by
    exact_mod_cast hc₁ [] L Y
  have h₂ : (oraclePrefixComplexityNat J Y L : ℝ) ≤
      (oraclePrefixComplexityNat A Y L : ℝ) + c₂ := by
    exact_mod_cast hc₂ Y L
  linarith only [hs, h₁, h₂]

/-! ### Grid codes -/

/-- A coarse grid code is described by the finer one at the cost of
the coarse precision. -/
theorem oracle_planeGridCode_coarsening (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : PlanePoint) (m n : ℕ), m ≤ n →
      (oraclePrefixComplexityNat A (planeGridCode z m) (planeGridCode z n) : ℝ) ≤
        2 * Real.logb 2 ((m : ℝ) + 1) + c := by
  obtain ⟨c₁, hc₁⟩ := oracle_condition_precision_finite_cost A
    (fun _ : Unit => fun z : BitString × ℕ => rationalCoarseGridCode 2 z.1 z.2)
    (fun _ => rationalCoarseGridCode_computable 2)
  obtain ⟨c₂, -, hc₂⟩ := oraclePrefixComplexityNat_self_bound A
  refine ⟨c₁ + c₂, fun z m n hmn => ?_⟩
  have h := hc₁ () (planeGridCode z m) (planeGridCode z n) m
  have hcode : rationalCoarseGridCode 2 (planeGridCode z n) m = planeGridCode z m := by
    unfold planeGridCode
    rw [rationalCoarseGridCode_vector, rationalDyadicGrid_realDyadicGrid z hmn]
  simp only [hcode] at h
  linarith only [h, hc₂ (planeGridCode z m)]

/-- The grid codes of a fixed point have linearly bounded complexity. -/
theorem oracle_planeGridCode_linear (A : Set ℕ) (z : PlanePoint) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℕ,
      (oracleComplexity A (planeGridCode z r) : ℝ) + 1 ≤ M * ((r : ℝ) + 2) := by
  obtain ⟨M, hM, hMb⟩ := oracle_paddedGrid_complexity_linear A z
  obtain ⟨c₁, hc₁⟩ := oracle_planeGridCode_coarsening A
  obtain ⟨c₂, hc₂⟩ := oracle_mutual_swap_quantitative A
  obtain ⟨cc, hcc⟩ := oracle_condition_compose_le A
  set s := dyadicGridShift 2
  refine ⟨M * ((s : ℝ) + 1) + 2 + |c₁| + (cc : ℝ), by positivity, fun r => ?_⟩
  have hfine := hMb r
  have hco := hc₁ z r (r + s) (Nat.le_add_right _ _)
  have hcomp : (oracleComplexity A (planeGridCode z r) : ℝ) ≤
      (oracleComplexity A (planeGridCode z (r + s)) : ℝ) +
        (oraclePrefixComplexityNat A (planeGridCode z r) (planeGridCode z (r + s)) : ℝ) +
        cc := by
    exact_mod_cast hcc [] (planeGridCode z (r + s)) (planeGridCode z r)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlog : Real.logb 2 ((r : ℝ) + 1) ≤ (r : ℝ) + 1 := by
    have hp : ((r : ℝ) + 1) ≤ (2 : ℝ) ^ (r + 1) := by
      have := Nat.lt_two_pow_self (n := r + 1)
      exact_mod_cast this.le
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hp
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
    push_cast at hl
    linarith
  change (oracleComplexity A (rationalEuclideanVectorCode 2
      (realDyadicGrid z (r + s))) : ℝ) + 1 ≤ M * ((r : ℝ) + 2) at hfine
  have hfine' : (oracleComplexity A (planeGridCode z (r + s)) : ℝ) + 1 ≤
      M * ((r : ℝ) + 2) := hfine
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hMs : M * ((r : ℝ) + 2) ≤ M * ((s : ℝ) + 1) * ((r : ℝ) + 2) := by
    have : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
    nlinarith
  have hc1 : c₁ ≤ |c₁| * ((r : ℝ) + 2) := by
    have := le_abs_self c₁
    have : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    nlinarith [abs_nonneg c₁]
  have hcc' : (cc : ℝ) ≤ (cc : ℝ) * ((r : ℝ) + 2) := by
    have : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) cc]
  nlinarith

/-- Logarithm of a linearly bounded complexity. -/
theorem logb_complexity_le_of_linear {K M : ℝ} (hM : 0 < M) (r : ℕ)
    (hK : 0 ≤ K) (h : K + 1 ≤ M * ((r : ℝ) + 2)) :
    Real.logb 2 (K + 1) ≤ windowLog r + Real.logb 2 M := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h
  rw [Real.logb_mul hM.ne' (by positivity)] at hl
  unfold windowLog
  linarith

/-! ### Independence of the target from the pin -/

/-- Retention of the target against an oracle computing the base oracle
and the pin makes the target independent of the pin at every precision:
`K^B_n(y) ≤ K^B_{n,n}(y | x) + O(log n)`. Csörnyei–Stull, C3. -/
theorem oracleRetention_conditional {B J : Set ℕ} {x y : PlanePoint}
    (hJ : charOracle (oracleJoin B (pointOracle x)) ≤ᵀ charOracle J)
    (h : OracleRetention B J y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius n) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y x n n : ℝ) +
          C * windowLog n + C := by
  obtain ⟨C, hC, R, hR⟩ := OracleRetention.mono_right hJ h
  obtain ⟨D, hD, hDb⟩ := conditional_direction_ge_join_precision B x y
  refine ⟨C + D, by positivity, R, fun n hn => ?_⟩
  have h₁ := hR n hn
  have h₂ := hDb n n le_rfl
  unfold windowLog
  linarith

/-! ### The two inequalities -/

private theorem windowLog_le_of_le_logb {m : ℕ} :
    Real.logb 2 ((m : ℝ) + 1) ≤ windowLog m := by
  unfold windowLog
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

/-- **First line-information inequality** (LI1). If the target is
independent of the pin at every large precision, then eventually, for
`m ≤ n`, `K_m(ℓ) ≤ K_m(ℓ | x) + K_{m,n}(ℓ | y) + O(log m + log n)`.
Csörnyei–Stull, Theorem 4.3, first display. -/
theorem lineInformation_first (B : Set ℕ) (x y ℓ : PlanePoint)
    (hind : ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius n) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y x n n : ℝ) +
          C * windowLog n + C) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      (precisionComplexityNat (euclideanPresentation 2) B ℓ (dyadicRadius m) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B ℓ x m m : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B ℓ y m n : ℝ) +
        C * (windowLog m + windowLog n) + C := by
  obtain ⟨Ci, hCi, R, hR⟩ := hind
  obtain ⟨cs, hcs⟩ := oracle_string_two_condition_information B
  obtain ⟨cg, hcg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv B 2
  obtain ⟨cm, hcm0, hcm⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) B
  obtain ⟨cc, hcc⟩ := oracle_planeGridCode_coarsening B
  obtain ⟨M, hM, hMb⟩ := oracle_planeGridCode_linear B ℓ
  refine ⟨20 + Ci + |cs| + 2 * |cg| + 4 * cm + |cc| + 2 * |Real.logb 2 M|, R, ?_⟩
  intro m n hRm hmn
  have hRn : R ≤ n := hRm.trans hmn
  have e7 := hcc x m n hmn
  have e8 := logb_complexity_le_of_linear hM m (Nat.cast_nonneg _) (hMb m)
  set L := planeGridCode ℓ m
  set X := planeGridCode x m
  set X' := planeGridCode x n
  set Y := planeGridCode y n
  have hs := hcs L X X' Y
  have e1 := (hcg ℓ m).1
  have e2 := (hcm ℓ y m n).2
  have e3 := (hcm ℓ x m m).2
  have e4 := (hcg y n).2
  have e5 := (hcm y x n n).1
  have e6 := hR n hRn
  simp only [max_eq_right hmn, max_self] at e2 e3 e5
  change (precisionComplexityNat _ B ℓ _ : ℝ) ≤ (oracleComplexity B L : ℝ) + _ + _ at e1
  change (oraclePrefixComplexityNat B L Y : ℝ) ≤ _ at e2
  change (oraclePrefixComplexityNat B L X : ℝ) ≤ _ at e3
  change (oracleComplexity B Y : ℝ) ≤ _ at e4
  change _ ≤ (oraclePrefixComplexityNat B Y X' : ℝ) + _ + _ at e5
  have hlm := windowLog_mono hmn
  have hl0 := windowLog_nonneg m
  have hl1 : Real.logb 2 ((m : ℝ) + 1) ≤ windowLog m := windowLog_le_of_le_logb
  have hwm : Real.logb 2 ((m : ℝ) + 2) = windowLog m := rfl
  have hwn : Real.logb 2 ((n : ℝ) + 2) = windowLog n := rfl
  rw [hwm] at e1 e3
  rw [hwn] at e2 e4 e5
  have hcm' : 0 ≤ cm := hcm0
  have k1 : cm * windowLog m ≤ cm * (windowLog m + windowLog n) := by nlinarith
  have k2 : cm * windowLog n ≤ cm * (windowLog m + windowLog n) := by nlinarith
  have k3 : Ci * windowLog n ≤ Ci * (windowLog m + windowLog n) := by nlinarith
  set W := windowLog m + windowLog n
  have hWdef : W = windowLog m + windowLog n := rfl
  have hW : 0 ≤ W := by rw [hWdef]; linarith
  have hbig : (8 + 3 * cm + Ci) * W ≤
      (20 + Ci + |cs| + 2 * |cg| + 4 * cm + |cc| + 2 * |Real.logb 2 M|) * W := by
    apply mul_le_mul_of_nonneg_right _ hW
    linarith [abs_nonneg cs, abs_nonneg cg, abs_nonneg cc, abs_nonneg (Real.logb 2 M)]
  have hY : (oracleComplexity B Y : ℝ) - (oraclePrefixComplexityNat B Y X' : ℝ) ≤
      4 * windowLog n + cg + Ci * windowLog n + Ci + cm * windowLog n + cm := by
    linarith only [e4, e5, e6]
  have hlogs : 2 * Real.logb 2 ((oracleComplexity B L : ℝ) + 1) ≤
      2 * windowLog m + 2 * |Real.logb 2 M| := by
    linarith only [e8, le_abs_self (Real.logb 2 M)]
  have hX : (oraclePrefixComplexityNat B X X' : ℝ) ≤ 2 * windowLog m + |cc| := by
    linarith only [e7, hl1, le_abs_self cc]
  linarith only [hs, e1, e2, e3, hY, hlogs, hX, hlm, hl0, k1, k2, k3, hbig, hWdef,
    le_abs_self cs, le_abs_self cg, hCi, hcm0]

/-- **Second line-information inequality** (LI2). If an oracle `J`
computing the base oracle retains the information of the target, then
eventually `K_n(ℓ) ≤ K_n(ℓ | y) + K^J_n(ℓ) + O(log n)`.
Csörnyei–Stull, Theorem 4.3, second display, and (15). -/
theorem lineInformation_second (B J : Set ℕ) (hBJ : charOracle B ≤ᵀ charOracle J)
    (y ℓ : PlanePoint) (hret : OracleRetention B J y) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (precisionComplexityNat (euclideanPresentation 2) B ℓ (dyadicRadius n) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B ℓ y n n : ℝ) +
        (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius n) : ℝ) +
        C * windowLog n + C := by
  obtain ⟨Cr, hCr, R, hR⟩ := hret
  obtain ⟨cs, hcs⟩ := oracle_string_extra_oracle_information B J hBJ
  obtain ⟨cg, hcg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv B 2
  obtain ⟨cJ, hcJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J 2
  obtain ⟨cm, hcm0, hcm⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) B
  obtain ⟨M, hM, hMb⟩ := oracle_planeGridCode_linear B ℓ
  refine ⟨20 + Cr + |cs| + 2 * |cg| + 2 * |cJ| + cm + 2 * |Real.logb 2 M|, R, ?_⟩
  intro n hn
  have e8 := logb_complexity_le_of_linear hM n (Nat.cast_nonneg _) (hMb n)
  set L := planeGridCode ℓ n
  set Y := planeGridCode y n
  have hs := hcs L Y
  have e1 := (hcg ℓ n).1
  have e2 := (hcm ℓ y n n).2
  have e3 := (hcJ ℓ n).2
  have e4 := (hcg y n).2
  have e5 := (hcJ y n).1
  have e6 := hR n hn
  simp only [max_self] at e2
  change (precisionComplexityNat _ B ℓ _ : ℝ) ≤ (oracleComplexity B L : ℝ) + _ + _ at e1
  change (oraclePrefixComplexityNat B L Y : ℝ) ≤ _ at e2
  change (oracleComplexity J L : ℝ) ≤ _ at e3
  change (oracleComplexity B Y : ℝ) ≤ _ at e4
  change (precisionComplexityNat _ J y _ : ℝ) ≤ (oracleComplexity J Y : ℝ) + _ + _ at e5
  have hwn : Real.logb 2 ((n : ℝ) + 2) = windowLog n := rfl
  rw [hwn] at e1 e2 e3 e4 e5 e6
  have hl0 := windowLog_nonneg n
  have hbig : (18 + cm + Cr) * windowLog n ≤
      (20 + Cr + |cs| + 2 * |cg| + 2 * |cJ| + cm + 2 * |Real.logb 2 M|) * windowLog n := by
    apply mul_le_mul_of_nonneg_right _ hl0
    linarith [abs_nonneg cs, abs_nonneg cg, abs_nonneg cJ, abs_nonneg (Real.logb 2 M)]
  linarith only [hs, e1, e2, e3, e4, e5, e6, e8, hl0, hbig,
    le_abs_self cs, le_abs_self cg, le_abs_self cJ, le_abs_self (Real.logb 2 M), hCr, hcm0]

end Kolmogorov.PointToSet
