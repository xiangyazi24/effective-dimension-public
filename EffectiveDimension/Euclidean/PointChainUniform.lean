/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Decoder for the words `[r, N, e₀, …, e_{d−1}]`: the rational vector with
coordinates `(e_j − N·2^r)/2^r`. -/
private def normGridWordDecoder (d : ℕ) (xs : List BitString) : BitString :=
  let r := decodeBits (xs.getD 0 [])
  let N := decodeBits (xs.getD 1 [])
  rationalEuclideanVectorCode d
    (fun j =>
      ((decodeBits (xs.getD (j.val + 2) []) : ℚ) - ((N * 2 ^ r : ℕ) : ℚ)) * ((2 : ℚ) ^ r)⁻¹)

private theorem normGridWordDecoder_computable (d : ℕ) :
    Computable (normGridWordDecoder d) := by
  have hread (k : ℕ) :
      Computable (fun xs : List BitString => decodeBits (xs.getD k [])) :=
    decodeBits_computable.comp
      ((Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const k)).to_comp
  have hshift : Computable (fun xs : List BitString =>
      ((decodeBits (xs.getD 1 []) * 2 ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp
      (Primrec.nat_mul.to_comp.comp (hread 1) (comp_pow.comp (hread 0)))
  have hinv : Computable (fun xs : List BitString => ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable_rational_dyadic_unit.comp (hread 0)
  have hcoord (j : Fin d) :
      Computable (fun xs : List BitString =>
        ((decodeBits (xs.getD (j.val + 2) []) : ℚ) -
          ((decodeBits (xs.getD 1 []) * 2 ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable₂_ratMul.comp
      (computable₂_ratSub.comp (computable_nat_to_rat.comp (hread (j.val + 2))) hshift) hinv
  exact (rationalEuclideanVectorCode_computable d).comp (computable_rational_coordinates _ hcoord)

private theorem pcu_logb_le_of_le {k : ℕ} {B : ℝ} (_hB : 1 ≤ B) (hk : (k : ℝ) + 1 ≤ B) :
    Real.logb 2 ((k : ℝ) + 1) ≤ Real.logb 2 B :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) hk

/-- The coarse dyadic-grid code of any point has oracle complexity
`O((r + 2)(log₂(‖y‖ + 2) + 1))`, with one constant for all points and
precisions. -/
theorem oracle_coarseGrid_complexity_linear_norm (A : Set ℕ) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (y : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) + 1 ≤
        M * (((r : ℝ) + 2) * (Real.logb 2 (‖y‖ + 2) + 1)) := by
  classical
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound A
  let F : List BitString →. BitString := fun xs => Part.some (normGridWordDecoder d xs)
  have hF : PartrecIn {charOracle A} F :=
    (normGridWordDecoder_computable d).computableIn.partrecIn
  obtain ⟨cTuple, hTuple⟩ := oracle_tuple_bounds_composition A (d + 2) F hF
  let M : ℝ := ((d : ℝ) + 2) * (6 + 2 * |cLog|) + (cTuple : ℝ) + 2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun y r => ?_⟩
  set Ly := Real.logb 2 (‖y‖ + 2) with hLy
  have hLy1 : 1 ≤ Ly := by
    rw [hLy, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp
  let N : ℕ := ⌈‖y‖⌉₊ + 1
  have hNy : ‖y‖ + 1 ≤ (N : ℝ) := by
    simp only [N]; push_cast; linarith [Nat.le_ceil ‖y‖]
  have hN2 : (N : ℝ) + 1 ≤ 2 * (‖y‖ + 2) := by
    simp only [N]; push_cast; linarith [Nat.ceil_lt_add_one (norm_nonneg y)]
  have hcoordle : ∀ j : Fin d, |y j| ≤ ‖y‖ := fun j => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  let e : Fin d → ℕ := fun j => (⌊y j * (2 : ℝ) ^ r⌋ + (N : ℤ) * 2 ^ r).toNat
  have hpow : (0 : ℝ) < 2 ^ r := by positivity
  have hnonneg (j : Fin d) : 0 ≤ ⌊y j * (2 : ℝ) ^ r⌋ + (N : ℤ) * 2 ^ r := by
    have h1 : -(‖y‖ * 2 ^ r) ≤ y j * 2 ^ r := by
      have := neg_abs_le (y j); nlinarith [hcoordle j]
    have h2 : (y j * 2 ^ r) - 1 < (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) := Int.sub_one_lt_floor _
    have h3 : (0 : ℝ) < ⌊y j * (2 : ℝ) ^ r⌋ + (N : ℝ) * 2 ^ r + 1 := by nlinarith
    have : (-1 : ℤ) < ⌊y j * (2 : ℝ) ^ r⌋ + (N : ℤ) * 2 ^ r := by
      have h4 : ((-1 : ℤ) : ℝ) < ((⌊y j * (2 : ℝ) ^ r⌋ + (N : ℤ) * 2 ^ r : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
    omega
  have heq (j : Fin d) : ((e j : ℕ) : ℤ) = ⌊y j * (2 : ℝ) ^ r⌋ + (N : ℤ) * 2 ^ r :=
    Int.toNat_of_nonneg (hnonneg j)
  have hebound (j : Fin d) : (e j : ℝ) + 1 ≤ 2 ^ (r + 1) * (N + 1) := by
    have h1 : (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) ≤ y j * 2 ^ r := Int.floor_le _
    have h2 : y j * 2 ^ r ≤ ‖y‖ * 2 ^ r := by
      have := le_abs_self (y j); nlinarith [hcoordle j]
    have hc : ((e j : ℕ) : ℝ) = (⌊y j * (2 : ℝ) ^ r⌋ : ℝ) + (N : ℝ) * 2 ^ r := by
      exact_mod_cast heq j
    rw [hc, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  let xs : List BitString := natBits r :: natBits N :: List.ofFn (fun j : Fin d => natBits (e j))
  have hread0 : decodeBits (xs.getD 0 []) = r := by simp [xs, natBits, decodeBits_natBits]
  have hread1 : decodeBits (xs.getD 1 []) = N := by simp [xs, natBits, decodeBits_natBits]
  have hread (j : Fin d) : decodeBits (xs.getD (j.val + 2) []) = e j := by
    dsimp only [xs]
    rw [List.getD_cons_succ, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [j.isLt, natBits, decodeBits_natBits]
  have hout : normGridWordDecoder d xs = rationalEuclideanVectorCode d (realDyadicGrid y r) := by
    unfold normGridWordDecoder
    dsimp only
    congr 1
    funext j
    rw [hread0, hread1, hread j]
    have hcast : (e j : ℚ) = (⌊y j * (2 : ℝ) ^ r⌋ : ℚ) + (N : ℚ) * (2 : ℚ) ^ r := by
      exact_mod_cast heq j
    change ((e j : ℚ) - ((N * 2 ^ r : ℕ) : ℚ)) * ((2 : ℚ) ^ r)⁻¹ =
      (⌊y j * (2 : ℝ) ^ r⌋ : ℚ) / (2 : ℚ) ^ r
    rw [hcast]
    push_cast
    ring
  have hlen : xs.length = d + 2 := by simp [xs]
  have hmem : rationalEuclideanVectorCode d (realDyadicGrid y r) ∈ F xs := by simp [F, hout]
  have htuple := hTuple xs _ hlen hmem
  have htupleR : (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) ≤
      ((xs.map (oracleComplexity A)).sum : ℝ) + (cTuple : ℝ) := by exact_mod_cast htuple
  have hsum : ((xs.map (oracleComplexity A)).sum : ℝ) =
      (oracleNatComplexity A r : ℝ) + oracleNatComplexity A N +
        ∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ) := by
    simp [xs, oracleNatComplexity, List.map_ofFn, List.sum_ofFn]; ring
  -- each word costs at most 2((r+2) + 2 Ly) + |cLog|
  set W : ℝ := 2 * (((r : ℝ) + 2) + 2 * Ly) + |cLog| with hW
  have hlogpow : Real.logb 2 ((2 : ℝ) ^ (r + 1) * (N + 1)) ≤ ((r : ℝ) + 2) + 2 * Ly := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    have h1 : Real.logb 2 ((N : ℝ) + 1) ≤ Real.logb 2 (2 * (‖y‖ + 2)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hN2
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
    push_cast
    linarith
  have hword (k : ℕ) (hk : (k : ℝ) + 1 ≤ 2 ^ (r + 1) * (N + 1)) :
      (oracleNatComplexity A k : ℝ) ≤ W := by
    have h := hLog k
    have hB : (1 : ℝ) ≤ 2 ^ (r + 1) * (N + 1) := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk
    have := pcu_logb_le_of_le hB hk
    rw [hW]; linarith [le_abs_self cLog]
  have hr1 : (r : ℝ) + 1 ≤ 2 ^ (r + 1) * (N + 1) := by
    have h := Nat.lt_two_pow_self (n := r + 1)
    have h' : ((r + 1 : ℕ) : ℝ) < ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hN1 : (N : ℝ) + 1 ≤ 2 ^ (r + 1) * (N + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsumBound : (∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ)) ≤ (d : ℝ) * W := by
    calc (∑ j : Fin d, (oracleNatComplexity A (e j) : ℝ)) ≤ ∑ _j : Fin d, W :=
          Finset.sum_le_sum (fun j _ => hword (e j) (hebound j))
      _ = (d : ℝ) * W := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvalue : (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicGrid y r)) : ℝ) ≤
      ((d : ℝ) + 2) * W + cTuple := by
    rw [hsum] at htupleR
    linarith [hword r hr1, hword N hN1]
  -- compare with the product form
  have hr2 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hprod : ((r : ℝ) + 2) + 2 * Ly ≤ 2 * (((r : ℝ) + 2) * (Ly + 1)) := by nlinarith
  have hprod1 : (1 : ℝ) ≤ ((r : ℝ) + 2) * (Ly + 1) := by nlinarith
  set P := ((r : ℝ) + 2) * (Ly + 1)
  have hWP : W ≤ (4 + |cLog|) * P := by rw [hW]; nlinarith [abs_nonneg cLog]
  have hd : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hWP hd
  have h2 : (cTuple : ℝ) + 1 ≤ ((cTuple : ℝ) + 2) * P := by nlinarith [Nat.cast_nonneg (α := ℝ) cTuple]
  have hP0 : (0 : ℝ) ≤ P := le_trans zero_le_one hprod1
  have hmono : ((d : ℝ) + 2) * ((4 + |cLog|) * P) ≤ ((d : ℝ) + 2) * (6 + 2 * |cLog|) * P := by
    have hc : (4 + |cLog|) * P ≤ (6 + 2 * |cLog|) * P :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg cLog]) hP0
    have := mul_le_mul_of_nonneg_left hc hd
    linarith only [this]
  have hMP : M * P = ((d : ℝ) + 2) * (6 + 2 * |cLog|) * P + ((cTuple : ℝ) + 2) * P := by
    dsimp [M]; ring
  rw [hMP]
  linarith only [hvalue, h1, h2, hmono]

private theorem pcu_logb_prec_le (r : ℕ) : Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have h := Nat.lt_two_pow_self (n := r + 2)
  have h' : ((r + 2 : ℕ) : ℝ) < ((2 ^ (r + 2) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  calc Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h'.le
    _ = (r : ℝ) + 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring

private theorem pcu_logb_prec_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

private theorem pcu_logNorm_ge_one {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    1 ≤ Real.logb 2 (‖y‖ + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp

/-- `log₂` of the product bound splits into the three printed error terms. -/
private theorem pcu_logb_product (M : ℝ) (hM : 0 < M) (r : ℕ) (Ly : ℝ) (hLy : 0 ≤ Ly) :
    Real.logb 2 (M * (((r : ℝ) + 2) * (Ly + 1))) =
      Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2) + Real.logb 2 (Ly + 1) := by
  rw [Real.logb_mul hM.ne' (by positivity), Real.logb_mul (by positivity) (by positivity)]
  ring

/-- **Lutz–Stull Lemma A.1(i), uniform form.** The point chain rule
`K_r(x,y) = K_r(y) + K_r(x | y) + O(log r) + O(log log ‖y‖)` with one constant
for all points `x`, `y` and all precisions `r`. -/
theorem euclideanPointChain_uniform (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          18 * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖y‖ + 2) + 1) + c) ∧
      ((precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          18 * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖y‖ + 2) + 1) + c) := by
  obtain ⟨cCh, hCh⟩ := euclideanPointChain_with_conditionCode m n hm hn A
  obtain ⟨M, hM, hGrid⟩ := oracle_coarseGrid_complexity_linear_norm A n
  refine ⟨cCh + 2 * |Real.logb 2 M|, fun x y r => ?_⟩
  obtain ⟨h1, h2⟩ := hCh x y r
  set Ly := Real.logb 2 (‖y‖ + 2)
  have hLy : 1 ≤ Ly := pcu_logNorm_ge_one y
  have hLL : 0 ≤ Real.logb 2 (Ly + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hL := pcu_logb_prec_nonneg r
  have hKlog : Real.logb 2
      ((oracleComplexity A (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1) ≤
      Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2) + Real.logb 2 (Ly + 1) := by
    rw [← pcu_logb_product M hM r Ly (by linarith)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (hGrid y r)
  have hab := le_abs_self (Real.logb 2 M)
  have habs := abs_nonneg (Real.logb 2 M)
  constructor
  · linarith only [h1, hLL, hL, habs]
  · linarith only [h2, hKlog, hab]

/-- Coarse grid codes with advice: `K^A(⟨p⟩_r | σ) + 1 = O((r+2)(log₂(‖p‖+2)+1))`,
with one constant for all points, advice strings and precisions. -/
theorem advisedGridCode_complexity_linear_norm (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : EuclideanSpace ℝ (Fin n)) (σ : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ : ℝ) +
          1 ≤ M * (((r : ℝ) + 2) * (Real.logb 2 (‖p‖ + 2) + 1)) := by
  obtain ⟨Mg, hMg, hGrid⟩ := oracle_coarseGrid_complexity_linear_norm A n
  obtain ⟨cIgnore, hIgnore⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n A
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cY, hY⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A n
  let K : ℝ := (cIgnore : ℝ) + 2 * |cG| + 4 + |cY|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Mg + K, by linarith, fun p σ r => ?_⟩
  set V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  set L := Real.logb 2 ((r : ℝ) + 2)
  set Lp := Real.logb 2 (‖p‖ + 2)
  have hLp : 1 ≤ Lp := pcu_logNorm_ge_one p
  have hL0 : 0 ≤ L := pcu_logb_prec_nonneg r
  have hLr : L ≤ (r : ℝ) + 2 := pcu_logb_prec_le r
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hA : (oraclePrefixComplexityNat A V σ : ℝ) ≤
      (advisedPrecisionComplexityNat n A p r σ : ℝ) + cG * L + cG := (hG σ p r).2
  have hB : (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A p (dyadicRadius r) : ℝ) +
        (cIgnore : ℝ) := by exact_mod_cast hIgnore σ p r
  have hC := (hY p r).1
  have hD := hGrid p r
  have hcG : cG * L + cG ≤ |cG| * L + |cG| :=
    add_le_add (mul_le_mul_of_nonneg_right (le_abs_self cG) hL0) (le_abs_self cG)
  have hsum : (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
      Mg * (((r : ℝ) + 2) * (Lp + 1)) + K * ((r : ℝ) + 2) := by
    have h4 : (|cG| + 4) * L ≤ (|cG| + 4) * ((r : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hLr (by positivity)
    have h5 : (cIgnore : ℝ) + |cG| + |cY| ≤
        ((cIgnore : ℝ) + |cG| + |cY|) * ((r : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hr1
        (show (0 : ℝ) ≤ (cIgnore : ℝ) + |cG| + |cY| by positivity)
      linarith only [this]
    have hcy := le_abs_self cY
    dsimp only [K]
    linarith only [hA, hB, hC, hD, hcG, h4, h5, hcy]
  have hrP : ((r : ℝ) + 2) ≤ ((r : ℝ) + 2) * (Lp + 1) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Lp + 1 by linarith)
      (show (0 : ℝ) ≤ (r : ℝ) + 2 by linarith)
    linarith only [this]
  have hKP := mul_le_mul_of_nonneg_left hrP hK
  have hexp : (Mg + K) * (((r : ℝ) + 2) * (Lp + 1)) =
      Mg * (((r : ℝ) + 2) * (Lp + 1)) + K * (((r : ℝ) + 2) * (Lp + 1)) := by ring
  rw [hexp]
  linarith only [hsum, hKP]

/-- **Lutz–Stull Lemma A.1(ii), uniform form** (relative to any advice
string `σ`): `K_{r,s}(z | z) + K_s(z) = K_r(z) + O(log r) + O(log log ‖z‖)`
for `s ≤ r`, with one constant for all points, advice strings and precisions. -/
theorem advisedSelfChain_uniform (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : BitString) (r s : ℕ), s ≤ r →
      ((advisedPrecisionComplexityNat n A z r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat n n hn hn A z z r s σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖z‖ + 2) + 1) + c) ∧
      ((advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖z‖ + 2) + 1) + c) := by
  obtain ⟨c₁, h₁⟩ := advisedPrecisionComplexity_le_coarse_add_conditional n hn A
  obtain ⟨c₂, h₂⟩ := advisedCoarse_add_conditional_le_precisionComplexity_of_gridBound n hn A
  obtain ⟨M, hM, hGrid⟩ := advisedGridCode_complexity_linear_norm n hn A
  refine ⟨|c₁| + |c₂| + 2 + 2 * |Real.logb 2 M|, fun z σ r s hsr => ?_⟩
  set Lz := Real.logb 2 (‖z‖ + 2)
  have hLz : 1 ≤ Lz := pcu_logNorm_ge_one z
  have hLL : 0 ≤ Real.logb 2 (Lz + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hL := pcu_logb_prec_nonneg r
  set L := Real.logb 2 ((r : ℝ) + 2)
  have hs : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hBnd : (oraclePrefixComplexityNat A
      (rationalEuclideanVectorCode n (realDyadicGrid z s)) σ : ℝ) + 1 ≤
      M * (((r : ℝ) + 2) * (Lz + 1)) := by
    refine (hGrid z σ s).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hRev := h₂ z σ r s hsr _ hBnd
  rw [pcu_logb_product M hM r Lz (by linarith)] at hRev
  have hFwd := h₁ σ z r s hsr
  have hc1 : c₁ * L ≤ |c₁| * L := mul_le_mul_of_nonneg_right (le_abs_self c₁) hL
  have hc2 : c₂ * L ≤ |c₂| * L := mul_le_mul_of_nonneg_right (le_abs_self c₂) hL
  have hcc : (|c₁| + |c₂| + 2) * L ≤ (|c₁| + |c₂| + 2 + 2 * |Real.logb 2 M|) * L :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.logb 2 M)]) hL
  have ha1 := le_abs_self c₁
  have ha2 := le_abs_self c₂
  have hab := le_abs_self (Real.logb 2 M)
  have habs := abs_nonneg (Real.logb 2 M)
  have hb1 := abs_nonneg c₁
  have hb2 := abs_nonneg c₂
  have hL1 : |c₁| * L ≤ (|c₁| + |c₂| + 2) * L := by
    have := mul_le_mul_of_nonneg_right (show |c₁| ≤ |c₁| + |c₂| + 2 by linarith) hL
    linarith only [this]
  have hL2 : |c₂| * L + 2 * L ≤ (|c₁| + |c₂| + 2) * L := by
    have := mul_le_mul_of_nonneg_right (show |c₂| + 2 ≤ |c₁| + |c₂| + 2 by linarith) hL
    linarith only [this]
  constructor
  · linarith only [hFwd, hc1, hL1, hcc, hLL, ha1, hb2, habs]
  · linarith only [hRev, hc2, hL2, hcc, ha2, hb1, hab]

end Kolmogorov.PointToSet
