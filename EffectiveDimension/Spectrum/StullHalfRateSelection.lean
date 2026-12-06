/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionSelectedScales
import EffectiveDimension.Spectrum.StullReferenceMachine
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Euclidean.PointChainUniform
import EffectiveDimension.Line.ConditionalOracleScale

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology ENNReal Computability BigOperators

noncomputable section

private def halfRate : ℕ → ℚ := fun _ => 1 / 2

private def halfLog (r : ℕ) : ℝ :=
  Real.logb 2 ((r : ℝ) + 2)

private theorem halfLog_nonneg (r : ℕ) : 0 ≤ halfLog r := by
  unfold halfLog
  exact Real.logb_nonneg (by norm_num) (by
    have := Nat.cast_nonneg (α := ℝ) r
    linarith)

private theorem halfLog_mono {s r : ℕ} (hsr : s ≤ r) :
    halfLog s ≤ halfLog r := by
  unfold halfLog
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast Nat.add_le_add_right hsr 2

private theorem halfRate_cut_twice (h : ℕ → ℕ) (j : ℕ)
    (he : 2 ∣ h j) :
    2 * highDimensionIndexedCut halfRate h j = h j := by
  obtain ⟨k, hk⟩ := he
  unfold highDimensionIndexedCut halfRate
  rw [hk]
  have heq : (((1 / 2 : ℚ) : ℝ) * ((2 * k : ℕ) : ℝ)) = (k : ℝ) := by
    push_cast
    ring
  rw [heq, Nat.floor_natCast]

private theorem halfRate_nat_lt_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := by positivity
      omega

private theorem halfRate_double_lt_pow (n : ℕ) (hn : 4 ≤ n) :
    2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      omega

private theorem halfRate_cube_le_pow (n : ℕ) (hn : 16 ≤ n) :
    n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h₁ : 4 * n ^ 2 ≤ n ^ 3 := by
        calc
          4 * n ^ 2 ≤ n * n ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          _ = n ^ 3 := by ring
      have h₂ : 4 * n ≤ n ^ 2 := by
        calc
          4 * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
          _ = n ^ 2 := by ring
      have h₃ : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        nlinarith only [h₁, h₂, hn]
      rw [pow_succ]
      calc
        (n + 1) ^ 3 ≤ 2 * n ^ 3 := h₃
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ n * 2 := by ring

private theorem halfRate_tower_error (h : ℕ → ℕ)
    (hh0 : h 0 = 2) (hh : ∀ j, h (j + 1) = 2 ^ h j)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ j, J ≤ j →
      D * (halfLog (h j) + 1) < (h j : ℝ) / (j : ℝ) := by
  have hindex : ∀ i, i + 2 ≤ h i := by
    intro i
    induction i with
    | zero => simp [hh0]
    | succ i ih =>
        rw [hh]
        have := halfRate_nat_lt_pow (h i)
        omega
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D)
  refine ⟨max 17 N, by omega, ?_⟩
  intro j hj
  have hjpos : 0 < j := by omega
  let p := h (j - 1)
  have hp : j + 1 ≤ p := by
    have hh' := hindex (j - 1)
    dsimp only [p]
    omega
  have hp16 : 16 ≤ p := by omega
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
  have hH : h j = 2 ^ p := by
    simpa only [p, hstep] using hh (j - 1)
  have hcube : (p : ℝ) ^ 3 ≤ (h j : ℝ) := by
    rw [hH]
    exact_mod_cast halfRate_cube_le_pow p hp16
  have hlog : halfLog (h j) ≤ (p : ℝ) + 1 := by
    unfold halfLog
    have hp2 : 2 ≤ (2 : ℕ) ^ p := by
      have := halfRate_nat_lt_pow p
      omega
    have hpow : (h j : ℝ) + 2 ≤ (2 : ℝ) ^ (p + 1) := by
      have hp2R : (2 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hp2
      simp only [hH, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      linarith only [hp2R]
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (p + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      _ = (p : ℝ) + 1 := by rw [Real.logb_pow]; norm_num
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hjR : (j : ℝ) ≤ p := by exact_mod_cast (show j ≤ p by omega)
  have hpD : 2 * D < (p : ℝ) :=
    hN.trans_le (by exact_mod_cast (show N ≤ p by omega))
  have hE : D * (halfLog (h j) + 1) ≤ 2 * D * (p : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left
      (show halfLog (h j) + 1 ≤ 2 * (p : ℝ) by linarith) hD
    linarith only [hm]
  apply (lt_div_iff₀ (Nat.cast_pos.mpr hjpos)).mpr
  calc
    D * (halfLog (h j) + 1) * (j : ℝ) ≤
        (2 * D * (p : ℝ)) * (j : ℝ) :=
      mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg j)
    _ ≤ (2 * D * (p : ℝ)) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hjR (by positivity)
    _ < (p : ℝ) ^ 3 := by
      have hm := mul_lt_mul_of_pos_right hpD
        (show 0 < (p : ℝ) ^ 2 by positivity)
      nlinarith only [hm]
    _ ≤ (h j : ℝ) := hcube

-- The logarithm in the string chain depends on the fixed parameter
-- point, not on the possibly varying observed abscissa.
private theorem halfRate_grid_log (p : PlanePoint) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S H : ℕ, S ≤ H →
      Real.logb 2 ((oracleComplexity ∅
        (rationalEuclideanVectorCode 2 (realDyadicGrid p S)) : ℝ) + 1) ≤
        halfLog H + B := by
  obtain ⟨M, hM, hLin⟩ := oracle_coarseGrid_complexity_linear_norm ∅ 2
  let T := M * (Real.logb 2 (‖p‖ + 2) + 1)
  have hT : 0 < T := by
    have hL : 0 ≤ Real.logb 2 (‖p‖ + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith only [norm_nonneg p])
    dsimp only [T]
    positivity
  refine ⟨|Real.logb 2 T|, abs_nonneg _, ?_⟩
  intro S H hSH
  have h₁ : (oracleComplexity ∅
      (rationalEuclideanVectorCode 2 (realDyadicGrid p S)) : ℝ) + 1 ≤
      T * ((S : ℝ) + 2) := by
    calc
      _ ≤ M * (((S : ℝ) + 2) * (Real.logb 2 (‖p‖ + 2) + 1)) := hLin p S
      _ = _ := by dsimp only [T]; ring
  have h₂ : T * ((S : ℝ) + 2) ≤ T * ((H : ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_left _ hT.le
    exact_mod_cast Nat.add_le_add_right hSH 2
  calc
    _ ≤ Real.logb 2 (T * ((H : ℝ) + 2)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (h₁.trans h₂)
    _ = Real.logb 2 T + halfLog H := by
      unfold halfLog
      rw [Real.logb_mul hT.ne' (by positivity)]
    _ ≤ halfLog H + |Real.logb 2 T| := by
      linarith only [le_abs_self (Real.logb 2 T)]

-- Cast only an abstract natural inequality. In particular, cast
-- normalization does not have to inspect the prefix-machine definitions.
private theorem halfRate_nat_add_le_real (u v c : ℕ) (h : u ≤ v + c) :
    (u : ℝ) ≤ (v : ℝ) + (c : ℝ) := by
  exact_mod_cast h

private def halfRate_pair_swap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem halfRate_pair_swap_computable :
    Computable halfRate_pair_swap := by
  have hArgs : Computable (fun s : BitString => (decodeSecond s, decodeFirst s)) :=
    decodeSecond_computable.pair decodeFirst_computable
  have hCode := pairCode_computable.comp hArgs
  exact hCode.of_eq (fun _ => rfl)

private theorem halfRate_pair_swap_pair (u v : BitString) :
    halfRate_pair_swap (pairCode u v) = pairCode v u := by
  simp only [halfRate_pair_swap, decodeFirst_pairCode, decodeSecond_pairCode]

private theorem halfRate_pair_swap_cost :
    ∃ c : ℕ, ∀ V Y : BitString,
      oracleComplexity ∅ (pairCode V Y) ≤
        oracleComplexity ∅ (pairCode Y V) + c := by
  obtain ⟨c, hc⟩ := oracle_output_map_le ∅
    halfRate_pair_swap halfRate_pair_swap_computable
  refine ⟨c, ?_⟩
  intro V Y
  have h := hc (pairCode Y V) []
  rw [halfRate_pair_swap_pair] at h
  change oraclePrefixComplexityNat ∅ (pairCode V Y) [] ≤
    oraclePrefixComplexityNat ∅ (pairCode Y V) [] + c
  exact h

-- Keep the arithmetic on real variables, rather than asking a tactic
-- to normalize or compare expressions containing prefix complexities.
private theorem halfRate_string_exchange_arithmetic
    (v x y u t p q l c d e : ℝ)
    (hx : x ≤ t + d) (hp : p ≤ q + e)
    (hl : v + t ≤ p + l + c) (hu : q ≤ y + u + c) :
    v + x ≤ y + u + l + (2 * |c| + d + e) := by
  linarith only [hx, hp, hl, hu, le_abs_self c]

-- Exchange the two joint-code orders and project the fine output.
private theorem halfRate_string_exchange (f : BitString → BitString)
    (hf : Computable f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ V Y : BitString,
      (oracleComplexity ∅ V : ℝ) + (oraclePrefixComplexityNat ∅ (f Y) V : ℝ) ≤
        (oracleComplexity ∅ Y : ℝ) + (oraclePrefixComplexityNat ∅ V Y : ℝ) +
        2 * Real.logb 2 ((oracleComplexity ∅ V : ℝ) + 1) + c := by
  obtain ⟨cCh, hCh⟩ := oracle_string_chain_quantitative ∅
  obtain ⟨cPr, hPr⟩ := oracle_output_map_le ∅ f hf
  obtain ⟨cSw, hSw⟩ := halfRate_pair_swap_cost
  refine ⟨2 * |cCh| + (cPr : ℝ) + (cSw : ℝ), by positivity, ?_⟩
  intro V Y
  have hp := halfRate_nat_add_le_real
    (oraclePrefixComplexityNat ∅ (f Y) V)
    (oraclePrefixComplexityNat ∅ Y V) cPr (hPr Y V)
  have hs := halfRate_nat_add_le_real
    (oracleComplexity ∅ (pairCode V Y))
    (oracleComplexity ∅ (pairCode Y V)) cSw (hSw V Y)
  have hl := (hCh V Y).2
  have hu := (hCh Y V).1
  exact halfRate_string_exchange_arithmetic
    (oracleComplexity ∅ V : ℝ)
    (oraclePrefixComplexityNat ∅ (f Y) V : ℝ)
    (oracleComplexity ∅ Y : ℝ)
    (oraclePrefixComplexityNat ∅ V Y : ℝ)
    (oraclePrefixComplexityNat ∅ Y V : ℝ)
    (oracleComplexity ∅ (pairCode V Y) : ℝ)
    (oracleComplexity ∅ (pairCode Y V) : ℝ)
    (2 * Real.logb 2 ((oracleComplexity ∅ V : ℝ) + 1))
    cCh (cPr : ℝ) (cSw : ℝ) hp hs hl hu

private theorem halfRate_abscissa_arithmetic
    {I I' K X N L cX cN cO : ℝ}
    (h₁ : I ≤ I') (h₂ : I' ≤ K + N + cO)
    (h₃ : K ≤ X + cX * L + cX)
    (h₄ : N ≤ 2 * L + cN)
    (hL : 0 ≤ L) (hO : 0 ≤ cO) :
    I ≤ X + (2 + cX + |cN| + cO) * (L + 1) := by
  have hE := mul_nonneg (add_nonneg (abs_nonneg cN) hO) hL
  nlinarith only [h₁, h₂, h₃, h₄, hE, le_abs_self cN]

-- The point oracle supplies the coarse parameter condition, with the
-- natural precision explicitly charged. The output grid stays fine.
private theorem halfRate_abscissa_information (a b : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : ℝ) (S H : ℕ), S ≤ H →
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x) (dyadicRadius S) : ℝ) ≤
      (oraclePrefixComplexityNat ∅
        (rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne x) H))
        (rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) S)) : ℝ) +
        c * (halfLog H + 1) := by
  let p := lineParameters a b
  obtain ⟨cX, hcX, hX⟩ := conditionalGrid_mixed_equiv 1 2 (by decide) (by decide) ∅
  obtain ⟨cO, hcO, hO⟩ :=
    precisionComplexityNat_pointOracle_le_conditional_add_scale
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨cN, hN⟩ := oracleNatComplexity_log_bound ∅
  refine ⟨2 + cX + |cN| + cO, by positivity, ?_⟩
  intro x S H hSH
  have hScale : (precisionComplexityNat (euclideanPresentation 1)
      (lineParameterOracle ∅ a b) (euclideanOne x) (dyadicRadius S) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x) (dyadicRadius H) : ℝ) := by
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 1
      (lineParameterOracle ∅ a b) (euclideanOne x) S H hSH
  have hOracle := hO (euclideanOne x) H S
  have hCondition := (hX (euclideanOne x) p H S).1
  simp only [max_eq_left hSH] at hCondition
  have hLogN : Real.logb 2 ((S : ℝ) + 1) ≤ halfLog H := by
    unfold halfLog
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have hs : (S : ℝ) ≤ H := by exact_mod_cast hSH
    linarith only [hs]
  have hNatural : (oracleNatComplexity ∅ S : ℝ) ≤ 2 * halfLog H + cN := by
    linarith only [hN S, hLogN]
  exact halfRate_abscissa_arithmetic hScale hOracle hCondition hNatural
    (halfLog_nonneg H) hcO

private theorem halfRate_grid_cost_arithmetic {K G L L' c : ℝ}
    (h : K ≤ G + 4 * L' + c) (hLL : L' ≤ L) (hL : 0 ≤ L) :
    K ≤ G + (4 + |c|) * (L + 1) := by
  have hCL := mul_nonneg (abs_nonneg c) hL
  nlinarith only [h, hLL, hCL, le_abs_self c]

private theorem halfRate_exchange_arithmetic
    {V X Y W K L B c : ℝ}
    (h : V + X ≤ Y + W + 2 * K + c)
    (hK : K ≤ L + B) (hL : 0 ≤ L) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    V + X ≤ Y + W + (2 + 2 * B + c) * (L + 1) := by
  have hBL := mul_nonneg (show 0 ≤ 2 * B + c by positivity) hL
  nlinarith only [h, hK, hBL]

private theorem halfRate_mix_arithmetic
    {P I O R V X Y W L G A B F : ℝ}
    (hP : P ≤ V + G * (L + 1))
    (hI : I ≤ X + A * (L + 1))
    (hO : Y ≤ O + G * (L + 1))
    (hR : W ≤ R + B * L + B)
    (hE : V + X ≤ Y + W + F * (L + 1)) :
    P + I ≤ O + R + (2 * G + A + B + F) * (L + 1) := by
  nlinarith only [hP, hI, hO, hR, hE]

-- The full fine observation grid is used in the exchange, while its
-- abscissa projection supplies the oracle-relative information.
private theorem halfRate_mixed_information (a b : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ) (S H : ℕ), S ≤ H →
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius S) : ℝ) +
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x) (dyadicRadius S) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius H) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x) S H : ℝ) +
      D * (halfLog H + 1) := by
  obtain ⟨cG, hG⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv ∅ 2
  obtain ⟨cP, hcP, hP⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) ∅
  obtain ⟨cA, hcA, hA⟩ := halfRate_abscissa_information a b
  obtain ⟨B, hB, hLog⟩ := halfRate_grid_log (lineParameters a b)
  let f : BitString → BitString := fun s => decodeFirst (rationalEuclideanSplitCode 1 1 s)
  obtain ⟨cF, hcF, hF⟩ := halfRate_string_exchange f
    (decodeFirst_computable.comp (rationalEuclideanSplitCode_computable 1 1))
  let G : ℝ := 4 + |cG|
  let F : ℝ := 2 + 2 * B + cF
  refine ⟨2 * G + cA + cP + F, by dsimp only [G, F]; positivity, ?_⟩
  intro x S H hSH
  let X := rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne x) H)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) S)
  let Y := rationalEuclideanVectorCode 2 (realDyadicGrid (linePoint a b x) H)
  have hL := halfLog_nonneg H
  have hLS := halfLog_mono hSH
  have hsplit : f Y = X := by
    dsimp only [f, Y, X]
    change decodeFirst (rationalEuclideanSplitCode 1 1
      (rationalEuclideanVectorCode 2 (realDyadicGrid
        (euclideanAppend (euclideanOne x) (euclideanOne (a * x + b))) H))) = _
    rw [realDyadicGrid_append, rationalEuclideanSplitCode_vector, decodeFirst_pairCode]
  have hEx := hF V Y
  rw [hsplit] at hEx
  have hExchange :
      (oracleComplexity ∅ V : ℝ) + (oraclePrefixComplexityNat ∅ X V : ℝ) ≤
        (oracleComplexity ∅ Y : ℝ) + (oraclePrefixComplexityNat ∅ V Y : ℝ) +
        F * (halfLog H + 1) :=
    halfRate_exchange_arithmetic hEx (hLog S H hSH) hL hB hcF
  have hParameter :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius S) : ℝ) ≤
        (oracleComplexity ∅ V : ℝ) + G * (halfLog H + 1) :=
    halfRate_grid_cost_arithmetic (hG (lineParameters a b) S).1 hLS hL
  have hObservation :
      (oracleComplexity ∅ Y : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius H) : ℝ) + G * (halfLog H + 1) :=
    halfRate_grid_cost_arithmetic (hG (linePoint a b x) H).2 le_rfl hL
  have hRecovery := (hP (lineParameters a b) (linePoint a b x) S H).2
  simp only [max_eq_right hSH] at hRecovery
  exact halfRate_mix_arithmetic hParameter (hA x S H hSH)
    hObservation hRecovery hExchange

-- Keep the final linear arithmetic independent of the representations
-- of the complexity quantities. The reference constant is nonnegative,
-- so it can also be included in the logarithmic coefficient.
private theorem halfRate_endpoint_arithmetic
    {q H P I O R U C cInfo cRec cMix F E L Lq : ℝ}
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hq : 2 * q = H)
    (hLog : C * Lq ≤ C * L)
    (hParam : 2 * q - C * (Lq + 1) ≤ U)
    (hRef : U ≤ P + F)
    (hInfo : q - cInfo * L - cInfo ≤ I)
    (hRec : R ≤ cRec * L + cRec)
    (hMix : P + I ≤ O + R + cMix * (L + 1))
    (hE : C + cInfo + cRec + cMix + F ≤ E) :
    (3 / 2 : ℝ) * H - E * (L + 1) ≤ O := by
  have hFL := mul_nonneg hF hL
  have hEL := mul_le_mul_of_nonneg_right hE hL
  nlinarith only [hLog, hParam, hRef, hInfo, hRec, hMix, hE, hEL, hFL, hq]

/-- Stull (2022), arXiv:2102.00134v3, Lemma 15, at the right
endpoint for the exact half-rate tower and logarithmically deficient
dimension-two parameters. A single canonical stream has a selected
continuation at every sufficiently late stage, uniformly over all
extensions of its completed prefix. No all-copy lower guard is asserted. -/
theorem stull2102_halfRate_endpoint_selection
    (a b : ℝ) (ha : 16 < a)
    (h : ℕ → ℕ) (hh0 : h 0 = 2)
    (hh : ∀ j, h (j + 1) = 2 ^ h j)
    (C : ℝ) (hC : 0 ≤ C)
    (hParam : ∀ r : ℕ,
      2 * (r : ℝ) - C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
        (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ))
    (y : ℝ) (hy : 0 ≤ y ∧ y < 1)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b)
      (euclideanOne y))
    (hZero : ∀ i < 4, signedBinaryBit y i = false) :
    ∃ (J : ℕ) (n : ℕ → ℕ) (w : ℕ → Bool),
      2 ≤ J ∧
      IsIndexedReciprocalBlockStream (1/a) (fun _ => (1/2 : ℚ))
        h n (signedBinaryBit y) w ∧
      HasCanonicalBinaryExpansion w ∧
      (∀ j, 0 < j → j < J → n j = 0) ∧
      ∀ j, J ≤ j → ∀ x : ℝ, 0 ≤ x → x < 1 →
        (∀ i < h j, signedBinaryBit x i = w i) →
        |(stullReferencePrecisionNat 2 ∅ (linePoint a b x) (h j) : ℝ) -
          (3/2 : ℝ) * (h j : ℝ)| < (h j : ℝ) / (j : ℝ) := by
  classical
  let β : ℝ := 1 / a
  have hβ : 0 < β ∧ β < 1 / 8 := by
    have ha0 : 0 < a := by linarith
    constructor
    · exact div_pos (by norm_num) ha0
    · change 1 / a < (1 / 8 : ℝ)
      apply (div_lt_iff₀ ha0).mpr
      linarith
  have hlam : a * β = 1 := by
    dsimp only [β]
    field_simp
  have hDyadic : ∃ e : ℤ, ∃ k : ℕ, (1 : ℝ) =
      (e : ℝ) * ((2 : ℝ) ^ k)⁻¹ := ⟨1, 0, by norm_num⟩
  let g : ℕ → ℕ := fun j => h (j + 1)
  let u := signedBinaryBit y
  have hmono : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hh]
    exact halfRate_nat_lt_pow _
  have hTwo : ∀ j, 2 ≤ h j := by
    intro j
    rw [← hh0]
    exact hmono.monotone (Nat.zero_le _)
  have hEven : ∀ j, 2 ∣ h j := by
    intro j
    cases j with
    | zero => simp [hh0]
    | succ j =>
        rw [hh]
        have hj := hTwo j
        refine ⟨2 ^ (h j - 1), ?_⟩
        conv_lhs => rw [show h j = (h j - 1) + 1 by omega, pow_succ]
        ring
  have hg0 : g 0 = 4 := by
    change h (0 + 1) = 4
    rw [hh 0, hh0]
    norm_num
  have hg4 : ∀ j, 4 ≤ g j := by
    intro j
    rw [← hg0]
    change h (0 + 1) ≤ h (j + 1)
    exact hmono.monotone (by omega)
  have hgrowth : ∀ j, 2 ^ g j ≤ g (j + 1) := by
    intro j
    change 2 ^ h (j + 1) ≤ h (j + 1 + 1)
    exact (hh (j + 1)).ge
  have hgcut : ∀ j, 2 * highDimensionIndexedCut halfRate g j = g j :=
    fun j => halfRate_cut_twice g j (hEven (j + 1))
  have hsep : ∀ j,
      0 < highDimensionIndexedCut halfRate g j ∧
      highDimensionIndexedCut halfRate g j < g j ∧
      g j < highDimensionIndexedCut halfRate g (j + 1) := by
    intro j
    have h₁ := hgcut j
    have h₂ := hgcut (j + 1)
    have h₃ := hg4 j
    have h₄ := halfRate_double_lt_pow (g j) h₃
    have h₅ := hgrowth j
    omega
  have hsq : ∀ j, g j ≤ (highDimensionIndexedCut halfRate g j)^2 := by
    intro j
    have h₁ := hgcut j
    have h₂ := hg4 j
    have h₃ : 2 ≤ highDimensionIndexedCut halfRate g j := by omega
    nlinarith only [h₁, h₃]
  have hgmono := indexedReciprocalBlockStream_strictMono halfRate g hsep
  have hinter : ∀ j, 0 < j →
      g (j - 1) < highDimensionIndexedCut halfRate g j ∧
      highDimensionIndexedCut halfRate g j < g j := by
    intro j hj
    exact ⟨by simpa only [Nat.sub_add_cancel hj] using (hsep (j - 1)).2.2,
      (hsep j).2.1⟩
  have hRandom' : IsRelativePrefixRandom (lineParameterOracle ∅ a b)
      (euclideanOne y) := by
    obtain ⟨_, _, d, hd, hdef⟩ := hRandom
    exact ⟨by simpa [euclideanOne] using hy.1,
      by simpa [euclideanOne] using hy.2, d, hd, hdef⟩
  obtain ⟨cInfo, hcInfo, hInfo⟩ :=
    indexedReciprocal_full_copy_prefix_information
      a b β hβ (euclideanOne y) hRandom' halfRate
  obtain ⟨cRec, hcRec, hRec⟩ :=
    indexedReciprocal_full_copy_parameter_recovery a b β 1 hβ hlam hDyadic
  obtain ⟨cMix, hcMix, hMix⟩ := halfRate_mixed_information a b
  obtain ⟨cZero, hcZero, hZeroCost⟩ := indexedReciprocal_zero_continuation_upper a b β
  obtain ⟨cVar, hcVar, hVar⟩ :=
    indexedReciprocal_adjacent_continuation_cost a b β 1 hβ hlam hDyadic
  obtain ⟨cTail, hcTail, hTail⟩ := reciprocalContinuation_tail_stability a b
  obtain ⟨cRef, hRef⟩ := exists_stullReferencePrecisionNat_comparison 2 ∅
  let E : ℝ := C + cInfo + cRec + cMix + cZero + cVar + (cRef : ℝ) + 2
  have hE : 0 < E := by dsimp only [E]; positivity
  let D : ℝ := E + cTail + (cRef : ℝ) + 1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨J, hJ, hSmall⟩ := halfRate_tower_error h hh0 hh D hD
  let S := highDimensionIndexedCut halfRate g
  let m : ℕ → ℕ := fun j => g j - S j
  let cost : ℕ → BitString → ℕ → ℝ := fun j pref k =>
    precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b (reciprocalContinuationAbscissa β pref (g j) k))
      (dyadicRadius (g j))
  let good : ℕ → BitString → ℕ → Prop := fun j pref k =>
    k ≤ m j ∧ |cost j pref k - (3/2 : ℝ) * (g j : ℝ)| ≤
      E * (halfLog (g j) + 1)
  have hExist (n : ℕ → ℕ) (w : ℕ → Bool)
      (hw : IsIndexedReciprocalBlockStream β halfRate g n u w)
      (j : ℕ) (hj : 0 < j) :
      ∃ k, good j (binaryPrefix w (S j)) k := by
    let H := g j
    let q := S j
    let pref := binaryPrefix w q
    let z := reciprocalContinuationAbscissa β pref H (m j)
    let L := halfLog H
    have hL : 0 ≤ L := halfLog_nonneg H
    have hq : 0 < q := (hsep j).1
    have hqH : q ≤ H := (hsep j).2.1.le
    have hH : 0 < H := hq.trans_le hqH
    have htwice : 2 * q = H := hgcut j
    have hm : m j = q := by
      change g j - S j = S j
      change 2 * S j = g j at htwice
      omega
    have hqR : (2 : ℝ) * (q : ℝ) = (H : ℝ) := by exact_mod_cast htwice
    have hLogq : halfLog q ≤ L := halfLog_mono hqH
    have hInfoRaw := hInfo g n w hsep hgrowth hsq
      (by simpa [u, euclideanOne] using hw) j H q hj hqH le_rfl le_rfl
    have hInfoBound : (q : ℝ) - cInfo * L - cInfo ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (lineParameterOracle ∅ a b) (euclideanOne z) (dyadicRadius q) : ℝ) := by
      simpa only [z, pref, q, S, H, m, L, halfLog] using hInfoRaw
    have hRecRaw := hRec halfRate g w j H hH hqH le_rfl
    have hsub : H - highDimensionIndexedCut halfRate g j = q := hm
    rw [hsub] at hRecRaw
    have hRecBound : (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ (lineParameters a b) (linePoint a b z)
        q H : ℝ) ≤ cRec * L + cRec := by
      simpa only [z, pref, q, S, H, m, hm, L, halfLog] using hRecRaw
    have hMixBound := hMix z q H hqH
    have hParamBound := hParam q
    have hRefBound : (stullReferencePrecisionNat 2 ∅ (lineParameters a b) q : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius q) : ℝ) + (cRef : ℝ) := by
      exact_mod_cast (hRef (lineParameters a b) q).1
    have hCLog := mul_le_mul_of_nonneg_left hLogq hC
    have hEFull : C + cInfo + cRec + cMix + (cRef : ℝ) ≤ E := by
      dsimp only [E]
      linarith
    have hFull : (3/2 : ℝ) * (H : ℝ) - E * (L+1) ≤ cost j pref (m j) := by
      change _ ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b z) (dyadicRadius H) : ℝ)
      change _ - C * (halfLog q + 1) ≤ _ at hParamBound
      change _ ≤ _ + cMix * (L + 1) at hMixBound
      exact halfRate_endpoint_arithmetic hL (Nat.cast_nonneg (α := ℝ) cRef)
        hqR hCLog hParamBound hRefBound hInfoBound hRecBound hMixBound hEFull
    have hZeroRaw := hZeroCost pref q H hq hqH (binaryPrefix_length w q)
    have hEZ : cZero ≤ E := by dsimp only [E]; linarith
    have hEZL := mul_le_mul_of_nonneg_right hEZ hL
    have hStart : cost j pref 0 ≤ (3/2 : ℝ) * (H : ℝ) + E * (L+1) := by
      change (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (reciprocalContinuationAbscissa β pref H 0))
        (dyadicRadius H) : ℝ) ≤ _
      change _ ≤ _ + _ + cZero * L + cZero at hZeroRaw
      nlinarith only [hZeroRaw, hEZ, hEZL, hqR]
    have hAdjacent : ∀ k, k < m j →
        |cost j pref (k+1) - cost j pref k| < E * (L+1) := by
      intro k hk
      have hVarRaw := hVar pref q H k H (binaryPrefix_length w q)
        hH hqH hk hqH le_rfl
      have hEV : cVar + 2 ≤ E := by dsimp only [E]; linarith
      have hEVL := mul_le_mul_of_nonneg_right hEV hL
      change |cost j pref (k+1) - cost j pref k| ≤ 1 + cVar * L + cVar
        at hVarRaw
      nlinarith only [hVarRaw, hEV, hEVL, hL]
    obtain ⟨k, hk, hlo, hhi⟩ :=
      finitePrecisionMinimum_crosses (m j) (cost j pref)
        ((3/2 : ℝ) * (H : ℝ)) (E * (L+1))
        (by positivity) hStart hFull hAdjacent
    refine ⟨k, hk, abs_le.mpr ?_⟩
    constructor <;> linarith only [hlo, hhi]
  -- For arbitrary length histories, clip their values to the block widths.
  -- This lets the existing causal selection theorem quantify over all histories.
  let clip : (ℕ → ℕ) → ℕ → ℕ := fun f j => min (f j) (m j)
  have hStreams (f : ℕ → ℕ) :
      ∃ w, IsIndexedReciprocalBlockStream β halfRate g (clip f) u w :=
    (exists_indexedReciprocalBlockStream β halfRate g (clip f) u
      hgmono hinter (fun j _ => min_le_right (f j) (m j))).exists
  let W : (ℕ → ℕ) → ℕ → Bool := fun f => Classical.choose (hStreams f)
  have hW (f : ℕ → ℕ) :
      IsIndexedReciprocalBlockStream β halfRate g (clip f) u (W f) :=
    Classical.choose_spec (hStreams f)
  let chooseLength : ℕ → BitString → ℕ := fun j pref =>
    if j+1 < J then 0 else
      if hex : ∃ k, good j pref k then Classical.choose hex else 0
  let choice : ℕ → (ℕ → ℕ) → ℕ := fun j f =>
    chooseLength j (binaryPrefix (W f) (S j))
  have hchoiceBound : ∀ j f, choice j f ≤ m j := by
    intro j f
    dsimp only [choice, chooseLength]
    split_ifs with hearly hex
    · exact Nat.zero_le _
    · exact (Classical.choose_spec hex).1
    · exact Nat.zero_le _
  have hcausal : ∀ j f f', (∀ k, k < j → f k = f' k) →
      choice j f = choice j f' := by
    intro j f f' hag
    have hp := indexedReciprocal_cut_prefix_independent
      β halfRate g (clip f) (clip f') u (W f) (W f')
      (hW f) (hW f') hsep j (by
        intro k hk
        simp only [clip, hag k hk])
    exact congrArg (chooseLength j) hp
  obtain ⟨nTail, hnTail, hfixed⟩ :=
    indexedReciprocal_causal_length_selection m choice hcausal hchoiceBound
  let w := W nTail
  have hclip : clip nTail = nTail := by
    funext j
    exact min_eq_left (hnTail j)
  have hw : IsIndexedReciprocalBlockStream β halfRate g nTail u w := by
    simpa only [hclip, w] using hW nTail
  have hcan := indexedReciprocalBlockStream_canonical β halfRate g nTail u w
    hβ hgmono (fun j _ => ⟨(hsep j).1, (hsep j).2.1⟩) hw
  have hEarly (j : ℕ) (hj : j+1 < J) : nTail j = 0 := by
    rw [hfixed j]
    simp only [choice, chooseLength, ite_eq_left hj]
  have hGood (j : ℕ) (hj : 0 < j) (hLate : J ≤ j+1) :
      good j (binaryPrefix w (S j)) (nTail j) := by
    have hex := hExist nTail w hw j hj
    rw [hfixed j]
    change good j (binaryPrefix w (S j))
      (chooseLength j (binaryPrefix w (S j)))
    simpa only [chooseLength, ite_eq_right (Nat.not_lt.mpr hLate), dite_eq_left hex]
      using Classical.choose_spec hex
  -- Restore the original indexing, leaving stage one equal to the
  -- four-zero initial source prefix on the shifted schedule.
  let n : ℕ → ℕ := fun j => if j ≤ 1 then 0 else nTail (j-1)
  have hFirst : h 1 = 4 := hg0
  have hCutFirst : highDimensionIndexedCut halfRate h 1 = 2 := by
    have h₁ := halfRate_cut_twice h 1 (hEven 1)
    omega
  have hStream : IsIndexedReciprocalBlockStream β halfRate h n u w := by
    constructor
    · intro i hi
      apply hw.1 i
      omega
    · intro j hj
      by_cases hj1 : j = 1
      · subst j
        have hn1 : n 1 = 0 := by simp [n]
        refine ⟨by simp [hn1], ?_, ?_⟩
        · intro i hi hicut
          rw [hCutFirst, hh0] at *
          omega
        · intro i hic hir
          have hi4 : i < 4 := by omega
          have hwi := hw.1 i (by omega)
          have huz : u i = false := hZero i hi4
          rw [hwi, huz, hn1, reciprocalContinuationWord_zero]
          simp
      · have hj2 : 1 < j := by omega
        let k := j-1
        have hk : 0 < k := by dsimp only [k]; omega
        have hstep : k+1 = j := by dsimp only [k]; omega
        have hgk : g k = h j := by simp only [g, hstep]
        have hgprev : g (k-1) = h (j-1) := by
          dsimp only [g, k]
          congr 1
          omega
        have hcut : highDimensionIndexedCut halfRate g k =
            highDimensionIndexedCut halfRate h j := by
          simp only [highDimensionIndexedCut, hgk]
          rfl
        have hnj : n j = nTail k := by simp [n, k, show ¬ j ≤ 1 by omega]
        simpa only [hgk, hgprev, hcut, hnj] using hw.2 k hk
  refine ⟨J, n, w, hJ, hStream, hcan, ?_, ?_⟩
  · intro j hj hlt
    by_cases he : j ≤ 1
    · simp [n, he]
    · have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
      simp only [n, ite_eq_right he]
      exact hEarly (j-1) (by simpa only [hstep] using hlt)
  · intro j hj x hx0 hx1 hx
    let k := j-1
    have hk : 0 < k := by dsimp only [k]; omega
    have hstep : k+1 = j := by dsimp only [k]; omega
    have hH : g k = h j := by simp only [g, hstep]
    have hLate : J ≤ k+1 := by omega
    obtain ⟨hBound, hCost⟩ := hGood k hk hLate
    let H := g k
    let q := S k
    let pref := binaryPrefix w q
    let z := reciprocalContinuationAbscissa β pref H (nTail k)
    have hqH : q < H := (hsep k).2.1
    have hPrefix : binaryPrefix (signedBinaryBit x) H = binaryPrefix w H := by
      unfold binaryPrefix
      apply List.map_congr_left
      intro i hi
      exact hx i (by simpa only [H, hH] using List.mem_range.mp hi)
    have hword := indexedReciprocalBlockStream_stage_prefix β halfRate g nTail u w
      hw k hk hqH hBound
    have hLen : pref.length = H - (H-q) := by
      rw [binaryPrefix_length]
      omega
    have hvalue := reciprocalContinuationAbscissa_word_value β hβ
      (H-q) (nTail k) H hBound (Nat.sub_le _ _) pref hLen
    have hzval : z = ((Kolmogorov.bitsValue
        (binaryPrefix (signedBinaryBit x) H) : ℚ) : ℝ) := by
      rw [hPrefix, hword]
      exact hvalue
    have hxReal := binaryReal_signedBinaryBit x hx0 hx1
    obtain ⟨hlo, hhi⟩ := slopeRecovery_binary_prefix_bounds (signedBinaryBit x) H
    rw [hxReal, ← hzval] at hlo hhi
    have hNear : |x-z| ≤ dyadicRadius H := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hhi]
    have hTailCost := hTail x z H H le_rfl hNear
    have hUpper : (stullReferencePrecisionNat 2 ∅ (linePoint a b x) H : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius H) : ℝ) + (cRef : ℝ) := by
      exact_mod_cast (hRef (linePoint a b x) H).1
    have hLower : (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius H) : ℝ) ≤
        (stullReferencePrecisionNat 2 ∅ (linePoint a b x) H : ℝ) + (cRef : ℝ) := by
      exact_mod_cast (hRef (linePoint a b x) H).2
    have hL := halfLog_nonneg H
    change |(precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b z) (dyadicRadius H) : ℝ) -
        (3/2 : ℝ) * (H : ℝ)| ≤ E * (halfLog H + 1) at hCost
    change _ ≤ cTail * halfLog H + cTail at hTailCost
    have hBudget := hSmall j hj
    rw [← hH] at hBudget
    change D * (halfLog H + 1) < (H : ℝ) / (j : ℝ) at hBudget
    have hMargin : E * (halfLog H + 1) + cTail * halfLog H +
        cTail + (cRef : ℝ) ≤ D * (halfLog H + 1) := by
      dsimp only [D]
      have hmul := mul_nonneg (show (0 : ℝ) ≤ (cRef : ℝ) + 1 by positivity) hL
      nlinarith only [hmul]
    rw [← hH]
    change |(stullReferencePrecisionNat 2 ∅ (linePoint a b x) H : ℝ) -
      (3/2 : ℝ) * (H : ℝ)| < (H : ℝ) / (j : ℝ)
    apply abs_lt.mpr
    have hClo := (abs_le.mp hCost).1
    have hChi := (abs_le.mp hCost).2
    have hTlo := (abs_le.mp hTailCost).1
    have hThi := (abs_le.mp hTailCost).2
    constructor <;>
      linarith only [hClo, hChi, hTlo, hThi, hUpper, hLower, hBudget, hMargin]

end

end Kolmogorov.PointToSet
