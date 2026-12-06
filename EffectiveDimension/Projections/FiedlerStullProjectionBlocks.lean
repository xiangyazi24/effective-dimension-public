/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullFiniteScale
import EffectiveDimension.Projections.UniformCanonicalComparison
import EffectiveDimension.Projections.FiedlerStullYellowBlocks
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Projections.DirectionGridOracle

/-!
# Projection information along a finite precision partition

Fiedler--Stull, Universal Sets for Projections, Propositions 20 and 23.
The partition size is allowed to grow. Each interval has a single
logarithmic charge and all conditions are finite rational grid names.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability BigOperators RealInnerProductSpace

noncomputable section

/-- The stabilized logarithm is monotone in the precision.
Fiedler--Stull, Proposition 23. -/
theorem fiedlerStull_log_mono {a b : ℕ} (h : a ≤ b) :
    finiteConditionedLog a ≤ finiteConditionedLog b := by
  unfold finiteConditionedLog
  apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  have h' : (a : ℝ) ≤ b := by exact_mod_cast h
  linarith

private theorem projectionBlock_telescope (g : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (g (j+1)-g j)) = g m-g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    ring

/-- Summation of canonical conditional information, with a coefficient
independent of the number of blocks. Fiedler--Stull, Proposition 23. -/
theorem fiedlerStull_projection_sumGrowingBlocks
    (A : Set ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x v : PlanePoint) (m a r : ℕ) (p : ℕ → ℕ) (σ : ℝ),
        a ≤ r → p 0 = a → p m = r →
        (∀ j < m, p (j+1) ≤ r) →
        (∀ j < m,
          stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j) ≤
          finiteFibrePointCost A x (p (j+1)) -
            finiteFibrePointCost A x (p j) -
            σ*((p (j+1) : ℝ)-(p j : ℝ)) +
            D*finiteFibreAllowance r) →
        stullProjectionConditionalInformation A x v r ≤
          finiteFibrePointCost A x r-σ*((r : ℝ)-(a : ℝ))+
            ((m : ℝ)+1)*C*finiteFibreAllowance r := by
  obtain ⟨cChain,hcChain,hChain⟩ := oracle_conditional_prefix_partition_le A
  obtain ⟨cCoarse,hCoarse⟩ := stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cGrid,hGrid⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv 2 3 (by decide) (by decide) A
  obtain ⟨cStart,hStart⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A 2
  obtain ⟨cIgnore,hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let C : ℝ := 16+|cGrid|+|cStart|+(cIgnore : ℝ)+D+|cCoarse|+cChain
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x v m a r p σ har hp₀ hp₁ hend hlocal
  let L := finiteConditionedLog r
  let U := finiteFibreAllowance r
  let K := finiteFibrePointCost A x
  let W := stullProjectionOutputCode x
  let Y := stullProjectionConditionCode x v r
  let g (j : ℕ) := K (p j)-σ*(p j : ℝ)
  let E := D*U+4*L+|cCoarse|
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have hU : 1 ≤ U := by change 1 ≤ L+1; linarith
  have hUL : L ≤ U := by change L ≤ L+1; linarith
  have hEach (j : ℕ) (hj : j < m) :
      (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ) ≤
        g (j+1)-g j+E := by
    have h := hCoarse x v r (p j) (p (j+1)) (hend j hj)
    change (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ) ≤
      stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j)+4*L+cCoarse at h
    dsimp only [g,K,E]
    linarith only [h,hlocal j hj,le_abs_self cCoarse]
  have hsum : (∑ j ∈ Finset.range m,
      (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ)) ≤
      g m-g 0+(m : ℝ)*E := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (g (j+1)-g j+E) :=
        Finset.sum_le_sum fun j hj => hEach j (Finset.mem_range.mp hj)
      _ = _ := by
        rw [Finset.sum_add_distrib,projectionBlock_telescope]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hChain' := hChain Y (fun j => W (p j)) m
  rw [hp₀,hp₁] at hChain'
  have hStart' : (oracleComplexity A (W a) : ℝ) ≤ K a+4*L+cStart := by
    have hh := hStart x a
    change (oracleComplexity A (W a) : ℝ) ≤ K a+4*finiteConditionedLog a+cStart at hh
    linarith only [hh,fiedlerStull_log_mono har]
  have hIgnore' : (oraclePrefixComplexityNat A (W a) Y : ℝ) ≤
      (oracleComplexity A (W a) : ℝ)+(cIgnore : ℝ) := by
    exact_mod_cast hIgnore (W a) Y
  have hGrid' : stullProjectionConditionalInformation A x v r ≤
      (oraclePrefixComplexityNat A (W r) Y : ℝ)+8*L+cGrid :=
    (hGrid x (stullProjectionConditionPoint x v) r).1
  have hRaw : stullProjectionConditionalInformation A x v r ≤
      K r-σ*((r : ℝ)-(a : ℝ))+
      (12*L+cStart+cGrid+(cIgnore : ℝ))+(m : ℝ)*(E+cChain) := by
    dsimp only [g] at hsum
    rw [hp₀,hp₁] at hsum
    linarith only [hChain',hsum,hStart',hIgnore',hGrid']
  have hbase : 12*L+cStart+cGrid+(cIgnore : ℝ) ≤ C*U := by
    have h1 := mul_le_mul_of_nonneg_left hU (abs_nonneg cGrid)
    have h2 := mul_le_mul_of_nonneg_left hU (abs_nonneg cStart)
    have h3 := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) cIgnore)
    have h4 := mul_nonneg (show 0 ≤ D+|cCoarse|+cChain+4 by positivity)
      (le_trans (by norm_num) hU)
    dsimp only [C]
    nlinarith only [hUL,h1,h2,h3,h4,le_abs_self cGrid,le_abs_self cStart]
  have hstep : E+cChain ≤ C*U := by
    have h1 := mul_le_mul_of_nonneg_left hU (abs_nonneg cCoarse)
    have h2 := mul_le_mul_of_nonneg_left hU hcChain
    have h3 := mul_nonneg (show 0 ≤ 12+|cGrid|+|cStart|+(cIgnore : ℝ) by positivity)
      (le_trans (by norm_num) hU)
    dsimp only [E,C]
    nlinarith only [hUL,h1,h2,h3]
  have hsum' := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) m)
  change _ ≤ K r-σ*((r : ℝ)-(a : ℝ))+((m : ℝ)+1)*C*U
  nlinarith only [hRaw,hbase,hsum']

/-- Paying for a scalar projection and the finite conditional
point description bounds the point complexity in an oracle computing
the direction. Fiedler--Stull, Propositions 20 and 23. -/
theorem fiedlerStull_projection_information_payment
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      finiteFibrePointCost O x r ≤
        (precisionComplexityNat realPresentation O (projectionScalar e x) (dyadicRadius r) : ℝ)+
        stullProjectionConditionalInformation A x e r+C*finiteFibreAllowance r := by
  obtain ⟨a,ha⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv O 2
  obtain ⟨b,hb⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv O 1
  obtain ⟨c,hc⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv (pointOracle e) 2
  obtain ⟨d,hd⟩ := pointOracle_precision_log e
  obtain ⟨f,hf⟩ := oracle_monotonicity (pointOracle e) O heO
  obtain ⟨g,hg⟩ := oraclePrefixComplexityNat_mono_oracle_conditional A O hAO
  obtain ⟨k,hk⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv 2 3 (by decide) (by decide) A
  obtain ⟨j,hj⟩ := oracle_realDyadicGrid_join_pair_equiv O 1 2
  obtain ⟨l,hl⟩ := oracle_string_chain_quantitative O
  obtain ⟨n,hn⟩ := oracle_output_map_le O decodeSecond decodeSecond_computable
  obtain ⟨p,hp⟩ := oracle_condition_map_le O
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨q,hq⟩ := precisionComplexityNat_real_euclideanOne_equiv O
  let C : ℝ := 22+|a|+|b|+|c|+|d|+|k|+2*|l|+
    (f : ℝ)+(g : ℝ)+(j : ℝ)+(n : ℝ)+(p : ℝ)+(q : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r
  let L := finiteConditionedLog r
  let U := finiteFibreAllowance r
  let y := euclideanOne (projectionScalar e x)
  let Y := stullProjectionConditionCode x e r
  let W := stullProjectionOutputCode x r
  let V := rationalEuclideanVectorCode 1 (realDyadicGrid y r)
  let Z := rationalEuclideanVectorCode 2 (realDyadicGrid e r)
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have hU : 1 ≤ U := by change 1 ≤ L+1; linarith
  have hLog : Real.logb 2 ((r : ℝ)+1) ≤ L := by
    unfold L finiteConditionedLog
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) (by linarith)
  have hX : finiteFibrePointCost O x r ≤ (oracleComplexity O W : ℝ)+4*L+a :=
    (ha x r).1
  have hS : (oracleComplexity O V : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) O y (dyadicRadius r) : ℝ)+4*L+b :=
    (hb y r).2
  have hReal : (precisionComplexityNat (euclideanPresentation 1) O y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat realPresentation O (projectionScalar e x) (dyadicRadius r) : ℝ)+(q : ℝ) := by
    exact_mod_cast (hq (projectionScalar e x) r).2
  have hZ₁ := (hc e r).2
  have hZ₂ := hd r
  have hZ₃ : (oracleComplexity O Z : ℝ) ≤
      (oracleComplexity (pointOracle e) Z : ℝ)+(f : ℝ) := by exact_mod_cast hf Z
  have hZ : (oracleComplexity O Z : ℝ) ≤ 6*L+c+d+(f : ℝ) := by
    change (oracleComplexity (pointOracle e) Z : ℝ) ≤ _+4*L+c at hZ₁
    linarith only [hZ₁,hZ₂,hZ₃,hLog]
  have hJoin : (oracleComplexity O Y : ℝ) ≤
      (oracleComplexity O (pairCode V Z) : ℝ)+(j : ℝ) := by
    exact_mod_cast (hj y e r).1
  have hCond : (oraclePrefixComplexityNat O Z V : ℝ) ≤
      (oracleComplexity O Z : ℝ)+(p : ℝ) := by exact_mod_cast hp Z V
  have hPay := (hl V Z).1
  have hY : (oracleComplexity O Y : ℝ) ≤
      (oracleComplexity O V : ℝ)+(oracleComplexity O Z : ℝ)+
        (j : ℝ)+(p : ℝ)+l := by
    linarith only [hJoin,hPay,hCond]
  have hInfo := (hk x (stullProjectionConditionPoint x e) r).2
  change (oraclePrefixComplexityNat A W Y : ℝ) ≤
    stullProjectionConditionalInformation A x e r+8*L+k at hInfo
  have hSim : (oraclePrefixComplexityNat O W Y : ℝ) ≤
      (oraclePrefixComplexityNat A W Y : ℝ)+(g : ℝ) := by exact_mod_cast hg W Y
  have hPair := (hl Y W).1
  have hOutputNat := hn (pairCode Y W) []
  rw [decodeSecond_pairCode] at hOutputNat
  have hOutput : (oracleComplexity O W : ℝ) ≤
      (oracleComplexity O (pairCode Y W) : ℝ)+(n : ℝ) := by exact_mod_cast hOutputNat
  have hRaw : finiteFibrePointCost O x r ≤
      (precisionComplexityNat realPresentation O (projectionScalar e x) (dyadicRadius r) : ℝ)+
      stullProjectionConditionalInformation A x e r+
      22*L+(a+b+c+d+k+2*l+(f : ℝ)+(g : ℝ)+(j : ℝ)+(n : ℝ)+(p : ℝ)+(q : ℝ)) := by
    linarith only [hX,hS,hReal,hZ,hY,hInfo,hSim,hPair,hOutput]
  have hconst : a+b+c+d+k+2*l+(f : ℝ)+(g : ℝ)+(j : ℝ)+(n : ℝ)+(p : ℝ)+(q : ℝ) ≤ C-22 := by
    dsimp only [C]
    linarith only [le_abs_self a,le_abs_self b,le_abs_self c,le_abs_self d,
      le_abs_self k,le_abs_self l]
  have hcoef : 22 ≤ C := by
    dsimp only [C]
    have h : 0 ≤ |a|+|b|+|c|+|d|+|k|+2*|l|+
        (f : ℝ)+(g : ℝ)+(j : ℝ)+(n : ℝ)+(p : ℝ)+(q : ℝ) := by positivity
    linarith only [h]
  have hmul := mul_le_mul_of_nonneg_right hcoef hL
  change _ ≤ _+_+C*U
  have hLU : U=L+1 := rfl
  nlinarith only [hRaw,hconst,hmul,hLU]

end

end Kolmogorov.PointToSet
