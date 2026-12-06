/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteRetainedInformation
import EffectiveDimension.Projections.DirectionGridOracle
import EffectiveDimension.Projections.CapConsolidation
import EffectiveDimension.Line.AdvisedPointChain

/-! # Finite direction information with source and cap data -/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- Cap advice has logarithmic complexity given the source's same-scale
coarse grid. The minimizing radius need not already contain that grid;
a dimension-only finite refinement supplies a valid rational centre. -/
theorem advisedCapAdvice_coarseGrid_cost {d : ℕ} (hd : 0 < d) (B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ), 0 ≤ η →
      ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation d) B z).1 →
      ∀ r : ℕ,
      (oraclePrefixComplexityNat B (advisedCapAdvice d hd B z η r)
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨a, ha, hcap⟩ := advisedCapAdvice_joint_bounds d d hd hd B z
  obtain ⟨b, hb⟩ := oracle_condition_advice_cost B
    (rationalConditionalRefinementCode d)
    (rationalConditionalRefinementCode_computable d) (refinementAdviceBound d)
  let C := a + 4 + |b|
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro η hη hdim r
  let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let Z' := rationalEuclideanVectorCode d (realDyadicGrid z (r + dyadicGridShift d))
  let σ := advisedCapAdvice d hd B z η r
  let j := decodeBits Z'
  obtain ⟨k, hk, heq⟩ := rationalConditionalRefinementCode_exists z r
  have hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r := by
    simpa only [j, Z', euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball z r))
  have hcode : natBits (euclideanCanonicalIndex d j) = Z' := by
    dsimp only [j, Z']
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hσ := (hcap η hη hdim r).2.2.2.1 j hj
  rw [hcode] at hσ
  have hb' := hb σ Z r k hk
  change rationalConditionalRefinementCode d Z r k = Z' at heq
  rw [heq] at hb'
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : a + 4 ≤ C := by dsimp [C]; linarith [abs_nonneg b]
  have hcst : a + b ≤ C := by dsimp [C]; linarith [le_abs_self b]
  change (oraclePrefixComplexityNat B σ Z : ℝ) ≤ _
  linarith only [hb', hσ, hcst, mul_le_mul_of_nonneg_right hcoef hlog]

private theorem fibreDirectionWords_log {m n : ℕ} (hm : 0 < m) (B : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ u : ℕ,
      let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
      2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) ≤
           4 * Real.logb 2 ((u : ℝ) + 2) + C := by
  have hmn : 0 < m+n := by omega
  obtain ⟨M, hM, hlin⟩ := advisedGridCode_complexity_linear_at_point
    (m+n) hmn B (euclideanAppend x y)
  obtain ⟨a, ha⟩ := oracle_realDyadicGrid_condition_first_equiv B m n
  obtain ⟨b, hb⟩ := oracle_output_map_le B decodeFirst decodeFirst_computable
  let N := M + (a : ℝ) + (b : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨4 * Real.logb 2 N, ?_⟩
  intro u
  let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
  let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
  let E := pairCode G X
  let P := rationalEuclideanVectorCode (m+n) (realDyadicGrid (euclideanAppend x y) u)
  have hE : (oracleComplexity B E : ℝ) ≤ (oracleComplexity B P : ℝ) + (a : ℝ) := by
    exact_mod_cast (ha x y u).2
  have hG : (oracleComplexity B G : ℝ) ≤ (oracleComplexity B E : ℝ) + (b : ℝ) := by
    have hh := hb E []
    simp only [E, decodeFirst_pairCode] at hh
    exact_mod_cast hh
  have hPos : (1 : ℝ) ≤ (u : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hScaled := mul_le_mul_of_nonneg_left hPos (show 0 ≤ (a : ℝ) + (b : ℝ) by positivity)
  have hPlin : (oracleComplexity B P : ℝ) + 1 ≤ M * ((u : ℝ) + 2) := hlin [] u
  have hGlin : (oracleComplexity B G : ℝ) + 1 ≤ N * ((u : ℝ) + 2) := by
    dsimp [N]
    linarith only [hE, hG, hPlin, hScaled]
  have hElin : (oracleComplexity B E : ℝ) + 1 ≤ N * ((u : ℝ) + 2) := by
    dsimp [N]
    linarith only [hE, hPlin, hScaled, Nat.cast_nonneg (α := ℝ) b]
  have hgl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hGlin
  have hel := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hElin
  rw [Real.logb_mul hN.ne' (by positivity)] at hgl hel
  change 2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B E : ℝ) + 1) ≤
      4 * Real.logb 2 ((u : ℝ) + 2) + 4 * Real.logb 2 N
  linarith only [hgl,hel]

/-- The retained and omitted direction blocks are at the same finite
scale. At any source scale satisfying the precision noninterference
inequality the prescribed slope survives, with the source-budget loss
and uniform logarithmic error charged separately. -/
theorem fibreDirection_information {m n d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d))
    (hO : charOracle (pointOracle (euclideanAppend x y)) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η loss D ε : ℝ) (u r : ℕ),
      0 ≤ η → ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation d) B z).1 →
      u ≤ r →
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
      let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
      let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
      (1-loss) * (u : ℝ) - D ≤ (oraclePrefixComplexityNat B X G : ℝ) →
      (1-loss) * (u : ℝ) - D - ε * (r : ℝ) -
        (C * Real.logb 2 ((r : ℝ) + 2) + C) ≤
        (oraclePrefixComplexityNat B X
          (pairCode (pairCode G Z) (advisedCapAdvice d hd B z η r)) : ℝ) := by
  obtain ⟨a, ha⟩ := oracle_finite_paired_retained_transfer B O hBO
  obtain ⟨b, hb0, hb⟩ := oracle_pairedDirectionGrid_log x y O hO
  obtain ⟨c, hc⟩ := fibreDirectionWords_log hm B x y
  obtain ⟨f, hf⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv B d
  obtain ⟨g, hg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv O d
  obtain ⟨k, hk0, hk⟩ := advisedCapAdvice_coarseGrid_cost hd B z
  obtain ⟨p, hp⟩ := oracle_condition_map_le B decodeSecond decodeSecond_computable
  obtain ⟨q, hq⟩ := oracle_recover_advice B
  let C := 18 + |a| + b + |c| + |f| + |g| + k + (p : ℝ) + (q : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro η loss D ε u r hη hdim hur hNI
  dsimp only
  intro hslope
  let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
  let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
  let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let σ := advisedCapAdvice d hd B z η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hT := ha G X Z u loss D hslope
  have hB := hb u
  have hLog := hc u
  change _ ≤ _ + _ + (oracleComplexity O (pairCode G X) : ℝ) +
    2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) + a at hT
  have hBase := (hf z r).2
  have hAux := (hg z r).1
  have hCap := hk η hη hdim r
  have hMap : (oraclePrefixComplexityNat B σ (pairCode G Z) : ℝ) ≤
      (oraclePrefixComplexityNat B σ Z : ℝ) + (p : ℝ) := by
    have hh := hp σ (pairCode G Z)
    rw [decodeSecond_pairCode] at hh
    exact_mod_cast hh
  have hRec : (oraclePrefixComplexityNat B X (pairCode G Z) : ℝ) ≤
      (oraclePrefixComplexityNat B X (pairCode (pairCode G Z) σ) : ℝ) +
        (oraclePrefixComplexityNat B σ (pairCode G Z) : ℝ) + (q : ℝ) := by
    exact_mod_cast hq σ X (pairCode G Z)
  have hur' : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hur
  have hLog₁ : Real.logb 2 ((u : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hCoeff : 18 + k ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg a, hb0, abs_nonneg c, abs_nonneg f, abs_nonneg g,
      Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hConst : a + b + c + f + g + k + (p : ℝ) + (q : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self a, le_abs_self c, le_abs_self f, le_abs_self g]
  change (1-loss) * (u : ℝ) - D - ε * (r : ℝ) - (C * L + C) ≤
    (oraclePrefixComplexityNat B X (pairCode (pairCode G Z) σ) : ℝ)
  change (oracleComplexity B Z : ℝ) ≤ _ at hBase
  change _ ≤ (oracleComplexity O Z : ℝ) + _ + g at hAux
  change (oraclePrefixComplexityNat B σ Z : ℝ) ≤ k * L + k at hCap
  change (oracleComplexity O (pairCode G X) : ℝ) ≤ _ at hB
  change 2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) ≤ _ at hLog
  linarith only [hT,hB,hLog,hBase,hAux,hNI,hCap,hMap,hRec,hLog₁,
    hConst,mul_le_mul_of_nonneg_right hCoeff hL]

/-- The information estimate holds with one coefficient for a finite
family of direction block orderings, without dependence on the
noninterference slack or the two precision indices. -/
theorem fibreDirection_information_family {ι : Type*} [Fintype ι] {m n d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (x : ι → EuclideanSpace ℝ (Fin m)) (y : ι → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d))
    (hO : ∀ i, charOracle (pointOracle (euclideanAppend (x i) (y i))) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (η loss D ε : ℝ) (u r : ℕ),
      0 ≤ η → ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation d) B z).1 →
      u ≤ r →
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
      let G := rationalEuclideanVectorCode n (realDyadicGrid (y i) u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid (x i) u)
      let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
      (1-loss) * (u : ℝ) - D ≤ (oraclePrefixComplexityNat B X G : ℝ) →
      (1-loss) * (u : ℝ) - D - ε * (r : ℝ) -
        (C * Real.logb 2 ((r : ℝ) + 2) + C) ≤
        (oraclePrefixComplexityNat B X
          (pairCode (pairCode G Z) (advisedCapAdvice d hd B z η r)) : ℝ) := by
  classical
  choose C hC hI using fun i => fibreDirection_information hm hd B O hBO (x i) (y i) z (hO i)
  let S : ℝ := ∑ i, C i
  refine ⟨S, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i η loss D ε u r hη hdim hur hNI
  dsimp only
  intro hSlope
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hs : C i ≤ S := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  exact le_trans (by linarith only [hs, mul_le_mul_of_nonneg_right hs hlog])
    (hI i η loss D ε u r hη hdim hur hNI hSlope)

end Kolmogorov.PointToSet
