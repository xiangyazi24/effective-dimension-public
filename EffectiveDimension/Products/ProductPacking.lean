/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ProductDimensions
import EffectiveDimension.Line.ConditionalDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information inequalities for Euclidean product sets

A dyadic description of a pair of Euclidean points is compared
with separate descriptions of its coordinate blocks. Point-to-set
principles then give the classical Hausdorff and packing bounds.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension* (2017), Section 5, Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- Two separate dyadic descriptions suffice to describe the
concatenated point with logarithmic overhead independent of the
two points. Lutz (2017), Theorem 4, upper chain inequality. -/
theorem euclideanProduct_precision_subadditive
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin m))
        (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation (m + n))
          A (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m)
          A x (dyadicRadius r) : ℝ) +
        (precisionComplexityNat (euclideanPresentation n)
          A y (dyadicRadius r) : ℝ) +
        16 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain_with_conditionCode m n hm hn A
  obtain ⟨cIgnore, hIgnore⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat
      m n hm hn A
  let C : ℝ := |cChain| + (cIgnore : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x y r
  have hCost := (hChain x y r).1
  have hIgnoreReal :
      (conditionalPrecisionComplexityNat m n hm hn A
        x y r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation m) A
        x (dyadicRadius r) : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnore x y r
  dsimp only [C]
  linarith only [hCost, hIgnoreReal, le_abs_self cChain]

private theorem euclideanProduct_nat_lt_two_pow (k : ℕ) :
    k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      have hpow : 0 < 2 ^ k := by positivity
      omega

private theorem euclideanProduct_log_le_linear (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hnat : r + 2 ≤ 2 ^ (r + 2) :=
    (euclideanProduct_nat_lt_two_pow (r + 2)).le
  have hreal :
      (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hnat
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (r : ℝ) + 2)
      hreal
  have hpow :
      Real.logb 2 ((2 : ℝ) ^ (r + 2)) =
        (r : ℝ) + 2 := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one
        (by norm_num : (1 : ℝ) < 2)]
    push_cast
    ring
  rw [hpow] at hlog
  exact hlog

private theorem euclideanProduct_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- A fixed Euclidean point has a dyadic rational grid-code
description of length bounded linearly in the precision. The
constant may depend on that point but not on precision.
Lutz (2017), Theorem 4, finite condition-code overhead. -/
theorem euclideanProduct_condition_grid_linear
    (n : ℕ) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ M : ℝ, 0 < M ∧
      ∀ r : ℕ,
        (oracleComplexity A
          (rationalEuclideanVectorCode n
            (realDyadicGrid y r)) : ℝ) + 1 ≤
          M * ((r : ℝ) + 2) := by
  have hChoose (j : Fin n) :
      ∃ R : ℕ, |y j| < (R : ℝ) :=
    exists_nat_gt (|y j|)
  choose R hR using hChoose
  let S : ℕ := (Finset.univ : Finset (Fin n)).sup R
  have hCoord (j : Fin n) : |y j| ≤ (S : ℝ) := by
    have hj : R j ≤ S := Finset.le_sup (Finset.mem_univ j)
    have hcast : (R j : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hj
    exact (hR j).le.trans hcast
  obtain ⟨Ms, hMs, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A n S
  obtain ⟨cg, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A n
  let M : ℝ := Ms + 4 + |cg| + 1
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : L ≤ (r : ℝ) + 2 :=
    euclideanProduct_log_le_linear r
  have hOne : (1 : ℝ) ≤ (r : ℝ) + 2 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hScaled :=
    mul_le_mul_of_nonneg_left hOne (abs_nonneg cg)
  have hc :
      cg ≤ |cg| * ((r : ℝ) + 2) := by
    nlinarith only [hScaled, le_abs_self cg]
  have hShellAt := hShell y hCoord r
  have hGridAt := (hGrid y r).2
  change
      (oracleComplexity A
        (rationalEuclideanVectorCode n
          (realDyadicGrid y r)) : ℝ) + 1 ≤
        M * ((r : ℝ) + 2)
  dsimp only [M]
  nlinarith only [hShellAt, hGridAt, hL, hc]

/-- A dyadic point-oracle approximation of a fixed condition
converts a conditional code to an oracle-relative code with
exactly two logarithms of overhead.
Lutz (2017), Theorem 4, relative information comparison;
Lutz–Stull (2020), Lemma 2.7. -/
private theorem euclideanProductOracleConditionalMonotonicityNat
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ u v : BitString,
      oraclePrefixComplexityNat B u v ≤
        oraclePrefixComplexityNat A u v + c := by
  have hUA := exists_optimalOraclePrefix_spec A
  have hUB := exists_optimalOraclePrefix_spec B
  have hD :
      IsDecompressorIn (charOracle B) (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hUA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAB
  obtain ⟨c, hc⟩ :=
    hUB.2.2 (optimalOraclePrefix A) hD hUA.2.1
  refine ⟨c, ?_⟩
  intro u v
  have hcast :
      (oraclePrefixComplexityNat B u v : ENat) ≤
        (oraclePrefixComplexityNat A u v : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe B u v,
      oraclePrefixComplexity_coe A u v]
    exact hc u v
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hcast)

private theorem euclideanProductOracleComplexity_le_conditional_with_oracle
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity B u : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) +
        (oracleComplexity B v : ℝ) + c := by
  obtain ⟨cm, hmono⟩ :=
    euclideanProductOracleConditionalMonotonicityNat A B hAB
  obtain ⟨cp, hprojection⟩ :=
    oracle_output_map_le B decodeSecond decodeSecond_computable
  obtain ⟨cs, hchain⟩ := oracle_string_chain_quantitative B
  refine ⟨(cm : ℝ) + (cp : ℝ) + cs, ?_⟩
  intro u v
  have hprojectionNat :
      oracleComplexity B u ≤
        oracleComplexity B (pairCode v u) + cp := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hprojection (pairCode v u) []
  have hprojectionReal :
      (oracleComplexity B u : ℝ) ≤
        (oracleComplexity B (pairCode v u) : ℝ) + cp := by
    exact_mod_cast hprojectionNat
  have hmonoReal :
      (oraclePrefixComplexityNat B u v : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) + cm := by
    exact_mod_cast hmono u v
  have hchainReal := (hchain v u).1
  linarith

private theorem euclideanProductNatCostCastLe {u v : ℕ} (h : u ≤ v) :
    (u : ℝ) ≤ (v : ℝ) := by
  exact_mod_cast h

private theorem euclideanProductNatCostCastAddLe {u v w : ℕ} (h : u ≤ v + w) :
    (u : ℝ) ≤ (v : ℝ) + (w : ℝ) := by
  exact_mod_cast h

private theorem euclideanProductConditionalPrecision_pointOracle_index_le
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n))
    (ct : ℝ)
    (htransfer :
      ∀ u v : BitString,
        (oracleComplexity (oracleJoin A (pointOracle y)) u : ℝ) ≤
          (oraclePrefixComplexityNat A u v : ℝ) +
            (oracleComplexity (oracleJoin A (pointOracle y)) v : ℝ) + ct)
    (x : EuclideanSpace ℝ (Fin m)) (q r j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius r) :
    (precisionComplexityNat (euclideanPresentation m)
        (oracleJoin A (pointOracle y)) x (dyadicRadius q) : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
        (oracleComplexity (oracleJoin A (pointOracle y))
            (natBits (euclideanCanonicalIndex n j)) : ℝ) + ct := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨i, hi, hcondition⟩ :=
    conditionalPrecisionComplexityNat_output_for_condition
      m n hm hn A x y q r j hj
  let u : BitString := natBits (euclideanCanonicalIndex m i)
  let v : BitString := natBits (euclideanCanonicalIndex n j)
  have hconditionReal :
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) :=
    euclideanProductNatCostCastLe hcondition
  have houtputNat :
      precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) ≤ oracleComplexity B u :=
    euclideanPrecisionComplexity_le_canonical B m x q i hi
  have houtputReal :
      (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) : ℝ) ≤ (oracleComplexity B u : ℝ) :=
    euclideanProductNatCostCastLe houtputNat
  calc
    (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) : ℝ) ≤
      (oracleComplexity B u : ℝ) := houtputReal
    _ ≤ (oraclePrefixComplexityNat A u v : ℝ) +
          (oracleComplexity B v : ℝ) + ct := htransfer u v
    _ ≤ (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
          (oracleComplexity B v : ℝ) + ct := by
            linarith [hconditionReal]

private theorem euclideanProductPointOracleCanonicalIndexLog
    (A : Set ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∃ d : ℝ, ∀ r : ℕ,
      (oracleComplexity (oracleJoin A (pointOracle y))
          (natBits (euclideanCanonicalIndex n (euclideanPointIndex y r))) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + d := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨cc, hcanonical⟩ :=
    oracle_euclideanCanonicalIndex_cost B n
  obtain ⟨cj, hjoin⟩ :=
    oracle_monotonicity (pointOracle y) B
      (oracle_joins_right A (pointOracle y))
  obtain ⟨cy, hpoint⟩ := euclideanPointIndex_complexity_log y
  refine ⟨(cc : ℝ) + (cj : ℝ) + cy, ?_⟩
  intro r
  let j : ℕ := euclideanPointIndex y r
  have hcanonicalNat :
      oracleComplexity B (natBits (euclideanCanonicalIndex n j)) ≤
        oracleNatComplexity B j + cc := hcanonical j
  have hcanonicalReal :
      (oracleComplexity B (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
        (oracleNatComplexity B j : ℝ) + (cc : ℝ) :=
    euclideanProductNatCostCastAddLe hcanonicalNat
  have hjoinNat :
      oracleNatComplexity B j ≤
        oracleNatComplexity (pointOracle y) j + cj := by
    simpa only [oracleNatComplexity] using hjoin (natBits j)
  have hjoinReal :
      (oracleNatComplexity B j : ℝ) ≤
        (oracleNatComplexity (pointOracle y) j : ℝ) + (cj : ℝ) :=
    euclideanProductNatCostCastAddLe hjoinNat
  have hpointReal :
      (oracleNatComplexity (pointOracle y) j : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + cy := hpoint r
  change
    (oracleComplexity B (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + ((cc : ℝ) + (cj : ℝ) + cy)
  linarith only [hcanonicalReal, hjoinReal, hpointReal]

private theorem euclideanProductLogbSuccLe (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  simp only [Real.logb]
  apply div_le_div_of_nonneg_right
  · apply Real.log_le_log
    · positivity
    · linarith
  · exact Real.log_nonneg (by norm_num)


private theorem euclideanProduct_pointOracle_precision_two
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m))
        (q r : ℕ), q ≤ r →
          (precisionComplexityNat (euclideanPresentation m)
            (oracleJoin A (pointOracle y))
            x (dyadicRadius q) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A
            x y q r : ℝ) +
            2 * Real.logb 2 ((r : ℝ) + 2) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨ct, htransfer⟩ :=
    euclideanProductOracleComplexity_le_conditional_with_oracle A B
      (oracle_joins A (pointOracle y))
  obtain ⟨d, hpointIndex⟩ :=
    euclideanProductPointOracleCanonicalIndexLog A y
  let c₀ : ℝ := ct + d
  refine ⟨max c₀ 0, le_max_right _ _, ?_⟩
  intro x q r hqr
  have hj :
      dist ((euclideanPresentation n).ι (euclideanPointIndex y r)) y <
        dyadicRadius r := euclideanPointIndex_spec y r
  have hcost :=
    euclideanProductConditionalPrecision_pointOracle_index_le
      m n hm hn A y ct htransfer x q r
      (euclideanPointIndex y r) hj
  have hindex := hpointIndex r
  have hlog := euclideanProductLogbSuccLe r
  have hconst : ct + d ≤ max c₀ 0 := by
    dsimp only [c₀]
    exact le_max_left _ _
  change
    (precisionComplexityNat (euclideanPresentation m) B x
      (dyadicRadius q) : ℝ) ≤
    (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
      2 * Real.logb 2 ((r : ℝ) + 2) + max c₀ 0
  linarith only [hcost, hindex, hlog, hconst]

/-- For one fixed condition point the joint description contains
the relative output information and the condition information,
up to twenty logarithms. Lutz (2017), Theorem 4 and equation (9). -/
theorem euclideanProduct_precision_relative_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation n)
          A y (dyadicRadius r) : ℝ) +
        (precisionComplexityNat (euclideanPresentation m)
          (oracleJoin A (pointOracle y))
          x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n))
          A (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        20 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain_with_conditionCode m n hm hn A
  obtain ⟨cOracle, hcOracle, hOracle⟩ :=
    euclideanProduct_pointOracle_precision_two
      m n hm hn A y
  obtain ⟨M, hM, hLinear⟩ :=
    euclideanProduct_condition_grid_linear n A y
  let C : ℝ :=
    |cChain| + cOracle + 2 * |Real.logb 2 M|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x r
  have hPoint := hOracle x r r le_rfl
  have hChainAt := (hChain x y r).2
  have hGrid :=
    oracle_coarseGrid_complexity_log_of_linear_bound
      A n M hM y r (hLinear r)
  dsimp only [C]
  linarith only [hPoint, hChainAt, hGrid,
    le_abs_self cChain, le_abs_self (Real.logb 2 M)]


private theorem euclideanProductPacking_log_over_precision :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (nhds 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have hh := hleft.mul hright
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem euclideanProductPacking_log_overhead
    (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (nhds 0) := by
  have hh :=
    (euclideanProductPacking_log_over_precision.const_mul
      (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at hh
  refine hh.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem euclideanProductPacking_overhead_zero
    (C c : ℝ) :
    Tendsto (fun k : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
          ((k + 1 : ℕ) : ℝ))) atTop
      (nhds (0 : ℝ≥0∞)) := by
  have hsucc :
      Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hh :=
    (euclideanProductPacking_log_overhead C c).comp hsucc
  have hreal :
      Tendsto (fun k : ℕ =>
        (C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + c) /
          ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def] using hh
  simpa using ENNReal.tendsto_ofReal hreal

private theorem euclideanProductPacking_nat_div
    (a b r : ℕ) (C c : ℝ) (hr : 0 < r)
    (hcost : (a : ℝ) ≤ (b : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + c) :
    (a : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (b : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + c) /
            (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv :
      (a : ℝ) / (r : ℝ) ≤
        (b : ℝ) / (r : ℝ) +
        (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
    have hh :=
      div_le_div_of_nonneg_right hcost hrpos.le
    calc
      (a : ℝ) / (r : ℝ) ≤
          ((b : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := hh
      _ = (b : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
        ring
  calc
    (a : ℝ≥0∞) / (r : ℝ≥0∞) =
        ENNReal.ofReal ((a : ℝ) / (r : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos hrpos]
          simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          ((b : ℝ) / (r : ℝ) +
            (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((b : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) /
              (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]

private theorem euclideanProductPacking_nat_sum_div
    (a b c r : ℕ) (D : ℝ) (hr : 0 < r)
    (hcost : (a : ℝ) ≤
      (b : ℝ) + (c : ℝ) +
        16 * Real.logb 2 ((r : ℝ) + 2) + D) :
    (a : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (b : ℝ≥0∞) / (r : ℝ≥0∞) +
        (c : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((16 * Real.logb 2 ((r : ℝ) + 2) + D) /
            (r : ℝ)) := by
  have hcost' : (a : ℝ) ≤
      ((b + c : ℕ) : ℝ) +
        16 * Real.logb 2 ((r : ℝ) + 2) + D := by
    simpa only [Nat.cast_add] using hcost
  have hh :=
    euclideanProductPacking_nat_div a (b + c) r 16 D hr hcost'
  simpa only [Nat.cast_add, ENNReal.add_div] using hh

private theorem euclideanProductPacking_nat_chain_div
    (a b c r : ℕ) (D : ℝ) (hr : 0 < r)
    (hcost : (a : ℝ) + (b : ℝ) ≤
      (c : ℝ) + 20 * Real.logb 2 ((r : ℝ) + 2) + D) :
    (a : ℝ≥0∞) / (r : ℝ≥0∞) +
        (b : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      (c : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((20 * Real.logb 2 ((r : ℝ) + 2) + |D|) /
            (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast hr
  have ha : 0 ≤ (a : ℝ) / (r : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hb : 0 ≤ (b : ℝ) / (r : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hdiv :
      (a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ) ≤
        (c : ℝ) / (r : ℝ) +
          (20 * Real.logb 2 ((r : ℝ) + 2) + |D|) /
            (r : ℝ) := by
    have hc :
        (a : ℝ) + (b : ℝ) ≤
          (c : ℝ) +
            20 * Real.logb 2 ((r : ℝ) + 2) + |D| := by
      linarith only [hcost, le_abs_self D]
    have hh := div_le_div_of_nonneg_right hc hrpos.le
    calc
      (a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ) =
          ((a : ℝ) + (b : ℝ)) / (r : ℝ) := by ring
      _ ≤ ((c : ℝ) +
            20 * Real.logb 2 ((r : ℝ) + 2) + |D|) / (r : ℝ) := hh
      _ = (c : ℝ) / (r : ℝ) +
          (20 * Real.logb 2 ((r : ℝ) + 2) + |D|) / (r : ℝ) := by ring
  calc
    (a : ℝ≥0∞) / (r : ℝ≥0∞) +
        (b : ℝ≥0∞) / (r : ℝ≥0∞) =
      ENNReal.ofReal
        ((a : ℝ) / (r : ℝ) + (b : ℝ) / (r : ℝ)) := by
          rw [ENNReal.ofReal_add ha hb,
            ENNReal.ofReal_div_of_pos hrpos,
            ENNReal.ofReal_div_of_pos hrpos]
          simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
        ((c : ℝ) / (r : ℝ) +
          (20 * Real.logb 2 ((r : ℝ) + 2) + |D|) /
            (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((c : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((20 * Real.logb 2 ((r : ℝ) + 2) + |D|) /
              (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hrpos]
      simp only [ENNReal.ofReal_natCast]

private theorem euclideanProductPacking_lower_dyadic
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).1 =
      liminf (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n)
          A z (dyadicRadius (k + 1)) : ℝ≥0∞) /
          ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
  exact staticPointDimension_dyadic_succ_liminf n A z

private theorem euclideanProductPacking_upper_dyadic
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).2 =
      limsup (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n)
          A z (dyadicRadius (k + 1)) : ℝ≥0∞) /
          ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation n) A z).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity
            (euclideanPresentation n) A z (dyadicRadius r))
          atTop :=
    dimension_along_scales_upper
      (euclideanPresentation n) A z dyadicRadius
      (fun r => dyadicRadius_pos r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  rw [hscales]
  calc
    limsup (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n)
          A z (dyadicRadius r)) atTop =
      limsup (fun k : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation n)
          A z (dyadicRadius (k + 1))) atTop :=
      (limsup_nat_add _ 1).symm
    _ = _ := by
      congr 1
      funext k
      rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation n) A z (k + 1) (by omega)]
      have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      simp only [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast]

private theorem euclideanProductPacking_liminf_add_upper
    (u v : ℕ → ℝ≥0∞) :
    liminf (fun k => u k + v k) atTop ≤
      liminf u atTop + limsup v atTop := by
  let V : ℕ → ℝ≥0∞ := fun N => ⨆ k ≥ N, v k
  have htail (N : ℕ) :
      liminf (fun k => u k + v k) atTop ≤
        liminf u atTop + V N := by
    have hEvt : ∀ᶠ k : ℕ in atTop, v k ≤ V N := by
      filter_upwards [eventually_ge_atTop N] with k hk
      exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    have hmono :
        liminf (fun k => u k + v k) atTop ≤
          liminf (fun k => u k + V N) atTop :=
      liminf_le_liminf
        (hEvt.mono fun _ hk => add_le_add le_rfl hk)
        (by isBoundedDefault) (by isBoundedDefault)
    exact hmono.trans_eq
      (liminf_add_const atTop u (V N)
        (by isBoundedDefault) (by isBoundedDefault))
  have hSup : limsup v atTop = ⨅ N : ℕ, V N := by
    simpa only [V] using
      (Filter.limsup_eq_iInf_iSup_of_nat (u := v))
  calc
    liminf (fun k => u k + v k) atTop ≤
        ⨅ N : ℕ, liminf u atTop + V N := le_iInf htail
    _ = liminf u atTop + (⨅ N : ℕ, V N) :=
      (ENNReal.add_iInf
        (a := liminf u atTop) (f := V)).symm
    _ = liminf u atTop + limsup v atTop := by rw [hSup]

private theorem euclideanProductPacking_limsup_add_lower
    (u v : ℕ → ℝ≥0∞) :
    limsup u atTop + liminf v atTop ≤
      limsup (fun k => u k + v k) atTop := by
  let V : Set ℝ≥0∞ :=
    {b | ∀ᶠ k : ℕ in atTop, b ≤ v k}
  have hV : liminf v atTop = ⨆ b : V, b.1 := by
    rw [Filter.liminf_eq]
    apply le_antisymm
    · apply sSup_le
      intro b hb
      exact le_iSup_of_le ⟨b, hb⟩ le_rfl
    · apply iSup_le
      intro b
      exact le_sSup b.2
  have : Nonempty V :=
    ⟨⟨0, Eventually.of_forall (fun _ => bot_le)⟩⟩
  calc
    limsup u atTop + liminf v atTop =
        limsup u atTop + ⨆ b : V, b.1 := by rw [hV]
    _ = ⨆ b : V, limsup u atTop + b.1 := by
      rw [ENNReal.add_iSup]
    _ ≤ limsup (fun k => u k + v k) atTop := by
      apply iSup_le
      intro b
      have hmono :
          limsup (fun k => u k + b.1) atTop ≤
            limsup (fun k => u k + v k) atTop :=
        limsup_le_limsup
          (b.2.mono fun k hk => add_le_add le_rfl hk)
          (by isBoundedDefault) (by isBoundedDefault)
      have hconst :
          limsup (fun k => u k + b.1) atTop =
            limsup u atTop + b.1 :=
        limsup_add_const atTop u b.1
          (by isBoundedDefault) (by isBoundedDefault)
      exact hconst ▸ hmono

/-- The upper limit of a sum of nonnegative extended-real sequences
does not exceed the sum of the upper limits. The argument uses
the directed dyadic tails, without a countable-intersection
filter hypothesis. Lutz (2017), Theorem 4. -/
private theorem euclideanProductPacking_limsup_add_upper
    (u v : ℕ → ℝ≥0∞) :
    limsup (fun k => u k + v k) atTop ≤
      limsup u atTop + limsup v atTop := by
  let U : ℕ → ℝ≥0∞ := fun N => ⨆ k ≥ N, u k
  let V : ℕ → ℝ≥0∞ := fun N => ⨆ k ≥ N, v k
  have hu (N k : ℕ) (hk : N ≤ k) : u k ≤ U N := by
    exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
  have hv (N k : ℕ) (hk : N ≤ k) : v k ≤ V N := by
    exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
  have htail (N : ℕ) :
      limsup (fun k => u k + v k) atTop ≤ U N + V N := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact add_le_add (hu N k hk) (hv N k hk)
  have huMono (N M : ℕ) (hNM : N ≤ M) : U M ≤ U N := by
    apply iSup_le
    intro k
    apply iSup_le
    intro hk
    exact le_iSup_of_le k
      (le_iSup_of_le (hNM.trans hk) le_rfl)
  have hvMono (N M : ℕ) (hNM : N ≤ M) : V M ≤ V N := by
    apply iSup_le
    intro k
    apply iSup_le
    intro hk
    exact le_iSup_of_le k
      (le_iSup_of_le (hNM.trans hk) le_rfl)
  have hSupU : limsup u atTop = ⨅ N : ℕ, U N := by
    simpa only [U] using
      (Filter.limsup_eq_iInf_iSup_of_nat (u := u))
  have hSupV : limsup v atTop = ⨅ N : ℕ, V N := by
    simpa only [V] using
      (Filter.limsup_eq_iInf_iSup_of_nat (u := v))
  calc
    limsup (fun k => u k + v k) atTop ≤
        ⨅ N : ℕ, U N + V N := le_iInf htail
    _ = (⨅ N : ℕ, U N) + (⨅ N : ℕ, V N) := by
      symm
      apply ENNReal.iInf_add_iInf
      intro N M
      refine ⟨max N M, ?_⟩
      exact add_le_add
        (huMono N (max N M) (le_max_left N M))
        (hvMono M (max N M) (le_max_right N M))
    _ = limsup u atTop + limsup v atTop := by rw [hSupU, hSupV]

/-- The joint lower effective dimension does not exceed the
lower dimension of the first coordinate plus the strong
dimension of the second coordinate.
Lutz (2017), Theorem 9, inequality (8), pointwise step. -/
theorem euclideanProduct_pointwise_mixed_upper
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).1 ≤
      (staticPointDimensions (euclideanPresentation m) A x).1 +
      (staticPointDimensions (euclideanPresentation n) A y).2 := by
  obtain ⟨C, hC, hFin⟩ :=
    euclideanProduct_precision_subadditive m n hm hn A
  let X : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation m) A
      x (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let Y : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n) A
      y (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let J : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((16 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + C) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) : J k ≤ X k + Y k + D k := by
    dsimp only [J, X, Y, D]
    exact euclideanProductPacking_nat_sum_div _ _ _ (k + 1) C
      (by omega) (hFin x y (k + 1))
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanProductPacking_overhead_zero 16 C
  calc
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).1 = liminf J atTop := by
      rw [euclideanProductPacking_lower_dyadic]
    _ ≤ liminf (fun k => (X k + Y k) + D k) atTop :=
      liminf_le_liminf (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun k => X k + Y k) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero hZero _
    _ ≤ liminf X atTop + limsup Y atTop :=
      euclideanProductPacking_liminf_add_upper X Y
    _ = (staticPointDimensions (euclideanPresentation m) A x).1 +
        (staticPointDimensions (euclideanPresentation n) A y).2 := by
      rw [euclideanProductPacking_lower_dyadic,
        euclideanProductPacking_upper_dyadic]

/-- The strong joint effective dimension does not exceed the
sum of the two marginal strong effective dimensions.
Lutz (2017), Theorem 9, inequality (10), pointwise step. -/
theorem euclideanProduct_pointwise_strong_upper
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 ≤
      (staticPointDimensions (euclideanPresentation m) A x).2 +
      (staticPointDimensions (euclideanPresentation n) A y).2 := by
  obtain ⟨C, hC, hFin⟩ :=
    euclideanProduct_precision_subadditive m n hm hn A
  let X : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation m) A
      x (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let Y : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n) A
      y (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let J : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((16 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + C) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) : J k ≤ X k + Y k + D k := by
    dsimp only [J, X, Y, D]
    exact euclideanProductPacking_nat_sum_div _ _ _ (k + 1) C
      (by omega) (hFin x y (k + 1))
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanProductPacking_overhead_zero 16 C
  calc
    (staticPointDimensions (euclideanPresentation (m + n)) A
        (euclideanAppend x y)).2 = limsup J atTop := by
      rw [euclideanProductPacking_upper_dyadic]
    _ ≤ limsup (fun k => (X k + Y k) + D k) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup (fun k => X k + Y k) atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hZero _
    _ ≤ limsup X atTop + limsup Y atTop :=
      euclideanProductPacking_limsup_add_upper X Y
    _ = (staticPointDimensions (euclideanPresentation m) A x).2 +
        (staticPointDimensions (euclideanPresentation n) A y).2 := by
      simpa only [X, Y] using
        (congrArg₂ (fun a b : ℝ≥0∞ => a + b)
          (euclideanProductPacking_upper_dyadic m A x).symm
          (euclideanProductPacking_upper_dyadic n A y).symm)

/-- The upper point dimension of the concatenated point
dominates the strong dimension of the condition and the lower
dimension of the output relative to the condition's point oracle.
Lutz (2017), Theorem 9, inequality (9), y-first chain estimate. -/
theorem euclideanProduct_pointwise_mixed_strong_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A y).2 +
      (staticPointDimensions (euclideanPresentation m)
        (oracleJoin A (pointOracle y)) x).1 ≤
    (staticPointDimensions (euclideanPresentation (m + n)) A
      (euclideanAppend x y)).2 := by
  obtain ⟨C, hC, hFin⟩ :=
    euclideanProduct_precision_relative_lower m n hm hn A y
  let B : Set ℕ := oracleJoin A (pointOracle y)
  let X : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation m) B
      x (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let Y : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation n) A
      y (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let J : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((20 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + |C|) /
        ((k + 1 : ℕ) : ℝ))
  have hAt (k : ℕ) : Y k + X k ≤ J k + D k := by
    dsimp only [Y, X, J, D]
    exact euclideanProductPacking_nat_chain_div
      _ _ _ (k + 1) C (by omega)
      (hFin x (k + 1))
  have hZero : Tendsto D atTop (nhds (0 : ℝ≥0∞)) :=
    euclideanProductPacking_overhead_zero 20 |C|
  calc
    (staticPointDimensions (euclideanPresentation n) A y).2 +
        (staticPointDimensions (euclideanPresentation m) B x).1 =
      limsup Y atTop + liminf X atTop := by
        rw [euclideanProductPacking_upper_dyadic,
          euclideanProductPacking_lower_dyadic]
    _ ≤ limsup (fun k => Y k + X k) atTop :=
      euclideanProductPacking_limsup_add_lower Y X
    _ ≤ limsup (fun k => J k + D k) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup J atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hZero _
    _ = (staticPointDimensions (euclideanPresentation (m + n))
          A (euclideanAppend x y)).2 := by
        rw [euclideanProductPacking_upper_dyadic]



/-- The Hausdorff dimension of a Euclidean product is at most
the Hausdorff dimension of its first factor plus the packing
dimension of its second factor. The same oracle attains both
factor bounds. Lutz (2017), Theorem 9, inequality (8). -/
theorem euclideanProduct_dimension_hausdorff_upper
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n E F) ≤
      dimH E + metricPackingDimension F := by
  obtain ⟨AE, _, hAE⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation m) E (∅ : Set ℕ)
  obtain ⟨AF, _, hAF⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation n) F (∅ : Set ℕ)
  let A : Set ℕ := oracleJoin AE AF
  have hE :
      dimH E =
        ⨆ x ∈ E,
          (staticPointDimensions (euclideanPresentation m)
            A x).1 :=
    (hAE A (oracle_joins AE AF)).1
  have hF :
      metricPackingDimension F =
        ⨆ y ∈ F,
          (staticPointDimensions (euclideanPresentation n)
            A y).2 :=
    (hAF A (oracle_joins_right AE AF)).2
  have hSup :
      (⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).1) ≤
      dimH E + metricPackingDimension F := by
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (euclideanProductSet_mem_iff m n E F z).mp hz
    subst z
    calc
      (staticPointDimensions (euclideanPresentation (m + n))
          A (euclideanAppend x y)).1 ≤
        (staticPointDimensions (euclideanPresentation m) A x).1 +
          (staticPointDimensions (euclideanPresentation n) A y).2 :=
        euclideanProduct_pointwise_mixed_upper m n hm hn A x y
      _ ≤ (⨆ u ∈ E,
            (staticPointDimensions (euclideanPresentation m) A u).1) +
          (⨆ v ∈ F,
            (staticPointDimensions (euclideanPresentation n) A v).2) := by
        apply add_le_add
        · exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
        · exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
      _ = dimH E + metricPackingDimension F := by
        rw [← hE, ← hF]
  calc
    dimH (euclideanProductSet m n E F) =
      ⨅ A : Set ℕ,
        ⨆ z ∈ euclideanProductSet m n E F,
          (staticPointDimensions (euclideanPresentation (m + n))
            A z).1 :=
      classicalPointToSet
        (euclideanPresentation (m + n))
        (euclideanProductSet m n E F)
    _ ≤ ⨆ z ∈ euclideanProductSet m n E F,
          (staticPointDimensions (euclideanPresentation (m + n))
            A z).1 :=
      iInf_le _ A
    _ ≤ dimH E + metricPackingDimension F := hSup

private theorem euclideanProductPacking_iSup_subtype
    {α β : Type*} [CompleteLattice β]
    (S : Set α) (f : α → β) :
    (⨆ x : {x // x ∈ S}, f x.1) = ⨆ x ∈ S, f x := by
  apply le_antisymm
  · apply iSup_le
    intro x
    exact le_iSup_of_le x.1 (le_iSup_of_le x.2 le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    exact le_iSup_of_le (⟨x, hx⟩ : {x // x ∈ S}) le_rfl

/-- For each oracle the product contains joint points whose
strong dimension has supremum at least the Hausdorff dimension
of E plus the packing dimension of F; first choose the
strong-information point in F, then relativize E to that point.
Lutz (2017), Theorem 9, inequality (9), oracle-supremum step. -/
theorem euclideanProduct_high_strong_point_sup
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty)
    (A : Set ℕ) :
    dimH E + metricPackingDimension F ≤
      ⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).2 := by
  let XE := {x : EuclideanSpace ℝ (Fin m) // x ∈ E}
  let YF := {y : EuclideanSpace ℝ (Fin n) // y ∈ F}
  obtain ⟨x₀, hx₀⟩ := hE
  obtain ⟨y₀, hy₀⟩ := hF
  let : Nonempty XE := ⟨⟨x₀, hx₀⟩⟩
  let : Nonempty YF := ⟨⟨y₀, hy₀⟩⟩
  have hFsup :
      metricPackingDimension F ≤
        ⨆ y : YF,
          (staticPointDimensions (euclideanPresentation n)
            A y.1).2 := by
    calc
      metricPackingDimension F ≤
        ⨆ y ∈ F,
          (staticPointDimensions (euclideanPresentation n)
            A y).2 :=
        packingLeSupPointDimension (euclideanPresentation n) F A
      _ = _ := by
        symm
        exact euclideanProductPacking_iSup_subtype F
          (fun y =>
            (staticPointDimensions (euclideanPresentation n)
              A y).2)
  have hEsup (y : YF) :
      dimH E ≤
        ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation m)
            (oracleJoin A (pointOracle y.1)) x.1).1 := by
    calc
      dimH E ≤
        ⨆ x ∈ E,
          (staticPointDimensions (euclideanPresentation m)
            (oracleJoin A (pointOracle y.1)) x).1 :=
        hausdorffLeSupPointDimension
          (euclideanPresentation m) E
          (oracleJoin A (pointOracle y.1))
      _ = _ := by
        symm
        exact euclideanProductPacking_iSup_subtype E
          (fun x =>
            (staticPointDimensions (euclideanPresentation m)
              (oracleJoin A (pointOracle y.1)) x).1)
  have hEach (y : YF) :
      (staticPointDimensions (euclideanPresentation n) A y.1).2 +
        dimH E ≤
      ⨆ x : XE,
        (staticPointDimensions (euclideanPresentation (m + n)) A
          (euclideanAppend x.1 y.1)).2 := by
    calc
      (staticPointDimensions (euclideanPresentation n) A y.1).2 +
          dimH E ≤
        (staticPointDimensions (euclideanPresentation n) A y.1).2 +
          (⨆ x : XE,
            (staticPointDimensions (euclideanPresentation m)
              (oracleJoin A (pointOracle y.1)) x.1).1) :=
        add_le_add le_rfl (hEsup y)
      _ = ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation n) A y.1).2 +
            (staticPointDimensions (euclideanPresentation m)
              (oracleJoin A (pointOracle y.1)) x.1).1 := by
        rw [ENNReal.add_iSup]
      _ ≤ ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n)) A
            (euclideanAppend x.1 y.1)).2 := by
        apply iSup_le
        intro x
        exact le_iSup_of_le x
          (euclideanProduct_pointwise_mixed_strong_lower
            m n hm hn A x.1 y.1)
  have hJoint :
      metricPackingDimension F + dimH E ≤
        ⨆ y : YF, ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n))
            A (euclideanAppend x.1 y.1)).2 := by
    calc
      metricPackingDimension F + dimH E ≤
          (⨆ y : YF,
            (staticPointDimensions (euclideanPresentation n)
              A y.1).2) + dimH E :=
        add_le_add hFsup le_rfl
      _ = ⨆ y : YF,
          (staticPointDimensions (euclideanPresentation n)
            A y.1).2 + dimH E := by
        rw [ENNReal.iSup_add]
      _ ≤ ⨆ y : YF, ⨆ x : XE,
          (staticPointDimensions (euclideanPresentation (m + n))
            A (euclideanAppend x.1 y.1)).2 := by
        apply iSup_le
        intro y
        exact le_iSup_of_le y (hEach y)
  calc
    dimH E + metricPackingDimension F =
        metricPackingDimension F + dimH E := add_comm _ _
    _ ≤ ⨆ y : YF, ⨆ x : XE,
        (staticPointDimensions (euclideanPresentation (m + n))
          A (euclideanAppend x.1 y.1)).2 := hJoint
    _ ≤ ⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).2 := by
      apply iSup_le
      intro y
      apply iSup_le
      intro x
      exact le_iSup_of_le (euclideanAppend x.1 y.1)
        (le_iSup_of_le
          (euclideanAppend_mem_productSet x.2 y.2) le_rfl)

/-- The packing dimension of the Euclidean product dominates
the sum of the Hausdorff dimension of E and the packing
dimension of F, without permuting coordinate blocks.
Lutz (2017), Theorem 9, inequality (9). -/
theorem euclideanProduct_dimension_packing_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty) :
    dimH E + metricPackingDimension F ≤
      metricPackingDimension (euclideanProductSet m n E F) := by
  rw [classicalPointToSet_upper
    (euclideanPresentation (m + n))
    (euclideanProductSet m n E F)]
  apply le_iInf
  intro A
  exact euclideanProduct_high_strong_point_sup
    m n hm hn E F hE hF A

/-- Packing dimension is subadditive for Euclidean products.
Lutz (2017), Theorem 9, inequality (10). -/
theorem euclideanProduct_dimension_packing_upper
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension (euclideanProductSet m n E F) ≤
      metricPackingDimension E + metricPackingDimension F := by
  obtain ⟨AE, _, hAE⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation m) E (∅ : Set ℕ)
  obtain ⟨AF, _, hAF⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation n) F (∅ : Set ℕ)
  let A : Set ℕ := oracleJoin AE AF
  have hE :
      metricPackingDimension E =
        ⨆ x ∈ E,
          (staticPointDimensions (euclideanPresentation m)
            A x).2 :=
    (hAE A (oracle_joins AE AF)).2
  have hF :
      metricPackingDimension F =
        ⨆ y ∈ F,
          (staticPointDimensions (euclideanPresentation n)
            A y).2 :=
    (hAF A (oracle_joins_right AE AF)).2
  have hSup :
      (⨆ z ∈ euclideanProductSet m n E F,
        (staticPointDimensions (euclideanPresentation (m + n))
          A z).2) ≤
      metricPackingDimension E + metricPackingDimension F := by
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (euclideanProductSet_mem_iff m n E F z).mp hz
    subst z
    calc
      (staticPointDimensions (euclideanPresentation (m + n))
          A (euclideanAppend x y)).2 ≤
        (staticPointDimensions (euclideanPresentation m) A x).2 +
          (staticPointDimensions (euclideanPresentation n) A y).2 :=
        euclideanProduct_pointwise_strong_upper m n hm hn A x y
      _ ≤ (⨆ u ∈ E,
            (staticPointDimensions (euclideanPresentation m) A u).2) +
          (⨆ v ∈ F,
            (staticPointDimensions (euclideanPresentation n) A v).2) := by
        apply add_le_add
        · exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
        · exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
      _ = metricPackingDimension E +
          metricPackingDimension F := by
        rw [← hE, ← hF]
  calc
    metricPackingDimension (euclideanProductSet m n E F) =
      ⨅ A : Set ℕ,
        ⨆ z ∈ euclideanProductSet m n E F,
          (staticPointDimensions (euclideanPresentation (m + n))
            A z).2 :=
      classicalPointToSet_upper
        (euclideanPresentation (m + n))
        (euclideanProductSet m n E F)
    _ ≤ ⨆ z ∈ euclideanProductSet m n E F,
          (staticPointDimensions (euclideanPresentation (m + n))
            A z).2 :=
      iInf_le _ A
    _ ≤ metricPackingDimension E + metricPackingDimension F :=
      hSup

/-- The Euclidean product of two nonempty sets satisfies the
four Hausdorff and packing dimension inequalities, including
the two mixed bounds.
Lutz (2017), Theorem 9, equations (7)–(10). -/
theorem euclideanProduct_dimension_chain
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty) :
    dimH E + dimH F ≤ dimH (euclideanProductSet m n E F) ∧
    dimH (euclideanProductSet m n E F) ≤
      dimH E + metricPackingDimension F ∧
    dimH E + metricPackingDimension F ≤
      metricPackingDimension (euclideanProductSet m n E F) ∧
    metricPackingDimension (euclideanProductSet m n E F) ≤
      metricPackingDimension E + metricPackingDimension F := by
  exact ⟨euclideanProduct_dimension_lower m n hm hn E F hE hF,
    euclideanProduct_dimension_hausdorff_upper m n hm hn E F,
    euclideanProduct_dimension_packing_lower m n hm hn E F hE hF,
    euclideanProduct_dimension_packing_upper m n hm hn E F⟩

end Kolmogorov.PointToSet
