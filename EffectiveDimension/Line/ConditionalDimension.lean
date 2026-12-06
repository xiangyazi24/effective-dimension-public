/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Analysis.SpecialFunctions.Log.Base


/-!
# Conditional complexity versus complexity relative to the condition's oracle

Lutz–Stull (2020), Lemma 2.7, at two precisions: for a fixed condition point `y`, the
precision-`q` complexity of `x` relative to `A ⊕ pointOracle y` is at most the conditional
precision complexity `K^A_{q,r}(x | y)` plus `C log₂(r+2) + c`, for all `q ≤ r`
(`conditionalPrecisionComplexityNat_pointOracle_two_scales`). Consequently the lower
dimension of `x` relative to `A ⊕ pointOracle p` is at most the conditional dimension
`dim^A(x | p)` (`staticPointDimensions_pointOracle_le_conditionalPointDimension`).

Reference: N. Lutz and D. M. Stull, Bounding the dimension of points on a line, Inform. and
Comput. 275 (2020) 104601, Lemma 2.7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem oracleConditionalMonotonicityNat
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

private theorem oracleComplexity_le_conditional_with_oracle
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity B u : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) +
        (oracleComplexity B v : ℝ) + c := by
  obtain ⟨cm, hmono⟩ :=
    oracleConditionalMonotonicityNat A B hAB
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

private theorem oracle_nat_cost_cast_le {u v : ℕ} (h : u ≤ v) :
    (u : ℝ) ≤ (v : ℝ) := by
  exact_mod_cast h

private theorem oracle_nat_cost_cast_add_le {u v w : ℕ} (h : u ≤ v + w) :
    (u : ℝ) ≤ (v : ℝ) + (w : ℝ) := by
  exact_mod_cast h

private theorem conditionalPrecisionComplexityNat_pointOracle_index_le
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
    oracle_nat_cost_cast_le hcondition
  have houtputNat :
      precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) ≤ oracleComplexity B u :=
    euclideanPrecisionComplexity_le_canonical B m x q i hi
  have houtputReal :
      (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) : ℝ) ≤ (oracleComplexity B u : ℝ) :=
    oracle_nat_cost_cast_le houtputNat
  calc
    (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius q) : ℝ) ≤
      (oracleComplexity B u : ℝ) := houtputReal
    _ ≤ (oraclePrefixComplexityNat A u v : ℝ) +
          (oracleComplexity B v : ℝ) + ct := htransfer u v
    _ ≤ (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
          (oracleComplexity B v : ℝ) + ct := by
            linarith [hconditionReal]

private theorem pointOracle_canonicalIndex_log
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
    oracle_nat_cost_cast_add_le hcanonicalNat
  have hjoinNat :
      oracleNatComplexity B j ≤
        oracleNatComplexity (pointOracle y) j + cj := by
    simpa only [oracleNatComplexity] using hjoin (natBits j)
  have hjoinReal :
      (oracleNatComplexity B j : ℝ) ≤
        (oracleNatComplexity (pointOracle y) j : ℝ) + (cj : ℝ) :=
    oracle_nat_cost_cast_add_le hjoinNat
  have hpointReal :
      (oracleNatComplexity (pointOracle y) j : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + cy := hpoint r
  change
    (oracleComplexity B (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + ((cc : ℝ) + (cj : ℝ) + cy)
  linarith only [hcanonicalReal, hjoinReal, hpointReal]

private theorem logb_nat_succ_le_succ (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  simp only [Real.logb]
  apply div_le_div_of_nonneg_right
  · apply Real.log_le_log
    · positivity
    · linarith
  · exact Real.log_nonneg (by norm_num)

/-- Point-oracle precision complexity at output scale q is bounded by
conditional precision complexity at output scale q and condition scale r,
up to a logarithmic description of r.
See Lutz–Stull (2020), Lemma 2.7. -/
theorem conditionalPrecisionComplexityNat_pointOracle_two_scales
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (q r : ℕ), q ≤ r →
        (precisionComplexityNat (euclideanPresentation m)
            (oracleJoin A (pointOracle y)) x (dyadicRadius q) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨ct, htransfer⟩ :=
    oracleComplexity_le_conditional_with_oracle A B
      (oracle_joins A (pointOracle y))
  obtain ⟨d, hpointIndex⟩ := pointOracle_canonicalIndex_log A y
  let c₀ : ℝ := ct + d
  refine ⟨2, max c₀ 0, by norm_num, le_max_right _ _, ?_⟩
  intro x q r _hqr
  have hj :
      dist ((euclideanPresentation n).ι (euclideanPointIndex y r)) y <
        dyadicRadius r := euclideanPointIndex_spec y r
  have hcost :=
    conditionalPrecisionComplexityNat_pointOracle_index_le
      m n hm hn A y ct htransfer x q r (euclideanPointIndex y r) hj
  have hindex := hpointIndex r
  have hlog := logb_nat_succ_le_succ r
  have hconst : ct + d ≤ max c₀ 0 := by
    dsimp [c₀]
    exact le_max_left _ _
  change
    (precisionComplexityNat (euclideanPresentation m) B x
      (dyadicRadius q) : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y q r : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + max c₀ 0
  linarith only [hcost, hindex, hlog, hconst]

private theorem logarithm_div_precision_tendsto_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto
        (fun r : ℕ =>
          Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtwo : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem logarithmic_overhead_div_tendsto_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have h :
      Tendsto
        (fun r : ℕ =>
          (C / Real.log 2) *
            (Real.log ((r : ℝ) + 2) / (r : ℝ)) +
              c / (r : ℝ))
        atTop (𝓝 ((C / Real.log 2) * 0 + 0)) :=
    (logarithm_div_precision_tendsto_zero.const_mul (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

private theorem ennreal_nat_div_eq (a r : ℕ) (hr : 0 < r) :
    ENNReal.ofReal ((a : ℝ) / (r : ℝ)) =
      (a : ℝ≥0∞) / (r : ℝ≥0∞) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [ENNReal.ofReal_div_of_pos hrpos]
  simp only [ENNReal.ofReal_natCast]

private theorem nat_cost_div_le_conditional
    (M N r : ℕ) (C c : ℝ) (hr : 0 < r)
    (hcost : (M : ℝ) ≤ (N : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + c) :
    ENNReal.ofReal ((M : ℝ) / (r : ℝ)) ≤
      (N : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiv :
      (M : ℝ) / (r : ℝ) ≤
        (N : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by
    calc
      (M : ℝ) / (r : ℝ) ≤
        ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + c) /
          (r : ℝ) :=
        div_le_div_of_nonneg_right hcost hrpos.le
      _ = (N : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ) := by ring
  calc
    ENNReal.ofReal ((M : ℝ) / (r : ℝ)) ≤
      ENNReal.ofReal
        ((N : ℝ) / (r : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((N : ℝ) / (r : ℝ)) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) :=
      ENNReal.ofReal_add_le
    _ = (N : ℝ≥0∞) / (r : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
      rw [ennreal_nat_div_eq N r hr]

private theorem normalizedPrecisionComplexity_pointOracle_le_conditional
    (A : Set ℕ) (x : RealPoint) (p : PlanePoint)
    (C c : ℝ)
    (htransfer :
      ∀ (x : EuclideanSpace ℝ (Fin 1)) (q r : ℕ), q ≤ r →
        (precisionComplexityNat (euclideanPresentation 1)
            (oracleJoin A (pointOracle p)) x (dyadicRadius q) : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 2
              (by decide) (by decide) A x p q r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + c)
    (r : ℕ) (hr : 1 ≤ r) :
    normalizedPrecisionComplexity (euclideanPresentation 1)
        (oracleJoin A (pointOracle p)) x (dyadicRadius r) ≤
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          A x p r r : ℝ≥0∞) / (r : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) := by
  let B : Set ℕ := oracleJoin A (pointOracle p)
  have hcost :
      (precisionComplexityNat (euclideanPresentation 1) B x
          (dyadicRadius r) : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2
            (by decide) (by decide) A x p r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c :=
    htransfer x r r (le_refl r)
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
    (euclideanPresentation 1) B x r hr]
  exact nat_cost_div_le_conditional _ _ r C c (by omega) hcost

private theorem pointOracle_lowerDimension_dyadic_succ
    (B : Set ℕ) (x : RealPoint) :
    (staticPointDimensions (euclideanPresentation 1) B x).1 =
      liminf (fun n : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation 1) B x
          (dyadicRadius (n + 1))) atTop := by
  have hscales :
      (staticPointDimensions (euclideanPresentation 1) B x).1 =
        liminf (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation 1) B x
            (dyadicRadius r)) atTop :=
    dimension_along_scales (euclideanPresentation 1) B x dyadicRadius
      (fun r => by unfold dyadicRadius; positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  rw [hscales]
  exact (liminf_nat_add
    (fun r : ℕ =>
      normalizedPrecisionComplexity (euclideanPresentation 1) B x
        (dyadicRadius r)) 1).symm

private theorem logarithmic_overhead_succ_tendsto_zero (C c : ℝ) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + c) /
          ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hnat_succ :
      Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hreal :
      Tendsto (fun n : ℕ =>
        (C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + c) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (logarithmic_overhead_div_tendsto_zero C c).comp hnat_succ
  simpa using ENNReal.tendsto_ofReal hreal

/-- The lower point dimension relative to the point oracle of the
condition is bounded by diagonal conditional point dimension.
See Lutz–Stull (2020), Lemma 2.7. -/
theorem staticPointDimensions_pointOracle_le_conditionalPointDimension
    (A : Set ℕ) (x : RealPoint) (p : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle p)) x).1 ≤
      conditionalPointDimension A x p := by
  let B : Set ℕ := oracleJoin A (pointOracle p)
  obtain ⟨C, c, hC, hc, htransfer⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) A p
  have hbound (n : ℕ) :
      normalizedPrecisionComplexity (euclideanPresentation 1) B x
          (dyadicRadius (n + 1)) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            A x p (n + 1) (n + 1) : ℝ≥0∞) / (n + 1 : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + c) /
              ((n + 1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (normalizedPrecisionComplexity_pointOracle_le_conditional
        A x p C c htransfer (n + 1) (by omega))
  calc
    (staticPointDimensions (euclideanPresentation 1) B x).1 =
      liminf (fun n : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation 1) B x
          (dyadicRadius (n + 1))) atTop :=
      pointOracle_lowerDimension_dyadic_succ B x
    _ ≤ liminf (fun n : ℕ =>
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            A x p (n + 1) (n + 1) : ℝ≥0∞) / (n + 1 : ℝ≥0∞) +
          ENNReal.ofReal
            ((C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + c) /
              ((n + 1 : ℕ) : ℝ))) atTop := by
      exact liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun n : ℕ =>
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            A x p (n + 1) (n + 1) : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) atTop := by
      exact
        (ENNReal.liminf_add_of_right_tendsto_zero
          (logarithmic_overhead_succ_tendsto_zero C c)
          (fun n : ℕ =>
            (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
                A x p (n + 1) (n + 1) : ℝ≥0∞) / (n + 1 : ℝ≥0∞)))
    _ = conditionalPointDimension A x p := rfl

end Kolmogorov.PointToSet
