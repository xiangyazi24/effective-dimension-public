/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Line.AdvisedPointChain
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import Mathlib.Order.LiminfLimsup

/-!
# Lower bounds for points on lines

Finite-precision estimates and liminf bookkeeping for the dimension
lower bound of Lutz–Stull (2020), Theorem 1.1, from the advised
complexity and enumeration inequalities of Section 3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- A lower bound on the liminf of normalized natural-number costs
gives a linear cost lower bound at all precisions, up to one additive
constant. See Lutz–Stull (2020), proof of Theorem 1.1, Section 3. -/
theorem natural_cost_linear_lower_of_liminf
    (f : ℕ → ℕ) (d : ℝ≥0∞) (hd : d ≠ ⊤)
    (hlim : d ≤
      liminf (fun k : ℕ =>
        (f k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ,
      (d.toReal - ε) * (k : ℝ) - C ≤ (f k : ℝ) := by
  have hdnonneg : 0 ≤ d.toReal := ENNReal.toReal_nonneg
  by_cases hsmall : d.toReal ≤ ε
  · refine ⟨0, ?_⟩
    intro k
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hf : 0 ≤ (f k : ℝ) := Nat.cast_nonneg (f k)
    have hmul :
        (d.toReal - ε) * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall) hk
    linarith only [hmul, hf]
  · have hdgt : ε < d.toReal := lt_of_not_ge hsmall
    have hqnonneg : 0 ≤ d.toReal - ε / 2 := by linarith
    have hq_lt :
        ENNReal.ofReal (d.toReal - ε / 2) < d :=
      (ENNReal.ofReal_lt_iff_lt_toReal hqnonneg hd).2 (by linarith)
    have hevent :
        ∀ᶠ k : ℕ in atTop,
          ENNReal.ofReal (d.toReal - ε / 2) <
            (f k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) :=
      eventually_lt_of_lt_liminf (hq_lt.trans_le hlim)
        (by isBoundedDefault)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    let C : ℝ := (d.toReal + 1) * ((N : ℝ) + 1)
    have hC : 0 ≤ C := by
      dsimp [C]
      positivity
    refine ⟨C, ?_⟩
    intro k
    by_cases hk : N ≤ k
    · have hratio :
          ENNReal.ofReal (d.toReal - ε / 2) <
            (f k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) :=
        hN k hk
      have hdenpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hquot :
          ENNReal.ofReal
              ((f k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
            (f k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hdenpos]
        simp only [ENNReal.ofReal_natCast]
      have hreal :
          d.toReal - ε / 2 <
            (f k : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        ((ENNReal.ofReal_lt_ofReal_iff').mp
          (by simpa only [hquot] using hratio)).1
      have hmul :
          (d.toReal - ε / 2) * ((k : ℝ) + 1) <
            (f k : ℝ) := by
        exact (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp
          (by simpa only [Nat.cast_add, Nat.cast_one] using hreal)
      have hkreal : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcoeff : d.toReal - ε ≤ d.toReal - ε / 2 := by
        linarith
      have hfirst :
          (d.toReal - ε) * (k : ℝ) ≤
            (d.toReal - ε / 2) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hkreal
      have hsecond :
          (d.toReal - ε / 2) * (k : ℝ) ≤
            (d.toReal - ε / 2) * ((k : ℝ) + 1) := by
        nlinarith [hqnonneg]
      linarith only [hfirst, hsecond, hmul, hC]
    · have hkN : k ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge hk)
      have hkreal : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      have hknonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hf : 0 ≤ (f k : ℝ) := Nat.cast_nonneg (f k)
      have hfirst :
          (d.toReal - ε) * (k : ℝ) ≤
            d.toReal * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hknonneg
      have hsecond : d.toReal * (k : ℝ) ≤ C := by
        dsimp [C]
        have hgap :
            0 ≤ d.toReal * ((N : ℝ) - (k : ℝ)) :=
          mul_nonneg hdnonneg (sub_nonneg.mpr hkreal)
        nlinarith only [hgap, hdnonneg, hkreal]
      linarith only [hfirst, hsecond, hf]

/-- The cap, the advised point-chain inequality and conditional preservation
give a finite-precision lower bound for the point on a line when the
advised triple satisfies the stated enumeration bound. The remaining
constant is independent of the precision and of the cap advice.
See Lutz–Stull (2020), Lemmas 3.1–3.3, Theorem 1.1. -/
theorem linePoint_precision_lower_of_enumeration
    (A : Set ℕ) (a b x η ρ : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, ∀ (r : ℕ) (D : ℝ),
      η * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius r) : ℝ) →
      (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r
          (advisedCapAdvice 2 (by decide) A
            (lineParameters a b) η r) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r
          (advisedCapAdvice 2 (by decide) A
            (lineParameters a b) η r) : ℝ) +
        ρ * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D →
      η * (r : ℝ) +
          (conditionalPrecisionComplexityNat 1 2
            (by decide) (by decide) A
            (euclideanOne x) (lineParameters a b) r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (linePoint a b x) (dyadicRadius r) : ℝ) +
          ρ * (r : ℝ) +
          (C + D) * Real.logb 2 ((r : ℝ) + 2) + (C + D) := by
  let p : PlanePoint := lineParameters a b
  let y : RealPoint := euclideanOne x
  let w : PlanePoint := linePoint a b x
  obtain ⟨cCap, hCap⟩ :=
    advisedCapAdvice_profile 2 (by decide) A p η hη
  obtain ⟨cPres, hPres⟩ :=
    advisedCap_condition_preservation
      1 2 (by decide) (by decide) A p η hη
  obtain ⟨cChain, hChain⟩ :=
    euclideanPointChain_with_advice
      1 2 (by decide) (by decide) A y p
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let C : ℝ :=
    |cCap| + |cPres| + |cChain| + (cIgnore : ℝ) + 2
  refine ⟨C, ?_⟩
  intro r D hηr hEnumer
  let σ : BitString := advisedCapAdvice 2 (by decide) A p η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let kp : ℝ := (advisedPrecisionComplexityNat 2 A p r σ : ℝ)
  let kc : ℝ :=
    (advisedConditionalPrecisionComplexityNat 1 2
      (by decide) (by decide) A y p r r σ : ℝ)
  let ku : ℝ :=
    (conditionalPrecisionComplexityNat 1 2
      (by decide) (by decide) A y p r r : ℝ)
  let kt : ℝ :=
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ)
  let ks : ℝ :=
    (advisedPrecisionComplexityNat 2 A w r σ : ℝ)
  let kb : ℝ :=
    (precisionComplexityNat (euclideanPresentation 2)
      A w (dyadicRadius r) : ℝ)
  have hLog : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hCapAt := (hCap r).2 r (le_refl r)
  have hMin :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2)
          A p (dyadicRadius r) : ℝ) = η * (r : ℝ) :=
    min_eq_left hηr
  rw [hMin] at hCapAt
  have hCapBound :
      η * (r : ℝ) ≤ kp + cCap * L + cCap := by
    change |kp - η * (r : ℝ)| ≤
      cCap * L + cCap at hCapAt
    have hlow := (abs_le.mp hCapAt).1
    linarith only [hlow]
  have hPresBound : ku ≤ kc + cPres * L + cPres := by
    exact hPres y r r
  have hChainBound : kp + kc ≤ kt + cChain * L + cChain := by
    exact (hChain σ r).2
  have hEnumBound : kt ≤ ks + ρ * (r : ℝ) + D * L + D := by
    exact hEnumer
  have hIgnoreBound : ks ≤ kb + (cIgnore : ℝ) := by
    have hi := hIgnore σ w r
    dsimp only [ks, kb]
    exact_mod_cast hi
  have hCoeff : cCap + cPres + cChain ≤ C := by
    dsimp [C]
    have hci : (0 : ℝ) ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
    linarith [le_abs_self cCap, le_abs_self cPres,
      le_abs_self cChain]
  have hConst :
      cCap + cPres + cChain + (cIgnore : ℝ) ≤ C := by
    dsimp [C]
    linarith [le_abs_self cCap, le_abs_self cPres,
      le_abs_self cChain]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff hLog
  change
    η * (r : ℝ) + ku ≤
      kb + ρ * (r : ℝ) + (C + D) * L + (C + D)
  linarith only [hCapBound, hPresBound, hChainBound, hEnumBound,
    hIgnoreBound, hScaled, hConst]

/-- The conditional lower dimension bound of Lutz–Stull (2020),
Theorem 1.1, implies its point-oracle form by Lemma 2.7. -/
theorem linePoint_dimension_lower_of_conditional
    (A : Set ℕ) (a b x : ℝ)
    (hConditional :
      conditionalPointDimension A
          (euclideanOne x) (lineParameters a b) +
        min
          (staticPointDimensions (euclideanPresentation 2) A
            (lineParameters a b)).1
          (staticPointDimensions (euclideanPresentation 1)
            (lineParameterOracle A a b) (euclideanOne x)).1 ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b x)).1) :
    (staticPointDimensions (euclideanPresentation 1)
        (lineParameterOracle A a b) (euclideanOne x)).1 +
      min
        (staticPointDimensions (euclideanPresentation 2) A
          (lineParameters a b)).1
        (staticPointDimensions (euclideanPresentation 1)
          (lineParameterOracle A a b) (euclideanOne x)).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (linePoint a b x)).1 := by
  have hOracle :=
    staticPointDimensions_pointOracle_le_conditionalPointDimension
      A (euclideanOne x) (lineParameters a b)
  change
    (staticPointDimensions (euclideanPresentation 1)
      (lineParameterOracle A a b) (euclideanOne x)).1 ≤
        conditionalPointDimension A
          (euclideanOne x) (lineParameters a b) at hOracle
  exact (add_le_add hOracle le_rfl).trans hConditional

end Kolmogorov.PointToSet
