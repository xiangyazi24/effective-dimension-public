/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Precision complexity of points near short dyadic rationals

A real number lying within `2⁻ʳ` of a dyadic rational with `a` binary digits
and bounded size has precision complexity at most `a` plus logarithmic terms,
uniformly in the precision `r`. In the plane the same holds for a point whose
second coordinate is near such a rational, with the first coordinate costing
`r` bits.

Reference: R. O. Davies, "Two counterexamples concerning Hausdorff
dimensions of projections" (1979), as adapted to effective dimension by
D. M. Stull, *Optimal Oracles for Point-to-Set Principles*, Theorem 29.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

private theorem daviesLogb_two_pow (n : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private theorem daviesLogb_le_self (a : ℕ) :
    Real.logb 2 ((a : ℝ) + 2) ≤ (a : ℝ) + 2 := by
  have hn : a + 2 < 2 ^ (a + 2) := Nat.lt_two_pow_self
  have hr : (a : ℝ) + 2 ≤ (2 : ℝ) ^ (a + 2) := by
    exact_mod_cast hn.le
  have hh := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (a : ℝ) + 2) hr
  rw [daviesLogb_two_pow] at hh
  push_cast at hh
  exact hh

private theorem daviesLogb_nonneg (a : ℕ) :
    0 ≤ Real.logb 2 ((a : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have h : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith only [h]

/-- The oracle complexity of the code of a one-coordinate dyadic rational
`(e - 2^a) / 2^a` with numerator `e ≤ 2^(a+3)` is `a` plus logarithmic
terms. -/
theorem daviesDyadicCode_complexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a e : ℕ, e ≤ 2 ^ (a + 3) →
      (oracleComplexity A (rationalEuclideanVectorCode 1
        (fun _ => ((e : ℚ) - (2 : ℚ) ^ a) * ((2 : ℚ) ^ a)⁻¹)) : ℝ) ≤
        (a : ℝ) + C * Real.logb 2 ((a : ℝ) + 2) + C := by
  obtain ⟨cF, hF⟩ := oracleComplexity_framed_le_length_add_log A 2
    (euclideanGridWordDecoder 1) (euclideanGridWordDecoder_computable 1)
  refine ⟨18 + |cF|, by positivity, ?_⟩
  intro a e he
  let xs : List BitString := [natBits a, natBits e]
  have hdec : euclideanGridWordDecoder 1 xs =
      rationalEuclideanVectorCode 1
        (fun _ => ((e : ℚ) - (2 : ℚ) ^ a) * ((2 : ℚ) ^ a)⁻¹) := by
    simp [euclideanGridWordDecoder, xs, natBits, decodeBits_natBits]
  have hlen : xs.length = 2 := rfl
  have hframe := hF xs hlen
  rw [hdec] at hframe
  have hsum : ((xs.map List.length).sum : ℝ) =
      ((Nat.bits a).length : ℝ) + ((Nat.bits e).length : ℝ) := by
    simp [xs, natBits]
  have heReal : (e : ℝ) + 1 ≤ (2 : ℝ) ^ (a + 4) := by
    have h1 : e + 1 ≤ 2 ^ (a + 4) := by
      have : 2 ^ (a + 4) = 2 * 2 ^ (a + 3) := by ring
      have hp : 0 < 2 ^ (a + 3) := by positivity
      omega
    exact_mod_cast h1
  have hbitsE : ((Nat.bits e).length : ℝ) ≤ (a : ℝ) + 5 := by
    have h1 := length_bits_le_logb_add_one e
    have h2 := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (e : ℝ) + 1) heReal
    rw [daviesLogb_two_pow] at h2
    push_cast at h2
    linarith only [h1, h2]
  have hbitsA : ((Nat.bits a).length : ℝ) ≤
      Real.logb 2 ((a : ℝ) + 2) + 1 := by
    have h1 := length_bits_le_logb_add_one a
    have h2 := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (a : ℝ) + 1)
      (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
    linarith only [h1, h2]
  have hL := daviesLogb_le_self a
  have hL0 := daviesLogb_nonneg a
  have hS : ((xs.map List.length).sum : ℝ) ≤
      (a : ℝ) + 6 + Real.logb 2 ((a : ℝ) + 2) := by
    linarith only [hsum, hbitsE, hbitsA]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hS2 : ((xs.map List.length).sum : ℝ) + 2 ≤
      (2 : ℝ) ^ 3 * ((a : ℝ) + 2) := by
    have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [h8]
    linarith only [hS, hL, ha0]
  have hlogS : Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) ≤
      Real.logb 2 ((a : ℝ) + 2) + 3 := by
    have hh := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < ((xs.map List.length).sum : ℝ) + 2) hS2
    have hrw : Real.logb 2 ((2 : ℝ) ^ 3 * ((a : ℝ) + 2)) =
        Real.logb 2 ((a : ℝ) + 2) + 3 := by
      rw [Real.logb_mul (by positivity : (2 : ℝ) ^ 3 ≠ 0)
        (by positivity : ((a : ℝ) + 2) ≠ 0), daviesLogb_two_pow]
      push_cast
      ring
    linarith only [hh, hrw]
  have hframe' : (oracleComplexity A (rationalEuclideanVectorCode 1
        (fun _ => ((e : ℚ) - (2 : ℚ) ^ a) * ((2 : ℚ) ^ a)⁻¹)) : ℝ) ≤
      ((xs.map List.length).sum : ℝ) +
        4 * Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) + cF := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] at hframe
    linarith only [hframe]
  have hcF := le_abs_self cF
  have hmul : (5 : ℝ) * Real.logb 2 ((a : ℝ) + 2) ≤
      (18 + |cF|) * Real.logb 2 ((a : ℝ) + 2) := by
    have h5 : (5 : ℝ) ≤ 18 + |cF| := by
      have := abs_nonneg cF
      linarith only [this]
    exact mul_le_mul_of_nonneg_right h5 hL0
  have h0 := abs_nonneg cF
  linarith only [hframe', hS, hlogS, hcF, hmul, h0]

/-- A real number within `2⁻ʳ` of a dyadic rational `N / 2^a` with
`-2^a ≤ N ≤ 2^(a+1)` has oracle-relative precision complexity at most `a`
plus logarithmic terms, uniformly in `r`. -/
theorem daviesPrecision_le_dyadic (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ) (N : ℤ) (a r : ℕ),
      -(2 : ℤ) ^ a ≤ N → N ≤ (2 : ℤ) ^ (a + 1) →
      |w - (N : ℝ) / 2 ^ a| < dyadicRadius r →
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne w)
        (dyadicRadius r) : ℝ) ≤
        (a : ℝ) + C * Real.logb 2 ((a : ℝ) + 2) + C := by
  obtain ⟨C, hC, h⟩ := daviesDyadicCode_complexity A
  refine ⟨C, hC, ?_⟩
  intro w N a r hN1 hN2 hw
  let e : ℕ := (N + (2 : ℤ) ^ a).toNat
  have he : (e : ℤ) = N + (2 : ℤ) ^ a :=
    Int.toNat_of_nonneg (by omega)
  have hebound : e ≤ 2 ^ (a + 3) := by
    have h2 : (e : ℤ) ≤ (2 : ℤ) ^ (a + 3) := by
      have hp : (2 : ℤ) ^ (a + 1) = 2 * 2 ^ a := by ring
      have hp3 : (2 : ℤ) ^ (a + 3) = 8 * 2 ^ a := by ring
      have hpos : (0 : ℤ) < 2 ^ a := by positivity
      omega
    exact_mod_cast h2
  let q : Fin 1 → ℚ := fun _ =>
    ((e : ℚ) - (2 : ℚ) ^ a) * ((2 : ℚ) ^ a)⁻¹
  have hqval : ((q 0 : ℚ) : ℝ) = (N : ℝ) / 2 ^ a := by
    have hcast : (e : ℝ) = (N : ℝ) + 2 ^ a := by
      have := congrArg (fun z : ℤ => (z : ℝ)) he
      simpa using this
    simp only [q]
    push_cast
    rw [hcast]
    field_simp
    ring
  have hpoint : rationalEuclideanPoint q = euclideanOne ((q 0 : ℚ) : ℝ) := by
    ext j
    simp [rationalEuclideanPoint, euclideanOne, Subsingleton.elim j 0]
  have hdist : dist (rationalEuclideanPoint q) (euclideanOne w) <
      dyadicRadius r := by
    rw [hpoint, euclideanOne_dist, Real.dist_eq, hqval, abs_sub_comm]
    exact hw
  have hnat := euclideanPrecisionComplexity_le_rationalVectorCode A 1
    (euclideanOne w) r q hdist
  have hcode := h a e hebound
  have hnatR : (precisionComplexityNat (euclideanPresentation 1) A
      (euclideanOne w) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode 1 q) : ℝ) := by
    exact_mod_cast hnat
  exact hnatR.trans hcode

/-- The precision complexity of a planar point whose second coordinate is
within `2⁻ʳ` of a dyadic rational with `a ≤ r` binary digits is at most
`r + a` plus logarithmic terms. -/
theorem daviesPlane_precision_le (A : Set ℕ) (x z : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℤ) (a r : ℕ),
      a ≤ r →
      -(2 : ℤ) ^ a ≤ N → N ≤ (2 : ℤ) ^ (a + 1) →
      |z - (N : ℝ) / 2 ^ a| < dyadicRadius r →
      (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaPlanePoint x z) (dyadicRadius r) : ℝ) ≤
        (r : ℝ) + a + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₁, hC₁, h₁⟩ := daviesPrecision_le_dyadic A
  obtain ⟨C₂, hC₂, h₂⟩ := euclidean_box_precision_upper 1 A
  obtain ⟨c₃, h₃⟩ := euclideanPointChain 1 1 (by decide) (by decide) A
    (euclideanOne x) (euclideanOne z)
  obtain ⟨c₄, h₄⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat
    1 1 (by decide) (by decide) A
  refine ⟨C₁ + C₂ + 18 + |c₃| + (c₄ : ℝ), by positivity, ?_⟩
  intro N a r har hN1 hN2 hz
  have hz' := h₁ z N a r hN1 hN2 hz
  have hx' := h₂ (euclideanOne x)
    (fun j => by simpa [euclideanOne] using hx) r
  have hchain : (precisionComplexityNat (euclideanPresentation 2) A
      (kakeyaPlanePoint x z) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne z)
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) A
        (euclideanOne x) (euclideanOne z) r r : ℝ) +
      18 * Real.logb 2 ((r : ℝ) + 2) + c₃ := (h₃ r).1
  have hcond : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) A
        (euclideanOne x) (euclideanOne z) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
        (dyadicRadius r) : ℝ) + c₄ := by
    exact_mod_cast h₄ (euclideanOne x) (euclideanOne z) r
  have hlog : Real.logb 2 ((a : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (a : ℝ) + 2)
    have : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast har
    linarith only [this]
  have hlogmul : C₁ * Real.logb 2 ((a : ℝ) + 2) ≤
      C₁ * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlog hC₁
  have hc3 := le_abs_self c₃
  have hL0 := daviesLogb_nonneg r
  have hL3 : 0 ≤ |c₃| * Real.logb 2 ((r : ℝ) + 2) := by positivity
  have hx1 : ((1 : ℕ) : ℝ) * (r : ℝ) = r := by simp
  nlinarith only [hchain, hcond, hz', hx', hlogmul, hc3, hx1, hL0, hL3, hC₂,
    mul_nonneg hC₂ hL0]

end Kolmogorov.PointToSet
