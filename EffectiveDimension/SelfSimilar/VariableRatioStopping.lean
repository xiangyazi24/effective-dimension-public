/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryMayordomo
import EffectiveDimension.SelfSimilar.VariableRatioIFS
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational stopping products for variable contraction ratios

The stopping test is performed over rational products.  Real products
are used only for perturbation estimates.
Lutz--Mayordomo (2008), Lemma 4.5 and Appendix C.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped BigOperators Topology

noncomputable section

/-- Rational approximations to the contraction ratios, with a common
positive lower and upper margin.  Lutz--Mayordomo (2008), Appendix C. -/
structure VariableRatioApproximation {k : ℕ}
    (S : VariableRatioSystem k) where
  δ : ℚ
  δ_pos : 0 < δ
  lower : ∀ i, (δ : ℝ) < S.ratio i
  upper : ∀ i, S.ratio i < 1 - (δ : ℝ)
  approx : Fin k → ℕ → ℚ
  approx_lower : ∀ i t, δ ≤ approx i t
  approx_upper : ∀ i t, approx i t ≤ 1 - δ
  approx_error : ∀ i t,
    |(approx i t : ℝ) - S.ratio i| ≤ (2 : ℝ)⁻¹ ^ t

/-- Computability of the rational approximation map is a separate
hypothesis.  Lutz--Mayordomo (2008), Appendix C. -/
def VariableRatioApproximationComputable {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S) : Prop :=
  Computable (fun p : Fin k × ℕ => A.approx p.1 p.2)

/-- The rational approximate product along a finite word, using
precision t+j at its j-th symbol.  Lutz--Mayordomo (2008), Appendix C. -/
def variableWordProductApprox {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S) :
    List (Fin k) → ℕ → ℚ
  | [], _ => 1
  | i :: w, t =>
      A.approx i t * variableWordProductApprox S A w (t + 1)

/-- The rational approximate product along the first m symbols of an
infinite address.  Lutz--Mayordomo (2008), Appendix C. -/
def variableProductApprox {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (T : KarySequence k) (m t : ℕ) : ℚ :=
  variableWordProductApprox S A (kAryPrefix T m) t

/-- The exact contraction ratio of a finite address prefix.
Lutz--Mayordomo (2008), Lemma 4.5. -/
def variablePrefixRatio {k : ℕ}
    (S : VariableRatioSystem k) (T : KarySequence k) (m : ℕ) : ℝ :=
  variableWordRatio S (kAryPrefix T m)

/-- The rational threshold with the fixed dyadic safety margin.
Lutz--Mayordomo (2008), Lemma 4.5 and Appendix C. -/
def variableStoppingThreshold (r m₀ : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ r - (2 : ℚ)⁻¹ ^ (r + m₀)

private theorem variableStoppingThreshold_cast (r m₀ : ℕ) :
    (variableStoppingThreshold r m₀ : ℝ) =
      (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
  simp [variableStoppingThreshold]

private theorem two_mul_half_pow_succ (n : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by
  rw [pow_succ]
  calc
    2 * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹) =
        (2 * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ n := by ring
    _ = (2 : ℝ)⁻¹ ^ n := by norm_num

private theorem two_mul_half_pow_eq_rpow (t : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ t = (2 : ℝ) ^ (1 - (t : ℝ)) := by
  calc
    2 * (2 : ℝ)⁻¹ ^ t =
        2 * ((2 : ℝ)⁻¹) ^ (t : ℝ) := by rw [← Real.rpow_natCast]
    _ = 2 * ((2 : ℝ) ^ (t : ℝ))⁻¹ := by
          rw [Real.inv_rpow (by norm_num)]
    _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (t : ℝ) := by
          rw [Real.rpow_one]
          ring
    _ = (2 : ℝ) ^ (1 - (t : ℝ)) := by
          rw [← Real.rpow_sub (by norm_num) (1 : ℝ) (t : ℝ)]

private theorem variableWordProductApprox_append {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (u v : List (Fin k)) (t : ℕ) :
    variableWordProductApprox S A (u ++ v) t =
      variableWordProductApprox S A u t *
        variableWordProductApprox S A v (t + u.length) := by
  induction u generalizing t with
  | nil =>
      simp [variableWordProductApprox]
  | cons i u ih =>
      simp only [List.cons_append, variableWordProductApprox,
        List.length_cons]
      rw [ih (t + 1)]
      have hidx : (t + 1) + u.length = t + (u.length + 1) := by omega
      rw [hidx]
      ring

private theorem variableWordProductApprox_bounds {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) :
    0 ≤ variableWordProductApprox S A w t ∧
      variableWordProductApprox S A w t ≤ 1 := by
  induction w generalizing t with
  | nil =>
      simp [variableWordProductApprox]
  | cons i w ih =>
      have h0 : 0 ≤ A.approx i t :=
        le_trans (le_of_lt A.δ_pos) (A.approx_lower i t)
      have h1 : A.approx i t ≤ 1 := by
        calc
          A.approx i t ≤ 1 - A.δ := A.approx_upper i t
          _ ≤ 1 := by linarith [A.δ_pos]
      constructor
      · change 0 ≤ A.approx i t *
          variableWordProductApprox S A w (t + 1)
        exact mul_nonneg h0 (ih (t + 1)).1
      · change A.approx i t *
          variableWordProductApprox S A w (t + 1) ≤ 1
        calc
          A.approx i t * variableWordProductApprox S A w (t + 1) ≤
              1 * 1 :=
            mul_le_mul h1 (ih (t + 1)).2 (ih (t + 1)).1 (by norm_num)
          _ = 1 := by norm_num

private theorem variableWordRatio_bounds01 {k : ℕ}
    (S : VariableRatioSystem k) (w : List (Fin k)) :
    0 < variableWordRatio S w ∧ variableWordRatio S w ≤ 1 := by
  induction w with
  | nil =>
      simp [variableWordRatio]
  | cons i w ih =>
      constructor
      · simpa [variableWordRatio, List.map_cons, List.prod_cons] using
          mul_pos (S.ratio_pos i) ih.1
      · change S.ratio i * variableWordRatio S w ≤ 1
        calc
          S.ratio i * variableWordRatio S w ≤ 1 * 1 :=
            mul_le_mul (S.ratio_lt_one i).le ih.2
              (le_of_lt (variableWordRatio_pos S w)) (by norm_num)
          _ = 1 := by norm_num

/-- The finite-word rational product differs from the true product
by less than 2^(1-t).  Lutz--Mayordomo (2008), Appendix C. -/
theorem variableWordProductApprox_error_lt {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) :
    |((variableWordProductApprox S A w t : ℚ) : ℝ) -
        variableWordRatio S w| <
      2 * (2 : ℝ)⁻¹ ^ t := by
  induction w generalizing t with
  | nil =>
      simp [variableWordProductApprox, variableWordRatio]
  | cons i w ih =>
      have hfactor := A.approx_error i t
      have hp := variableWordProductApprox_bounds S A w (t + 1)
      have hq := variableWordRatio_bounds01 S w
      have htail := ih (t + 1)
      have htail0 :
          0 ≤ ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) := by
        exact_mod_cast hp.1
      have htail1 :
          ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) ≤ 1 := by
        exact_mod_cast hp.2
      have hdecomp :
          ((variableWordProductApprox S A (i :: w) t : ℚ) : ℝ) -
              variableWordRatio S (i :: w) =
            (((A.approx i t : ℚ) : ℝ) - S.ratio i) *
                ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) +
              S.ratio i *
                (((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                  variableWordRatio S w) := by
        simp [variableWordProductApprox, variableWordRatio,
          List.map_cons, List.prod_cons]; ring_nf
      have hfirst :
          |((A.approx i t : ℚ) : ℝ) - S.ratio i| *
              ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) ≤
            (2 : ℝ)⁻¹ ^ t := by
        calc
          _ ≤ |((A.approx i t : ℚ) : ℝ) - S.ratio i| * 1 :=
            mul_le_mul_of_nonneg_left htail1 (abs_nonneg _)
          _ = |((A.approx i t : ℚ) : ℝ) - S.ratio i| := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ t := hfactor
      have hsecond :
          S.ratio i *
              |((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                  variableWordRatio S w| ≤
            |((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                variableWordRatio S w| := by
        have hratio : 0 ≤ 1 - S.ratio i := by
          linarith [S.ratio_lt_one i]
        have habs : 0 ≤
            |((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
              variableWordRatio S w| := abs_nonneg _
        nlinarith [mul_nonneg hratio habs]
      have hhalf : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
      calc
        |((variableWordProductApprox S A (i :: w) t : ℚ) : ℝ) -
            variableWordRatio S (i :: w)| =
          |(((A.approx i t : ℚ) : ℝ) - S.ratio i) *
              ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) +
            S.ratio i *
              (((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                variableWordRatio S w)| := by rw [hdecomp]
        _ ≤
          |(((A.approx i t : ℚ) : ℝ) - S.ratio i) *
              ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ)| +
            |S.ratio i *
              (((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                variableWordRatio S w)| := abs_add_le _ _
        _ =
          |((A.approx i t : ℚ) : ℝ) - S.ratio i| *
              ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) +
            S.ratio i *
              |((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
                variableWordRatio S w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg htail0,
            abs_of_nonneg (S.ratio_pos i).le]
        _ ≤ (2 : ℝ)⁻¹ ^ t +
            |((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) -
              variableWordRatio S w| := add_le_add hfirst hsecond
        _ < (2 : ℝ)⁻¹ ^ t + 2 * (2 : ℝ)⁻¹ ^ (t + 1) :=
          by linarith only [htail]
        _ = 2 * (2 : ℝ)⁻¹ ^ t := by
          rw [pow_succ]
          calc
            (2 : ℝ)⁻¹ ^ t + 2 * ((2 : ℝ)⁻¹ ^ t * (2 : ℝ)⁻¹) =
                (2 : ℝ)⁻¹ ^ t + (2 : ℝ)⁻¹ ^ t := by
                  calc
                    _ = (2 : ℝ)⁻¹ ^ t +
                        ((2 : ℝ) * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ t := by ring
                    _ = _ := by rw [hhalf]; ring
            _ = 2 * (2 : ℝ)⁻¹ ^ t := by ring

/-- The approximate product is the finite product with precision
t+j at position j.  Lutz--Mayordomo (2008), Appendix C. -/
theorem variableProductApprox_eq_finset {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (T : KarySequence k) (m t : ℕ) :
    variableProductApprox S A T m t =
      ∏ j ∈ Finset.range m, A.approx (T j) (t + j) := by
  induction m with
  | zero =>
      simp [variableProductApprox, variableWordProductApprox, kAryPrefix]
  | succ m ih =>
      have ih' :
          variableWordProductApprox S A (kAryPrefix T m) t =
            ∏ j ∈ Finset.range m, A.approx (T j) (t + j) := by
        simpa [variableProductApprox] using ih
      calc
        variableProductApprox S A T (m + 1) t =
            variableWordProductApprox S A
              (kAryPrefix T m ++ [T m]) t := by
                simp [variableProductApprox, kAryPrefix_succ]
        _ = variableWordProductApprox S A (kAryPrefix T m) t *
              variableWordProductApprox S A [T m]
                (t + (kAryPrefix T m).length) :=
          variableWordProductApprox_append S A _ _ _
        _ = (∏ j ∈ Finset.range m, A.approx (T j) (t + j)) *
              A.approx (T m) (t + m) := by
          rw [ih']
          simp [variableWordProductApprox, kAryPrefix_length]
        _ = ∏ j ∈ Finset.range (m + 1), A.approx (T j) (t + j) := by
          rw [Finset.prod_range_succ]

/-- The approximate product differs from the true prefix ratio by
at most 2^(1-t).  Lutz--Mayordomo (2008), Appendix C, equation (C.6). -/
theorem variableProductApprox_error {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (T : KarySequence k) (m t : ℕ) :
    |(∏ j ∈ Finset.range m,
        (A.approx (T j) (t + j) : ℝ)) -
      variablePrefixRatio S T m| ≤
        (2 : ℝ) ^ (1 - (t : ℝ)) := by
  have hprod :
      (∏ j ∈ Finset.range m, (A.approx (T j) (t + j) : ℝ)) =
        ((variableProductApprox S A T m t : ℚ) : ℝ) := by
    rw [variableProductApprox_eq_finset]
    norm_cast
  rw [hprod]
  have h := variableWordProductApprox_error_lt S A (kAryPrefix T m) t
  have hle :
      |((variableWordProductApprox S A (kAryPrefix T m) t : ℚ) : ℝ) -
          variablePrefixRatio S T m| ≤
        2 * (2 : ℝ)⁻¹ ^ t := h.le
  rw [two_mul_half_pow_eq_rpow] at hle
  exact hle

private theorem variableWordProductApprox_le_upper_pow {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) (u : ℝ)
    (hu0 : 0 ≤ u)
    (hu : ∀ i t, (A.approx i t : ℝ) ≤ u) :
    ((variableWordProductApprox S A w t : ℚ) : ℝ) ≤ u ^ w.length := by
  induction w generalizing t with
  | nil =>
      simp [variableWordProductApprox]
  | cons i w ih =>
      have htail0 :
          0 ≤ ((variableWordProductApprox S A w (t + 1) : ℚ) : ℝ) := by
        exact_mod_cast (variableWordProductApprox_bounds S A w (t + 1)).1
      simp only [variableWordProductApprox, Rat.cast_mul,
        List.length_cons]
      calc
        _ ≤ u * u ^ w.length :=
          mul_le_mul (hu i t) (ih (t + 1)) htail0 hu0
        _ = u ^ (w.length + 1) := by rw [pow_succ]; ring

private theorem variableStoppingThreshold_pos (r m₀ : ℕ)
    (hm₀ : 2 ≤ m₀) :
    0 < variableStoppingThreshold r m₀ := by
  have hm₀' : 1 ≤ m₀ := le_trans (by decide : 1 ≤ 2) hm₀
  have hhalf : (2 : ℝ)⁻¹ ^ m₀ ≤ (2 : ℝ)⁻¹ := by
    simpa using
      (pow_le_pow_of_le_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hm₀')
  have hhalf' : (2 : ℝ)⁻¹ ^ m₀ < 1 :=
    lt_of_le_of_lt hhalf (by norm_num)
  have hp : 0 < (2 : ℝ)⁻¹ ^ r := pow_pos (by norm_num) _
  have hpow :
      (2 : ℝ)⁻¹ ^ (r + m₀) =
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ m₀ := by rw [pow_add]
  have hreal :
      0 < (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
    rw [hpow]
    nlinarith
  have hcast :
      (0 : ℝ) < (variableStoppingThreshold r m₀ : ℝ) := by
    rw [variableStoppingThreshold_cast]
    exact hreal
  exact_mod_cast hcast

/-- A sufficiently long approximate product crosses the rational
threshold.  Lutz--Mayordomo (2008), Lemma 4.5 and Appendix C. -/
private theorem variableStopping_exists {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) :
    ∃ m, variableProductApprox S A T m (r + m₀ + 1) ≤
      variableStoppingThreshold r m₀ := by
  have hk : 0 < k :=
    lt_of_lt_of_le (by decide : 0 < 2) S.card_ge_two
  let i : Fin k := ⟨0, hk⟩
  have hδlt : (A.δ : ℝ) < 1 :=
    (A.lower i).trans (S.ratio_lt_one i)
  have hu0 : 0 ≤ 1 - (A.δ : ℝ) := by linarith
  have hδpos : (0 : ℝ) < (A.δ : ℝ) := by exact_mod_cast A.δ_pos
  have hu1 : 1 - (A.δ : ℝ) < 1 := by linarith
  have hthreshold :
      0 < (variableStoppingThreshold r m₀ : ℝ) := by
    exact_mod_cast variableStoppingThreshold_pos r m₀ hm₀
  have hlim :
      Tendsto (fun m : ℕ => (1 - (A.δ : ℝ)) ^ m)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1
  have hsmall :
      ∀ᶠ m : ℕ in atTop,
        (1 - (A.δ : ℝ)) ^ m <
          (variableStoppingThreshold r m₀ : ℝ) :=
    hlim.eventually (Iio_mem_nhds hthreshold)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  have hupperFactor (i : Fin k) (t : ℕ) :
      (A.approx i t : ℝ) ≤ 1 - (A.δ : ℝ) := by
    exact_mod_cast A.approx_upper i t
  have hupper :
      ((variableProductApprox S A T N (r + m₀ + 1) : ℚ) : ℝ) ≤
        (1 - (A.δ : ℝ)) ^ N := by
    simpa [variableProductApprox] using
      variableWordProductApprox_le_upper_pow S A (kAryPrefix T N)
        (r + m₀ + 1) (1 - (A.δ : ℝ)) hu0 hupperFactor
  have hN' := hN N le_rfl
  have hreal :
      ((variableProductApprox S A T N (r + m₀ + 1) : ℚ) : ℝ) ≤
        (variableStoppingThreshold r m₀ : ℝ) :=
    hupper.trans hN'.le
  exact_mod_cast hreal

/-- The least length whose rational approximate product crosses
the safety-adjusted threshold.  Lutz--Mayordomo (2008), Lemma 4.5. -/
noncomputable def variableStoppingLength {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) : ℕ :=
  Nat.find (variableStopping_exists S A m₀ hm₀ r T)

/-- The stopped approximate product is at most the threshold.
Lutz--Mayordomo (2008), Lemma 4.5. -/
theorem variableStoppingLength_spec {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) :
    variableProductApprox S A T
        (variableStoppingLength S A m₀ hm₀ r T) (r + m₀ + 1) ≤
      variableStoppingThreshold r m₀ :=
  Nat.find_spec (variableStopping_exists S A m₀ hm₀ r T)

/-- Every strictly shorter prefix has approximate product above
the threshold.  Lutz--Mayordomo (2008), Lemma 4.5. -/
theorem variableStoppingLength_min {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k)
    (j : ℕ)
    (hj : j < variableStoppingLength S A m₀ hm₀ r T) :
    variableStoppingThreshold r m₀ <
      variableProductApprox S A T j (r + m₀ + 1) := by
  have hnot := Nat.find_min
    (variableStopping_exists S A m₀ hm₀ r T) hj
  exact lt_of_not_ge hnot

/-- The canonical stopped prefix of an infinite address.
Lutz--Mayordomo (2008), Lemma 4.5(ii). -/
noncomputable def canonicalApproxPrefix {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) : List (Fin k) :=
  kAryPrefix T (variableStoppingLength S A m₀ hm₀ r T)

/-- A word crosses the rational stopping threshold when its
approximate product is below the threshold and every shorter prefix
is above it.  Lutz--Mayordomo (2008), Lemma 4.5. -/
def VariableStoppingCrossing {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (w : List (Fin k)) : Prop :=
  variableWordProductApprox S A w (r + m₀ + 1) ≤
      variableStoppingThreshold r m₀ ∧
    ∀ j < w.length,
      variableStoppingThreshold r m₀ <
        variableWordProductApprox S A (w.take j) (r + m₀ + 1)

/-- A finite word is a prefix of an infinite address exactly when
it is the corresponding initial segment.  Lutz--Mayordomo (2008),
Lemma 4.5(ii). -/
def VariablePrefixOf {k : ℕ}
    (w : List (Fin k)) (T : KarySequence k) : Prop :=
  w = kAryPrefix T w.length

/-- A word is the canonical stopping prefix of the specified
infinite address.  Lutz--Mayordomo (2008), Lemma 4.5(ii). -/
def VariableCanonicalPrefix {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (T : KarySequence k) (w : List (Fin k)) : Prop :=
  VariableStoppingCrossing S A m₀ r w ∧ VariablePrefixOf w T

/-- The finite-word prefix relation used for adjacent stopping
lengths.  Lutz--Mayordomo (2008), equation (4.19). -/
def VariableListPrefix {k : ℕ}
    (u v : List (Fin k)) : Prop :=
  u = v.take u.length ∧ u.length ≤ v.length

/-- A word is a proper prefix of another finite word.
Lutz--Mayordomo (2008), Lemma 4.5(i). -/
def VariableProperPrefix {k : ℕ}
    (u v : List (Fin k)) : Prop :=
  u = v.take u.length ∧ u.length < v.length

/-- The stopping predicate at precision r along address T.
Lutz--Mayordomo (2008), Lemma 4.5. -/
abbrev CanonicalAt {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (T : KarySequence k) (w : List (Fin k)) : Prop :=
  VariableCanonicalPrefix S A m₀ r T w

private theorem kAryPrefix_take {k : ℕ}
    (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    (kAryPrefix T n).take m = kAryPrefix T m := by
  simp only [kAryPrefix]
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left hmn]

/-- The stopped prefix satisfies the canonical minimality predicate.
Lutz--Mayordomo (2008), Lemma 4.5. -/
theorem canonicalApproxPrefix_isCanonical {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) :
    VariableCanonicalPrefix S A m₀ r T
      (canonicalApproxPrefix S A m₀ hm₀ r T) := by
  let m := variableStoppingLength S A m₀ hm₀ r T
  have hstop := variableStoppingLength_spec S A m₀ hm₀ r T
  have hmin : ∀ j < m,
      variableStoppingThreshold r m₀ <
        variableProductApprox S A T j (r + m₀ + 1) := by
    intro j hj
    exact variableStoppingLength_min S A m₀ hm₀ r T j hj
  constructor
  · constructor
    · simpa [canonicalApproxPrefix, variableProductApprox, m] using hstop
    · intro j hj
      have hj' : j < m := by
        simpa [canonicalApproxPrefix, m] using hj
      have htake := kAryPrefix_take T (Nat.le_of_lt hj')
      simpa [canonicalApproxPrefix, variableProductApprox, m, htake] using
        hmin j hj'
  · simp [VariablePrefixOf, canonicalApproxPrefix]

/-- Every address has exactly one canonical stopping prefix at each
precision.  Lutz--Mayordomo (2008), Lemma 4.5(ii). -/
theorem existsUnique_variableCanonicalPrefix {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (T : KarySequence k) :
    ∃! w : List (Fin k), VariableCanonicalPrefix S A m₀ r T w := by
  refine ⟨canonicalApproxPrefix S A m₀ hm₀ r T,
    canonicalApproxPrefix_isCanonical S A m₀ hm₀ r T, ?_⟩
  intro w hw
  let m := variableStoppingLength S A m₀ hm₀ r T
  have hstopW :
      variableProductApprox S A T w.length (r + m₀ + 1) ≤
        variableStoppingThreshold r m₀ := by
    have h := hw.1.1
    rw [hw.2] at h
    simpa [variableProductApprox] using h
  have hle : m ≤ w.length :=
    Nat.find_min' (variableStopping_exists S A m₀ hm₀ r T) hstopW
  have hge : w.length ≤ m := by
    by_contra hnot
    have hj : m < w.length := by omega
    have hmin := hw.1.2 m hj
    have htake := kAryPrefix_take T (Nat.le_of_lt hj)
    rw [hw.2, htake] at hmin
    have hmin' :
        variableStoppingThreshold r m₀ <
          variableProductApprox S A T m (r + m₀ + 1) := by
      simpa [variableProductApprox] using hmin
    have hstop := variableStoppingLength_spec S A m₀ hm₀ r T
    exact (not_lt_of_ge hstop) hmin'
  have hlen : w.length = m := Nat.le_antisymm hge hle
  calc
    w = kAryPrefix T w.length := hw.2
    _ = kAryPrefix T m := by rw [hlen]
    _ = canonicalApproxPrefix S A m₀ hm₀ r T := by
      simp [canonicalApproxPrefix, m]

/-- A stopped word has true contraction ratio strictly below its
dyadic precision.  Lutz--Mayordomo (2008), Lemma 4.5. -/
theorem variableStoppingCrossing_ratio_lt {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S A m₀ r w) :
    variableWordRatio S w < (2 : ℝ)⁻¹ ^ r := by
  have hstop :
      ((variableWordProductApprox S A w (r + m₀ + 1) : ℚ) : ℝ) ≤
        (variableStoppingThreshold r m₀ : ℝ) := by
    exact_mod_cast hw.1
  have herr :=
    variableWordProductApprox_error_lt S A w (r + m₀ + 1)
  have hE :
      2 * (2 : ℝ)⁻¹ ^ (r + m₀ + 1) =
        (2 : ℝ)⁻¹ ^ (r + m₀) := by
    simpa [Nat.add_assoc] using two_mul_half_pow_succ (r + m₀)
  have hlow := (abs_lt.mp herr).1
  have hstep :
      variableWordRatio S w <
        ((variableWordProductApprox S A w (r + m₀ + 1) : ℚ) : ℝ) +
          (2 : ℝ)⁻¹ ^ (r + m₀) := by
    rw [← hE]
    linarith
  have hsum :
      ((variableWordProductApprox S A w (r + m₀ + 1) : ℚ) : ℝ) +
          (2 : ℝ)⁻¹ ^ (r + m₀) ≤
        (2 : ℝ)⁻¹ ^ r := by
    rw [variableStoppingThreshold_cast] at hstop
    linarith
  exact hstep.trans_le hsum

/-- The finer-precision stopping word cannot be a proper prefix of
the coarser-precision stopping word.  Lutz--Mayordomo (2008),
Lemma 4.5(i). -/
theorem variableCanonicalPrefix_cross_level {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r s : ℕ) (hm₀ : 2 ≤ m₀) (hrs : r < s)
    (T : KarySequence k)
    (u v : List (Fin k))
    (hu : CanonicalAt S A m₀ r T u)
    (hv : CanonicalAt S A m₀ s T v) :
    ¬ VariableProperPrefix v u := by
  rintro ⟨hvPrefix, hvLength⟩
  have hratioS :=
    variableStoppingCrossing_ratio_lt S A m₀ s v hv.1
  have hpowS :
      (2 : ℝ)⁻¹ ^ s ≤ (2 : ℝ)⁻¹ ^ (r + 1) :=
    pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (Nat.succ_le_of_lt hrs)
  have htrueV :
      variableWordRatio S v < (2 : ℝ)⁻¹ ^ (r + 1) :=
    hratioS.trans_le hpowS
  have hpowM :
      (2 : ℝ)⁻¹ ^ (r + m₀) ≤ (2 : ℝ)⁻¹ ^ (r + 2) :=
    pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (Nat.add_le_add_left hm₀ r)
  have hpow1 :
      (2 : ℝ)⁻¹ ^ (r + 1) =
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ := by
    rw [pow_succ]
  have hpow2 :
      (2 : ℝ)⁻¹ ^ (r + 2) =
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ 2 := by
    calc
      (2 : ℝ)⁻¹ ^ (r + 2) =
          (2 : ℝ)⁻¹ ^ ((r + 1) + 1) := by congr 1
      _ = (2 : ℝ)⁻¹ ^ (r + 1) * (2 : ℝ)⁻¹ := by rw [pow_succ]
      _ = (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ 2 := by rw [hpow1]; ring
  have hcoeff :
      (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 2 ≤
        1 - (2 : ℝ)⁻¹ ^ 2 := by norm_num
  have hgeom :
      (2 : ℝ)⁻¹ ^ (r + 1) +
          (2 : ℝ)⁻¹ ^ (r + m₀) ≤
        (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
    calc
      _ ≤ (2 : ℝ)⁻¹ ^ (r + 1) +
          (2 : ℝ)⁻¹ ^ (r + 2) := add_le_add le_rfl hpowM
      _ = (2 : ℝ)⁻¹ ^ r *
          ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 2) := by
            rw [hpow1, hpow2]
            ring
      _ ≤ (2 : ℝ)⁻¹ ^ r *
          (1 - (2 : ℝ)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hcoeff
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) r)
      _ = (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + 2) := by
            rw [hpow2]
            ring
      _ ≤ (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
            linarith
  have herrR :=
    variableWordProductApprox_error_lt S A v (r + m₀ + 1)
  have hE :
      2 * (2 : ℝ)⁻¹ ^ (r + m₀ + 1) =
        (2 : ℝ)⁻¹ ^ (r + m₀) := by
    simpa [Nat.add_assoc] using two_mul_half_pow_succ (r + m₀)
  have hupperApprox :
      ((variableWordProductApprox S A v (r + m₀ + 1) : ℚ) : ℝ) <
        variableWordRatio S v + (2 : ℝ)⁻¹ ^ (r + m₀) := by
    have h := (abs_lt.mp herrR).2
    rw [hE] at h
    linarith
  have hgeom' :
      variableWordRatio S v + (2 : ℝ)⁻¹ ^ (r + m₀) ≤
        (variableStoppingThreshold r m₀ : ℝ) := by
    rw [variableStoppingThreshold_cast]
    linarith
  have hsum :
      ((variableWordProductApprox S A v (r + m₀ + 1) : ℚ) : ℝ) <
        (variableStoppingThreshold r m₀ : ℝ) :=
    hupperApprox.trans_le hgeom'
  have hmin := hu.1.2 v.length hvLength
  rw [← hvPrefix] at hmin
  have hminR :
      (variableStoppingThreshold r m₀ : ℝ) <
        ((variableWordProductApprox S A v (r + m₀ + 1) : ℚ) : ℝ) := by
    exact_mod_cast hmin
  linarith

end
end Kolmogorov.PointToSet

