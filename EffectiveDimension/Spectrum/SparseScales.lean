/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.Basic
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Line.PointsOnLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sparse scales attaining lower dimension

The scale sequence is selected at the first positive dyadic
precision exceeding the previous exponential threshold whose
oracle complexity ratio is below a prescribed margin.
Stull (2022), Section 4, proof of Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem sparsePrecision_cofinal
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius n) : ℝ) ≤
          (d + ε) * (n : ℝ) := by
  let f : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation 2) A p
      (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  have hlim : liminf f atTop = ENNReal.ofReal d := by
    simpa only [f] using
      (staticPointDimension_dyadic_succ_liminf 2 A p).symm.trans hDim
  have hmargin : d < d + ε := by linarith only [hε]
  have hmarginENN :
      ENNReal.ofReal d < ENNReal.ofReal (d + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).2 hmargin
  have hfreq : ∃ᶠ k : ℕ in atTop,
      f k < ENNReal.ofReal (d + ε) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [hlim]
    exact hmarginENN
  obtain ⟨k, hk, hkN⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq :
      f k = ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius (k + 1)) : ℝ) /
          ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast]
  rw [heq] at hk
  have hquotNonneg :
      0 ≤ (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  have hcostRatio :
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) < d + ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquotNonneg).1 hk
  have hcost :
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) ≤
          (d + ε) * ((k + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hpos).1 hcostRatio.le
  exact ⟨k + 1, by omega, hcost⟩

private noncomputable def firstSparsePrecision
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d) (j previous : ℕ) : ℕ :=
  Nat.find
    (sparsePrecision_cofinal A p d hd hDim
      (1 / ((j + 1 : ℕ) : ℝ)) (by positivity)
      (2 ^ previous))

private theorem firstSparsePrecision_spec
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d) (j previous : ℕ) :
    2 ^ previous ≤ firstSparsePrecision A p d hd hDim j previous ∧
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (firstSparsePrecision A p d hd hDim j previous)) : ℝ) ≤
        (d + 1 / ((j + 1 : ℕ) : ℝ)) *
          (firstSparsePrecision A p d hd hDim j previous : ℝ) ∧
      (∀ n : ℕ, 2 ^ previous ≤ n →
        n < firstSparsePrecision A p d hd hDim j previous →
        (d + 1 / ((j + 1 : ℕ) : ℝ)) * (n : ℝ) <
          (precisionComplexityNat (euclideanPresentation 2) A p
            (dyadicRadius n) : ℝ)) := by
  let hex := sparsePrecision_cofinal A p d hd hDim
    (1 / ((j + 1 : ℕ) : ℝ)) (by positivity) (2 ^ previous)
  obtain ⟨hpow, hcost⟩ := Nat.find_spec hex
  refine ⟨hpow, hcost, ?_⟩
  intro n hn hlt
  apply lt_of_not_ge
  intro hbad
  have hFound : Nat.find hex ≤ n :=
    Nat.find_min' hex ⟨hn, hbad⟩
  change n < Nat.find hex at hlt
  omega

private noncomputable def sparseDimensionScaleSequence
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun j previous => firstSparsePrecision A p d hd hDim j previous)

private theorem sparseNat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hpow : 0 < 2 ^ n := by positivity
    omega

/-- There exist first-hitting dyadic scales at every stage whose
ratios approach the prescribed lower parameter dimension and
whose gaps grow at least exponentially. Stull (2022),
Section 4, proof of Theorem 9. -/
theorem exists_sparse_dimension_scales
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d) :
    ∃ h : ℕ → ℕ,
      h 0 = 1 ∧
      StrictMono h ∧
      ∀ j : ℕ, 0 < j →
        2 ^ (h (j - 1)) ≤ h j ∧
        (precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius (h j)) : ℝ) ≤
          (d + 1 / (j : ℝ)) * (h j : ℝ) ∧
        (∀ n : ℕ, 2 ^ (h (j - 1)) ≤ n → n < h j →
          (d + 1 / (j : ℝ)) * (n : ℝ) <
            (precisionComplexityNat (euclideanPresentation 2) A p
              (dyadicRadius n) : ℝ)) := by
  let h := sparseDimensionScaleSequence A p d hd hDim
  have hstep (j : ℕ) :
      2 ^ (h j) ≤ h (j + 1) ∧
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (h (j + 1))) : ℝ) ≤
        (d + 1 / ((j + 1 : ℕ) : ℝ)) * (h (j + 1) : ℝ) ∧
      (∀ n : ℕ, 2 ^ (h j) ≤ n → n < h (j + 1) →
        (d + 1 / ((j + 1 : ℕ) : ℝ)) * (n : ℝ) <
          (precisionComplexityNat (euclideanPresentation 2) A p
            (dyadicRadius n) : ℝ)) := by
    change
      2 ^ (h j) ≤
        firstSparsePrecision A p d hd hDim j (h j) ∧
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (firstSparsePrecision A p d hd hDim j (h j))) : ℝ) ≤
        (d + 1 / ((j + 1 : ℕ) : ℝ)) *
          (firstSparsePrecision A p d hd hDim j (h j) : ℝ) ∧
      (∀ n : ℕ, 2 ^ (h j) ≤ n →
        n < firstSparsePrecision A p d hd hDim j (h j) →
        (d + 1 / ((j + 1 : ℕ) : ℝ)) * (n : ℝ) <
          (precisionComplexityNat (euclideanPresentation 2) A p
            (dyadicRadius n) : ℝ))
    exact firstSparsePrecision_spec A p d hd hDim j (h j)
  have hmono : StrictMono h :=
    strictMono_nat_of_lt_succ
      (fun j => (sparseNat_lt_two_pow (h j)).trans_le (hstep j).1)
  refine ⟨h, rfl, hmono, ?_⟩
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
      change
        2 ^ (h j) ≤ h (j + 1) ∧
        (precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius (h (j + 1))) : ℝ) ≤
          (d + 1 / ((j + 1 : ℕ) : ℝ)) * (h (j + 1) : ℝ) ∧
        (∀ n : ℕ, 2 ^ (h j) ≤ n → n < h (j + 1) →
          (d + 1 / ((j + 1 : ℕ) : ℝ)) * (n : ℝ) <
            (precisionComplexityNat (euclideanPresentation 2) A p
              (dyadicRadius n) : ℝ))
      exact hstep j

/-- Every stage sequence satisfying exponential separation
diverges to infinity. Stull (2022), Section 4. -/
theorem sparse_dimension_scales_tendsto
    (h : ℕ → ℕ)
    (hmono : StrictMono h) :
    Tendsto h atTop atTop :=
  hmono.tendsto_atTop

/-- The previous stage length is at most the binary logarithm
of the next stage length. Stull (2022), Section 4,
sparse-stage description overhead. -/
theorem sparse_dimension_scales_log_previous
    (h : ℕ → ℕ)
    (hgrowth : ∀ j : ℕ, 2 ^ (h j) ≤ h (j + 1))
    (j : ℕ) :
    (h j : ℝ) ≤ Real.logb 2 (h (j + 1) : ℝ) := by
  have hp : ((2 : ℝ) ^ (h j)) ≤ (h (j + 1) : ℝ) := by
    exact_mod_cast hgrowth j
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (h j))
      hp
  have hlogpow :
      Real.logb 2 ((2 : ℝ) ^ (h j)) = (h j : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)]
    simp
  linarith only [hlog, hlogpow]

/-- An exponentially growing stage sequence satisfies j ≤ log₂(h_j)
at every stage. Stull (2022), Section 4, self-delimiting
stage descriptions. -/
theorem sparse_dimension_scales_log_index
    (h : ℕ → ℕ) (hzero : h 0 = 1)
    (hgrowth : ∀ j : ℕ, 2 ^ (h j) ≤ h (j + 1))
    (j : ℕ) :
    (j : ℝ) ≤ Real.logb 2 (h j : ℝ) := by
  have htwo (k : ℕ) : 2 ^ k ≤ h k := by
    induction k with
    | zero => simpa only [pow_zero] using hzero.symm.le
    | succ k ih =>
        have hk : k + 1 ≤ h k :=
          Nat.succ_le_of_lt ((sparseNat_lt_two_pow k).trans_le ih)
        have hp : 2 ^ (k + 1) ≤ 2 ^ (h k) :=
          Nat.pow_le_pow_right (by decide) hk
        exact hp.trans (hgrowth k)
  have hp : (2 : ℝ) ^ j ≤ (h j : ℝ) := by
    exact_mod_cast htwo j
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)
      hp
  have heq : Real.logb 2 ((2 : ℝ) ^ j) = (j : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)]
    simp
  linarith only [hlog, heq]

private theorem sparseNat_square_le_two_pow (n : ℕ) (hn : 4 ≤ n) :
    n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hm : 4 * n ≤ n * n :=
        Nat.mul_le_mul_right n hn
      rw [pow_succ]
      nlinarith [hm, ih, hn]

/-- The bit-copy blocks are eventually disjoint: every next
floor at fractional proportion s exceeds the preceding stage.
Stull (2022), Section 4, proof of Theorem 9. -/
theorem sparse_dimension_scales_floor_separated
    (h : ℕ → ℕ) (hzero : h 0 = 1)
    (hmono : StrictMono h)
    (hgrowth : ∀ j : ℕ, 2 ^ (h j) ≤ h (j + 1))
    (s : ℝ) (hs : 0 < s) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      h j < ⌊s * (h (j + 1) : ℝ)⌋₊ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  have hNS : 2 < s * (N : ℝ) := by
    have hh := (div_lt_iff₀ hs).mp hN
    nlinarith only [hh]
  have hindex (j : ℕ) : j + 1 ≤ h j := by
    induction j with
    | zero => simpa only [Nat.zero_add, Nat.cast_one] using hzero.symm.le
    | succ j ih =>
        have hsuc : h j < h (j + 1) := hmono (Nat.lt_succ_self j)
        omega
  refine ⟨max 4 N, ?_⟩
  intro j hj
  have hn4 : 4 ≤ h j := by
    have hh := hindex j
    omega
  have hnN : N ≤ h j := by
    have hh := hindex j
    omega
  have hnr : (N : ℝ) ≤ (h j : ℝ) := by exact_mod_cast hnN
  have hsFactor : 2 ≤ s * (h j : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hnr hs.le
    linarith only [hm, hNS]
  have hquad : (h j : ℝ) * (h j : ℝ) ≤
      ((2 ^ (h j) : ℕ) : ℝ) := by
    exact_mod_cast sparseNat_square_le_two_pow (h j) hn4
  have hnext : ((2 ^ (h j) : ℕ) : ℝ) ≤
      (h (j + 1) : ℝ) := by
    exact_mod_cast hgrowth j
  have hquadBound : s * ((h j : ℝ) * (h j : ℝ)) ≤
      s * (h (j + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left (hquad.trans hnext) hs.le
  have htwice : 2 * (h j : ℝ) ≤
      s * ((h j : ℝ) * (h j : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hsFactor
      (Nat.cast_nonneg (h j) : (0 : ℝ) ≤ (h j : ℝ))
    nlinarith only [hh]
  have h1 : (1 : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast (show 1 ≤ h j by omega)
  have hfloorReal :
      (h j : ℝ) + 1 ≤ s * (h (j + 1) : ℝ) := by
    linarith only [htwice, hquadBound, h1]
  have hf :
      h j + 1 ≤ ⌊s * (h (j + 1) : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_add, Nat.cast_one] using hfloorReal
  exact Nat.lt_of_succ_le hf

private theorem sparseLogOverPrecision_zero :
    Tendsto
      (fun r : ℕ =>
        Real.logb 2 ((r : ℝ) + 2) / (r : ℝ))
      atTop (nhds (0 : ℝ)) := by
  have H := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul,
    add_neg_cancel_right] using H

/-- A logarithmic stage description has negligible cost
relative to an increasing sparse stage length. Stull (2022),
Section 4, proof of Theorem 9. -/
theorem sparse_dimension_scales_log_ratio
    (h : ℕ → ℕ) (hmono : StrictMono h) (c : ℝ) :
    Tendsto
      (fun j : ℕ =>
        c * Real.logb 2 ((h j : ℝ) + 2) / (h j : ℝ))
      atTop (nhds (0 : ℝ)) := by
  have hratio :=
    sparseLogOverPrecision_zero.comp hmono.tendsto_atTop
  have hmul := hratio.const_mul c
  simpa only [Function.comp_def, div_eq_mul_inv, mul_assoc,
    mul_zero] using hmul


/-- A sparse first-hitting precision schedule for the lower dimension
`d` of `p` relative to `A`: it starts at `1`, increases strictly, and at
every stage `j > 0` the scale `h j` is at least `2 ^ h (j - 1)`, has
complexity rate at most `d + 1 / j`, and is the first precision from
`2 ^ h (j - 1)` on with that property. Stull (2022), Section 4.2. -/
def IsSparseDimensionScales (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (h : ℕ → ℕ) : Prop :=
  h 0 = 1 ∧
  StrictMono h ∧
  ∀ j : ℕ, 0 < j →
    2 ^ (h (j - 1)) ≤ h j ∧
    (precisionComplexityNat (euclideanPresentation 2) A p
      (dyadicRadius (h j)) : ℝ) ≤
      (d + 1 / (j : ℝ)) * (h j : ℝ) ∧
    (∀ n : ℕ, 2 ^ (h (j - 1)) ≤ n → n < h j →
      (d + 1 / (j : ℝ)) * (n : ℝ) <
        (precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius n) : ℝ))

/-- Every planar point of lower dimension `d` admits a sparse
first-hitting precision schedule. Stull (2022), Section 4.2. -/
theorem exists_isSparseDimensionScales
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d) :
    ∃ h : ℕ → ℕ, IsSparseDimensionScales A p d h :=
  exists_sparse_dimension_scales A p d hd hDim

/-- Consecutive sparse scales grow at least exponentially.
Stull (2022), Section 4.2. -/
theorem IsSparseDimensionScales.growth
    {A : Set ℕ} {p : PlanePoint} {d : ℝ} {h : ℕ → ℕ}
    (hS : IsSparseDimensionScales A p d h) (j : ℕ) :
    2 ^ (h j) ≤ h (j + 1) := by
  have := (hS.2.2 (j + 1) (Nat.succ_pos j)).1
  simpa using this

end Kolmogorov.PointToSet

