/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Distance.PinnedIntervals
import EffectiveDimension.Projections.UniformBootstrapTransfer
import EffectiveDimension.Line.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer precision profile and its affine growth

The integer precision-complexity profile has the monotonicity needed
for the partition theorem. Its affine interpolation agrees with
the precision profile in Stull's Theorem 13, Section 3.2.

Lower constructive dimension greater than one implies a uniform
linear lower bound at sufficiently large integer precisions.
Affine interpolation carries this lower bound to real precisions
and yields the growth premise of Lemma 21.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

private theorem precisionInterpolation_cell
    (F : ℕ → ℕ) (u : ℝ) (hu : 0 ≤ u) :
    EffectiveDimension.Distance.ProfilePartitionInteger.interpolate F u =
      (F ⌊u⌋₊ : ℝ) +
        (u - (⌊u⌋₊ : ℝ)) *
          ((F (⌊u⌋₊ + 1) : ℝ) - (F ⌊u⌋₊ : ℝ)) := by
  let n : ℕ := ⌊u⌋₊
  have hnLower : (n : ℝ) ≤ u := by
    change (⌊u⌋₊ : ℝ) ≤ u
    exact Nat.floor_le hu
  have hnUpper : u < (n : ℝ) + 1 := by
    change u < (⌊u⌋₊ : ℝ) + 1
    exact Nat.lt_floor_add_one u
  have hCell : u ∈ Set.Icc ((n : ℤ) : ℝ) (((n : ℤ) : ℝ) + 1) := by
    constructor
    · simpa only [Int.cast_natCast] using hnLower
    · simpa only [Int.cast_natCast] using hnUpper.le
  have h :=
    EffectiveDimension.Distance.ProfilePartitionInteger.interpolate_cell
      F (n : ℤ) hCell
  rw [← Int.natCast_succ, Int.toNat_natCast,
    Int.toNat_natCast, Int.cast_natCast] at h
  simpa only [n] using h

/-- The integer planar precision complexities form a monotone
integer profile. Stull, Theorem 13, Section 3.2;
Lutz–Stull (2020), Lemma 2.6. -/
noncomputable def stullPrecisionIntegerProfile
    (A : Set ℕ) (x : PlanePoint) :
    EffectiveDimension.Distance.ProfilePartitionInteger.IntegerProfile where
  value := fun n =>
    precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius n)
  mono := by
    intro a b hab
    exact euclideanPrecisionComplexityNat_scale_monotone
      2 A x a b hab

/-- The integer-profile interpolation agrees on the nonnegative
half-line with the affine precision profile used in
Stull, Theorem 13, Section 3.2. -/
theorem stullPrecisionIntegerProfile_interpolate
    (A : Set ℕ) (x : PlanePoint) (u : ℝ) (hu : 0 ≤ u) :
    EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
      (stullPrecisionIntegerProfile A x).value u =
        stullPrecisionAffineProfile A x u := by
  simpa only [stullPrecisionIntegerProfile,
    stullPrecisionAffineProfile, pinnedDistancePrecisionProfile] using
    (precisionInterpolation_cell
      (fun n : ℕ =>
        precisionComplexityNat (euclideanPresentation 2)
          A x (dyadicRadius n)) u hu)

private theorem precisionInterpolation_linear_lower
    (F : ℕ → ℕ) (γ : ℝ) (N : ℕ)
    (hF : ∀ n : ℕ, N ≤ n → γ * (n : ℝ) ≤ (F n : ℝ))
    (u : ℝ) (hu : (N : ℝ) ≤ u) :
    γ * u ≤
      EffectiveDimension.Distance.ProfilePartitionInteger.interpolate F u := by
  let n : ℕ := ⌊u⌋₊
  have hNNonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have huNonneg : 0 ≤ u := le_trans hNNonneg hu
  have hnLower : (n : ℝ) ≤ u := by
    change (⌊u⌋₊ : ℝ) ≤ u
    exact Nat.floor_le huNonneg
  have hnUpper : u < (n : ℝ) + 1 := by
    change u < (⌊u⌋₊ : ℝ) + 1
    exact Nat.lt_floor_add_one u
  have hNn : N ≤ n := by
    by_contra hnot
    have hnN : n < N := Nat.lt_of_not_ge hnot
    have hnSucc : n + 1 ≤ N := Nat.succ_le_of_lt hnN
    have hnReal :
        (n : ℝ) + 1 ≤ (N : ℝ) := by
      have hc : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr hnSucc
      simpa only [Nat.cast_add, Nat.cast_one] using hc
    linarith only [hnUpper, hnReal, hu]
  let δ : ℝ := u - (n : ℝ)
  have hδNonneg : 0 ≤ δ := by
    dsimp only [δ]
    linarith only [hnLower]
  have hδLeOne : δ ≤ 1 := by
    dsimp only [δ]
    linarith only [hnUpper.le]
  have hOneMinus : 0 ≤ 1 - δ := by
    linarith only [hδLeOne]
  have hLeft :
      (1 - δ) * (γ * (n : ℝ)) ≤ (1 - δ) * (F n : ℝ) :=
    mul_le_mul_of_nonneg_left (hF n hNn) hOneMinus
  have hRight :
      δ * (γ * ((n + 1 : ℕ) : ℝ)) ≤ δ * (F (n + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left
      (hF (n + 1) (hNn.trans (Nat.le_succ n))) hδNonneg
  calc
    γ * u =
        (1 - δ) * (γ * (n : ℝ)) +
          δ * (γ * ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [δ]
      push_cast
      ring
    _ ≤ (1 - δ) * (F n : ℝ) + δ * (F (n + 1) : ℝ) :=
      add_le_add hLeft hRight
    _ =
        EffectiveDimension.Distance.ProfilePartitionInteger.interpolate F u := by
      rw [precisionInterpolation_cell F u huNonneg]
      dsimp only [δ, n]
      ring

/-- Dimension strictly above one supplies a rational slope greater
than one and an eventual growth threshold for both integer
precision complexities and their affine interpolation.
Stull, Theorem 13, Section 3.2, and Lemma 21;
Lutz–Stull (2020), Lemma 2.6. -/
theorem stullPrecisionIntegerProfile_growth_of_dimension_gt
    (A : Set ℕ) (x : PlanePoint)
    (hDim : (1 : ℝ≥0∞) <
      (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∃ γ : ℚ, (1 : ℚ) < γ ∧
      ∃ s₀ : ℕ,
        (∀ u : ℝ, (s₀ : ℝ) ≤ u →
          EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
            (stullPrecisionIntegerProfile A x).value 0 <
          EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
            (stullPrecisionIntegerProfile A x).value u - u) ∧
        (∀ r : ℕ, s₀ ≤ r →
          (γ : ℝ) * (r : ℝ) ≤
            ((stullPrecisionIntegerProfile A x).value r : ℝ)) := by
  obtain ⟨w, hOneW, hwDim⟩ := exists_between hDim
  have hwTop : w ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt (hwDim.trans_le le_top)
  have hOneWReal : (1 : ℝ) < w.toReal := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal
      (show (0 : ℝ) ≤ 1 by norm_num) hwTop).mp
      (by simpa using hOneW)
  obtain ⟨γ, hγOneReal, hγW⟩ := exists_rat_btwn hOneWReal
  have hγOne : (1 : ℚ) < γ := by
    exact_mod_cast hγOneReal
  have hγNonneg : (0 : ℝ) ≤ (γ : ℝ) :=
    le_of_lt ((by norm_num : (0 : ℝ) < 1).trans hγOneReal)
  have hγDim :
      ENNReal.ofReal (γ : ℝ) <
        (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    ((ENNReal.ofReal_lt_iff_lt_toReal hγNonneg hwTop).mpr hγW).trans hwDim
  obtain ⟨N, hN⟩ :=
    pinnedDyadicEventually_of_dimension_gt
      (euclideanPresentation 2) A x hγDim
  have hProfileNat (r : ℕ) (hr : N ≤ r) :
      (γ : ℝ) * (r : ℝ) ≤
        ((stullPrecisionIntegerProfile A x).value r : ℝ) :=
    hN r hr
  have hγGap : (0 : ℝ) < (γ : ℝ) - 1 :=
    sub_pos.mpr hγOneReal
  obtain ⟨Nδ, hNδ⟩ :=
    exists_nat_gt
      (((stullPrecisionIntegerProfile A x).value 0 : ℝ) /
        ((γ : ℝ) - 1))
  let s₀ : ℕ := max N Nδ
  have hNs₀ : N ≤ s₀ := Nat.le_max_left N Nδ
  have hNδs₀ : Nδ ≤ s₀ := Nat.le_max_right N Nδ
  have hNδReal : (Nδ : ℝ) ≤ (s₀ : ℝ) := by
    exact_mod_cast hNδs₀
  have hSlopeAtStart :
      ((stullPrecisionIntegerProfile A x).value 0 : ℝ) <
        ((γ : ℝ) - 1) * (s₀ : ℝ) := by
    have hQuotient :
        ((stullPrecisionIntegerProfile A x).value 0 : ℝ) /
            ((γ : ℝ) - 1) < (s₀ : ℝ) :=
      lt_of_lt_of_le hNδ hNδReal
    have hMult := (div_lt_iff₀ hγGap).mp hQuotient
    nlinarith only [hMult]
  have hAtZero :
      EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
        (stullPrecisionIntegerProfile A x).value 0 =
          ((stullPrecisionIntegerProfile A x).value 0 : ℝ) := by
    simp [EffectiveDimension.Distance.ProfilePartitionInteger.interpolate,
      EffectiveDimension.Distance.ProfilePartitionInteger.rinterpolate]
  refine ⟨γ, hγOne, s₀, ?_, ?_⟩
  · intro u hu
    have hNs₀Real : (N : ℝ) ≤ (s₀ : ℝ) := by
      exact_mod_cast hNs₀
    have hNu : (N : ℝ) ≤ u :=
      hNs₀Real.trans hu
    have hInterpolation :=
      precisionInterpolation_linear_lower
        (stullPrecisionIntegerProfile A x).value (γ : ℝ)
        N hProfileNat u hNu
    have hSlopeAtU :
        ((stullPrecisionIntegerProfile A x).value 0 : ℝ) <
          ((γ : ℝ) - 1) * u := by
      have hMonotone :=
        mul_le_mul_of_nonneg_left hu (le_of_lt hγGap)
      linarith only [hSlopeAtStart, hMonotone]
    calc
      EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
          (stullPrecisionIntegerProfile A x).value 0 =
          ((stullPrecisionIntegerProfile A x).value 0 : ℝ) :=
        hAtZero
      _ < ((γ : ℝ) - 1) * u := hSlopeAtU
      _ = (γ : ℝ) * u - u := by ring
      _ ≤
          EffectiveDimension.Distance.ProfilePartitionInteger.interpolate
            (stullPrecisionIntegerProfile A x).value u - u := by
        linarith only [hInterpolation]
  · intro r hr
    exact hProfileNat r (hNs₀.trans hr)

end

end Kolmogorov.PointToSet
