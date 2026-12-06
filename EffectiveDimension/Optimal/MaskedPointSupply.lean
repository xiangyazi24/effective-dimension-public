/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.EpochMask
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Euclidean.RelativeRandomReal

/-!
# Points of prescribed precision profile relative to every oracle

For the mask `epochMask α β`, and for every oracle `B`, there is a real in the
unit interval whose unrelativized precision complexity is the number of kept
positions up to a logarithmic error, and whose `B`-relative precision
complexity is at least that number up to a logarithmic error.

Reference: D. M. Stull (2022), Lemma 37.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Precision complexity of a real, read through the one-dimensional Euclidean
presentation, at dyadic precision `r`. -/
noncomputable def eucPrecision (A : Set ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
    (dyadicRadius r) : ℝ)

/-- For every oracle there is a unit-interval real whose complexity profile
is the profile `M` up to a logarithmic error without oracle, and at least `M`
up to a logarithmic error relative to the oracle. -/
def MaskPointSupply (M : ℕ → ℕ) : Prop :=
  ∀ B : Set ℕ, ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
    eucPrecision ∅ x r ≤ (M r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C ∧
    (M r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤ eucPrecision B x r

theorem binaryReal_nonneg_of (w : ℕ → Bool) : 0 ≤ binaryReal w := by
  unfold binaryReal
  refine tsum_nonneg fun n => ?_
  positivity

theorem binaryReal_lt_one_of (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w) :
    binaryReal w < 1 := by
  have := binaryReal_prefix_strict_upper w hw 0
  have h0 : ((Kolmogorov.bitsValue ([] : Kolmogorov.BitString) : ℚ) : ℝ) = 0 := by
    simp [Kolmogorov.bitsValue, Kolmogorov.bitsNum]
  simp only [binaryPrefix, List.range_zero, List.map_nil] at this
  rw [h0] at this
  simpa using this

theorem maskPointSupply_epochMask (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    MaskPointSupply (maskOnCount (epochMask α β)) := by
  intro B
  obtain ⟨y, hy0, hy1, Cy, hCy0, hCy⟩ := exists_relative_prefix_random B
  obtain ⟨Cu, hCu0, hCu⟩ :=
    masked_precision_upper (∅ : Set ℕ) epochMaskCode epochMaskCode_primrec
  obtain ⟨Cl, hCl0, hCl⟩ :=
    masked_precision_lower B epochMaskCode epochMaskCode_primrec
  have hw := signedBinaryBit_canonical (y 0)
  have hwr := binaryReal_signedBinaryBit (y 0) hy0 hy1
  have hmw : HasCanonicalBinaryExpansion
      (maskedBits (epochMask α β) (signedBinaryBit (y 0))) :=
    maskedBits_canonical _ _ hw
  have hyone : euclideanOne (y 0) = y := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [euclideanOne]
  refine ⟨binaryReal (maskedBits (epochMask α β) (signedBinaryBit (y 0))),
    binaryReal_nonneg_of _, binaryReal_lt_one_of _ hmw,
    5 * Cu + Cy + 5 * Cl, by positivity, fun r => ?_⟩
  have hmask : ∀ n, n < r →
      epochMaskCode (epochCode α β r) n = epochMask α β n :=
    fun n hn => epochMaskCode_eq α β r n hn.le
  have hcode := epochCode_logb α β hα0 hα1 hβ0 hβ1 r
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hu := hCu (epochMask α β) (signedBinaryBit (y 0)) (epochCode α β r) r hw hmask
  have hl := hCl (epochMask α β) (signedBinaryBit (y 0)) (epochCode α β r) r hw hmask
  rw [hwr, hyone] at hl
  have hr := hCy r
  have hcnt := maskOnCount_add_maskOffCount (epochMask α β) r
  have hcntR : (maskOnCount (epochMask α β) r : ℝ) +
      (maskOffCount (epochMask α β) r : ℝ) = (r : ℝ) := by
    exact_mod_cast hcnt
  have hCuL := mul_le_mul_of_nonneg_left hcode hCu0
  have hClL := mul_le_mul_of_nonneg_left hcode hCl0
  have p1 := mul_nonneg hCu0 hL
  have p2 := mul_nonneg hCl0 hL
  have p3 := mul_nonneg hCy0 hL
  unfold eucPrecision
  constructor
  · linarith only [hu, hCuL, p1, p2, p3, hCu0, hCl0, hCy0]
  · linarith only [hl, hClL, hr, hcntR, p1, p2, p3, hCu0, hCl0, hCy0]

end Kolmogorov.PointToSet
