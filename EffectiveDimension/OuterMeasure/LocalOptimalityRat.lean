/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.OuterMeasure.LocalOptimal
import EffectiveDimension.OuterMeasure.SingletonDomination
import EffectiveDimension.OuterMeasure.SetComplexityApproximation
import EffectiveDimension.OuterMeasure.GlobalOptimal
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.OuterMeasure.Basic

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Rational-valued lower semicomputability on finite rational sets,
including rational support. Lutz–Lutz, *Algorithmically Optimal Outer
Measures*, Section 3, p. 3. -/
def LowerSemicomputableOuterMeasureRat {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0 ∧
  ∃ a : ℕ → List (Fin n → ℚ) → ℚ,
    Computable₂ a ∧
    (∀ s L, 0 ≤ a s L) ∧
    (∀ s L, a s L ≤ a (s + 1) L) ∧
    (∀ s L, ENNReal.ofReal (a s L : ℝ) ≤ μ (rationalVectorSet L.toFinset)) ∧
    (∀ L, (⨆ s, ENNReal.ofReal (a s L : ℝ)) = μ (rationalVectorSet L.toFinset))

/-- A scale factor is subexponential when it is eventually at least
`2 ^ (-(r / k))` for every fixed rate `1 / k`. The exponent is the real
`r / k`, which is the paper's form; the integer threshold `r / k` gives the
same class, since `2 * ((r / (2 * k))) ≤ r / k` implies
`2 ^ (-(r / k)) ≤ 2 ^ (-2 * ((r / (2 * k))))`, but the real form makes the
product closure `IsSubexponentialFactor.mul` an exact exponent identity
`-(r / (2k)) + -(r / (2k)) = -(r / k)`. Lutz–Lutz, Section 4, p. 11. -/
def IsSubexponentialFactor (b : ℕ → ℝ≥0∞) : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) ≤ b r

/-- Domination on all dyadic cubes with a single subexponential factor
chosen before the scale and cube. Lutz–Lutz, Section 4, p. 11. -/
def CubeDominatesRat {n : ℕ}
    (μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ b : ℕ → ℝ≥0∞, IsSubexponentialFactor b ∧
    ∀ r : ℕ, ∀ m : Fin n → ℤ,
      b r * ν (dyadicCube r m) ≤ μ (dyadicCube r m)

/-- Local optimality for the rational-valued finite-set interface.
Lutz–Lutz, Definition in Section 4, p. 11. -/
def IsLocallyOptimalRat {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  StronglyFiniteOuterMeasure μ ∧
  LowerSemicomputableOuterMeasureRat μ ∧
  ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
    StronglyFiniteOuterMeasure ν →
    LowerSemicomputableOuterMeasureRat ν →
    CubeDominatesRat μ ν

/-- Products of subexponential scale factors are subexponential.
Lutz–Lutz, Section 4, p. 11, composition of domination factors. -/
theorem IsSubexponentialFactor.mul
    {b c : ℕ → ℝ≥0∞}
    (hb : IsSubexponentialFactor b)
    (hc : IsSubexponentialFactor c) :
    IsSubexponentialFactor (fun r => b r * c r) := by
  intro k hk
  obtain ⟨N₁, h₁⟩ := hb (2 * k) (by omega)
  obtain ⟨N₂, h₂⟩ := hc (2 * k) (by omega)
  refine ⟨max N₁ N₂, fun r hr => ?_⟩
  have h₁r := h₁ r (le_trans (le_max_left _ _) hr)
  have h₂r := h₂ r (le_trans (le_max_right _ _) hr)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hexp : -((r : ℝ) / (k : ℝ)) =
      -((r : ℝ) / ((2 * k : ℕ) : ℝ)) + -((r : ℝ) / ((2 * k : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul h₁r h₂r (by positivity) (by positivity)

/-- Corollary 4.6: among strongly finite rational-valued lower
semicomputable outer measures, local optimality is equivalent to
domination of the locally optimal reference measure on dyadic cubes.
Lutz–Lutz, Corollary 4.6, p. 12. -/
theorem locallyOptimal_iff_cubeDomination
    {n : ℕ} (μ κ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hμlsc : LowerSemicomputableOuterMeasureRat μ)
    (hκ : IsLocallyOptimalRat κ) :
    IsLocallyOptimalRat μ ↔ CubeDominatesRat μ κ := by
  constructor
  · intro h
    exact h.2.2 κ hκ.1 hκ.2.1
  · rintro ⟨b, hb, hdom⟩
    refine ⟨hμ, hμlsc, ?_⟩
    intro ν hν hνlsc
    obtain ⟨c, hc, hκν⟩ := hκ.2.2 ν hν hνlsc
    refine ⟨fun r => b r * c r, hb.mul hc, ?_⟩
    intro r m
    calc
      (b r * c r) * ν (dyadicCube r m) =
          b r * (c r * ν (dyadicCube r m)) := by ac_rfl
      _ ≤ b r * κ (dyadicCube r m) := by
        exact mul_le_mul_of_nonneg_left (hκν r m) (zero_le : (0 : ℝ≥0∞) ≤ b r)
      _ ≤ μ (dyadicCube r m) := hdom r m

end Kolmogorov.PointToSet
