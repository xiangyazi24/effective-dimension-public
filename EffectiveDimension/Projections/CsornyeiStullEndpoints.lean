/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentration
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import EffectiveDimension.Line.FurstenbergSets

/-!
# The two external estimates used by Csörnyei–Stull

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228v4), use two results from the literature:

* Theorem 2.1, the incidence estimate of Ren–Wang
  (arXiv:2308.08819v3, Theorem 4.1), stated here for the normalized dyadic
  configurations of `IsDyadicIncidenceConfiguration`;
* Theorem 2.2, the thin-tube estimate of Orponen–Shmerkin–Wang
  (arXiv:2209.00348v1, Corollary 2.21).

This file only *states* the two estimates as propositions. They are not
axioms: every theorem that uses one of them takes it as an explicit
hypothesis, so the dependency is visible in its type.

The statements are deliberately at most as strong as the cited sources.
In the incidence estimate the gain exponent `η`, the threshold scale and the
constant may depend on the fibre-size comparison constants as well as on
`ε, s, t`, and the configurations are those of the unit chart. In the thin-tube estimate both measures
are additionally assumed to be compactly supported, which is the setting of
every application in Csörnyei–Stull.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The incidence exponent `min{t, (s + t)/2, 1}` of Ren–Wang.
Csörnyei–Stull, Theorem 2.1, (6). -/
def renWangExponent (s t : ℝ) : ℝ :=
  min t (min ((s + t) / 2) 1)

/-- The unit normalization of an incidence configuration: the point cells lie in
`[0,1)²` and every tube has slope in `[-1,1)` (the setting of Ren–Wang's
`δ`-tubes meeting `[0,1]²`, and of every application in Csörnyei–Stull). -/
def IsUnitDyadicIncidence (k : ℕ) (P : Finset DyadicCellAddress)
    (T : DyadicCellAddress → Finset DyadicCellAddress) : Prop :=
  (∀ Q ∈ P, 0 ≤ Q.1 ∧ Q.1 < 2 ^ k ∧ 0 ≤ Q.2 ∧ Q.2 < 2 ^ k) ∧
    ∀ Q ∈ P, ∀ L ∈ T Q, -(2 : ℤ) ^ k ≤ L.1 ∧ L.1 < 2 ^ k

/-- **Ren–Wang incidence estimate** (Csörnyei–Stull, Theorem 2.1).
For every `ε > 0`, `0 < s ≤ 1` and `0 < t ≤ 2` there are `η > 0`, a
threshold scale and a constant `c₀ > 0` such that every normalized dyadic
configuration at scale `2⁻ᵏ` in the unit chart (`R = 1`, point cells in
`[0,1)²`, slopes in `[-1,1)`) whose point family is a `(2⁻ᵏ, t, 2^{kη})`-set
and whose tube fibres are `(2⁻ᵏ, s, 2^{kη})`-sets of common size `≍ M`
satisfies `|⋃_Q T(Q)| ≥ c₀ 2^{k(min{t,(s+t)/2,1} - ε)} M`.

Ren–Wang, arXiv:2308.08819v3, Theorem 4.1. Proved from Ren–Wang's Theorem 6.1
in `renWangIncidence_of_thm61` (`RenWangFromThm61.lean`). -/
def RenWangIncidenceEstimate : Prop :=
  ∀ ε s t : ℝ, 0 < ε → 0 < s → s ≤ 1 → 0 < t → t ≤ 2 →
  ∀ cmin cmax : ℝ, 0 < cmin → cmin ≤ cmax →
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ k : ℕ, k₀ ≤ k →
    ∀ (M : ℕ) (P : Finset DyadicCellAddress)
      (T : DyadicCellAddress → Finset DyadicCellAddress),
      IsDyadicIncidenceConfiguration k s t η cmin cmax 1 M P T →
      IsUnitDyadicIncidence k P T →
      c₀ * (FrostmanDyadic.side k) ^ (-(renWangExponent s t) + ε) * (M : ℝ) ≤
        ((activeDyadicTubes P T).card : ℝ)

/-- An affine line in the plane, given by a point and a nonzero direction. -/
def IsPlaneAffineLine (L : Set PlanePoint) : Prop :=
  ∃ p e : PlanePoint, e ≠ 0 ∧ L = lineCarrier p e

/-- A finite Borel measure on the plane is supported in some compact set. -/
def HasCompactSupportSet (μ : Measure PlanePoint) : Prop :=
  ∃ K : Set PlanePoint, IsCompact K ∧ μ Kᶜ = 0

/-- **Orponen–Shmerkin–Wang thin tubes** (Csörnyei–Stull, Theorem 2.2).
Let `0 < s ≤ 1` and let `μ, ν` be compactly supported Borel probability
measures on the plane, both `s`-Frostman, with `μ(L) ν(L) < 1` for every
affine line `L`. For every `0 ≤ σ < s` there are a Borel relation `E` of
positive `μ × ν` mass and one constant `C` such that every tube of width `r`
around a line through a pin `x` carries at most `C r^σ` of the fibre `E_x`.

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Corollary 2.21 with
Definition 2.1. -/
def OSWThinTubesEstimate : Prop :=
  ∀ (s : ℝ≥0) (μ ν : Measure PlanePoint) (Cμ Cν : ℝ),
    s ≤ 1 → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    HasCompactSupportSet μ → HasCompactSupportSet ν →
    FrostmanBallBound μ s Cμ → FrostmanBallBound ν s Cν →
    (∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1) →
    ∀ σ : ℝ, 0 ≤ σ → σ < s →
      ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧
        0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
        ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
          ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤
            ENNReal.ofReal (C * r ^ σ)

/-- The incidence exponent never exceeds one. -/
theorem renWangExponent_le_one (s t : ℝ) : renWangExponent s t ≤ 1 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The incidence exponent never exceeds the point exponent. -/
theorem renWangExponent_le_left (s t : ℝ) : renWangExponent s t ≤ t :=
  min_le_left _ _

/-- The incidence exponent is monotone in both exponents. -/
theorem renWangExponent_mono {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    renWangExponent s t ≤ renWangExponent s' t' := by
  unfold renWangExponent
  exact min_le_min ht (min_le_min (by linarith) le_rfl)

end

end Kolmogorov.PointToSet
