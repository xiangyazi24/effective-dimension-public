/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SetTheory.CountablePredecessorJoins

/-!
# Meager covering thresholds in Cantor space

The covering hypothesis says that every family of fewer than kappa dense
open subsets of Cantor space has nonempty intersection. This is the
regular-open formulation of the covering number of the meager ideal.

Reference: Stull, Lemma 18, and the simultaneous finite-word selection
argument for the block construction.
-/

namespace Kolmogorov.PointToSet

open scoped Topology

/-- Every family of fewer than kappa dense open subsets of Cantor space
has nonempty intersection. This is the dense-open formulation of the
meager covering threshold used in the finite-word selection argument.
Stull, Lemma 18, Route 1. -/
def MeagerCoveringAtLeast (kappa : Cardinal) : Prop :=
  ∀ S : Set (Set (ℕ → Bool)),
    Cardinal.mk S < kappa →
    (∀ U ∈ S, IsOpen U ∧ Dense U) →
    (Set.sInter S).Nonempty

/-- A covering hypothesis at a larger cardinal implies the same
hypothesis at every smaller cardinal. Stull, Lemma 18, Route 1. -/
theorem MeagerCoveringAtLeast.mono
    {κ μ : Cardinal} (hκμ : κ ≤ μ)
    (hμ : MeagerCoveringAtLeast μ) :
    MeagerCoveringAtLeast κ := by
  intro S hS hFamily
  exact hμ S (lt_of_lt_of_le hS hκμ) hFamily

end Kolmogorov.PointToSet
