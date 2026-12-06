/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Nat.Basic

/-!
# Moving Dirac masses and coordinatewise maxima

A bound on each stage's total singleton mass does not bound the
sum of the coordinatewise maxima over stages. Two singleton
coordinates already contradict the common-stage selection used
in Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Lemma 3.4, equation (3.9).
-/

namespace Kolmogorov.PointToSet

/-- The singleton mass at coordinate q of the Dirac mass located
at stage s. This is the singleton specialization of the moving
Dirac example for Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Construction 3.3. -/
def movingDiracMass (s q : ℕ) : ℕ :=
  if q = s then 1 else 0

/-- At every stage, the total moving Dirac mass on coordinates
zero and one is at most one. This is the two-coordinate instance
of the budget in Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Construction 3.3, equation (3.2). -/
theorem movingDiracMass_twoPointBudget (s : ℕ) :
    movingDiracMass s 0 + movingDiracMass s 1 ≤ 1 := by
  by_cases hzero : 0 = s
  · subst s
    simp [movingDiracMass]
  · by_cases hone : 1 = s
    · subst s
      simp [movingDiracMass]
    · simp [movingDiracMass, hzero, hone]

/-- Taking the coordinatewise maxima over stages zero and one
produces total singleton mass two. This exhibits the accumulation
that invalidates the inference in Lutz–Lutz,
*Algorithmically Optimal Outer Measures*, Lemma 3.4,
equation (3.9). -/
theorem movingDiracMass_sumOfMaxima :
    max (movingDiracMass 0 0) (movingDiracMass 1 0) +
      max (movingDiracMass 0 1) (movingDiracMass 1 1) = 2 := by
  simp [movingDiracMass]

/-- No single stage realizes the sum of the two coordinatewise
maxima. Thus the common-stage selection asserted in Lutz–Lutz,
*Algorithmically Optimal Outer Measures*, Lemma 3.4,
equation (3.9), does not follow from the stage budgets. -/
theorem movingDiracMass_sumOfMaxima_ne_stageSum (s : ℕ) :
    max (movingDiracMass 0 0) (movingDiracMass 1 0) +
      max (movingDiracMass 0 1) (movingDiracMass 1 1) ≠
        movingDiracMass s 0 + movingDiracMass s 1 := by
  intro h
  have hbudget := movingDiracMass_twoPointBudget s
  rw [← h, movingDiracMass_sumOfMaxima] at hbudget
  exact (by decide : ¬ ((2 : ℕ) ≤ 1)) hbudget

end Kolmogorov.PointToSet
