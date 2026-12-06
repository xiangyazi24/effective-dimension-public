/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import EffectiveDimension.Distance.PinnedIntervals

/-!
# Cholak et al., Theorem 3: conditional finishing estimate

See arXiv:2509.05211v2, §4, (22)–(23) and the inequality chain that
follows (23). This module does not prove the incidence/decoder step.

A needed repair to the printed chain is explicit in the input:
the witness's coarse cost must be bounded by the original point's
coarse cost, up to the log budget. For example, impose a coarse-cost
cap when enumerating X (with the cap in the finite advice); then
prove all the cardinality and enumeration claims for that new X.

A separate outstanding input is a valid narrow-neighbour bound for
the radial relation in Lemma 1. Very close centres can have nearly
parallel rays toward the target while their connecting line is
transverse. Counting only centres in an angular cap about the ray
from one centre does not give that bound: take v = (0, 0), u = (0, 2⁻¹²),
and d = (1, 0). The two rays to d differ by less than 2⁻⁸, while the
unit vector from v to u is orthogonal to the ray from v to d. This affects existence of
the witness and is not hidden inside a proof of Theorem 3 here.
-/

namespace Kolmogorov.PointToSet.Cholak

noncomputable section

/-- A two-centre certificate for the nontrivial branch of Theorem 3, §4.
The four costs are the witness's fine and coarse costs and the two
radius description costs. The common logarithmic allowance may absorb
different fixed constants in the separate inequalities. -/
structure PairBudget
    (point radius coarse loss angular remainder : ℝ) where
  fineCost : ℝ
  coarseCost : ℝ
  leftCost : ℝ
  rightCost : ℝ
  fineLower : point ≤ fineCost + 2 * loss + remainder
  coarseUpper : coarseCost ≤ coarse + remainder
  decode : fineCost ≤ leftCost + rightCost + coarseCost + 4 * angular + remainder
  leftUpper : leftCost ≤ radius + remainder
  rightUpper : rightCost ≤ radius + remainder

/-- Finishing arithmetic for the repaired (22)–(23) in Theorem 3:
subtract the *original* coarse cost using the certificate's upper
bound on the witness coarse cost. -/
theorem PairBudget.bound
    {point radius coarse loss angular remainder : ℝ}
    (h : PairBudget point radius coarse loss angular remainder) :
    point - coarse ≤ 2 * radius + 2 * loss + 4 * angular + 5 * remainder := by
  linarith only [h.fineLower, h.coarseUpper, h.decode, h.leftUpper, h.rightUpper]

/-- Theorem 3, (16), conditional on the finite two-centre certificates.
The uniform logarithmic constant and the certificate cutoff are
selected before r and s. The first disjunct in the input handles
the trivial branch by a nonpositive target; the other disjunct bears
the data and costs of (22)–(23). The real inequality `δ < ε/6` used here
is the numerical consequence of the theorem's direction threshold and
the unit-circle dimension cap. This lemma does not establish either
the certificate family or the unit-circle cap. -/
theorem mixedHalf_eventually_of_pairBudget
    (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ)
    (hε : 0 < (ε : ℝ)) (hδ : (δ : ℝ) < (ε : ℝ) / 6)
    (hcert : ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      RetainsPointAt A y x δ r → ∀ s : ℕ,
      let X : ℝ := conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x x r s
      let D : ℝ := conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        (oracleJoin A (pointOracle y))
        (euclideanOne (dist x y)) (euclideanOne (dist x y)) r s
      let L := C * Real.logb 2 ((r : ℝ) + 2)
      X ≤ 2 * (ε : ℝ) * (r : ℝ) ∨
        ∃ P K T : ℝ, X ≤ P - K + L ∧ T ≤ (ε : ℝ) * (r : ℝ) / 3 ∧
          Nonempty (PairBudget P D K ((δ : ℝ) * (r : ℝ)) T L)) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → RetainsPointAt A y x δ r →
      ∀ s : ℕ, MixedHalfAt A y x (dist x y) ε r s := by
  obtain ⟨C, hC, R, hR⟩ := hcert
  have hη : 0 < (ε : ℝ) / 18 := by positivity
  obtain ⟨RLog, hLog⟩ :=
    eventually_logarithmic_precision_bound C ((ε : ℝ) / 18) hη
  refine ⟨max R RLog, ?_⟩
  intro r hr hret s
  have hr' : R ≤ r := (le_max_left _ _).trans hr
  have hrlog : RLog ≤ r := (le_max_right _ _).trans hr
  have hsmall := hLog r hrlog
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hδr := mul_le_mul_of_nonneg_right hδ.le hr0
  have hc := hR r hr' hret s
  dsimp only at hc
  unfold MixedHalfAt
  rcases hc with htriv | ⟨P, K, T, hX, hT, ⟨hpair⟩⟩
  · have hD : (0 : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          (oracleJoin A (pointOracle y))
          (euclideanOne (dist x y)) (euclideanOne (dist x y)) r s : ℝ) :=
      Nat.cast_nonneg _
    linarith only [htriv, hD]
  · have hb := hpair.bound
    have hL : C * Real.logb 2 ((r : ℝ) + 2) ≤ ((ε : ℝ) / 18) * (r : ℝ) := by
      calc
        C * Real.logb 2 ((r : ℝ) + 2) ≤ C * Real.logb 2 ((r : ℝ) + 2) + C :=
          le_add_of_nonneg_right hC
        _ ≤ _ := hsmall
    linarith only [hX, hT, hb, hδr, hL]

end

end Kolmogorov.PointToSet.Cholak
