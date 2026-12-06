/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison

/-! # Dyadic direction names relative to a point oracle -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The paired retained/omitted grid word has logarithmic complexity
in any oracle computing the direction point oracle. No decision of
dyadic-boundary equalities is needed. Lutz–Stull, repaired Theorem 4.1,
the finite retained-coordinate comparison. -/
theorem oracle_pairedDirectionGrid_log {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (O : Set ℕ) (hO : charOracle (pointOracle (euclideanAppend x y)) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℕ,
      (oracleComplexity O (pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid y u))
        (rationalEuclideanVectorCode m (realDyadicGrid x u))) : ℝ) ≤
        6 * Real.logb 2 ((u : ℝ) + 2) + C := by
  let z := euclideanAppend x y
  let V := pointOracle z
  obtain ⟨a, ha⟩ := pointOracle_precision_log z
  obtain ⟨b, hb⟩ := euclideanAppend_coarseGridCode_equiv V m n
  obtain ⟨c, hc⟩ := oracle_monotonicity V O hO
  refine ⟨max 0 (a + b + (c : ℝ)), le_max_left _ _, ?_⟩
  intro u
  let E := pairCode
    (rationalEuclideanVectorCode n (realDyadicGrid y u))
    (rationalEuclideanVectorCode m (realDyadicGrid x u))
  have hm : (oracleComplexity O E : ℝ) ≤ (oracleComplexity V E : ℝ) + (c : ℝ) := by
    exact_mod_cast hc E
  have hlog : Real.logb 2 ((u : ℝ) + 1) ≤ Real.logb 2 ((u : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · positivity
    · linarith
  have hmax : a + b + (c : ℝ) ≤ max 0 (a+b+(c : ℝ)) := le_max_right _ _
  have hbox := (hb x y u).2
  have hp := ha u
  exact hm.trans (by linarith only [hbox, hp, hlog, hmax])

/-- One auxiliary oracle can compute the point names of each of a
countable family of reordered directions. Fix it only after selecting
the direction; no randomness relative to this auxiliary oracle is
asserted. Lutz–Stull, Theorem 4.1 and the order of its application. -/
theorem pointOracle_family_upperCone {ι : Type*} [Encodable ι] {d : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ V : Set ℕ, ∀ i, charOracle (pointOracle (z i)) ≤ᵀ charOracle V := by
  let F (j : ℕ) : Set ℕ :=
    (Encodable.decode (α := ι) j).elim ∅ (fun i => pointOracle (z i))
  refine ⟨oracleCountableJoin F, fun i => ?_⟩
  have h := oracle_joins_countable F (Encodable.encode i)
  simpa only [F, Encodable.encodek, Option.elim_some] using h

end Kolmogorov.PointToSet
