/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalProductFactors
import EffectiveDimension.Optimal.OneDimensionalOptimalTransport
import EffectiveDimension.Optimal.HalfDimensionalCantorSet

/-!
# Nonoptimal Hausdorff oracles in every positive Euclidean dimension

The one-dimensional construction and the critical plane case are
base cases. Higher dimensions follow by adjoining a singleton or
the regular unit-interval attractor.

D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18 and Theorem 22.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The critical two-dimensional set of Hausdorff dimension one has
no optimal Hausdorff oracle under the continuum hypothesis.
Stull, Lemmas 18 and 21, Theorem 22. -/
theorem exists_euclideanPlane_set_withoutOptimalOracle_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      E.Nonempty ∧ dimH E = ENNReal.ofReal 1 ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation 2) E A := by
  obtain ⟨Gstull, hGnonempty, hGdimension, hGnonoptimal⟩ :=
    Kolmogorov.PointToSet.exists_euclideanOne_set_withoutOptimalOracle_of_CH
      CH (1 / 2 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨hProductNonempty, hProductDimension, hProductNonoptimal⟩ :=
    halfCantorStullProduct Gstull hGnonempty hGdimension
      (fun ⟨A, hA⟩ => hGnonoptimal A hA)
  refine ⟨euclideanProductSet 1 1 halfCantorSet Gstull,
    hProductNonempty, hProductDimension, ?_⟩
  intro A hA
  exact hProductNonoptimal ⟨A, hA⟩

/-- Transport of a set without an optimal oracle along an equality of
ambient dimensions. -/
private theorem euclideanSet_transport {n n' : ℕ} (h : n = n') (s : ℝ)
    (H : ∃ E : Set (EuclideanSpace ℝ (Fin n)),
      E.Nonempty ∧ dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation n) E A) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n')),
      E.Nonempty ∧ dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation n') E A := by
  subst h
  exact H

/-- Every strictly intermediate Hausdorff dimension in every
positive Euclidean dimension is realized by a nonempty set with
no optimal Hausdorff oracle under the continuum hypothesis.
Stull, Theorem 22. -/
theorem exists_euclideanSet_withoutOptimalOracle_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) (hsn : s < n) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)),
      E.Nonempty ∧ dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation n) E A := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
      by_cases hnone : n = 1
      · subst n
        obtain ⟨E, hE, hdimension, hnonoptimal⟩ :=
          exists_euclideanOne_set_withoutOptimalOracle_of_CH
            CH s hs (by exact_mod_cast hsn)
        exact ⟨E, hE, hdimension, hnonoptimal⟩
      · have hnlarge : 2 ≤ n := by omega
        obtain ⟨m, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hm : 0 < m := by omega
        by_cases hsmall : s < m
        · obtain ⟨G, hGnonempty, hGdimension, hGnonoptimal⟩ :=
            ih m (by omega) hm s hs hsmall
          obtain ⟨hne, hdim, hno⟩ :=
            singletonProduct_step m hm G hGnonempty s
              hGdimension (fun ⟨A, hA⟩ => hGnonoptimal A hA)
          exact euclideanSet_transport (by omega : 1 + m = m.succ) s
            ⟨_, hne, hdim, fun A hA => hno ⟨A, hA⟩⟩
        · by_cases hone : s = 1
          · have hms : (m : ℝ) ≤ s := le_of_not_gt hsmall
            have hmLower : (1 : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast hm
            have hmUpper : (m : ℝ) ≤ 1 := by
              simpa [hone] using hms
            have hmEqReal : (m : ℝ) = 1 :=
              le_antisymm hmUpper hmLower
            have hmEq : m = 1 := by exact_mod_cast hmEqReal
            subst m
            subst s
            simpa using
              exists_euclideanPlane_set_withoutOptimalOracle_of_CH CH
          · have hms : (m : ℝ) ≤ s := le_of_not_gt hsmall
            have hlarge : 1 < s := by
              by_contra hnot
              have hsle : s ≤ 1 := le_of_not_gt hnot
              have hmLower : (1 : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast hm
              have hmUpper : (m : ℝ) ≤ 1 := hms.trans hsle
              have hmEqReal : (m : ℝ) = 1 :=
                le_antisymm hmUpper hmLower
              have hmEq : m = 1 := by exact_mod_cast hmEqReal
              have hsEq : s = 1 :=
                le_antisymm hsle (by simpa [hmEq] using hms)
              exact hone hsEq
            have hst : 0 < s - 1 := by linarith
            have hsn' : s < (m : ℝ) + 1 := by exact_mod_cast hsn
            have hstUpper : s - 1 < m := by linarith
            obtain ⟨G, hGnonempty, hGdimension, hGnonoptimal⟩ :=
              ih m (by omega) hm (s - 1) hst hstUpper
            obtain ⟨hProductNonempty, hProductDimension,
              hProductNonoptimal⟩ :=
              unitIntervalProduct_step m hm G hGnonempty (s - 1)
                hst.le hGdimension (fun ⟨A, hA⟩ => hGnonoptimal A hA)
            have hdimension :
                dimH (euclideanProductSet 1 m unitRegularSet G) =
                  ENNReal.ofReal s := by
              calc
                dimH (euclideanProductSet 1 m unitRegularSet G) =
                    ENNReal.ofReal (1 + (s - 1)) :=
                  hProductDimension
                _ = ENNReal.ofReal s :=
                  congrArg ENNReal.ofReal (by ring)
            exact euclideanSet_transport (by omega : 1 + m = m.succ) s
              ⟨_, hProductNonempty, hdimension,
                fun A hA => hProductNonoptimal ⟨A, hA⟩⟩

end Kolmogorov.PointToSet
