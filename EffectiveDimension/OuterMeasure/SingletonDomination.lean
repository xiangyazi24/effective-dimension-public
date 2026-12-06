/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalAtomic
import EffectiveDimension.OuterMeasure.SetComplexity
import EffectiveDimension.OuterMeasure.GlobalOptimal
import EffectiveDimension.OuterMeasure.RationalSemimeasureTransport
import KolmogorovMathlib.AlgorithmicProbability.Coding
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.NormNum

/-!
# Domination of rational singleton masses

A finite-set lower approximation restricts to singleton lists. The
resulting rational mass is summable for a strongly finite outer measure.
Canonical-code transport and dyadic normalization give a uniform bound by
the optimal prefix-complexity weight, which is bounded by the a priori
semimeasure with empty auxiliary input.

Lutz–Lutz, *Algorithmically Optimal Outer Measures*, equation (4.3).
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open Kolmogorov
open scoped ENNReal Computability

/-- Restricting a lower approximation on finite rational sets to singleton
lists gives uniformly lower-semicomputable rational singleton masses.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, equation (4.3). -/
theorem LowerSemicomputableOuterMeasure.singletonMass {n : ℕ}
    {ν : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hν : LowerSemicomputableOuterMeasure ν) :
    IsLowerSemicomputableSingletonMass ν := by
  classical
  obtain ⟨a, hbelow, hmono, hsup, hcomp⟩ := hν.2
  have hset (q : Fin n → ℚ) :
      rationalVectorSet ([q].toFinset) =
        ({rationalEuclideanPoint q} :
          Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp [rationalVectorSet, eq_comm]
  refine ⟨fun s q => a s [q], ?_, ?_, ?_, ?_⟩
  · intro q s
    simpa only [hset] using hbelow [q] s
  · intro q s
    exact hmono [q] s
  · intro q
    simpa only [hset] using hsup [q]
  · have hf := (Computable.fst :
      Computable (Prod.fst : ℕ × (Fin n → ℚ) → ℕ))
    have hq := (Computable.snd :
      Computable (Prod.snd : ℕ × (Fin n → ℚ) → (Fin n → ℚ)))
    have hlist := (Primrec.list_cons (α := Fin n → ℚ)).to_comp.comp
      hq (Computable.const ([] : List (Fin n → ℚ)))
    have h := hcomp.comp (hf.pair hlist)
    exact h.of_eq fun p => rfl

/-- The rational singleton masses of a strongly finite
lower-semicomputable outer measure are dominated by the a priori
semimeasure of an optimal conditional prefix machine at empty auxiliary
input. One strictly positive coefficient works for every rational point.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, equation (4.3). -/
theorem stronglyFiniteOuterMeasure_singletonDomination {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hstrong : StronglyFiniteOuterMeasure ν)
    (hlsc : LowerSemicomputableOuterMeasure ν) :
    ∃ a : ℝ≥0∞, 0 < a ∧
      ∀ q : Fin n → ℚ,
        a * ν {rationalEuclideanPoint q} ≤
          aprioriMeasure U (rationalEuclideanVectorCode n q) [] := by
  let T : ℝ≥0∞ :=
    ∑' q : Fin n → ℚ, ν {rationalEuclideanPoint q}
  let B : ℝ≥0∞ := max 1 T
  have hBpos : 0 < B :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1)
      (le_max_left 1 T)
  have hBfin : B < ⊤ := max_lt (by norm_num) hstrong.2
  have hbound :
      (∑' q : Fin n → ℚ, ν {rationalEuclideanPoint q}) ≤ B :=
    le_max_right 1 T
  have hmass : IsLowerSemicomputableSingletonMass ν :=
    hlsc.singletonMass
  obtain ⟨C, hC⟩ :=
    canonicalRationalVectorMass_le_prefixComplexityWeight
      ν hmass B hBpos hBfin hbound hU
  refine ⟨C / B, hC.1, ?_⟩
  intro q
  have hq := hC.2.2 (rationalEuclideanVectorCode n q)
  rw [canonicalRationalVectorMass_code] at hq
  exact hq.trans
    (complexityWeight_KP_le_aprioriMeasure U
      (rationalEuclideanVectorCode n q) [])

end Kolmogorov.PointToSet
