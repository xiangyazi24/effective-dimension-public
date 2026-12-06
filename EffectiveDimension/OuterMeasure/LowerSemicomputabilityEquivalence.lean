/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalOptimalitySingletonMass
import KolmogorovMathlib.Foundation.PrimrecExtras
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Order.MonotoneConvergence

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal Topology

/-- A rational-valued lower approximation on finite rational lists
induces a dyadic-natural lower approximation by rounding down at the
current precision. The support condition is the same in both
presentations. Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Section 3, definition of lower semicomputability. -/
theorem lowerSemicomputableOuterMeasure_of_rat {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : LowerSemicomputableOuterMeasureRat μ) :
    LowerSemicomputableOuterMeasure μ := by
  classical
  obtain ⟨a, ha, hnonneg, hmono, hbound, hsup⟩ := hμ.2
  have hmon (L : List (Fin n → ℚ)) :
      Monotone (fun s => a s L) :=
    monotone_nat_of_le_succ (fun s => hmono s L)
  have hlim (L : List (Fin n → ℚ)) :
      (⨆ s, dyadicValue (ratDyadicFloor (a s L) s) s) =
        μ (rationalVectorSet L.toFinset) := by
    rw [iSup_dyadicValue_ratDyadicFloor (hmon L)]
    exact hsup L
  refine ⟨hμ.1, fun s L => ratDyadicFloor (a s L) s, ?_, ?_, ?_, ?_⟩
  · intro L s
    exact (le_iSup
      (fun k => dyadicValue (ratDyadicFloor (a k L) k) k) s).trans_eq
        (hlim L)
  · intro L s
    exact dyadicValue_ratDyadicFloor_mono_of_le (hmono s L) s
  · exact hlim
  · have hf : Computable (Prod.fst :
        ℕ × List (Fin n → ℚ) → ℕ) := Computable.fst
    have hL : Computable (Prod.snd :
        ℕ × List (Fin n → ℚ) → List (Fin n → ℚ)) := Computable.snd
    have hvalue := ha.comp hf hL
    have h := computable_ratDyadicFloor.comp hvalue hf
    exact h.of_eq fun p => rfl

end Kolmogorov.PointToSet
