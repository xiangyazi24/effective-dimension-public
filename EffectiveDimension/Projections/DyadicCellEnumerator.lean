/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCardinalityCoding
import EffectiveDimension.Oracle.ShortestProgram
import Mathlib.Data.Finset.Prod

/-!
# Complexity-bounded normalized dyadic cells

The relation below uses conditional oracle prefix complexity:
the output is the normalized dyadic cell word, and its condition is the
advice string. The uniform-enumeration parameter is
`pairCode (pairCode (natBits bound) advice) (natBits scale)`.
Thus its outer first component contains the packed advice/threshold pair,
and its outer second component contains the scale. The threshold is decoded
from the first component of the packed advice/threshold pair; the original
advice is its second component. This is the relation needed for
Csörnyei–Stull (2025), p. 6, equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A normalized cell word whose conditional oracle prefix complexity,
given the specified advice, is at most the specified threshold.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
def dyadicCellComplexityRelation (A : Set ℕ) (bound n : ℕ)
    (w z : BitString) : Prop :=
  ∃ Q : DyadicCellCode,
    z = dyadicCellWord n Q ∧
    (∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) ∧
    oraclePrefixComplexityNat A z w ≤ bound

/-- The parameter-record relation obtained by packing threshold, advice,
and scale into the parameter expected by the uniform enumeration theorem.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
def dyadicCellComplexityRelationPacked (A : Set ℕ)
    (a z : BitString) : Prop :=
  dyadicCellComplexityRelation A
    (decodeBits (decodeFirst (decodeFirst a)))
    (decodeBits (decodeSecond a))
    (decodeSecond (decodeFirst a)) z

/-- The exact finite-domain representation required to apply the
uniform-enumeration cardinality theorem to a complexity-bounded cell fiber.
The finite set P lists precisely the normalized cells in that fiber.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem enumeratesDyadicFamily_of_complexity
    (A : Set ℕ) (bound n : ℕ) (w : BitString)
    (P : Finset DyadicCellCode)
    (hFiber : ∀ s : BitString,
      dyadicCellComplexityRelationPacked A
        (pairCode (pairCode (natBits bound) w) (natBits n)) s
        ↔ s ∈ P.image (dyadicCellWord n)) :
    EnumeratesDyadicFamily (dyadicCellComplexityRelationPacked A)
      n (pairCode (natBits bound) w) P := by
  intro s
  exact hFiber s

/-- The precise domain-witness obligation for uniform relative
enumerability of the packed complexity-bounded cell relation.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
def dyadicCellComplexityRelationSemidecisionExistence
    (A : Set ℕ) : Prop :=
  ∃ f : BitString × BitString →. ℕ,
    PartrecIn {charOracle A} f ∧
    ∀ a z : BitString,
      dyadicCellComplexityRelationPacked A a z ↔ (f (a, z)).Dom

end Kolmogorov.PointToSet
