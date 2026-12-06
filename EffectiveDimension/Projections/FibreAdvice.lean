/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumeration
import EffectiveDimension.Euclidean.ConditionalOutputMap

/-! # Finite advice comparisons for scalar projection -/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- A fixed finite word can be added to the decoder's condition at
constant program cost. The word is fixed before the point, scale and
remaining advice. -/
theorem advisedPrecisionComplexityNat_fix_condition (A : Set ℕ) (J : BitString) :
    ∃ C : ℕ, ∀ (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) (σ : BitString),
      advisedPrecisionComplexityNat d A z r σ ≤
        advisedPrecisionComplexityNat d A z r (pairCode J σ) + C := by
  let f : BitString → BitString := fun x => pairCode J x
  have hf : Computable f := by
    have h := pairCode_computable.comp ((Computable.const J).pair Computable.id)
    exact h
  obtain ⟨C, hC⟩ := oracle_condition_map_le A f hf
  refine ⟨C, ?_⟩
  intro d z r σ
  obtain ⟨i, hi, hmin⟩ := lineEnumeration_advised_center_attained d A z r (pairCode J σ)
  let w := natBits (euclideanCanonicalIndex d i)
  have hb : advisedPrecisionComplexity d A z r σ ≤ (oraclePrefixComplexityNat A w σ : ENat) := by
    unfold advisedPrecisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hn := (ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  change advisedPrecisionComplexityNat d A z r σ ≤ oraclePrefixComplexityNat A w σ at hn
  exact hn.trans (by simpa only [f, w, ← hmin] using hC w σ)

/-- The same fixed-condition comparison at the extended-natural
precision complexity level. -/
theorem advisedPrecisionComplexity_fix_condition (A : Set ℕ) (J : BitString) :
    ∃ C : ℕ, ∀ (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) (σ : BitString),
      advisedPrecisionComplexity d A z r σ ≤
        advisedPrecisionComplexity d A z r (pairCode J σ) + (C : ENat) := by
  obtain ⟨C, hC⟩ := advisedPrecisionComplexityNat_fix_condition A J
  refine ⟨C, ?_⟩
  intro d z r σ
  have h := hC d z r σ
  change (advisedPrecisionComplexity d A z r σ).toNat ≤
    (advisedPrecisionComplexity d A z r (pairCode J σ)).toNat + C at h
  have h' := ENat.natCast_le_natCast.mpr h
  simpa only [Nat.cast_add,
    ENat.natCast_toNat (advisedPrecisionComplexity_finite d A z r σ),
    ENat.natCast_toNat (advisedPrecisionComplexity_finite d A z r (pairCode J σ))] using h'

/-- The extra rational condition centre can always be ignored.
The one decoding overhead is uniform in both dimensions, all centres,
both precisions, and the finite advice. -/
theorem advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat_uniform
    (A : Set ℕ) :
    ∃ C : ℕ, ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n))
      (r a : ℕ) (σ : BitString),
      advisedConditionalPrecisionComplexityNat m n hm hn A y z r a σ ≤
        advisedPrecisionComplexityNat m A y r σ + C := by
  obtain ⟨C, hC⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨C, ?_⟩
  intro m n hm hn y z r a σ
  obtain ⟨i, hi, hmin⟩ := lineEnumeration_advised_center_attained m A y r σ
  apply advisedConditionalPrecisionComplexityNat_le_of_centers
  intro j _
  refine ⟨i, hi, ?_⟩
  rw [hmin]
  simpa only [decodeSecond_pairCode] using
    hC (natBits (euclideanCanonicalIndex m i))
      (pairCode (natBits (euclideanCanonicalIndex n j)) σ)

end Kolmogorov.PointToSet
