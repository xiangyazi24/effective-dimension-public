/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionProgramCoding
import KolmogorovMathlib.MonotoneComplexity.EffectiveOpen

/-!
# Computable cylinder realization of sampled program distributions
Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.

A recursively enumerable cylinder graph suffices for the coding bound.
This permits sampling with fair binary input rather than evaluating
Hausdorff surface measure on individual oracle cylinders.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set
open scoped ENNReal

/-- The joint law of an independent direction and program stream has
lower semicomputable output masses when each first-output event has
an effective open pullback to fair binary input. -/
theorem directionProgramMass_isLSC_of_cylinders (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (j : ℕ)
    (F : CantorSeq → EuclideanSpace ℝ (Fin n) × CantorSeq)
    (hF : MeasurePreserving F uniformMeasure (μ.prod uniformMeasure))
    (R : BitString → BitString → Prop)
    (hR : IsRE (fun q : BitString × BitString => R q.1 q.2))
    (hset : ∀ w, F ⁻¹' directionProgramEvent n j w = cantorOpen R w) :
    IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w) := by
  apply (IsLSCIn.of_isLSC (∅ : Set ℕ) (cantorOpenMass_isLSC hR)).congr
  intro w _
  unfold cantorOpenMass directionProgramMass
  rw [← hset w, ← hF.map_eq,
    Measure.map_apply hF.measurable (directionProgramEvent_measurable n j w)]

/-- A finite observation table has an outer option for unresolved
tests and an inner option for the value of a resolved test. -/
def directionPrefixFirst (T : BitString → ℕ → Option (Option ℕ))
    (p w : BitString) : Prop :=
  ∃ k, T p k = some (some (Encodable.encode w)) ∧
    ∀ l < k, T p l = some none

/-- A sound, monotone and pointwise complete finite observation table
describes exactly the first-success output event by cylinders, on
every input where the table is complete. -/
theorem directionPrefixFirst_cantorOpen (n j : ℕ)
    (F : CantorSeq → EuclideanSpace ℝ (Fin n) × CantorSeq)
    (T : BitString → ℕ → Option (Option ℕ))
    (hsound : ∀ b p k a, b ∈ cantorCylinder p → T p k = some a →
      directionProgramTest n j (F b).1 (F b).2 k = a)
    (hmono : ∀ p q k a, p <+: q → T p k = some a → T q k = some a)
    (b : CantorSeq)
    (hcomplete : ∀ k, ∃ s, T (cantorPrefix b s) k =
      some (directionProgramTest n j (F b).1 (F b).2 k))
    (w : BitString) :
    F b ∈ directionProgramEvent n j w ↔
      b ∈ cantorOpen (directionPrefixFirst T) w := by
  constructor
  · rintro ⟨k, hk, hprev⟩
    have hsim : ∀ m : ℕ, ∃ s, ∀ l < m,
        T (cantorPrefix b s) l =
          some (directionProgramTest n j (F b).1 (F b).2 l) := by
      intro m
      induction m with
      | zero => exact ⟨0, fun l hl => (Nat.not_lt_zero l hl).elim⟩
      | succ m ih =>
          obtain ⟨s, hs⟩ := ih
          obtain ⟨t, ht⟩ := hcomplete m
          refine ⟨max s t, fun l hl => ?_⟩
          by_cases h : l < m
          · exact hmono _ _ _ _ (cantorPrefix_mono b (le_max_left s t)) (hs l h)
          · have heq : l = m := by omega
            subst l
            exact hmono _ _ _ _ (cantorPrefix_mono b (le_max_right s t)) ht
    obtain ⟨s, hs⟩ := hsim (k + 1)
    have hcert : directionPrefixFirst T (cantorPrefix b s) w := by
      refine ⟨k, ?_, fun l hl => ?_⟩
      · rw [hs k (by omega), hk]
      · rw [hs l (by omega), hprev l hl]
    apply mem_iUnion.mpr
    refine ⟨cantorPrefix b s, mem_iUnion.mpr ⟨hcert, ?_⟩⟩
    change IsCantorPrefix (cantorPrefix b s) b
    rw [isCantorPrefix_iff_cantorPrefix_eq, cantorPrefix_length]
  · intro h
    obtain ⟨p, hp⟩ := mem_iUnion.mp h
    obtain ⟨hc, hb⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk, hprev⟩ := hc
    exact ⟨k, hsound b p k _ hb hk, fun l hl => hsound b p l _ hb (hprev l hl)⟩

/-- Conull equality of pullbacks suffices; exceptional inputs on
boundaries of the sampling parametrization may be discarded. -/
theorem directionProgramMass_isLSC_of_ae_cylinders (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (j : ℕ)
    (F : CantorSeq → EuclideanSpace ℝ (Fin n) × CantorSeq)
    (hF : MeasurePreserving F uniformMeasure (μ.prod uniformMeasure))
    (R : BitString → BitString → Prop)
    (hR : IsRE (fun q : BitString × BitString => R q.1 q.2))
    (hset : ∀ w, ∀ᵐ b ∂uniformMeasure,
      F b ∈ directionProgramEvent n j w ↔ b ∈ cantorOpen R w) :
    IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w) := by
  apply (IsLSCIn.of_isLSC (∅ : Set ℕ) (cantorOpenMass_isLSC hR)).congr
  intro w _
  have he : (F ⁻¹' directionProgramEvent n j w) =ᵐ[uniformMeasure]
      cantorOpen R w := by
    filter_upwards [hset w] with b hb
    exact propext hb
  unfold cantorOpenMass directionProgramMass
  rw [← hF.map_eq, Measure.map_apply hF.measurable
    (directionProgramEvent_measurable n j w)]
  exact (measure_congr he).symm

end Kolmogorov.PointToSet
