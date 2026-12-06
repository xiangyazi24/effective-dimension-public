/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.OracleWitnessesUpper
import EffectiveDimension.Hamel.SpanCardinality
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Independent oracle witnesses in a retained-digit Cantor set

Lutz–Qi–Yu, Theorem 1: schedule the pairs consisting of an oracle and
one of its exact-dimension witnesses. Recursion on the initial ordinal
of the continuum chooses a witness outside the preceding rational span.
-/

namespace Kolmogorov.PointToSet

open scoped Cardinal

/-- Oracle–point pairs in the exact relative-dimension fibres, as scheduled
in the transfinite construction of Lutz–Qi–Yu, Theorem 1. -/
def hamelOracleWitnessPairs (s : ℝ) : Type :=
  Σ A : Set ℕ, hamelOracleWitnessSet s A

/-- The schedule of oracle–point pairs has cardinality continuum.
Lutz–Qi–Yu, Theorem 1, pair schedule for the transfinite construction. -/
theorem hamelOracleWitnessPairs_cardinality
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    #(hamelOracleWitnessPairs s) = 𝔠 := by
  change #(Σ A : Set ℕ, hamelOracleWitnessSet s A) = 𝔠
  rw [Cardinal.mk_sigma]
  simp_rw [hamelOracleWitnessSet_cardinality hs0 hs1]
  rw [Cardinal.sum_const]
  simp only [Cardinal.mk_set_nat, Cardinal.lift_id,
    Cardinal.continuum_mul_self]

private theorem exists_independent_continuum_selection
    (F : (Cardinal.continuum : Cardinal.{0}).ord.ToType → Set ℝ)
    (hF : ∀ i, #(F i) = 𝔠) :
    ∃ f : (Cardinal.continuum : Cardinal.{0}).ord.ToType → ℝ,
      LinearIndependent ℚ f ∧
        ∀ i, f i ∈ F i ∧
          f i ∉ Submodule.span ℚ (f '' Set.Iio i) := by
  classical
  let I : Type := Cardinal.continuum.ord.ToType
  have hstep (i : I) (g : ∀ j : I, j < i → ℝ) :
      ∃ x ∈ F i,
        x ∉ Submodule.span ℚ
          (Set.range fun j : Set.Iio i => g j.1 j.2) := by
    apply exists_mem_not_mem_span_of_card_eq_continuum _ _ (hF i)
    exact (Cardinal.mk_range_le
      (f := fun j : Set.Iio i => g j.1 j.2)).trans_lt
        (by simpa only [I, Cardinal.mk_ord_toType] using
          Cardinal.mk_Iio_lt i (by simp [I]))
  let step : ∀ i : I, (∀ j : I, j < i → ℝ) → ℝ :=
    fun i g => Classical.choose (hstep i g)
  let f : I → ℝ :=
    WellFounded.fix (r := fun i j : I => i < j) wellFounded_lt step
  have hf (i : I) :
      f i ∈ F i ∧
        f i ∉ Submodule.span ℚ (f '' Set.Iio i) := by
    have hfix : f i = step i (fun j _ => f j) :=
      WellFounded.fix_eq wellFounded_lt step i
    have hchoose :
        step i (fun j _ => f j) ∈ F i ∧
          step i (fun j _ => f j) ∉ Submodule.span ℚ
            (Set.range fun j : Set.Iio i => f j.1) :=
      Classical.choose_spec (hstep i (fun j _ => f j))
    have hrange :
        (Set.range fun j : Set.Iio i => f j.1) =
          f '' Set.Iio i := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
    rw [hrange] at hchoose
    rw [hfix]
    exact hchoose
  have hfinite (t : Finset I) :
      LinearIndepOn ℚ f (t : Set I) := by
    refine Finset.induction_on_max t ?_ ?_
    · simpa only [Finset.coe_empty] using
        (linearIndepOn_empty ℚ f)
    · intro a t hlt ht
      have hsub : f '' (t : Set I) ⊆ f '' Set.Iio a :=
        Set.image_mono (fun j hj => hlt j hj)
      have hnot : f a ∉ Submodule.span ℚ (f '' (t : Set I)) :=
        fun hx => (hf a).2 (Submodule.span_mono hsub hx)
      simpa only [Finset.coe_insert] using ht.insert hnot
  exact ⟨f, linearIndependent_iff_finset_linearIndependent.mpr hfinite, hf⟩

/-- A retained-digit Cantor set contains a rationally independent set
meeting every oracle's exact-dimension fibre. The selection is indexed
by the initial ordinal of the continuum, using the oracle–point pair
schedule of Lutz–Qi–Yu, Theorem 1. -/
theorem exists_hamelCantorSet_independent_oracle_witnesses
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ W : Set ℝ,
      W ⊆ hamelCantorSet s ∧
        LinearIndepOn ℚ id W ∧
          ∀ A : Set ℕ, ∃ x ∈ W, x ∈ hamelOracleWitnessSet s A := by
  classical
  let e : (Cardinal.continuum : Cardinal.{0}).ord.ToType ≃
      hamelOracleWitnessPairs s :=
    Classical.choice (Cardinal.eq.mp
      ((Cardinal.mk_ord_toType Cardinal.continuum).trans
        (hamelOracleWitnessPairs_cardinality hs0 hs1).symm))
  obtain ⟨f, hli, hf⟩ :=
    exists_independent_continuum_selection
      (fun i => hamelOracleWitnessSet s (e i).1)
      (fun i => hamelOracleWitnessSet_cardinality hs0 hs1 (e i).1)
  refine ⟨Set.range f, ?_, hli.linearIndepOn_id, ?_⟩
  · rintro x ⟨i, rfl⟩
    exact ((hf i).1).1
  · intro A
    have hne : (hamelOracleWitnessSet s A).Nonempty := by
      apply Cardinal.mk_set_ne_zero_iff.mp
      rw [hamelOracleWitnessSet_cardinality hs0 hs1 A]
      exact Cardinal.continuum_ne_zero
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, hi⟩ :=
      e.surjective (⟨A, ⟨y, hy⟩⟩ : hamelOracleWitnessPairs s)
    have hA : (e i).1 = A :=
      congrArg (fun p : hamelOracleWitnessPairs s => p.1) hi
    refine ⟨f i, ⟨i, rfl⟩, ?_⟩
    simpa only [hA] using (hf i).1

end Kolmogorov.PointToSet
