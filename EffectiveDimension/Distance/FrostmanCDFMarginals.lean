/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanAddressRank
import EffectiveDimension.Distance.FrostmanEntropyPolytope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cumulative marginals of a quadtree probability

For the entropy selection argument for Fiedler–Stull, arXiv:2309.11701,
Lemma 39, cylinder mass bounds for an address probability certify the
nonemptiness of every finite cumulative feasibility set.
-/

namespace Kolmogorov.PointToSet

open Quadtree MeasureTheory Set
open scoped ENNReal

/-- The finite prefix rank is a measurable address observable. -/
theorem measurable_frostmanAddressRank (n : ℕ) :
    Measurable (fun a : Address => frostmanAddressRank a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [frostmanAddressRank_succ]
    exact (measurable_const.mul ih).add
      ((measurable_of_countable (Fin.val : Fin 4 → ℕ)).comp (measurable_pi_apply n))

/-- Each finite rank fibre is measurable. -/
theorem measurableSet_frostmanAddressRank_eq (n i : ℕ) :
    MeasurableSet {a : Address | frostmanAddressRank a n = i} :=
  (measurableSet_singleton i).preimage (measurable_frostmanAddressRank n)

/-- The cumulative coordinate at `i` is the probability that the level's
lexicographic index is strictly less than `i`. -/
noncomputable def frostmanCDFOfAddressMeasure (ν : Measure Address) [IsProbabilityMeasure ν] :
    FrostmanCDFArray := fun n => by
  let v (i : Fin (4 ^ n + 1)) := (ν {a | frostmanAddressRank a n < i.val}).toReal
  have hv (i : Fin (4 ^ n + 1)) : v i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hm : ν {a | frostmanAddressRank a n < i.val} ≤ 1 := by
      rw [← measure_univ (μ := ν)]
      exact measure_mono (subset_univ _)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
  refine ⟨fun i => ⟨v i, hv i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (fun a ha =>
      ha.trans_le (show i.val ≤ j.val from hij)))
  · have he : {a : Address | frostmanAddressRank a n < (0 : Fin (4 ^ n + 1)).val} = ∅ := by
      ext a
      simp
    change v 0 = 0
    simp only [v, he, measure_empty, ENNReal.toReal_zero]
  · have he : {a : Address | frostmanAddressRank a n < (Fin.last (4 ^ n)).val} = univ := by
      ext a
      exact iff_of_true (frostmanAddressRank_lt a n) (mem_univ a)
    change v (Fin.last (4 ^ n)) = 1
    simp only [v, he, measure_univ, ENNReal.toReal_one]

/-- The cumulative cut sums the address mass at all smaller ranks. -/
@[simp] theorem frostmanCDFEval_ofAddressMeasure (ν : Measure Address) [IsProbabilityMeasure ν]
    (n : ℕ) (i : Fin (4 ^ n + 1)) :
    frostmanCDFEval (frostmanCDFOfAddressMeasure ν n) i =
      (ν {a | frostmanAddressRank a n < i.val}).toReal := rfl

/-- Consecutive cumulative coordinates recover the mass of one leaf. -/
theorem frostmanCDFMass_ofAddressMeasure (ν : Measure Address) [IsProbabilityMeasure ν]
    (n : ℕ) (i : Fin (4 ^ n)) : frostmanCDFMass (frostmanCDFOfAddressMeasure ν n) i =
      (ν {a | frostmanAddressRank a n = i.val}).toReal := by
  let L : Set Address := {a | frostmanAddressRank a n < i.val}
  let S : Set Address := {a | frostmanAddressRank a n = i.val}
  have he : {a : Address | frostmanAddressRank a n < i.val + 1} = L ∪ S := by
    ext a
    change frostmanAddressRank a n < i.val + 1 ↔
      frostmanAddressRank a n < i.val ∨ frostmanAddressRank a n = i.val
    omega
  have hd : Disjoint L S := disjoint_left.mpr fun a hL hS => (ne_of_lt hL) hS
  change (ν {a | frostmanAddressRank a n < i.val + 1}).toReal - (ν L).toReal = (ν S).toReal
  rw [he, measure_union hd (measurableSet_frostmanAddressRank_eq n i.val),
    ENNReal.toReal_add (measure_ne_top ν L) (measure_ne_top ν S), add_sub_cancel_left]

private theorem frostmanAddressRank_lt_cut {k N : ℕ} (h : k ≤ N) (i : Fin (4 ^ k + 1)) :
    {a : Address | frostmanAddressRank a N < (frostmanCDFCut h i).val} =
      {a : Address | frostmanAddressRank a k < i.val} := by
  ext a
  change frostmanAddressRank a N < i.val * 4 ^ (N - k) ↔ frostmanAddressRank a k < i.val
  rw [← frostmanAddressRank_div a h]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).symm

/-- Every level of the cumulative array obeys its coarser cut equalities. -/
theorem frostmanCDFOfAddressMeasure_consistent (ν : Measure Address) [IsProbabilityMeasure ν]
    {k N : ℕ} (h : k ≤ N) :
    frostmanCDFPrefix h (frostmanCDFOfAddressMeasure ν N) = frostmanCDFOfAddressMeasure ν k := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change frostmanCDFEval (frostmanCDFPrefix h (frostmanCDFOfAddressMeasure ν N)) i =
    frostmanCDFEval (frostmanCDFOfAddressMeasure ν k) i
  rw [frostmanCDFEval_prefix, frostmanCDFEval_ofAddressMeasure, frostmanCDFEval_ofAddressMeasure,
    frostmanAddressRank_lt_cut h i]

/-- Measured cylinder caps give a feasible terminal vector at every depth. -/
theorem exists_frostmanCDFFeasible_of_addressMeasure (ν : Measure Address) [IsProbabilityMeasure ν]
    (cap : ∀ n : ℕ, Fin (4 ^ n) → ℚ)
    (hcap : ∀ n (i : Fin (4 ^ n)), (ν {a | frostmanAddressRank a n = i.val}).toReal ≤ (cap n i : ℝ))
    (N : ℕ) : ∃ C : FrostmanCDFLevel N, FrostmanCDFFeasible cap C := by
  refine ⟨frostmanCDFOfAddressMeasure ν N, fun k hk i => ?_⟩
  rw [frostmanCDFOfAddressMeasure_consistent ν hk, frostmanCDFMass_ofAddressMeasure]
  exact hcap k i

/-- A probability carried by the paths of a tree obeys the caps that assign
zero mass off the tree, whenever it obeys the caps on the tree. -/
theorem exists_frostmanCDFFeasible_of_addressMeasure_tree (ν : Measure Address) [IsProbabilityMeasure ν]
    (T : ℕ × ℕ → Bool) (cap : ∀ n : ℕ, Fin (4 ^ n) → ℚ)
    (hT : ∀ᵐ a : Address ∂ν, ∀ n, T (n, frostmanAddressRank a n) = true)
    (hcap : ∀ n (i : Fin (4 ^ n)), (ν {a | frostmanAddressRank a n = i.val}).toReal ≤ (cap n i : ℝ))
    (N : ℕ) : ∃ C : FrostmanCDFLevel N,
      FrostmanCDFFeasible (fun n i => if T (n, i.val) then cap n i else 0) C := by
  refine exists_frostmanCDFFeasible_of_addressMeasure ν _ (fun n i => ?_) N
  cases h : T (n, i.val) with
  | true => simpa only [h, ↓reduceIte] using hcap n i
  | false =>
    have hne : ∀ᵐ a : Address ∂ν, frostmanAddressRank a n ≠ i.val := by
      filter_upwards [hT] with a ha
      intro he
      have ha' := ha n
      rw [he, h] at ha'
      exact Bool.false_ne_true ha'
    have hz : ν {a | frostmanAddressRank a n = i.val} = 0 := by
      simpa only [not_ne_iff] using ae_iff.mp hne
    simp [hz]

end Kolmogorov.PointToSet
