/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger
import EffectiveDimension.Distance.PinnedIntervals

namespace EffectiveDimension.Distance.ProfilePartitionInteger

open Set Kolmogorov.PointToSet

noncomputable section

/-- A nondecreasing integer profile with one high initial jump,
a constant stretch, then one additional jump. -/
def roundingObstructionValues : ℕ → ℕ
  | 0 => 0
  | 1 | 2 | 3 => 5
  | _ => 7

/-- This profile meets the input's exact integer monotonicity. -/
theorem roundingObstruction_mono : Monotone roundingObstructionValues := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  · exact le_rfl

private theorem obstructionInterpolation (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    interpolate roundingObstructionValues x =
      (roundingObstructionValues k : ℝ) + (x - k) *
        ((roundingObstructionValues (k + 1) : ℝ) - roundingObstructionValues k) := by
  have h := interpolate_cell roundingObstructionValues (k : ℤ)
    (by simpa only [Int.cast_natCast] using hx)
  rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at h
  exact h

private theorem obstructionZero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    interpolate roundingObstructionValues x = 5 * x := by
  have h := obstructionInterpolation 0 (by simpa using hx)
  norm_num [roundingObstructionValues] at h
  linarith only [h]

private theorem obstructionFlat {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 3) :
    interpolate roundingObstructionValues x = 5 := by
  rcases le_total x 2 with h | h
  · have hw := obstructionInterpolation 1 (by norm_num; exact ⟨hx.1, h⟩)
    simpa [roundingObstructionValues] using hw
  · have hw := obstructionInterpolation 2 (by norm_num; exact ⟨h, hx.2⟩)
    simpa [roundingObstructionValues] using hw

private theorem obstructionRise {x : ℝ} (hx : x ∈ Icc (3 : ℝ) 4) :
    interpolate roundingObstructionValues x = 5 + 2 * (x-3) := by
  have h := obstructionInterpolation 3 (by norm_num; exact hx)
  norm_num [roundingObstructionValues] at h
  linarith only [h]

private theorem firstYellow :
    Yellow (interpolate roundingObstructionValues) 0 (1/2) := by
  intro x hx
  rw [obstructionZero (by norm_num), obstructionZero ⟨hx.1, by linarith [hx.2]⟩]
  linarith only [hx.1]

private theorem secondYellow :
    Yellow (interpolate roundingObstructionValues) (1/2) 4 := by
  intro x hx
  rw [obstructionZero (by norm_num)]
  rcases le_total x 1 with h | h
  · rw [obstructionZero ⟨by linarith [hx.1], h⟩]
    linarith only [hx.1]
  · rcases le_total x 3 with hh | hh
    · rw [obstructionFlat ⟨h, hh⟩]
      linarith only [hh]
    · rw [obstructionRise ⟨hh, hx.2⟩]
      linarith only [hh]

/-- The two-piece admissible real chain has endpoints [0, 1/2, 4]. -/
def roundingObstructionChain :
    Chain (Admissible (interpolate roundingObstructionValues) 4) 0 4 2 :=
  .cons (by norm_num : (0 : ℝ) < 1/2) ⟨by norm_num, Or.inl firstYellow⟩
    (.cons (by norm_num) ⟨by norm_num, Or.inl secondYellow⟩ (.nil 4))

/-- Rounding this actual admissible chain by floor and ceiling
places 1 and 4 consecutively in the rounded endpoint set. -/
theorem roundingObstruction_endpointSet :
    (((roundingObstructionChain.endpoints.map (fun x => ⌊x⌋₊)) ++
      (roundingObstructionChain.endpoints.map (fun x => ⌈x⌉₊))).toFinset : Finset ℕ) =
      {0, 1, 4} := by
  have hf : ⌊(1/2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hc : ⌈(1/2 : ℝ)⌉₊ = 1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by norm_num)
    · exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by norm_num))
  simp only [one_div] at hf hc
  simp [roundingObstructionChain, Chain.endpoints, one_div, hf, hc]

/-- The rounded long piece is neither exact yellow nor exact teal.
Thus adjacency in the rounded endpoint set plus containment in a
real coloured piece is not enough to restrict the color predicate. -/
theorem roundingObstruction_not_colored :
    let f : ℕ → ℝ := fun n => (roundingObstructionValues n : ℝ)
    ¬ (PinnedDistanceYellowInterval f 1 4 ∨ PinnedDistanceTealInterval f 1 4) := by
  dsimp only
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · have h3 := h 3 (by decide) (by decide)
    norm_num [roundingObstructionValues] at h3
  · have h3 := h 3 (by decide) (by decide)
    norm_num [roundingObstructionValues] at h3

end

end EffectiveDimension.Distance.ProfilePartitionInteger
