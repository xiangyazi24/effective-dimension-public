/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.CantorCoveringNumbers

/-!
# Exact covering numbers of masked Cantor sets

On a prescribed set of free coordinates, a masked sequence has arbitrary
bits; elsewhere it is zero. At dyadic radius, every assignment to the
free positions of the prefix corresponds to exactly one realized prefix.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric Set
open scoped NNReal

local instance maskedCantorMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-- Binary sequences whose bits outside `F` are zero. -/
def maskedCantor (F : Set ℕ) : Set CantorSeq :=
  {x | ∀ i, i ∉ F → x i = false}

/-- The free positions in the first `n` coordinates. -/
abbrev MaskedRetainedIndex (F : Set ℕ) (n : ℕ) :=
  {i : Fin n // (i : ℕ) ∈ F}

/-- Number of free positions in the first `n` coordinates. -/
def maskedRetainedCount (F : Set ℕ) (n : ℕ) : ℕ :=
  Nat.card (MaskedRetainedIndex F n)

/-- Set-theoretic form of the retained count, useful for sparse scale bounds. -/
theorem maskedRetainedCount_eq_ncard (F : Set ℕ) (n : ℕ) :
    maskedRetainedCount F n = (Set.Iio n ∩ F).ncard := by
  unfold maskedRetainedCount
  change Nat.card (MaskedRetainedIndex F n) = Nat.card ↥(Set.Iio n ∩ F)
  exact Nat.card_congr
    { toFun := fun i => ⟨i.val, i.val.isLt, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def maskedPrefix (F : Set ℕ) (n : ℕ)
    (g : MaskedRetainedIndex F n → Bool) : BitString := by
  classical
  exact List.ofFn (fun i : Fin n => if h : (i : ℕ) ∈ F then g ⟨i, h⟩ else false)

private theorem maskedPrefix_injective (F : Set ℕ) (n : ℕ) :
    Function.Injective (maskedPrefix F n) := by
  classical
  intro f g h
  unfold maskedPrefix at h
  have hfg := List.ofFn_injective h
  funext i
  simpa only [dite_eq_left i.property] using congrFun hfg i.val

private theorem maskedCantor_prefix_image (F : Set ℕ) (n : ℕ) :
    (fun x => cantorPrefix x n) '' maskedCantor F = Set.range (maskedPrefix F n) := by
  classical
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => x i.val, ?_⟩
    unfold maskedPrefix cantorPrefix
    apply congrArg List.ofFn
    funext i
    by_cases hi : (i : ℕ) ∈ F
    · simp only [dite_eq_left hi]
    · rw [dite_eq_right hi, hx _ hi]
  · rintro ⟨g, rfl⟩
    let x : CantorSeq := fun j =>
      if h : j < n ∧ j ∈ F then g ⟨⟨j, h.1⟩, h.2⟩ else false
    have hx : x ∈ maskedCantor F := by
      intro j hj
      simp [x, hj]
    refine ⟨x, hx, ?_⟩
    unfold cantorPrefix maskedPrefix
    apply congrArg List.ofFn
    funext i
    by_cases hi : (i : ℕ) ∈ F
    · have h : (i : ℕ) < n ∧ (i : ℕ) ∈ F := ⟨i.isLt, hi⟩
      simp only [x, dite_eq_left hi, dite_eq_left h]
    · simp [x, hi]

/-- Exact number of length-`n` prefixes realized by a masked set. -/
theorem maskedCantor_prefix_encard (F : Set ℕ) (n : ℕ) :
    ((fun x => cantorPrefix x n) '' maskedCantor F).encard =
      (2 : ℕ∞) ^ maskedRetainedCount F n := by
  classical
  rw [maskedCantor_prefix_image, (maskedPrefix_injective F n).encard_range]
  simp [ENat.card_eq_coe_fintype_card, maskedRetainedCount,
    Nat.card_eq_fintype_card]

/-- The covering number with centers in the set at the closed dyadic radius. -/
theorem maskedCantor_coveringNumber_dyadic (F : Set ℕ) (n : ℕ) :
    coveringNumber ((1 / 2 : ℝ≥0) ^ n) (maskedCantor F) =
      (2 : ℕ∞) ^ maskedRetainedCount F n := by
  rw [coveringNumber_dyadic_eq_prefix_encard, maskedCantor_prefix_encard]

/-- The same dyadic count even when centers are allowed outside the set. -/
theorem maskedCantor_externalCoveringNumber_dyadic (F : Set ℕ) (n : ℕ) :
    externalCoveringNumber ((1 / 2 : ℝ≥0) ^ n) (maskedCantor F) =
      (2 : ℕ∞) ^ maskedRetainedCount F n := by
  rw [externalCoveringNumber_dyadic_eq_prefix_encard, maskedCantor_prefix_encard]

end

end EffectiveDimension.CantorMetric
