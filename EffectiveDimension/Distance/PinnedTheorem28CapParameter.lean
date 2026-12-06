/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Recovery

namespace Kolmogorov.PointToSet

noncomputable section

/-- The rational cap used at precision r; the numerator is rounded from
the real target without any computability assumption on d. -/
def pinned28CapParameter (d : ℝ) (ε : ℚ) (r : ℕ) : ℚ :=
  (⌊(((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ)⌋₊ : ℚ) / (r : ℚ)

/-- The rational cap is nonnegative and its bit budget differs by at most
one from the target bit budget. -/
theorem pinned28CapParameter_bounds (d : ℝ) (ε : ℚ) (r : ℕ)
    (hd : 1 < d) (hε : ε < 1 / 40) (hr : 0 < r) :
    0 ≤ pinned28CapParameter d ε r ∧
      (((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ) - 1 ≤
        (pinned28CapParameter d ε r : ℝ) * (r : ℝ) ∧
      (pinned28CapParameter d ε r : ℝ) * (r : ℝ) ≤
        (((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ) := by
  have hε' : (ε : ℝ) < 1 / 40 := by
    have h : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hε
    norm_num at h ⊢
    exact h
  let a := (((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 ≤ a := mul_nonneg (by linarith) hr'.le
  have hm : (pinned28CapParameter d ε r : ℝ) * (r : ℝ) = (⌊a⌋₊ : ℝ) := by
    dsimp [pinned28CapParameter, a]
    push_cast
    exact div_mul_cancel₀ _ hr'.ne'
  refine ⟨by unfold pinned28CapParameter; positivity, ?_, ?_⟩
  · change a - 1 ≤ _
    rw [hm]
    linarith only [Nat.lt_floor_add_one a]
  · change _ ≤ a
    rw [hm]
    exact Nat.floor_le ha

end

end Kolmogorov.PointToSet
