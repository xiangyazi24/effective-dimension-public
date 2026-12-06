/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullNormalLine
import EffectiveDimension.Projections.FiniteFibreSeparateCentres

/-!
# Fiedler–Stull (arXiv:2408.00889), Lemma 16 with independent centres

Lemma 16 bounds `K^A_{b,b,b,a}(x | p_e x, e, x)` by `b - a + O(log b)`, where the
conditions are the projection scalar and the direction at precision `b` and the point at
precision `a`, each given by its own rational approximation. The bound for a single joint
centre of the scalar and the direction is `fiedlerStull2408_lemma16`; here it is combined
with the conversion from independent centres to a joint centre
(`finiteFibre_separate_le_joint`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- **Fiedler–Stull (arXiv:2408.00889), Lemma 16**, with independent rational centres for
the projection scalar, the direction and the point. For a fixed oracle and point there is a
constant `D` such that, uniformly in the unit direction `e` and in `a ≤ b`,
`K^A_{b,b,b,a}(x | p_e x, e, x) ≤ (b - a) + D (log b + O(1))`. -/
theorem fiedlerStull2408_lemma16_separateCentres (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → a ≤ b →
      (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
        ((b - a : ℕ) : ℝ) + D * finiteFibreAllowance b := by
  obtain ⟨D₁, hD₁, h₁⟩ := fiedlerStull2408_lemma16 A x
  obtain ⟨C, hC, h₂⟩ := finiteFibre_separate_le_joint A
  refine ⟨D₁ + C, add_nonneg hD₁ hC, fun e a b he hab => ?_⟩
  have h := h₂ x e b a
  have h' := h₁ e a b he hab
  rw [add_mul]
  linarith only [h, h']

end

end Kolmogorov.PointToSet
