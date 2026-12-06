/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPropositionFour

/-!
# Fiedler–Stull, arXiv:2411.16001v2, Proposition 20

The qualitative estimate allows a dimension strip in the hypotheses.
Its tolerance is chosen after the projection target and the relative gap
bound, and before the oracles or the point.
-/
namespace Kolmogorov.PointToSet
open Filter
open scoped ENNReal Computability

/-- A sufficiently narrow dimension strip yields each strictly subcritical projection bound. -/
theorem fiedlerStullPropositionTwenty_dimension_strip (σ α β : ℝ) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1) (hα : 0 < α) (hβ : 0 ≤ β) (hβμ : β < min α σ) (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < α ∧ ∀ (A O : Set ℕ), charOracle A ≤ᵀ charOracle O →
      ∀ (x e : PlanePoint), ‖e‖ = 1 → charOracle (pointOracle e) ≤ᵀ charOracle O →
      ∀ (a b : ℕ → ℕ), StrictMono a → 1 ≤ a 0 → (∀ n, b n ≤ K * a n) →
      FiedlerStullSparseDirectionProfile A e σ a b →
      ENNReal.ofReal (α - ε) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 →
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal α →
      (∀ᶠ r in atTop, finiteFibrePointCost A x r - ε * r ≤ finiteFibrePointCost O x r) →
      ENNReal.ofReal β ≤ (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  obtain ⟨ℓ, hℓ, _, hest⟩ :=
    fiedlerStullPropositionTwenty_slope σ hσ hσ₁ α β hα hβ hβμ K
  refine ⟨ℓ/2, by positivity, by linarith, ?_⟩
  intro A O hAO x e he hO a b ha ha₀ hb hdir hlow hup hret
  apply hest A O hAO x e he hO a b ha ha₀ hb hdir
  have hlo : ENNReal.ofReal (α-ℓ) < ENNReal.ofReal (α-ℓ/2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hhi : ENNReal.ofReal α < ENNReal.ofReal (α+ℓ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
    A x (hlo.trans_le hlow)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, precisionDyadic_eventually_le_of_upperDimension_lt
    (euclideanPresentation 2) A x (hup.trans_lt hhi), hret] with r hr hur hrr
  exact ⟨⟨hN r hr, hur⟩, (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by linarith : ℓ/2 ≤ ℓ) (Nat.cast_nonneg r)) _).trans hrr⟩

end Kolmogorov.PointToSet
