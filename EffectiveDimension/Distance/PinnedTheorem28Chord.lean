/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import EffectiveDimension.Distance.PinnedLemma29Bounded

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The long-chord inequality in Theorem 28 (49)–(50).  The single
projection threshold is selected before the chord, the depth, and the
advice.  The separate finite transfer hypotheses identify exactly the
two uses of C2/C4 that the arithmetic here does not prove. -/
theorem pinned28LongChord_of_projection
    (A : Set ℕ) (x y : PlanePoint)
    (h13 : StullProjectionUniform A x) (h1 : PinnedConditionC1 A x)
    (δ : ℚ) (hδ : 0 < δ) (C : ℕ) (hC : 0 < C) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ N : ℕ,
      ∀ (z : PlanePoint) (σ : BitString) (r T : ℕ)
        (hyz : y ≠ z) (_heq : dist x y = dist x z)
        (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
        let s := pinnedChordDyadicPrecision y z hyz r hsmall hr
        let R := r - s
        let v := pinnedChordDirection y z
        N ≤ R → T ≤ R → R ≤ C * T →
        (∀ u : ℕ, u ≤ T →
          (u : ℝ) - (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
            pinned28PointK (oracleJoin A (pointOracle x)) v u) →
        ∀ b : ℝ, 0 ≤ b →
          (r : ℝ) ≤ (R : ℝ) + (T : ℝ) + 2 * pinned28Log b r →
          pinned28PointK A x R - pinned28Log b r ≤
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x y R r σ : ℝ) →
          (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
            (r : ℝ) / 2 - (δ : ℝ) * (r : ℝ) -
            (pinned28Log a r + 2 * pinned28Log b r) ≤
            (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
  obtain ⟨N, hN⟩ := h13 h1 δ C hδ hC
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  let a := cL + (cF : ℝ)
  refine ⟨a, by dsimp [a]; positivity, N, ?_⟩
  intro z σ r T hyz heq hsmall hr s R v hNR hTR hRC hdir b hb hRT hmix
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  let K := (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
    A x w R R : ℝ)
  let Kσ := (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
    A x w R R σ : ℝ)
  have h13' : K ≤ pinned28PointK A x R -
      ((R : ℝ) + (T : ℝ)) / 2 + (δ : ℝ) * (R : ℝ) :=
    hN R T v hNR hTR hRC (pinnedChordDirection_unit y z hyz) hdir
  have hF' : Kσ ≤ K + (cF : ℝ) := by
    dsimp only [Kσ, K]
    exact_mod_cast hF σ x w R R
  have hL' : (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y R r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) + Kσ + pinned28Log cL r := by
    simpa only [pinned28Log, add_assoc] using hL z σ r hyz heq hsmall hr
  have hrR : (R : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show R ≤ r from Nat.sub_le r s)
  have hδ' : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ.le
  have hδR := mul_le_mul_of_nonneg_left hrR hδ'
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hLF : pinned28Log cL r + (cF : ℝ) ≤ pinned28Log a r := by
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) cF) hlog
    dsimp [pinned28Log, a]
    rw [add_mul]
    linarith only [hp]
  linarith only [h13', hF', hL', hRT, hmix, hδR, hLF]

end

end Kolmogorov.PointToSet
