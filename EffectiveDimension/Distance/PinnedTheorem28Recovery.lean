/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import EffectiveDimension.Distance.PinnedLemma12
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import EffectiveDimension.Line.AdvisedCap

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- Finite cap construction and uniform separation at the crossing.
The exact all-competitor requirement is the decoder's own predicate.
The retention bounds use the same advice on both sides and at both
precisions. Stull, Theorem 28, (44), (48), (51), and Lemma 11(iii). -/
def Pinned28CapCertificate (d : ℝ) (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → ∀ ε : ℚ, 0 < ε → ε < 1 / 40 → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ r t : ℕ, N ≤ r → t + 1 < r →
      (d / 4) * (r : ℝ) - pinned28Log c₀ r ≤ (t : ℝ) →
      pinned28PointK A y t ≤ (d / 2) * (r : ℝ) →
      (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) →
      ∃ η : ℚ, 0 ≤ η ∧
        let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
        let J := oracleJoin A (pointOracle x)
        ((((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ) - 1 ≤
          (η : ℝ) * (r : ℝ) ∧
        ((η : ℝ) * (r : ℝ) ≤ (((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ))) ∧
        (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ pinned28Log C r ∧
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) ∧
        StullCircleSeparation A x y r t ε η σ ∧
        (η : ℝ) * (r : ℝ) - (ε : ℝ) * (r : ℝ) - pinned28Log C r ≤
          (advisedPrecisionComplexityNat 2 J y r σ : ℝ) ∧
        (advisedPrecisionComplexityNat 2 J y t σ : ℝ) ≤
          pinned28PointK A y t + pinned28Log C r

private theorem pinned28UnitLog (r : ℕ) :
    1 ≤ pinned28Log 1 r := by
  unfold pinned28Log
  have h := Real.logb_nonneg (b := 2) (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith

private theorem pinned28Log_add (a b : ℝ) (r : ℕ) :
    pinned28Log (a + b) r = pinned28Log a r + pinned28Log b r := by
  unfold pinned28Log
  ring

private theorem pinned28Log_mono {a b : ℝ} (h : a ≤ b) (r : ℕ) :
    pinned28Log a r ≤ pinned28Log b r := by
  unfold pinned28Log
  exact add_le_add (mul_le_mul_of_nonneg_right h
    (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r]))) h

/-- The exact finite-condition first-hit decoder, oracle-advice forgetting,
and two-scale symmetry give the residual row from the finite cap data.
No arbitrary rational condition centre is selected by this argument. -/
theorem pinned28CrossingDistanceBound_of_capCertificate
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (hcert : Pinned28CapCertificate d A x y) :
    Pinned28CrossingDistanceBound d A x y := by
  let J := oracleJoin A (pointOracle x)
  obtain ⟨cL, hcL, hL⟩ := stull_pinnedLemma12 A x
  obtain ⟨cS, hS⟩ := advisedPrecisionComplexity_le_coarse_add_conditional
    2 (by decide) J
  obtain ⟨cF, hF⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    1 2 (by decide) (by decide) J
  intro c₀ hc₀ ε hε hεsmall
  obtain ⟨c, hc, N, hN⟩ := hcert c₀ hc₀ ε hε hεsmall
  obtain ⟨NL, hNL⟩ := hL ε hε
  let C := c + c + c + cL + |cS| + ((cF : ℝ) + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, max N NL, ?_⟩
  intro r t hNR htr hscale h0 h1
  obtain ⟨η, hη, hline, hparam, hcap, hsep, hretain, hcoarse⟩ :=
    hN r t (by omega) htr hscale h0 h1
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
  obtain ⟨_, hdecode⟩ :=
    hNL y η σ r t hη (by omega) (by omega) hcap hsep
  let Y := (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
     J y y r t σ : ℝ)
  let D := (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
     J (euclideanOne (dist x y)) y r t σ : ℝ)
  have hD : Y ≤ D + ((oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
      3 * (ε : ℝ) * (r : ℝ) + cL * Real.logb 2 ((r : ℝ) + 2) + cL) := hdecode
  have hS' : (advisedPrecisionComplexityNat 2 J y r σ : ℝ) ≤
    (advisedPrecisionComplexityNat 2 J y t σ : ℝ) + Y + pinned28Log cS r := by
    simpa only [pinned28Log, Y, add_assoc] using hS σ y r t (by omega)
  have hF' : D ≤ pinned28DistanceOnPoint A x y r t + (cF : ℝ) := by
    dsimp only [D, pinned28DistanceOnPoint, J]
    exact_mod_cast hF σ (euclideanOne (dist x y)) y r t
  have hserr := pinned28Log_mono (le_abs_self cS) r
  have hforgeterr := mul_le_mul_of_nonneg_left (pinned28UnitLog r)
    (show 0 ≤ (cF : ℝ) + 1 by positivity)
  have hone : (cF : ℝ) + 1 ≤ pinned28Log ((cF : ℝ) + 1) r := by
    unfold pinned28Log at *
    ring_nf at hforgeterr ⊢
    linarith only [hforgeterr]
  have hE : pinned28Log C r = pinned28Log c r + pinned28Log c r +
      pinned28Log c r + pinned28Log cL r + pinned28Log |cS| r +
      pinned28Log ((cF : ℝ) + 1) r := by simp only [C, pinned28Log_add]
  have hD' : Y ≤ D + ((oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (r : ℝ) + (pinned28Log cL r - cL) + cL) := by
    dsimp only [pinned28Log]
    linarith only [hD]
  have hfloor := hline.1
  have hcombine : (((d + 1) / 2) - 4 * (ε : ℝ)) * (r : ℝ) -
      (d / 2) * (r : ℝ) - 4 * (ε : ℝ) * (r : ℝ) - pinned28Log C r ≤
        pinned28DistanceOnPoint A x y r t := by
    linarith only [hfloor, hS', hD', hF', hserr, hretain, hcoarse, h0, hparam,
      hone, hE]
  convert hcombine using 1
  ring

end

end Kolmogorov.PointToSet
