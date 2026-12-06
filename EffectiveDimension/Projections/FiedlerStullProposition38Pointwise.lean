/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStull2408Theorem11
import EffectiveDimension.Projections.FractionalDirectionLocal
import EffectiveDimension.Euclidean.AlmostEveryFullDimension

/-!
# Fiedler–Stull (2408.00889v2), Proposition 38: pointwise in the direction

For one direction specified before the threshold, the profile in (P3) either
holds globally or fails at a scale eventually included in every allowed window.
In the global case Theorem 11 can be used with cutoff `r - 1`, independently
of the cutoff in Proposition 38. No near-regularity assumption is needed.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Endpoint specialization of Fiedler–Stull Theorem 11 for Proposition 38.
With a profile through the penultimate precision, `r - t` costs just one
step. The whole plane supplies the upper-dimension bound `D = 2`. -/
theorem fiedlerStull_projection_of_penultimateProfile
    (A : Set ℕ) (x : PlanePoint) {σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (C' : ℕ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (r : ℕ) (e : PlanePoint), R ≤ r → ‖e‖ = 1 →
      FractionalDirectionProfile A x C' σ (r - 1) e →
      stullProjectionConditionalInformation A x e r ≤
        pinnedDistancePrecisionProfile A x r - σ * r + ε * r := by
  have hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]
    exact_mod_cast euclidean_upper_relative_dimension_le_ambient 2 A x
  obtain ⟨N, hN⟩ := fiedlerStull2408_theorem11 A x hσ hσ1 hdim hDim 2 C'
    (half_pos hε)
  obtain ⟨B, hB⟩ := exists_nat_ge (2 / ε)
  refine ⟨max N (max B 2), ?_⟩
  intro r e hr he hprof
  have hr₂ : 2 ≤ r := by omega
  have hrB : B ≤ r := by omega
  have hα : min (2 : ℝ) (1 + σ) = 1 + σ := min_eq_right (by linarith)
  have hcut : σ * (1 + σ - min 2 (1 + σ)) * r ≤
      (min 2 (1 + σ) + σ + σ ^ 2 - σ * min 2 (1 + σ)) * ((r - 1 : ℕ) : ℝ) := by
    rw [hα, sub_self, mul_zero, zero_mul,
      show 1 + σ + σ + σ ^ 2 - σ * (1 + σ) = 1 + σ by ring]
    positivity
  have h := hN r (r - 1) e (by omega) (by omega) (by omega) hcut he hprof
  have hstep : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  rw [hα, show 1 + σ - σ = 1 by ring, mul_one, hstep, mul_one] at h
  have hfrac : σ / (1 + σ) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hbudget := (div_le_iff₀ hε).mp (hB.trans (Nat.cast_le.mpr hrB))
  change stullProjectionConditionalInformation A x e r ≤
    pinnedDistancePrecisionProfile A x r - σ * r + σ / (1 + σ) + ε / 2 * r at h
  linarith only [h, hfrac, hbudget]

/-- Gap-free pointwise form of Fiedler–Stull Proposition 38, with literal
`log₂ s` in (P3). Only the failed-profile case needs to choose `R` after `e`. -/
theorem fiedlerStull_projection_pointwise
    (A : Set ℕ) (x e : PlanePoint) {σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (C C' : ℕ) (hC : 0 < C) (he : ‖e‖ = 1) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (r t : ℕ), R ≤ r → r ≤ C * t →
      (∀ s : ℕ, s ≤ t → σ * s - C' * Real.logb 2 (s : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      stullProjectionConditionalInformation A x e r ≤
        pinnedDistancePrecisionProfile A x r - σ * r + ε * r := by
  let Q (s : ℕ) : Prop := σ * s - C' * Real.logb 2 (s : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)
  by_cases hall : ∀ s, Q s
  · obtain ⟨R, hR⟩ := fiedlerStull_projection_of_penultimateProfile A x hσ hσ1 hdim C' hε
    refine ⟨R, ?_⟩
    intro r t hr _ _
    apply hR r e hr he
    intro s _
    have hlog : Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((s : ℝ) + 2) := by
      rcases Nat.eq_zero_or_pos s with hs | hs
      · rw [hs, Nat.cast_zero, zero_add, Real.logb_zero, Real.logb_self_eq_one (by norm_num)]
        norm_num
      · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hs) (by linarith)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C')) _).trans (hall s)
  · obtain ⟨s, hs⟩ := Classical.not_forall.mp hall
    refine ⟨C * s, ?_⟩
    intro r t hr ht hprof
    exact (hs (hprof s (Nat.le_of_mul_le_mul_left (hr.trans ht) hC))).elim

/-- **Fiedler–Stull (2408.00889v2), Proposition 38**, with the precision
threshold pointwise in the unit direction and the original `log₂ s` profile.
The tolerance can be chosen before even the slope and the requested error. -/
theorem fiedlerStullProposition38Pointwise
    (d : ℝ) (C : ℕ) (_hd : 0 < d) (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint),
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ) →
      ∀ (σ ε : ℚ) (C' : ℕ), 0 < σ → σ < 1 → (σ : ℝ) < d → 0 < ε →
        ∀ e : PlanePoint, ‖e‖ = 1 → ∃ R : ℕ, ∀ (r t : ℕ), R ≤ r → r ≤ C * t →
          (∀ s : ℕ, s ≤ t → (σ : ℝ) * s - C' * Real.logb 2 (s : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2)
              (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
          stullProjectionConditionalInformation A x e r ≤
            pinnedDistancePrecisionProfile A x r - (σ : ℝ) * r + (ε : ℝ) * r := by
  refine ⟨1, by norm_num, ?_⟩
  intro A x hdim _ σ ε C' hσ hσ1 hσd hε e he
  have hs : 0 < (σ : ℝ) := by exact_mod_cast hσ
  exact fiedlerStull_projection_pointwise A x e hs (by exact_mod_cast hσ1.le)
    (hdim ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).2 hσd) C C' hC he
    (by exact_mod_cast hε)

end Kolmogorov.PointToSet
