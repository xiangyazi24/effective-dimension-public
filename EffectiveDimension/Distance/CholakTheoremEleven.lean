/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakCoarseDistance
import EffectiveDimension.Distance.CholakCircleSeparation
import EffectiveDimension.Distance.CholakDistanceRecovery

/-!
# The pointwise pinned distance bound

Cholak et al., arXiv:2509.05211v2, Theorem 11. The coarse distance
bound, capped circle separation, and conditional recovery together
give an eventual lower bound at every fine precision.
-/

namespace Kolmogorov.PointToSet.Cholak

open scoped ENNReal

/-- The uniform finite-precision projection bound of Lemma 10. The
direction is allowed to vary with the two precisions, and its
information bound extends past the direction horizon by truncation. -/
def CholakLemma10FiniteProfile (A : Set ℕ) (x : PlanePoint) (σ : ℝ) : Prop :=
  ∀ C : ℕ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 ≤ D →
    ∃ N : ℕ, ∀ (r t : ℕ) (v : PlanePoint), N ≤ r →
      t ≤ r → r ≤ C * t → ‖v‖ = 1 → FractionalDirectionProfile A x D σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * ((r : ℝ) + t) / 2 + ε * (r : ℝ)

/-- The uniform projection estimate of Lemma 10 implies the pointwise
lower bound in Theorem 11. The cap parameters are chosen after the
desired loss and before the outer precision. -/
theorem cholak_theorem11_of_lemma10 {A : Set ℕ} {x y : PlanePoint} {σ : ℝ}
    (hproj : CholakLemma10FiniteProfile A x σ) : Theorem11 A x y σ := by
  intro h
  have h' := h
  obtain ⟨hxy, hσ, hσ1, _, hy, C, hC, hdir, Ncond, hcond⟩ := h'
  have hc2 : FiedlerStull2408C2 A σ x y := by
    refine ⟨C, hC, fun r => ?_⟩
    by_cases hr : 0 < r
    · linarith only [hdir r hr, hC]
    · have hz : r = 0 := by omega
      subst r
      have hL : 0 ≤ Real.logb 2 (2 : ℝ) :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      rw [Nat.cast_zero, mul_zero, zero_add, zero_sub]
      exact (sub_nonpos.mpr ((neg_nonpos.mpr (mul_nonneg hC hL)).trans hC)).trans
        (Nat.cast_nonneg _)
  have hc3 : PinnedConditionC4 A x y := by
    refine ⟨C, hC, Ncond, fun r hr => ?_⟩
    linarith only [(hcond r hr).1, hC]
  have hc4 : FiedlerStull2408C4 A σ x y := by
    refine ⟨C, hC, Ncond, fun t r hr ht => ?_⟩
    linarith only [(hcond r hr).2 t ht, hC]
  obtain ⟨C₀, hC₀σ⟩ := exists_nat_ge ((8 : ℝ) / σ)
  have hC₀ : 0 < C₀ := by
    exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 8) hσ).trans_le hC₀σ
  have hCmul : (8 : ℝ) ≤ (C₀ : ℝ) * σ := (div_le_iff₀ hσ).1 hC₀σ
  obtain ⟨Ny, hNy⟩ :=
    pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y hy
  apply pinnedDyadicLowerDimension_of_eventual
  intro μ hμ
  let E := 16 + 3 / σ
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨ε, hε, hεup⟩ :=
    exists_rat_btwn (show (0 : ℝ) < min (σ / 10) (μ / E) by positivity)
  have hεσ : (ε : ℝ) < σ / 10 := hεup.trans_le (min_le_left _ _)
  have hεμ : (ε : ℝ) < μ / E := hεup.trans_le (min_le_right _ _)
  have hεrat : (0 : ℚ) < ε := by exact_mod_cast hε
  have hEε : E * (ε : ℝ) ≤ μ := by
    have hm := (lt_div_iff₀ hE).1 hεμ
    simpa only [mul_comm] using hm.le
  obtain ⟨η, hηlo, hηhi⟩ := exists_rat_btwn
    (show σ - 5 * (ε : ℝ) < σ - 4 * (ε : ℝ) by linarith only [hε])
  have hη : (0 : ℝ) ≤ η := by linarith only [hηlo, hεσ, hσ]
  have hηrat : (0 : ℚ) ≤ η := by exact_mod_cast hη
  have hησ : (η : ℝ) ≤ σ := by linarith only [hηhi, hε]
  obtain ⟨Ncoarse, hcoarse⟩ := cholak_half_distance A x y h hε
  obtain ⟨Nsep, hsep⟩ :=
    cholak_separation_of_projection A x y hxy hσ hσ1.le hc2 hc3 hc4 hy C₀ ε hεrat
      (fun D hD => hproj (2 * C₀) (by omega) ((ε : ℝ) / 2 / 4) (by positivity) D hD)
  obtain ⟨Nrec, hrec⟩ :=
    cholak_distance_of_separation A x y hσ hσ1.le hc3 ε η hεrat hηrat
  refine ⟨max (C₀ * max Ny 1) (max Ncoarse (max Nsep Nrec)), fun r hr => ?_⟩
  have hthreshold : C₀ * max Ny 1 ≤ r := (le_max_left _ _).trans hr
  have hNcoarse : Ncoarse ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hNsep : Nsep ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hNrec : Nrec ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  obtain ⟨t, htr, htRatio, hKtLo, hKtHi, hDt⟩ := hcoarse r hNcoarse
  have hr₀ : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrC : r ≤ C₀ * t := by
    have ht := mul_le_mul_of_nonneg_left htRatio (Nat.cast_nonneg (α := ℝ) C₀)
    have hr' := mul_le_mul_of_nonneg_right hCmul hr₀
    have hC : (r : ℝ) ≤ (C₀ : ℝ) * (t : ℝ) := by nlinarith only [ht, hr']
    exact_mod_cast hC
  have htscale : max Ny 1 ≤ t := Nat.le_of_mul_le_mul_left (hthreshold.trans hrC) hC₀
  have ht₁ : 1 ≤ t := (le_max_right _ _).trans htscale
  have htNy : Ny ≤ t := (le_max_left _ _).trans htscale
  have htFine := hNy t htNy
  change σ * (t : ℝ) ≤ pinned28PointK A y t at htFine
  have htHalf : (2 : ℝ) * (t : ℝ) ≤ r := by
    exact le_of_mul_le_mul_left
      (show σ * (2 * (t : ℝ)) ≤ σ * (r : ℝ) by linarith only [htFine, hKtHi]) hσ
  have ht₂ : 2 * t ≤ r + 1 := by
    have ht' : 2 * t ≤ r := by exact_mod_cast htHalf
    omega
  have hKr := hNy r (htNy.trans htr.le)
  change σ * (r : ℝ) ≤ pinned28PointK A y r at hKr
  have hcap : (η : ℝ) * r ≤ pinned28PointK A y r :=
    (mul_le_mul_of_nonneg_right hησ hr₀).trans hKr
  have hsep' := hsep t r ht₁ htr ht₂ hrC hNsep hKtLo η hηrat hηhi.le
  have hrec' := hrec r t hNrec htr hcap hsep'
  change σ * (r : ℝ) / 4 - (ε : ℝ) * r ≤ pinned28DistanceK A x y t at hDt
  have hcapLo := mul_le_mul_of_nonneg_right hηlo.le hr₀
  have hLoss := mul_le_mul_of_nonneg_right hEε hr₀
  dsimp only [E] at hLoss
  change (3 * σ / 4 - μ) * (r : ℝ) ≤ pinned28DistanceK A x y r
  nlinarith only [hrec', hDt, hKtHi, hcapLo, hLoss]

end Kolmogorov.PointToSet.Cholak
