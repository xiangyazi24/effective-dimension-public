/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakLineProfile
import EffectiveDimension.Distance.CholakNormalLineChart
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.FractionalDirectionLocal

/-!
# A uniform finite-profile projection estimate

Cholak et al., arXiv:2509.05211v2, §6, Lemma 10. The slope/intercept chart
parametrizes the line normal to the given direction. Both the choice of
chart and the truncation horizon lie inside the quantifier on precision.
-/

namespace Kolmogorov.PointToSet.Cholak

open Filter
open scoped ENNReal

/-- Cholak et al., Lemma 10 with a uniform cutoff for the direction,
real slopes, an arbitrary positive scale ratio and no dimension ceiling. -/
theorem cholak_lemma10_uniform (A : Set ℕ) (x : PlanePoint) {σ a C ε : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ha : 0 < a) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → a * r ≤ t → t ≤ r → ∀ e : PlanePoint, ‖e‖ = 1 →
      FractionalDirectionProfile A x C σ t e →
      stullProjectionConditionalInformation A x e r ≤
        pinnedDistancePrecisionProfile A x r - σ * ((r : ℝ) + t) / 2 + ε * r := by
  obtain ⟨β, hσβ, hβ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hβ' : σ < (β : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hσβ
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hσβ).1
  obtain ⟨M, hM⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x
    (b := (β : ℝ)) (by rwa [ENNReal.ofReal_coe_nnreal])
  obtain ⟨u, hu⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨v, _, hv⟩ := normalChart_pointComplexity A
  obtain ⟨S, hS⟩ := eventually_log_add_le 4 (u + v) ((β : ℝ) - σ) (by norm_num) (by linarith)
  have hpoint (i : Fin 2) : ∀ᶠ m : ℕ in atTop,
      σ * m ≤ (oracleComplexity A (planeGridCode (normalChartPoint i x) m) : ℝ) := by
    apply eventually_atTop.mpr
    refine ⟨max M S, fun m hm => ?_⟩
    have hlo := hM m (by omega)
    have hgrid := (hu x m).1
    change _ ≤ (oracleComplexity A (planeGridCode x m) : ℝ) + _ + _ at hgrid
    linarith only [hlo, hgrid, hv x i m, hS m (by omega)]
  obtain ⟨j, hj⟩ := normalChart_incidence x
  obtain ⟨D, hD, hprof⟩ := normalChart_lineProfile A x hσ.le hσ1 hC
  obtain ⟨p, hp, hout⟩ := normalChart_projectionCost A x
  obtain ⟨s, hswap⟩ := oracle_mutual_swap_quantitative A
  obtain ⟨B, hB, hlinear⟩ := advisedGridCode_complexity_linear_bounded 2 (by decide) A (2 ^ j + 1)
  have hhalf : 0 < ε / 2 := by positivity
  choose N hN using fun i : Fin 2 =>
    cholak_lemma10_line_grid A (normalChartPoint i x) j hσ hσ1 ha hD hhalf (hpoint i)
  obtain ⟨U, hU⟩ := eventually_log_add_le (p + 6) (p + s + 2 * Real.logb 2 B + u + v)
    (ε / 2) (by linarith) hhalf
  refine ⟨max (max (N 0) (N 1)) (max U 2), ?_⟩
  intro r t hr hat htr e he hdir
  obtain ⟨i, hi, hden⟩ := normalChart_exists_dominant e he
  let P := normalChartPoint i x
  let ℓ := normalChartLine i x e
  obtain ⟨h0, h1, hℓ0, hℓ1, hinc⟩ := hj e i he hi hden
  have hrN : N i ≤ r := by
    fin_cases i
    · change N 0 ≤ r
      exact (le_max_left (N 0) (N 1)).trans ((le_max_left _ _).trans hr)
    · change N 1 ≤ r
      exact (le_max_right (N 0) (N 1)).trans ((le_max_left _ _).trans hr)
  have hgain := hN i r hrN t hat htr ℓ h0 h1 hℓ0 hℓ1 hinc
    (hprof e i r t he hden hdir)
  have hcost := hout e i r he hden (by omega)
  have hbox : ∀ k : Fin 2, |ℓ k| ≤ ((2 ^ j + 1 : ℕ) : ℝ) := by
    change |ℓ 0| ≤ 1 at hℓ0
    change |ℓ 1| < (2 : ℝ) ^ j at hℓ1
    intro k
    fin_cases k
    · exact hℓ0.trans (by push_cast; linarith [show (0 : ℝ) ≤ 2 ^ j by positivity])
    · exact hℓ1.le.trans (by push_cast; linarith)
  have hlin := hlinear ℓ hbox [] r
  change (oracleComplexity A (planeGridCode ℓ r) : ℝ) + 1 ≤ _ at hlin
  have hlog := oracle_coarseGrid_complexity_log_of_linear_bound A 2 B hB ℓ r hlin
  change 2 * Real.logb 2 ((oracleComplexity A (planeGridCode ℓ r) : ℝ) + 1) ≤ _ at hlog
  have hsym := (hswap (planeGridCode P r) (planeGridCode ℓ r)).1
  have hgrid := (hu x r).2
  change (oracleComplexity A (planeGridCode x r) : ℝ) ≤ pinnedDistancePrecisionProfile A x r + _ + _ at hgrid
  have hreverse := hv P i r
  change (oracleComplexity A (planeGridCode P r) : ℝ) ≤
    (oracleComplexity A (planeGridCode (normalChartPoint i (normalChartPoint i x)) r) : ℝ) + v at hreverse
  rw [normalChart_point_involutive] at hreverse
  change stullProjectionConditionalInformation A x e r ≤
    (oraclePrefixComplexityNat A (planeGridCode P r) (planeGridCode ℓ r) : ℝ) + _ + _ at hcost
  change (oraclePrefixComplexityNat A (planeGridCode ℓ r) (planeGridCode P r) : ℝ) +
    σ * ((r : ℝ) + t) / 2 - ε / 2 * r ≤ _ at hgain
  linarith only [hgain, hcost, hsym, hlog, hgrid, hreverse, hU r (by omega)]

/-- Cholak et al., Lemma 10 as printed. The quotient uses a positive
denominator and the logarithmic direction bound starts at precision one. -/
theorem cholak_lemma10 (A : Set ℕ) (x : PlanePoint) (σ : ℚ) (C : ℕ)
    (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hdim : ENNReal.ofReal (σ : ℝ) < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ 1) :
    ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → (r : ℝ) / C ≤ t → t < r → ∀ e : PlanePoint, ‖e‖ = 1 →
      (∀ s : ℕ, 0 < s → s ≤ t → (σ : ℝ) * s - (C : ℝ) * Real.logb 2 s ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x)) e
          (dyadicRadius s) : ℝ)) →
      stullProjectionConditionalInformation A x e r ≤ pinnedDistancePrecisionProfile A x r -
        (σ : ℝ) * ((r : ℝ) + t) / 2 + ε * r := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨N, hN⟩ := cholak_lemma10_uniform A x (a := (C : ℝ)⁻¹) (C := (C : ℝ))
    (by exact_mod_cast hσ) (by exact_mod_cast hσ1.le) (inv_pos.mpr hCr)
    (Nat.cast_nonneg _) hε hdim.1
  refine ⟨N, fun r t hr ht htr e he hp => hN r t hr (by simpa only [div_eq_mul_inv, mul_comm (r : ℝ)] using ht)
    htr.le e he ?_⟩
  intro s hs
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub]
    calc -((C : ℝ) * Real.logb 2 2) ≤ 0 := neg_nonpos.mpr
           (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by norm_num)))
         _ ≤ _ := Nat.cast_nonneg _
  · have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast h : (0 : ℝ) < s) (by linarith : (s : ℝ) ≤ s + 2)
    linarith only [hp s h hs, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) C)]

end Kolmogorov.PointToSet.Cholak
