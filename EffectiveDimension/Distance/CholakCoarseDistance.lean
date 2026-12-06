/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakTheoremThree
import EffectiveDimension.Distance.PinnedDistanceIntervalPayment
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Line.PrecisionSymmetry

/-!
# Coarse precision and coarse distance information

Cholak et al., arXiv:2509.05211v2, Theorem 11, equations (35) and (36).
The coarse precision is the last scale below the complexity threshold.
The distance estimate applies the repaired Theorem 3 at this precision,
with the condition scale set to zero.
-/

namespace Kolmogorov.PointToSet.Cholak

open scoped ENNReal

noncomputable section

private theorem coarse_log_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])

private theorem coarse_log_mono {s r : ℕ} (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have hs : (s : ℝ) ≤ r := by exact_mod_cast hsr
  linarith only [hs]

/-- The coarse output precision in Theorem 11. The last precision
below the threshold has point complexity within any positive linear
loss of the threshold, and is at least `σ * r / 8`. -/
theorem cholak_coarse_precision (A : Set ℕ) (y : PlanePoint) {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η)
    (hy : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∃ t : ℕ,
      t < r ∧ σ * (r : ℝ) / 8 ≤ (t : ℝ) ∧
      σ * (r : ℝ) / 2 - η * r ≤ pinned28PointK A y t ∧
      pinned28PointK A y t ≤ σ * (r : ℝ) / 2 := by
  classical
  obtain ⟨Ndim, hNdim⟩ :=
    pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y hy
  obtain ⟨C, hC, hstep⟩ := intervalPrecisionGrowth_le A y
  let B := pinned28PointK A y 0
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let η' := min η (σ / 8)
  have hη' : 0 < η' := lt_min hη (by positivity)
  let D := C + B + 2
  have _hD : 0 ≤ D := by dsimp [D]; linarith only [hC, hB]
  obtain ⟨Nlog, hNlog⟩ := eventually_logarithmic_precision_bound D η' hη'
  refine ⟨max (max Ndim Nlog) 1, fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_right _ _).trans hr
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hNdimr : Ndim ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hNlogr : Nlog ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hη'r : η' * (r : ℝ) ≤ σ / 8 * r :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hrPos.le
  have hηr : η' * (r : ℝ) ≤ η * r :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hrPos.le
  have hbudget : B + 2 + C * Real.logb 2 ((r : ℝ) + 2) + C ≤ η' * r := by
    have hDC : C ≤ D := by dsimp [D]; linarith only [hB]
    have hm := mul_le_mul_of_nonneg_right hDC (coarse_log_nonneg r)
    have hlarge := hNlog r hNlogr
    dsimp only [D] at hm hlarge
    linarith only [hm, hlarge]
  let P : ℕ → Prop := fun u => σ * (r : ℝ) / 2 < pinned28PointK A y u
  have hrCross : P r := by
    change σ * (r : ℝ) / 2 < pinned28PointK A y r
    have hdim := hNdim r hNdimr
    change σ * (r : ℝ) ≤ pinned28PointK A y r at hdim
    linarith only [hdim, mul_pos hσ hrPos]
  have hex : ∃ u, P u := ⟨r, hrCross⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have hjr : j ≤ r := Nat.find_min' hex hrCross
  have hjpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero] at hj
    change σ * (r : ℝ) / 2 < B at hj
    have hclog := mul_nonneg hC (coarse_log_nonneg r)
    linarith only [hη'r, hbudget, hclog, hC, hj, mul_pos hσ hrPos]
  let t := j - 1
  have htj : t + 1 = j := by dsimp [t]; omega
  have hltj : t < j := by omega
  have hltr : t < r := hltj.trans_le hjr
  have htCross : ¬ P t := Nat.find_min hex hltj
  have htUp : pinned28PointK A y t ≤ σ * (r : ℝ) / 2 := le_of_not_gt htCross
  have hlogCmp (u : ℕ) (hur : u ≤ r) :
      C * Real.logb 2 ((u : ℝ) + 2) ≤ C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (coarse_log_mono hur) hC
  have hstepj := hstep t j hltj.le
  have hjCast : (j : ℝ) = t + 1 := by exact_mod_cast htj.symm
  have hjDiff : (j : ℝ) - t = 1 := by rw [hjCast]; ring
  have htLow : σ * (r : ℝ) / 2 - η' * r ≤ pinned28PointK A y t := by
    change σ * (r : ℝ) / 2 < pinned28PointK A y j at hj
    rw [hjDiff] at hstepj
    linarith only [hstepj, hlogCmp j hjr, hbudget, hB, hj]
  have hstep0 : pinned28PointK A y t - B ≤
      2 * (t : ℝ) + C * Real.logb 2 ((t : ℝ) + 2) + C := by
    simpa only [Nat.cast_zero, sub_zero] using hstep 0 t (Nat.zero_le t)
  refine ⟨t, hltr, ?_, ?_, htUp⟩
  · linarith only [hstep0, hlogCmp t hltr.le, hη'r, hbudget, htLow]
  · linarith only [htLow, hηr]

/-- Coarse point and distance information in Theorem 11, (35)–(36).
Conditions C1–C3 suffice for these estimates. -/
theorem cholak_half_distance (A : Set ℕ) (x y : PlanePoint) {σ η : ℝ}
    (h : Theorem11Conditions A x y σ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∃ t : ℕ,
      t < r ∧ σ * (r : ℝ) / 8 ≤ (t : ℝ) ∧
      σ * (r : ℝ) / 2 - η * r ≤ pinned28PointK A y t ∧
      pinned28PointK A y t ≤ σ * (r : ℝ) / 2 ∧
      σ * (r : ℝ) / 4 - η * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius t) : ℝ) := by
  obtain ⟨hxy, hσ, _, hx, hy, C, hC, hdir, Nret, hret⟩ := h
  let J := oracleJoin A (pointOracle x)
  let e := pinnedRadialDirection x y
  let d := euclideanOne (dist x y)
  have he : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) J e).1 := by
    apply pinnedDyadicLowerDimension_of_eventual
    intro μ hμ
    obtain ⟨N, hN⟩ := eventually_logarithmic_precision_bound C μ hμ
    refine ⟨max N 1, fun r hr => ?_⟩
    have hrN : N ≤ r := (le_max_left _ _).trans hr
    have hr₁ : 1 ≤ r := (le_max_right _ _).trans hr
    have hD := hdir r hr₁
    change σ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) <
      (precisionComplexityNat (euclideanPresentation 2) J e (dyadicRadius r) : ℝ) at hD
    linarith only [hD, hN r hrN, hC]
  obtain ⟨ε, hε, hεup⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (η / 4) by positivity)
  have hε₁ : (ε : ℝ) < 1 := hεup.trans_le (min_le_left _ _)
  have hεη : (ε : ℝ) ≤ η / 4 := hεup.le.trans (min_le_right _ _)
  obtain ⟨δ, hδ, hδup⟩ :=
    exists_rat_btwn (show (0 : ℝ) < min 1 ((ε : ℝ) * σ / 6) by positivity)
  have hδ₁ : (δ : ℝ) < 1 := hδup.trans_le (min_le_left _ _)
  have hδσ : (δ : ℝ) < (ε : ℝ) * σ / 6 := hδup.trans_le (min_le_right _ _)
  have hratio : 6 * (δ : ℝ) / ε < σ := by
    apply (div_lt_iff₀ hε).2
    linarith only [hδσ, mul_comm (ε : ℝ) σ]
  have hratioE : ENNReal.ofReal (6 * (δ : ℝ) / ε) <
      (staticPointDimensions (euclideanPresentation 2) J e).1 :=
    ((ENNReal.ofReal_lt_ofReal_iff hσ).2 hratio).trans_le he
  have hratioX := (ENNReal.ofReal_le_ofReal hratio.le).trans_lt hx
  obtain ⟨Nhalf, hNhalf⟩ := cholak_theorem3_repaired A y x δ ε hxy.symm
    (by exact_mod_cast hδ) (by exact_mod_cast hδ₁) (by exact_mod_cast hε) (by exact_mod_cast hε₁)
    hratioE hratioX
  obtain ⟨Nlog, hNlog⟩ := eventually_logarithmic_precision_bound C (δ : ℝ) hδ
  obtain ⟨Npoint, hNpoint⟩ :=
    cholak_coarse_precision A y hσ (show 0 < η / 2 by positivity) hy
  obtain ⟨cY, hcY⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  obtain ⟨cD, hcD⟩ := conditionalPrecisionComplexityNat_le_precisionComplexity 1 (by decide) J
  let E := |pinned28PointK A y 0 + cY| / 2 + (cD : ℝ)
  let U := max Nret (max Nlog Nhalf)
  obtain ⟨Nlarge, hNlarge⟩ := exists_nat_ge (max (8 * (U : ℝ) / σ) (2 * E / η))
  refine ⟨max Npoint Nlarge, fun r hr => ?_⟩
  have hrNpoint : Npoint ≤ r := (le_max_left _ _).trans hr
  have hrNlarge : Nlarge ≤ r := (le_max_right _ _).trans hr
  obtain ⟨t, htr, htratio, htlo, htup⟩ := hNpoint r hrNpoint
  have hrLarge : max (8 * (U : ℝ) / σ) (2 * E / η) ≤ r :=
    hNlarge.trans (by exact_mod_cast hrNlarge)
  have hUt : U ≤ t := by
    have hlarge := (div_le_iff₀ hσ).1 ((le_max_left _ _).trans hrLarge)
    have hcast : (U : ℝ) ≤ t := by linarith only [hlarge, htratio, mul_comm (r : ℝ) σ]
    exact_mod_cast hcast
  have hE : E ≤ η / 2 * (r : ℝ) := by
    have hlarge := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hrLarge)
    linarith only [hlarge, mul_comm (r : ℝ) η]
  have htRet : RetainsPointAt A x y δ t := by
    have hret' := (hret t ((le_max_left _ _).trans hUt)).1
    have hlog' := hNlog t ((le_max_left _ _).trans ((le_max_right _ _).trans hUt))
    unfold RetainsPointAt
    linarith only [hret', hlog', hC]
  have hhalf := hNhalf t ((le_max_right _ _).trans ((le_max_right _ _).trans hUt)) htRet 0
  rw [dist_comm y x] at hhalf
  unfold MixedHalfAt at hhalf
  have hY := hcY y t 0
  change pinned28PointK A y t ≤ pinned28PointK A y 0 +
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y t 0 : ℝ) + cY at hY
  have hD : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) J d d t 0 : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) J d (dyadicRadius t) : ℝ) + (cD : ℝ) := by
    exact_mod_cast hcD d t 0
  change
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y t 0 : ℝ) / 2 -
      (ε : ℝ) * t ≤
    (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) J d d t 0 : ℝ) at hhalf
  have hbase : (pinned28PointK A y 0 + cY) / 2 + (cD : ℝ) ≤ E := by
    dsimp only [E]
    linarith only [le_abs_self (pinned28PointK A y 0 + cY)]
  have htR : (t : ℝ) ≤ r := by exact_mod_cast htr.le
  have hεt : (ε : ℝ) * t ≤ η / 4 * (r : ℝ) :=
    mul_le_mul hεη htR (Nat.cast_nonneg t) (by positivity)
  have hrPos : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  refine ⟨t, htr, htratio, ?_, htup, ?_⟩
  · linarith only [htlo, mul_nonneg hη.le hrPos]
  · change σ * (r : ℝ) / 4 - η * r ≤
      (precisionComplexityNat (euclideanPresentation 1) J d (dyadicRadius t) : ℝ)
    linarith only [hY, hD, hhalf, htlo, hbase, hE, hεt]

end

end Kolmogorov.PointToSet.Cholak
