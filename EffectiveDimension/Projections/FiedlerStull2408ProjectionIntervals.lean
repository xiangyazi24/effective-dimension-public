/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreQuantitative
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Projections.FiedlerStull2408FibreEnumeration
import EffectiveDimension.Projections.FiedlerStullLemma15ApproximateProjection

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemmas 14 and 15

The estimates concern independent finite approximations to the projection
scalar, direction, and coarse point. The full point oracle in the direction
hypothesis gives the finite condition at logarithmic cost.
-/

namespace Kolmogorov.PointToSet

private theorem fiedlerStull2408_colour_bounds_positive
    (A : Set ℕ) (x : PlanePoint) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → 1 ≤ t → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → σ * (s : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      ((∀ s : ℕ, t ≤ s → s ≤ r →
          σ * ((s - t : ℕ) : ℝ) - ε * r ≤ finiteFibreConditionCost A x x s t) →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤
          finiteFibreConditionCost A x x r t - σ * ((r - t : ℕ) : ℝ) + 5 * ε * r / σ) ∧
      ((∀ s : ℕ, t ≤ s → s ≤ r →
          finiteFibreConditionCost A x x r s ≤ σ * ((r - s : ℕ) : ℝ) + ε * r) →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤ 5 * ε * r / σ) := by
  obtain ⟨D, hD, hColour⟩ := finiteFibre_colour_error_uniform A x σ hσ hσ1
  obtain ⟨F, G, hF, hG, hTransfer⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales 2 2 (by decide) (by decide) A x
  let Z := 4 * (C + F + G) + σ * D
  have _hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound Z ε hε
  refine ⟨R, fun e t r he ht htr hr hDir => ?_⟩
  let L := finiteConditionedLog r
  let U := finiteFibreAllowance r
  have hL : 1 ≤ L := finiteConditionedLog_one_le r
  have hU : U = L + 1 := rfl
  have hU0 : 0 ≤ U := by rw [hU]; linarith
  let E := ε * (r : ℝ) + (C + F + G) * U
  have hExtra : 0 ≤ (C + F + G) * U := by positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hEbase : ε * (r : ℝ) ≤ E := by dsimp only [E]; linarith
  have hDir' (s : ℕ) (hs : s ≤ r - t) :
      σ * (s : ℝ) - E ≤ finiteFibreConditionCost A e x s r := by
    have hFin := hTransfer e s r (hs.trans (Nat.sub_le _ _))
    change _ ≤ finiteFibreConditionCost A e x s r + F * L + G at hFin
    have hFull := hDir s hs
    change σ * (s : ℝ) - C * L ≤ _ at hFull
    have hG' : G ≤ G * U := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ U by rw [hU]; linarith) hG
      simpa only [mul_one] using this
    have hL' : L ≤ U := by rw [hU]; linarith
    have hCF := mul_le_mul_of_nonneg_left hL' (add_nonneg hC hF)
    have hεr : 0 ≤ ε * (r : ℝ) := by positivity
    dsimp only [E]
    nlinarith only [hFin, hFull, hG', hCF, hεr]
  obtain ⟨hY, hT⟩ := hColour e t r E he ht htr hE hDir'
  have hBudget : 4 / σ * E + D * U ≤ 5 * ε * (r : ℝ) / σ := by
    have hZU := hR r hr
    change Z * L + Z ≤ ε * (r : ℝ) at hZU
    have hZu : Z * U ≤ ε * (r : ℝ) := by rw [hU, mul_add, mul_one]; exact hZU
    apply (le_div_iff₀ hσ).2
    have hmul : σ * (4 / σ) = 4 := by field_simp
    calc
      (4 / σ * E + D * U) * σ = 4 * E + σ * D * U := by
        calc
          _ = σ * (4 / σ) * E + σ * D * U := by ring
          _ = _ := by rw [hmul]
      _ ≤ 5 * ε * (r : ℝ) := by
        dsimp only [Z] at hZu
        dsimp only [E]
        nlinarith only [hZu]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hLocal := hY (fun s hts hsr => by linarith only [h s hts hsr, hEbase])
    linarith only [hLocal, hBudget]
  · exact (hT (fun s hts hsr => by linarith only [h s hts hsr, hEbase])).trans hBudget

private theorem fiedlerStull2408_colour_bounds
    (A : Set ℕ) (x : PlanePoint) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → σ * (s : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      ((∀ s : ℕ, t ≤ s → s ≤ r →
          σ * ((s - t : ℕ) : ℝ) - ε * r ≤ finiteFibreConditionCost A x x s t) →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤
          finiteFibreConditionCost A x x r t - σ * ((r - t : ℕ) : ℝ) + 7 * ε * r / σ) ∧
      ((∀ s : ℕ, t ≤ s → s ≤ r →
          finiteFibreConditionCost A x x r s ≤ σ * ((r - s : ℕ) : ℝ) + ε * r) →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤ 7 * ε * r / σ) := by
  let ε' := 6 * ε / 5
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨Rp, hPositive⟩ := fiedlerStull2408_colour_bounds_positive A x σ hσ hσ1 C ε' hC hε'
  obtain ⟨c, hc⟩ := finiteFibreSeparate_zero_le_one A x
  obtain ⟨L, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  obtain ⟨U, hU, hUrow⟩ := finiteFibre_self_chain_lower A x
  let Z := finiteFibrePointCost A x 1 + |L| + U
  have _hZ : 0 ≤ Z := by dsimp only [Z, finiteFibrePointCost]; positivity
  obtain ⟨Rl, hLog⟩ := eventually_logarithmic_precision_bound Z (ε / 5) (by positivity)
  obtain ⟨Rc, hConst⟩ := eventually_logarithmic_precision_bound (σ * ((c : ℝ) + σ))
    ε hε
  let R := max 1 (max Rp (max Rl Rc))
  refine ⟨R, ?_⟩
  intro e t r he htr hr hDir
  have hR := max_le_iff.mp hr
  obtain ⟨hRp, hG⟩ := max_le_iff.mp hR.2
  obtain ⟨hRl, hRc⟩ := max_le_iff.mp hG
  have hri : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hTol : ε * (r : ℝ) ≤ ε' * r := by
    dsimp only [ε']
    nlinarith only [mul_nonneg hε.le hri]
  have hCost : 5 * ε' * r / σ = 6 * ε * r / σ := by dsimp only [ε']; ring
  have hPad : (c : ℝ) + σ ≤ ε * r / σ := by
    have hNow := hConst r hRc
    have hLogNonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith only [hri])
    apply (le_div_iff₀ hσ).2
    nlinarith only [hNow,
      mul_nonneg (show 0 ≤ σ * ((c : ℝ) + σ) by positivity) hLogNonneg]
  have h6le7 : 6 * ε * r / σ ≤ 7 * ε * r / σ := by
    apply (div_le_div_iff_of_pos_right hσ).2
    nlinarith only [mul_nonneg hε.le hri]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst t
    have hDir' s (hs : s ≤ r - 1) := hDir s (by simpa only [Nat.sub_zero] using hs.trans (Nat.sub_le r 1))
    obtain ⟨hY, hT⟩ := hPositive e 1 r he le_rfl hR.1 hRp hDir'
    have hCoarse : (finiteFibreSeparateComplexityNat A x e r 0 : ℝ) ≤
        (finiteFibreSeparateComplexityNat A x e r 1 : ℝ) + (c : ℝ) := by
      exact_mod_cast hc e r
    have hSelfMono : finiteFibreConditionCost A x x r 1 ≤ finiteFibreConditionCost A x x r 0 := by
      unfold finiteFibreConditionCost
      exact_mod_cast fsl15r_conditional_condition_mono 2 2 (by decide) (by decide) A x x r 1 0
        (Nat.zero_le 1)
    have hTransfer (s : ℕ) (hs : s ≤ r) :
        finiteFibreConditionCost A x x s 0 ≤ finiteFibreConditionCost A x x s 1 + ε / 5 * r := by
      let V := finiteFibreAllowance r
      have hV : 1 ≤ V := by
        change 1 ≤ finiteConditionedLog r + 1
        linarith only [finiteConditionedLog_one_le r]
      have hA := hUrow 0 s (Nat.zero_le s)
      have hB := hL x s 1
      change finiteFibrePointCost A x s ≤
        finiteFibrePointCost A x 1 + finiteFibreConditionCost A x x s 1 + L at hB
      have hLogMono : finiteConditionedLog s ≤ finiteConditionedLog r := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        exact_mod_cast Nat.add_le_add_right hs 2
      have hVmono : finiteFibreAllowance s ≤ V := add_le_add hLogMono le_rfl
      have hUmono := mul_le_mul_of_nonneg_left hVmono hU
      have hNonneg : 0 ≤ finiteFibrePointCost A x 0 := by unfold finiteFibrePointCost; positivity
      have hPad' : finiteFibrePointCost A x 1 + |L| ≤
          (finiteFibrePointCost A x 1 + |L|) * V := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hV (by
          unfold finiteFibrePointCost
          positivity : 0 ≤ finiteFibrePointCost A x 1 + |L|)
      have hBudget : Z * V ≤ ε / 5 * r := by
        change Z * (finiteConditionedLog r + 1) ≤ _
        rw [mul_add, mul_one]
        exact hLog r hRl
      dsimp only [Z] at hBudget
      nlinarith only [hA, hB, hUmono, hNonneg, hPad', hBudget, le_abs_self L]
    have hGap : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hR.1, Nat.cast_one]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hBound := hY (fun s _ hs => by
        have hL := h s (Nat.zero_le s) hs
        rw [Nat.sub_zero] at hL
        have hLen : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
        have hSlope := mul_le_mul_of_nonneg_left hLen hσ.le
        dsimp only [ε']
        linarith only [hL, hTransfer s hs, hSlope])
      rw [hCost, hGap] at hBound
      rw [Nat.sub_zero]
      have hTerms : 6 * ε * r / σ + ε * r / σ = 7 * ε * r / σ := by ring
      nlinarith only [hBound, hCoarse, hPad, hSelfMono, hTerms]
    · have hBound := hT (fun s _ hs => by
        linarith only [h s (Nat.zero_le s) hs, hTol])
      rw [hCost] at hBound
      have hTerms : 6 * ε * r / σ + ε * r / σ = 7 * ε * r / σ := by ring
      linarith only [hBound, hCoarse, hPad, hTerms, hσ]
  · obtain ⟨hY, hT⟩ := hPositive e t r he ht htr hRp hDir
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hBound := hY (fun s hts hsr => by linarith only [h s hts hsr, hTol])
      linarith only [hBound, hCost, h6le7]
    · have hBound := hT (fun s hts hsr => by linarith only [h s hts hsr, hTol])
      linarith only [hBound, hCost, h6le7]

/-- Lemma 14 (lines 356–364), the yellow-interval estimate with an
`εr` allowance in the self-information hypothesis. -/
theorem fiedlerStull2408_lemma14
    (A : Set ℕ) (x : PlanePoint) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → σ * (s : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        σ * ((s - t : ℕ) : ℝ) - ε * r ≤ finiteFibreConditionCost A x x s t) →
      (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤
        finiteFibreConditionCost A x x r t - σ * ((r - t : ℕ) : ℝ) + 7 * ε * r / σ := by
  obtain ⟨R, h⟩ := fiedlerStull2408_colour_bounds A x σ hσ hσ1 C ε hC hε
  exact ⟨R, fun e t r he htr hR hDir => (h e t r he htr hR hDir).1⟩

/-- Lemma 15 (lines 421–429), the teal-interval estimate with an
`εr` allowance in the self-information hypothesis. -/
theorem fiedlerStull2408_lemma15
    (A : Set ℕ) (x : PlanePoint) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → σ * (s : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        finiteFibreConditionCost A x x r s ≤ σ * ((r - s : ℕ) : ℝ) + ε * r) →
      (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤ 7 * ε * r / σ := by
  obtain ⟨R, h⟩ := fiedlerStull2408_colour_bounds A x σ hσ hσ1 C ε hC hε
  exact ⟨R, fun e t r he htr hR hDir => (h e t r he htr hR hDir).2⟩

end Kolmogorov.PointToSet
