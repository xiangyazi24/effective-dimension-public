/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma9Enumeration
import EffectiveDimension.Projections.FiedlerStullLemma14

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 13

A first-hit enumeration for the exact projection fibre. The seed's
allowance is ε/2 times the precision, as in the PDF. The competitor gap
keeps the first hit in the annuli where two planar offsets suffice.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Lemma 13 (lines 341–352), with annular precisions rounded up.
The attained program length supplies the search budget directly,
so the description cost of the rational parameters can be omitted. -/
private theorem fibre_bound_on_annuli (B : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (hσ : 0 < σ) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PlanePoint) (t r : ℕ) (η : ℚ),
      ‖e‖ = 1 → 1 ≤ t → t ≤ r →
      finiteFibrePointCost B x r ≤ (η : ℝ) * r + (ε : ℝ) * r / 2 →
      (∀ s : ℕ, t < s → s ≤ r → ∀ w : PlanePoint,
        dist x w < dyadicRadius t → dyadicRadius s ≤ dist x w →
        dist x w < dyadicRadius (s - 1) → projectionScalar e w = projectionScalar e x →
        (η : ℝ) * r + min ((ε : ℝ) * r)
          (σ * ((r - s : ℕ) : ℝ) - (ε : ℝ) * r) ≤ finiteFibrePointCost B w r) →
      (finiteFibreSeparateComplexityNat B x e r t : ℝ) ≤
        3 * (ε : ℝ) * r / σ + C * finiteFibreAllowance r := by
  obtain ⟨C, hC, D, hD, hEnum⟩ := finiteFibre_enumeration_log B x
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  have hMap : Computable (fun v : BitString => pairCode v ([] : BitString)) :=
    pairCode_computable.comp
      (Computable.id.pair (Computable.const ([] : BitString)))
  obtain ⟨d, hd⟩ := oracle_condition_map_le B _ hMap
  obtain ⟨S, hS, hSeparate⟩ := finiteFibre_separate_le_joint B
  let K := C + (c : ℝ)
  have _hK : 0 ≤ K := by dsimp only [K]; positivity
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := eventually_logarithmic_precision_bound K ((ε : ℝ) / 4) (by positivity)
  refine ⟨2 * K / σ + D + 2 * (N : ℝ) + d + S, by positivity, ?_⟩
  intro e t r η he ht htr hSeed hSep
  let U := finiteFibreAllowance r
  let H := (3 * (ε : ℝ) * r / 2 + K * U) / σ + (N : ℝ)
  have hU : 1 ≤ U := by
    change 1 ≤ finiteConditionedLog r + 1
    linarith only [finiteConditionedLog_one_le r]
  have hU0 : 0 ≤ U := by linarith only [hU]
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hEnum' := hEnum [] e r t H he ht htr hH (by
    intro s hts hsr w hNear hLow hHigh hProj hCost
    by_cases hNr : N ≤ r
    · have hGap := hN r hNr
      change K * finiteConditionedLog r + K ≤ (ε : ℝ) / 4 * (r : ℝ) at hGap
      have hSmall : K * U < (ε : ℝ) * r / 2 := by
        have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        change K * (finiteConditionedLog r + 1) < _
        nlinarith only [hGap, mul_pos hεR hr]
      have hW : finiteFibrePointCost B w r ≤ (advisedPrecisionComplexityNat 2 B w r [] : ℝ) := by
        unfold finiteFibrePointCost
        exact_mod_cast pinnedProjection_ordinary_le_empty_advice B w r
      have hX : (advisedPrecisionComplexityNat 2 B x r [] : ℝ) ≤
          finiteFibrePointCost B x r + (c : ℝ) := by
        unfold finiteFibrePointCost
        exact_mod_cast hc [] x r
      have hUpper : finiteFibrePointCost B w r ≤ (η : ℝ) * r + (ε : ℝ) * r / 2 + K * U := by
        change _ ≤ (advisedPrecisionComplexityNat 2 B x r [] : ℝ) +
          C * finiteConditionedLog r + C at hCost
        have hl : 0 ≤ finiteConditionedLog r := by linarith only [finiteConditionedLog_one_le r]
        change _ ≤ _ + K * (finiteConditionedLog r + 1)
        dsimp only [K]
        nlinarith only [hW, hX, hSeed, hCost, mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hl]
      have hLower := hSep s hts hsr w hNear hLow hHigh hProj
      have hRight : σ * ((r - s : ℕ) : ℝ) - (ε : ℝ) * r ≤ (ε : ℝ) * r := by
        by_contra! h
        rw [min_eq_left h.le] at hLower
        linarith only [hLower, hUpper, hSmall]
      rw [min_eq_right hRight] at hLower
      have hBound : ((r - s : ℕ) : ℝ) ≤ (3 * (ε : ℝ) * r / 2 + K * U) / σ :=
        (le_div_iff₀ hσ).2 (by nlinarith only [hLower, hUpper])
      exact hBound.trans (le_add_of_nonneg_right (Nat.cast_nonneg N))
    · have hSmall : ((r - s : ℕ) : ℝ) ≤ N := by exact_mod_cast (show r - s ≤ N by omega)
      exact hSmall.trans (le_add_of_nonneg_left (by positivity)))
  have hRem : (fibreConditionalComplexityNat B x e r t : ℝ) ≤
      (advisedFibreConditionalComplexityNat B x e r t [] : ℝ) + (d : ℝ) := by
    exact_mod_cast fibreCapWordRemoval_of_string_bound B x e r t [] d (fun u v => hd u v)
  have hSep' := hSeparate x e r t
  change _ ≤ 2 * H + D * finiteConditionedLog r + D at hEnum'
  change _ ≤ 3 * (ε : ℝ) * r / σ + (2 * K / σ + D + 2 * (N : ℝ) + d + S) * U
  have hDU : D * U = D * finiteConditionedLog r + D := by
    change D * (finiteConditionedLog r + 1) = _
    ring
  have hPad : 2 * (N : ℝ) + d ≤ (2 * (N : ℝ) + d) * U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * (N : ℝ) + d)
  have h2H : 2 * H = 3 * (ε : ℝ) * r / σ + (2 * K / σ) * U + 2 * (N : ℝ) := by
    dsimp only [H]
    ring
  rw [h2H] at hEnum'
  change _ ≤ _ + S * U at hSep'
  nlinarith only [hSep', hRem, hEnum', hPad, hDU]

/-- The precision-zero spatial condition may be replaced by a fixed
precision-one centre for the point, at constant description cost. -/
theorem finiteFibreSeparate_zero_le_one (B : Set ℕ) (x : PlanePoint) :
    ∃ c : ℕ, ∀ (e : PlanePoint) (r : ℕ),
      finiteFibreSeparateComplexityNat B x e r 0 ≤
        finiteFibreSeparateComplexityNat B x e r 1 + c := by
  let q₁ := realDyadicGrid x (1 + dyadicGridShift 2)
  let qcode := rationalEuclideanVectorCode 2 q₁
  let F (s : BitString) := pairCode (decodeFirst s) qcode
  have hF : Computable F :=
    (pairCode_computable.comp (decodeFirst_computable.pair (Computable.const qcode))).of_eq
      (fun _ => rfl)
  obtain ⟨c, hc⟩ := oracle_condition_map_le B F hF
  refine ⟨c, fun e r => ?_⟩
  let m := finiteFibreSeparateComplexityNat B x e r 1 + c
  have hbound : finiteFibreSeparateComplexity B x e r 0 ≤ (m : ENat) := by
    unfold finiteFibreSeparateComplexity
    refine iSup_le fun p => iSup_le fun hp => iSup_le fun v => iSup_le fun hv =>
      iSup_le fun q => iSup_le fun _ => ?_
    obtain ⟨i, hi, hcost⟩ := finiteFibreSeparateComplexity_attained B x e r 1 p hp v hv
      q₁ (Metric.mem_ball.mp (realDyadicGrid_mem_ball x 1))
    let pair := pairCode (rationalEuclideanVectorCode 1 p) (rationalEuclideanVectorCode 2 v)
    have hmap := hc (natBits (euclideanCanonicalIndex 2 i))
      (pairCode pair (rationalEuclideanVectorCode 2 q))
    simp only [F, decodeFirst_pairCode] at hmap
    exact iInf₂_le_of_le i hi (by exact_mod_cast hmap.trans (Nat.add_le_add_right hcost c))
  exact ENat.toNat_le_toNat hbound (ENat.natCast_ne_top m)

/-- Fiedler–Stull, Lemma 13. The competitor's separation exponent is the real
number minus the binary logarithm of its distance from the source. The bound
holds for all coarse precisions below the target precision, including zero. -/
theorem fiedlerStull2408_lemma13 (B : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (hσ : 0 < σ) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PlanePoint) (t r : ℕ) (η : ℚ),
      ‖e‖ = 1 → t < r →
      finiteFibrePointCost B x r ≤ (η : ℝ) * r + (ε : ℝ) * r / 2 →
      (∀ w : PlanePoint, w ≠ x → dist x w < dyadicRadius t →
        projectionScalar e w = projectionScalar e x → -Real.logb 2 (dist x w) ≤ r →
        (η : ℝ) * r + min ((ε : ℝ) * r)
          (σ * ((r : ℝ) + Real.logb 2 (dist x w)) - (ε : ℝ) * r) ≤
            finiteFibrePointCost B w r) →
      (finiteFibreSeparateComplexityNat B x e r t : ℝ) ≤
        3 * (ε : ℝ) * r / σ + C * finiteFibreAllowance r := by
  obtain ⟨D, hD, hAnn⟩ := fibre_bound_on_annuli B x σ hσ ε hε
  obtain ⟨c, hc⟩ := finiteFibreSeparate_zero_le_one B x
  refine ⟨D + c, by positivity, ?_⟩
  intro e t r η he htr hSeed hSep
  let a := max t 1
  have hbound := hAnn e a r η he (le_max_right _ _) (max_le htr.le (by omega)) hSeed (by
    intro s _ hsr w hnear hlo _ hproj
    have hd := (dyadicRadius_pos s).trans_le hlo
    have hl : -(s : ℝ) ≤ Real.logb 2 (dist x w) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (dyadicRadius_pos s) hlo
      simpa [dyadicRadius, Real.logb_pow, Real.logb_inv] using h
    have hs : (s : ℝ) ≤ r := by exact_mod_cast hsr
    refine le_trans ?_ (hSep w (dist_pos.mp hd).symm
      (hnear.trans_le (dyadicRadius_antitone (le_max_left _ _))) hproj (by linarith))
    rw [Nat.cast_sub hsr]
    have hscale : (r : ℝ) - s ≤ r + Real.logb 2 (dist x w) := by linarith only [hl]
    gcongr)
  have hcoarse : finiteFibreSeparateComplexityNat B x e r t ≤
      finiteFibreSeparateComplexityNat B x e r a + c := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa only [a, Nat.zero_max] using hc e r
    · rw [show a = t from max_eq_left ht]
      exact Nat.le_add_right _ _
  have hU : 1 ≤ finiteFibreAllowance r := by
    change 1 ≤ finiteConditionedLog r + 1
    linarith only [finiteConditionedLog_one_le r]
  have hcost : (finiteFibreSeparateComplexityNat B x e r t : ℝ) ≤
      (finiteFibreSeparateComplexityNat B x e r a : ℝ) + c := by exact_mod_cast hcoarse
  nlinarith only [hcost, hbound, mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) c)]

end Kolmogorov.PointToSet
