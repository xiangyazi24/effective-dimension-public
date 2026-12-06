/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.SelfChainUniform
import EffectiveDimension.Projections.StullPinnedLemma4
import EffectiveDimension.Projections.FiedlerStullLemma15ApproximateProjection

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemmas 7, 8 and 12

These are the cited finite-precision information estimates used in the paper's
projection argument. The annular precision in Lemma 12 is the ceiling of the
negative binary logarithm of the separation.
-/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace

/-- Lemma 7 (lines 227–230): equal-precision joint information and
mixed-precision self-information, with uniform size-dependent errors. -/
theorem fiedlerStull2408_lemma7 (A : Set ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      |(conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
        (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ)| ≤
        18 * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖y‖ + 2) + 1) + c) ∧
    (∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r s : ℕ), s ≤ r →
      |(conditionalPrecisionComplexityNat m m hm hm A x x r s : ℝ) +
        (precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius s) : ℝ) -
        (precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℝ)| ≤
        c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖x‖ + 2) + 1) + c) := by
  obtain ⟨c, hJoint⟩ := euclideanPointChain_uniform m n hm hn A
  obtain ⟨d, hSelf⟩ := euclideanSelfChain_uniform m hm A
  refine ⟨⟨c, fun x y r => ?_⟩, ⟨d, fun x r s hsr => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := hJoint x y r
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · obtain ⟨h₁, h₂⟩ := hSelf x r s hsr
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Lemma 8 (lines 232–235): retention against the point oracle at
precision `r` gives lower-scale retention and mixed-precision independence. -/
theorem fiedlerStull2408_lemma8
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ∃ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
        (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - a * Real.logb 2 ((r : ℝ) + 2) →
      ∀ s ≤ r,
        (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius s) : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) ∧
        (conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) :=
  stull_pinned_lemma4 m n hm hn x z a

/-- Lemma 12 (lines 329–336) on the annuli where both precisions in
the displayed formula are defined. The direction precision dominates the
ceiling of the real precision difference, including at nonintegral separation
scales. Projection coordinates may differ by one precision-`r` radius. -/
private theorem fiedlerStull2408_lemma12_positive (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 → ∀ (r t : ℕ) (w : PlanePoint),
      1 ≤ t → t ≤ r →
      |projectionScalar e w - projectionScalar e x| < dyadicRadius r →
      dyadicRadius t ≤ dist x w → dist x w < dyadicRadius (t - 1) →
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ) +
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (r - t + 1) r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) : ℝ) := by
  obtain ⟨C, hC, hFibre⟩ := fiedlerStull_lemma15_approximateProjection A x
  obtain ⟨D, hD, hStep⟩ :=
    conditionalPrecisionComplexityNat_output_sensitivity 2 2 (by decide) (by decide) A
  refine ⟨C + D + 2, by positivity, ?_⟩
  intro e he r t w ht htr hProjection hNear hFar
  have hAnnular := hFibre e he r t w ht htr hProjection hNear hFar
  have hOne := hStep e x (r - t) r 1
  norm_num only [Nat.cast_ofNat, Nat.cast_one, mul_one] at hOne
  have harg : (((r - t : ℕ) : ℝ) + 1 + 2) ≤ (r : ℝ) + 2 := by
    have hh : (r - t + 1 : ℕ) ≤ r := by omega
    exact_mod_cast Nat.add_le_add_right hh 2
  have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < (↑(r - t) : ℝ) + 1 + 2 by positivity) harg
  have hLog := mul_le_mul_of_nonneg_left hmono hD
  have hnonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [hAnnular, hOne, hLog, hnonneg]


/-- The zero-separation-precision endpoint of Lemma 12. A displacement
by half a precision radius places the competitor in the first annulus. -/
private theorem fiedlerStull2408_lemma12_zero (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 → ∀ (r : ℕ) (w : PlanePoint),
      |projectionScalar e w - projectionScalar e x| < dyadicRadius r →
      dist x w = 1 →
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 0) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x r r : ℝ) -
        C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) : ℝ) := by
  obtain ⟨P, hP, hFibre⟩ := fiedlerStull2408_lemma12_positive A x
  obtain ⟨D, hD, hStep⟩ :=
    conditionalPrecisionComplexityNat_output_sensitivity 2 2 (by decide) (by decide) A
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale
    2 2 (by decide) (by decide) A
  obtain ⟨u, hu⟩ := fsl15r_unitBall_precision_zero A
  let K := (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 0) : ℝ)
  let C := P + D + 2 + (c : ℝ) + (u : ℝ) + K
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro e he r w hProj hDist
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  by_cases hr : 2 ≤ r
  · let b := r - 1
    have hb : 1 ≤ b := by dsimp only [b]; omega
    have hEq : r = b + 1 := by dsimp only [b]; omega
    have hbR : (b : ℝ) + 1 = r := by exact_mod_cast hEq.symm
    have hbr : b ≤ r := by omega
    let δ := dyadicRadius r / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith only [dyadicRadius_pos r]
    have hδ1 : δ ≤ 1 / 2 := by
      have h := dyadicRadius_antitone (Nat.zero_le r)
      change dyadicRadius r ≤ (2 : ℝ)⁻¹ ^ (0 : ℕ) at h
      rw [pow_zero] at h
      dsimp only [δ]
      linarith only [h]
    let v := x + (1 - δ) • (w - x)
    have hNorm : ‖w - x‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
    have hV : v - x = (1 - δ) • (w - x) := by dsimp only [v]; abel
    have hNear : dist x v = 1 - δ := by
      rw [dist_comm, dist_eq_norm, hV, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith only [hδ1]), hNorm, mul_one]
    have hShift : dist w v = δ := by
      have h : w - v = δ • (w - x) := by
        dsimp only [v]
        rw [sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le, hNorm, mul_one]
    have hRadius : dyadicRadius b = 2 * dyadicRadius r := by
      rw [hEq]
      unfold dyadicRadius
      rw [pow_succ]
      ring
    have hn : 0 ≤ 1 - δ := by linarith only [hδ1]
    have hPv : |projectionScalar e v - projectionScalar e x| < dyadicRadius b := by
      have hEq' : projectionScalar e v - projectionScalar e x =
          (1 - δ) * (projectionScalar e w - projectionScalar e x) := by
        simp only [v, projectionScalar, inner_add_right, inner_smul_right, inner_sub_right]
        ring
      rw [hEq', abs_mul, abs_of_nonneg hn, hRadius]
      have hmul : (1 - δ) * |projectionScalar e w - projectionScalar e x| ≤
          |projectionScalar e w - projectionScalar e x| :=
        mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hδ])
      linarith only [hmul, hProj, dyadicRadius_pos r]
    have hAnnular := hFibre e he b 1 v le_rfl hb hPv
      (by rw [hNear]; norm_num [dyadicRadius]; linarith only [hδ1])
      (by rw [hNear]; norm_num [dyadicRadius]; linarith only [hδ])
    rw [show b - 1 + 1 = b by omega] at hAnnular
    have hW : (precisionComplexityNat (euclideanPresentation 2) A v (dyadicRadius b) : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) := by
      exact_mod_cast fsl15r_precision_le_of_ball A v w r b (fun q hq => by
        have h := dist_triangle q w v
        rw [hShift] at h
        rw [hRadius]
        dsimp only [δ] at h
        linarith only [h, hq, dyadicRadius_pos r])
    have hK : K ≤ (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 1) : ℝ) := by
      dsimp only [K]
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x 0 1 (by omega)
    have hMono : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x r r : ℝ) ≤
        conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x r b := by
      exact_mod_cast fsl15r_conditional_condition_mono 2 2 (by decide) (by decide) A e x r r b hbr
    have hFiner := hStep e x b b 1
    norm_num only [Nat.cast_ofNat, Nat.cast_one, mul_one] at hFiner
    rw [← hEq, hbR] at hFiner
    have hLog : P * Real.logb 2 ((b : ℝ) + 2) ≤ P * L := by
      have h : (b : ℝ) + 2 ≤ (r : ℝ) + 2 := by linarith only [hbR]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) h) hP
    have hExtra : 0 ≤ (2 + (c : ℝ) + (u : ℝ) + K) * L := by positivity
    change K + _ - C * L - C ≤ _
    dsimp only [C]
    change _ ≤ _ + 2 + D * L + D at hFiner
    nlinarith only [hAnnular, hW, hK, hMono, hFiner, hLog, hExtra, hK0,
      Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) u]
  · have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
    have h0 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x 0 r : ℝ) ≤
        (u : ℝ) + c := by
      have h := (hc e x 0 r).trans (Nat.add_le_add_right (hu e he.le) c)
      exact_mod_cast h
    have hStep' := hStep e x 0 r r
    norm_num only [zero_add, Nat.cast_zero, Nat.cast_ofNat] at hStep'
    change _ ≤ _ + 2 * (r : ℝ) + D * L + D at hStep'
    have hCL : 0 ≤ (P + 2 + (c : ℝ) + (u : ℝ) + K) * L :=
      mul_nonneg (by positivity) hL0
    change K + _ - C * L - C ≤ _
    dsimp only [C]
    nlinarith only [hStep', h0, hr', hP, hCL,
      show 0 ≤ (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) : ℝ) from
        Nat.cast_nonneg _]

/-- Lemma 12 over all nonnegative separation precisions. In a positive
annulus the direction is recovered at one extra precision, which covers
upward rounding of the real precision difference. -/
theorem fiedlerStull2408_lemma12 (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 → ∀ (r t : ℕ) (w : PlanePoint),
      t ≤ r → |projectionScalar e w - projectionScalar e x| < dyadicRadius r →
      ((t = 0 ∧ dist x w = 1) ∨
        (1 ≤ t ∧ dyadicRadius t ≤ dist x w ∧ dist x w < dyadicRadius (t - 1))) →
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x
          (if t = 0 then r else r - t + 1) r : ℝ) -
        C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius r) : ℝ) := by
  obtain ⟨P, hP, hPositive⟩ := fiedlerStull2408_lemma12_positive A x
  obtain ⟨Z, hZ, hZero⟩ := fiedlerStull2408_lemma12_zero A x
  refine ⟨P + Z, add_nonneg hP hZ, ?_⟩
  intro e he r t w htr hProj hSpec
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  rcases hSpec with ⟨rfl, hDist⟩ | ⟨ht, hLo, hHi⟩
  · have h := hZero e he r w hProj hDist
    change (_ : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x r r : ℝ) -
      (P + Z) * Real.logb 2 ((r : ℝ) + 2) - (P + Z) ≤ _
    nlinarith only [h, hP, mul_nonneg hP hL]
  · have h := hPositive e he r t w ht htr hProj hLo hHi
    rw [ite_eq_right (show t ≠ 0 by omega)]
    nlinarith only [h, hZ, mul_nonneg hZ hL]

end Kolmogorov.PointToSet
