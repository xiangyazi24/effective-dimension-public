/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import EffectiveDimension.Line.CoarseRefinement

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

/-- Nonnegativity of the binary precision logarithm.
Lutz–Lutz (2018), Theorem 3. -/
private theorem stullPrecisionLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- Monotonicity of the binary precision logarithm.
Lutz–Lutz (2018), Theorem 3. -/
private theorem stullPrecisionLog_mono
    (a b : ℕ) (hab : a ≤ b) :
    Real.logb 2 ((a : ℝ) + 2) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have habReal : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith only [habReal]

/-- A signed logarithmic error at a smaller precision is controlled
by its absolute coefficient at the larger precision.
Lutz–Stull (2020), Lemma 2.6. -/
private theorem stullPrecisionLog_abs
    (c : ℝ) (a b : ℕ) (hab : a ≤ b) :
    c * Real.logb 2 ((a : ℝ) + 2) + c ≤
      |c| * Real.logb 2 ((b : ℝ) + 2) + |c| := by
  have ha := stullPrecisionLog_nonneg a
  have habLog := stullPrecisionLog_mono a b hab
  calc
    c * Real.logb 2 ((a : ℝ) + 2) + c ≤
        |c| * Real.logb 2 ((a : ℝ) + 2) + |c| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self c) ha)
        (le_abs_self c)
    _ ≤ |c| * Real.logb 2 ((b : ℝ) + 2) + |c| :=
      add_le_add
        (mul_le_mul_of_nonneg_left habLog (abs_nonneg c))
        le_rfl

/-- Planar coarse-to-fine precision growth, with one oracle-dependent
constant fixed before both precisions. Lutz–Stull (2020),
Lemma 3.1; Lutz–Lutz (2018), Theorem 3. -/
private theorem stullPrecisionGrowth_le
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), a ≤ b →
        pinned28PointK A x b -
          pinned28PointK A x a ≤
          2 * ((b : ℝ) - (a : ℝ)) +
            C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cRefine, hRefine⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode
      2 (by decide) A (Real.sqrt 2)
  let C : ℝ := 16 + 2 * |cGrid| + |cAdvice| + |cRefine|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b hab
  let Ga := rationalEuclideanVectorCode 2 (realDyadicGrid x a)
  let Gb := rationalEuclideanVectorCode 2 (realDyadicGrid x b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hFine :
      (precisionComplexityNat (euclideanPresentation 2) A x
        (dyadicRadius b) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid x b).1
  have hCoarse :
      (oracleComplexity A Ga : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius a) : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid x a).2
  have hFineAdvice :
      (oracleComplexity A Gb : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x b
          ([] : BitString) : ℝ) +
          cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) x b).2
  have hRefinement :
      (advisedPrecisionComplexityNat 2 A x b
        ([] : BitString) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) +
          2 * ((b : ℝ) - (a : ℝ)) +
          cRefine * Lb + cRefine := by
    simpa only [Ga, Lb, oracleComplexity, Nat.cast_ofNat] using
      (hRefine ([] : BitString) x (realDyadicGrid x a) b a
        hab (realDyadicGrid_dist_le x a))
  have hLogCoarse : 4 * La ≤ 4 * Lb :=
    mul_le_mul_of_nonneg_left
      (stullPrecisionLog_mono a b hab) (by norm_num)
  have hRaw :
      pinned28PointK A x b -
        pinned28PointK A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) +
          (8 + cAdvice + cRefine) * Lb +
          (2 * cGrid + cAdvice + cRefine) := by
    dsimp only [pinned28PointK]
    linarith only [hFine, hCoarse, hFineAdvice,
      hRefinement, hLogCoarse]
  have hCoefficient : 8 + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cAdvice, le_abs_self cRefine,
      abs_nonneg cGrid]
  have hConstant :
      2 * cGrid + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cGrid, le_abs_self cAdvice,
      le_abs_self cRefine]
  have hLogCoefficient :
      (8 + cAdvice + cRefine) * Lb ≤ C * Lb :=
    mul_le_mul_of_nonneg_right hCoefficient
      (stullPrecisionLog_nonneg b)
  have hClosing :
      pinned28PointK A x b -
        pinned28PointK A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) + C * Lb + C := by
    linarith only [hRaw, hLogCoefficient, hConstant]
  exact hClosing


/-- Every plane point y and oracle A satisfy the planar profile
refinement rows: the one-step growth and the 2u upper bound on K^A_u(y),
each up to a logarithmic error.
Stull, Lemma 2; Theorem 28, equation (44). -/
theorem pinned28ProfileRows_proved (A : Set ℕ) (y : PlanePoint) :
    Pinned28ProfileRows A y := by
  obtain ⟨c, hc, hgrow⟩ := stullPrecisionGrowth_le A y
  let C := c + pinned28PointK A y 0 + 2
  have hzero : 0 ≤ pinned28PointK A y 0 := by unfold pinned28PointK; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r u hu
  have h₁ := hgrow u (u + 1) (by omega)
  have h₂ := hgrow 0 u (by omega)
  have h₃ := stullPrecisionLog_mono (u + 1) r (by omega)
  have h₄ := stullPrecisionLog_mono u r (by omega)
  have h₃' := mul_le_mul_of_nonneg_left h₃ hc
  have h₄' := mul_le_mul_of_nonneg_left h₄ hc
  have h₅ := stullPrecisionLog_nonneg r
  have hlarge : c + 2 ≤ C := by dsimp [C]; linarith
  have hlargeLog := mul_le_mul_of_nonneg_right
    (show c ≤ C by linarith) h₅
  have hgap : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by push_cast; ring
  rw [hgap] at h₁
  simp only [Nat.cast_zero, sub_zero] at h₂
  unfold pinned28Log
  constructor
  · linarith only [h₁, h₃', hlargeLog, hlarge]
  · have heq : C = c + pinned28PointK A y 0 + 2 := rfl
    linarith only [h₂, h₄', hlargeLog, heq]

end

end Kolmogorov.PointToSet
