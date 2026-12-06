/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalAppendChain
import EffectiveDimension.Euclidean.ConditionalOutputSensitivity
import EffectiveDimension.Projections.ProjectionConditionReconstruction
import EffectiveDimension.Projections.DirectionInformation
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Optimal.MaskedPointSupply
import EffectiveDimension.Optimal.EpochMaskCount
import EffectiveDimension.Optimal.DilutionScale
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Euclidean.PointChainComparison

/-!
# Fiedler–Stull, Theorem 10 is false as printed

Fiedler–Stull (arXiv:2411.16001v2), §3, Theorem 10 bounds K^A_r(x | p_e x, e) by
max{K^A_r(x) − r, (K^A_r(x) − t)/2, 0} + 10Cεr under t ≥ r/C and
K^A_{s,r}(e | x) ≥ s − εr for s ≤ t, with no hypothesis on x. We refute it with A = ∅,
C = 1, ε = 1/100, t = r = 2T, where x has complexity profile 2·M(s) for the epoch mask
M of rates 0 and 1, and T is the start of an odd epoch: then the projection loses T bits,
while the printed bound is 0.2T + o(T).
-/

namespace Kolmogorov.PointToSet

open Filter

/-- The printed statement of Fiedler–Stull, Theorem 10. -/
def FiedlerStullTheoremTenPrinted : Prop :=
  ∀ (A : Set ℕ) (x e : PlanePoint), ‖e‖ = 1 → ∀ ε C : ℝ, 0 < ε → 1 ≤ C →
    ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t ≤ r → (r : ℝ) / C ≤ t →
      (∀ s : ℕ, s ≤ t → (s : ℝ) - ε * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x s r : ℝ)) →
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
          (euclideanAppend (euclideanOne (projectionScalar e x)) e) r r : ℝ) ≤
        max (max ((precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) - r)
          (((precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) - t) / 2)) 0
          + 10 * C * ε * r

private theorem fsTen_logb_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Real.logb 2 (r + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith)

private theorem fsTen_logb_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.logb 2 (a + 2) ≤ Real.logb 2 (b + 2) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- The projection given the direction at precision 2T costs at most the point at
precision T plus T bits. -/
theorem fsTen_projection_upper (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x e : PlanePoint) (T : ℕ), 3 ≤ T → ‖x‖ ≤ 2 → ‖e‖ ≤ 1 →
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
          (euclideanOne (projectionScalar e x)) e (T + T) (T + T) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius T) : ℝ) + T +
          C * Real.logb 2 (((T + T : ℕ) : ℝ) + 2) + C := by
  obtain ⟨C1, hC1, hOS1⟩ := conditionalPrecisionComplexityNat_output_sensitivity 1 2
    (by decide) (by decide) A
  obtain ⟨C4, hC4, hOS4⟩ := conditionalPrecisionComplexityNat_output_sensitivity 1 4
    (by decide) (by decide) A
  obtain ⟨Cc, hCc, hChain⟩ := conditionalPrecisionComplexityNat_append_chain A 1 2 2
    (by decide) (by decide) (by decide)
  obtain ⟨cU, hU⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat 2 2
    (by decide) (by decide) A
  obtain ⟨Cr, hCr, hRec⟩ := projectionScalar_conditional_reconstruction A
  refine ⟨C1 + C4 + Cc + Cr + cU + 3, by positivity, ?_⟩
  intro x e T hT hx he
  set L := Real.logb 2 (((T + T : ℕ) : ℝ) + 2)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hLT : Real.logb 2 ((T : ℝ) + 2) ≤ L := fsTen_logb_mono hT0 (by push_cast; linarith)
  have hLT3 : Real.logb 2 (((T - 3 : ℕ) : ℝ) + 2) ≤ L :=
    fsTen_logb_mono (Nat.cast_nonneg _) (by push_cast [Nat.cast_sub hT]; linarith)
  have hLT3' : Real.logb 2 (((T - 3 : ℕ) : ℝ) + 3 + 2) ≤ L :=
    fsTen_logb_mono (by positivity) (by push_cast [Nat.cast_sub hT]; linarith)
  have hL0 : 0 ≤ Real.logb 2 (((T - 3 : ℕ) : ℝ) + 2) := fsTen_logb_nonneg _ (Nat.cast_nonneg _)
  have hL0' : 0 ≤ Real.logb 2 ((T : ℝ) + 2) := fsTen_logb_nonneg _ hT0
  have hL0'' : 0 ≤ Real.logb 2 (((T - 3 : ℕ) : ℝ) + 3 + 2) :=
    fsTen_logb_nonneg _ (by positivity)
  -- output sensitivity from T to T + T
  have h1 := hOS1 (euclideanOne (projectionScalar e x)) e T (T + T) T
  have hL1 : Real.logb 2 ((T : ℝ) + (T : ℕ) + 2) = L := by simp only [L, Nat.cast_add]
  rw [hL1, Nat.cast_one, one_mul] at h1
  -- condition precision T + T is finer than T
  have h2 : (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A (euclideanOne (projectionScalar e x)) e T (T + T) : ℝ) ≤
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A (euclideanOne (projectionScalar e x)) e T T := by
    exact_mod_cast conditionalPrecisionComplexityNat_condition_antitone_general 1 2
      (by decide) (by decide) A (euclideanOne (projectionScalar e x)) e T T (T + T) (by omega)
  -- chain through the point
  have h3 := hChain (euclideanOne (projectionScalar e x)) e x T
  have h4 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x e T T : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius T) : ℝ) + cU := by
    exact_mod_cast hU x e T
  -- projection given point and direction
  have h5 := hOS4 (euclideanOne (projectionScalar e x)) (euclideanAppend x e) (T - 3) T 3
  have hT3 : T - 3 + 3 = T := by omega
  rw [hT3] at h5
  have h6 := hRec x e (T - 3) hx he
  rw [hT3] at h6
  have hS1 := mul_le_mul_of_nonneg_left hLT hCc
  have hS4 := mul_le_mul_of_nonneg_left hLT3' hC4
  have hSr := mul_le_mul_of_nonneg_left hLT3 hCr
  push_cast at h5 ⊢
  rw [one_mul] at h5
  change (conditionalPrecisionComplexityNat 1 (2 + 2) _ _ A (euclideanOne (projectionScalar e x)) (euclideanAppend x e) T T : ℝ) ≤ _
    at h5
  have t1 : (conditionalPrecisionComplexityNat 1 (2 + 2) (by decide) (by decide) A
      (euclideanOne (projectionScalar e x)) (euclideanAppend x e) T T : ℝ) ≤ 3 + C4 * L + C4 + Cr * L + Cr := by
    linarith only [h5, h6, hS4, hSr]
  have t2 : (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
      (euclideanOne (projectionScalar e x)) e (T + T) (T + T) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x e T T : ℝ) +
      (conditionalPrecisionComplexityNat 1 (2 + 2) (by decide) (by decide) A
        (euclideanOne (projectionScalar e x)) (euclideanAppend x e) T T : ℝ) +
      Cc * Real.logb 2 ((T : ℝ) + 2) + Cc + T + C1 * L + C1 := by
    linarith only [h1, h2, h3]
  have hLnn : 0 ≤ L := hL0'.trans hLT
  have hring : (C1 + C4 + Cc + Cr + (cU : ℝ) + 3) * L =
      C1 * L + C4 * L + Cc * L + Cr * L + (cU : ℝ) * L + 3 * L := by ring
  have hcUL := mul_nonneg (Nat.cast_nonneg (α := ℝ) cU) hLnn
  linarith only [t1, t2, h4, hS1, hC1, hC4, hCc, hCr, Nat.cast_nonneg (α := ℝ) cU, hring, hcUL,
    hLnn]

/-- Mask counts at the start T of an odd epoch of the mask with rates 0 and 1: the count
at T is at most the start of the previous (rate 0) epoch, and the count grows by T on [T, 2T]. -/
theorem fsTen_mask_counts :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, 2 ≤ epochStart (2 * i + 1) →
      (maskOnCount (epochMask 0 1) (epochStart (2 * i + 1)) : ℝ) ≤ epochStart (2 * i) ∧
      (maskOnCount (epochMask 0 1) (epochStart (2 * i + 1)) : ℝ) + epochStart (2 * i + 1) -
          C * Real.logb 2 (((epochStart (2 * i + 1) + epochStart (2 * i + 1) : ℕ) : ℝ) + 2) - C ≤
        maskOnCount (epochMask 0 1) (epochStart (2 * i + 1) + epochStart (2 * i + 1)) ∧
      (maskOnCount (epochMask 0 1) (epochStart (2 * i + 1) + epochStart (2 * i + 1)) : ℝ) ≤
        maskOnCount (epochMask 0 1) (epochStart (2 * i + 1)) + epochStart (2 * i + 1) +
          C * Real.logb 2 ((epochStart (2 * i + 1) : ℝ) + 2) + C := by
  obtain ⟨C, hC, hb⟩ := epochRate_count_bounds 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC, fun i hT => ?_⟩
  set T := epochStart (2 * i + 1)
  set S := epochStart (2 * i)
  have hodd : epochRate 0 1 (2 * i + 1) = 1 := by
    unfold epochRate; split_ifs with h
    · omega
    · rfl
  have heven : epochRate 0 1 (2 * i) = 0 := by
    unfold epochRate; split_ifs with h
    · rfl
    · omega
  have hzero : ∀ n, dilutionCount (epochRate 0 1 (2 * i)) n = 0 := by
    intro n
    have h := (hb (2 * i) n).2
    rw [heven, zero_mul] at h
    rw [heven]
    exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
  have hEven := epochMask_interval 0 1 (2 * i) S T le_rfl (epochStart_mono (by omega)) le_rfl
  rw [hzero, hzero] at hEven
  have hSle : maskOnCount (epochMask 0 1) S ≤ S := maskOnCount_le _ _
  have hTT : T + T ≤ epochStart (2 * i + 1 + 1) := by
    rw [epochStart_succ]; nlinarith
  have hOdd := epochMask_interval 0 1 (2 * i + 1) T (T + T) le_rfl (by omega) hTT
  have hOddR : (maskOnCount (epochMask 0 1) (T + T) : ℝ) +
      dilutionCount (epochRate 0 1 (2 * i + 1)) T =
      maskOnCount (epochMask 0 1) T + dilutionCount (epochRate 0 1 (2 * i + 1)) (T + T) := by
    exact_mod_cast hOdd
  have h1 := hb (2 * i + 1) T
  have h2 := hb (2 * i + 1) (T + T)
  rw [hodd, one_mul] at h1 h2
  rw [hodd] at hOddR
  push_cast at h1 h2 ⊢
  refine ⟨by exact_mod_cast (show maskOnCount (epochMask 0 1) T ≤ S by omega), ?_, ?_⟩
  · linarith only [hOddR, h1.2, h2.1]
  · linarith only [hOddR, h1.1, h2.2]

private theorem fsTen_euclideanOne_norm_sq (x : ℝ) : ‖euclideanOne x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanOne, Real.norm_eq_abs, sq_abs]

/-- A plane point in the unit square whose complexity profile is twice the mask count, up
to logarithmic error: without oracle from above, and relative to the given oracle from below. -/
theorem fsTen_point (B : Set ℕ) :
    ∃ x : PlanePoint, ‖x‖ ≤ 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ) ≤
          2 * (maskOnCount (epochMask 0 1) r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      2 * (maskOnCount (epochMask 0 1) r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) := by
  have hS := maskPointSupply_epochMask 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
  obtain ⟨a, ha0, ha1, Ca, hCa, hA⟩ := hS B
  obtain ⟨b, hb0, hb1, Cb, hCb, hBb⟩ := hS (oracleJoin B (pointOracle (euclideanOne a)))
  obtain ⟨c1, hc1⟩ := euclideanPointChain 1 1 (by decide) (by decide) B
    (euclideanOne b) (euclideanOne a)
  obtain ⟨c0, hc0⟩ := euclideanPointChain 1 1 (by decide) (by decide) ∅
    (euclideanOne b) (euclideanOne a)
  obtain ⟨C2, c2, hC2, hc2, h2⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower 1 1 (by decide) (by decide) B
      (euclideanOne a)
  obtain ⟨cU, hU⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat 1 1
    (by decide) (by decide) ∅
  refine ⟨euclideanAppend (euclideanOne b) (euclideanOne a), ?_,
    Ca + Cb + C2 + c2 + |c1| + |c0| + cU + 18, by positivity, fun r => ?_⟩
  · have hn := euclideanAppend_norm_sq (euclideanOne b) (euclideanOne a)
    rw [fsTen_euclideanOne_norm_sq, fsTen_euclideanOne_norm_sq] at hn
    have hn0 := norm_nonneg (euclideanAppend (euclideanOne b) (euclideanOne a))
    nlinarith
  have hL := fsTen_logb_nonneg (r : ℝ) (Nat.cast_nonneg r)
  set x : PlanePoint := euclideanAppend (euclideanOne b) (euclideanOne a)
  have hAr := hA r
  have hBr := hBb r
  unfold eucPrecision at hAr hBr
  have hlow : (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne a)
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) B
        (euclideanOne b) (euclideanOne a) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + c1 := (hc1 r).2
  have hup : (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅ (euclideanOne a) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) ∅
        (euclideanOne b) (euclideanOne a) r r : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + c0 :=
    (hc0 r).1
  have hpo := h2 (euclideanOne b) r
  have hu : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) ∅
      (euclideanOne b) (euclideanOne a) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅ (euclideanOne b) (dyadicRadius r) : ℝ)
        + cU := by exact_mod_cast hU _ _ r
  have hcU := Nat.cast_nonneg (α := ℝ) cU
  set L := Real.logb 2 ((r : ℝ) + 2)
  have n1 := mul_nonneg hC2 hL
  have n2 := mul_nonneg hc2 hL
  have n3 := mul_nonneg (abs_nonneg c1) hL
  have n4 := mul_nonneg (abs_nonneg c0) hL
  have n5 := mul_nonneg hcU hL
  have n6 := mul_nonneg hCa hL
  have n7 := mul_nonneg hCb hL
  have hring : (Ca + Cb + C2 + c2 + |c1| + |c0| + (cU : ℝ) + 18) * L =
      Ca * L + Cb * L + C2 * L + c2 * L + |c1| * L + |c0| * L + (cU : ℝ) * L + 18 * L := by ring
  constructor
  · linarith only [hAr.1, hBr.1, hup, hu, hring, n1, n2, n3, n4, n5, hC2, hc2, le_abs_self c0, hcU,
      abs_nonneg c1, hL]
  · linarith only [hAr.2, hBr.2, hlow, hpo, hring, n1, n3, n4, n5, n2, hc2, hC2, le_abs_self c1, neg_abs_le c1,
      abs_nonneg c0, hcU, hL]

private theorem fsTen_stullProjectionAngle_norm (θ : ℝ) : ‖stullProjectionAngle θ‖ = 1 := by
  have hs : ‖stullProjectionAngle θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs, norm_nonneg (stullProjectionAngle θ)]

private theorem fsTen_retained_empty (s : ℕ) : fiedlerStullRetainedCount ∅ s = s := by
  simp [fiedlerStullRetainedCount, fiedlerStullErasedCount]

/-- **Fiedler–Stull, Theorem 10 is false as printed.** -/
theorem not_fiedlerStullTheoremTenPrinted : ¬ FiedlerStullTheoremTenPrinted := by
  intro H
  obtain ⟨θ, -, hθ⟩ := exists_fiedlerStull_maskedDirection ∅ ∅
  set e := stullProjectionAngle θ
  have he : ‖e‖ = 1 := fsTen_stullProjectionAngle_norm θ
  set B1 : Set ℕ := oracleJoin ∅ (pointOracle e)
  obtain ⟨x, hx, Cx, hCx, hX⟩ := fsTen_point B1
  obtain ⟨Cp, hCp, hP⟩ := fsTen_projection_upper ∅
  obtain ⟨Cc, hCc, hChain⟩ := conditionalPrecisionComplexityNat_append_chain ∅ 2 2 1
    (by decide) (by decide) (by decide)
  obtain ⟨Cl, cl, hCl, hcl, hLow⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower 2 2 (by decide) (by decide) ∅ e
  obtain ⟨D, hD, hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry ∅ B1
    (oracle_joins ∅ _) e x (oracle_joins_right ∅ _)
  obtain ⟨Cm, hCm, hMask⟩ := fsTen_mask_counts
  obtain ⟨N, hN⟩ := H ∅ x e he (1 / 100) 1 (by norm_num) le_rfl
  set K := Cx + Cp + Cc + Cl + cl + D + Cm + 10 with hKdef
  have hK : 10 ≤ K := by
    rw [hKdef]; linarith only [hCx, hCp, hCc, hCl, hcl, hD, hCm]
  obtain ⟨R0, hR0⟩ := eventually_atTop.1
    (dilution_logError_eventually (13 * K) (1 / 1000) (by norm_num))
  set i := N + R0 + 4
  set T := epochStart (2 * i + 1)
  set S := epochStart (2 * i)
  set r := T + T
  have hTS : T = S ^ 2 := epochStart_succ (2 * i)
  have hS8 : 2 * i < S := lt_epochStart (2 * i)
  have hS : (8 : ℝ) ≤ S := by
    have : 8 ≤ S := by omega
    exact_mod_cast this
  have hTN : N ≤ r := by
    have := lt_epochStart (2 * i + 1); omega
  have hTR : R0 ≤ r := by
    have := lt_epochStart (2 * i + 1); omega
  have hT3 : 3 ≤ T := by
    have := lt_epochStart (2 * i + 1); omega
  have hTR' : (T : ℝ) = (S : ℝ) ^ 2 := by exact_mod_cast hTS
  have hr : (r : ℝ) = T + T := by push_cast [r]; ring
  have hErr := hR0 r hTR
  obtain ⟨hM1, hM2, hM3⟩ := hMask i (by omega)
  have hXr := hX r
  have hXT := hX T
  have hp := hP x e T hT3 hx he.le
  have hc := hChain x e (euclideanOne (projectionScalar e x)) r
  have hlo := hLow x r
  set L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := fsTen_logb_nonneg _ (Nat.cast_nonneg _)
  have hLT : Real.logb 2 ((T : ℝ) + 2) ≤ L := fsTen_logb_mono (Nat.cast_nonneg _) (by
    rw [hr]; linarith [Nat.cast_nonneg (α := ℝ) T])
  have hLT0 : 0 ≤ Real.logb 2 ((T : ℝ) + 2) := fsTen_logb_nonneg _ (Nat.cast_nonneg _)
  -- the hypothesis on the direction
  have hDir : ∀ s : ℕ, s ≤ r → (s : ℝ) - 1 / 100 * r ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ e x s r : ℝ) := by
    intro s hs
    have h1 := hSym s r hs
    have h2 := hθ s
    rw [fsTen_retained_empty] at h2
    have h2' : (s : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ e (dyadicRadius s) : ℝ) + 5 := by
      exact_mod_cast h2
    have hm := mul_le_mul_of_nonneg_right
      (show 2 * Cx + D ≤ 13 * K by linarith only [hKdef, hCp, hCc, hCl, hcl, hCm, hCx, hD]) hL
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith only [h1, h2', hXr.1, hXr.2, hm, hErr, hr0, hKdef, hCp, hCc, hCl, hcl, hCm, hCx, hD]
  have hMain := hN r r hTN le_rfl (by rw [div_one]) hDir
  -- lower bound for the left side
  have hLHS : (T : ℝ) - 10 * K * L - 10 * K ≤
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x
        (euclideanAppend (euclideanOne (projectionScalar e x)) e) r r : ℝ) := by
    have hEq : (conditionalPrecisionComplexityNat 2 (1 + 2) (by decide) (by omega) ∅ x
        (euclideanAppend (euclideanOne (projectionScalar e x)) e) r r : ℝ) =
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x
        (euclideanAppend (euclideanOne (projectionScalar e x)) e) r r : ℝ) := rfl
    rw [hEq] at hc
    have hm1' := mul_le_mul_of_nonneg_left hLT hCx
    have hm2 := mul_le_mul_of_nonneg_right
      (show 2 * Cx + Cp + Cc + Cl + 2 * Cm ≤ 10 * K by linarith only [hKdef, hCx, hcl, hD, hCp, hCc, hCl, hCm]) hL
    linarith only [hc, hlo, hp, hXT.1, hXr.2, hM2, hm1', hm2, hKdef, hCx, hCp, hCc, hcl, hCm, hD,
      hCl]
  -- upper bound for the right side
  set Kx := (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ)
  have hKx : Kx - r ≤ 2 * S + 3 * K * L + 3 * K := by
    have hm1 := mul_le_mul_of_nonneg_left hLT hCm
    have hm2 := mul_le_mul_of_nonneg_right
      (show Cx + 2 * Cm ≤ 3 * K by linarith only [hKdef, hCp, hCc, hCl, hcl, hD, hCx, hCm]) hL
    linarith only [hXr.1, hM1, hM3, hm1, hm2, hr, hKdef, hCp, hCc, hCl, hcl, hD, hCx, hCm]
  have hRHS : max (max (Kx - r) ((Kx - r) / 2)) 0 + 10 * 1 * (1 / 100) * r ≤
      2 * S + 3 * K * L + 3 * K + (T : ℝ) / 5 := by
    have h3 : 0 ≤ 2 * (S : ℝ) + 3 * K * L + 3 * K := by
      have := mul_nonneg (show (0 : ℝ) ≤ 3 * K by linarith) hL; positivity
    rw [hr]
    have : max (max (Kx - r) ((Kx - r) / 2)) 0 ≤ 2 * S + 3 * K * L + 3 * K := by
      refine max_le (max_le hKx ?_) h3
      rcases le_total 0 (Kx - r) with h | h <;> linarith only [h, hKx, h3]
    rw [hr] at this
    linarith only [this]
  have hfinal := hMain.trans hRHS
  have hSq : 2 * (S : ℝ) ≤ (T : ℝ) / 2 := by rw [hTR']; nlinarith only [hS]
  have hErr' : 13 * K * L + 13 * K ≤ 1 / 1000 * (T + T) := by rw [← hr]; linarith only [hErr]
  have hTpos : (0 : ℝ) < T := by rw [hTR']; nlinarith only [hS]
  linarith only [hfinal, hLHS, hSq, hErr', hTpos]

end Kolmogorov.PointToSet
