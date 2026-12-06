/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Lemma34

/-!
# Fiedler–Stull (2408.00889), exact-slope Lemma 34

A single finite-profile estimate suffices when the direction complexity
bound holds at every precision. The profile target is σ times the terminal
precision; the lower dimension of the pin bounds the profile deficit.
-/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace Computability ENNReal

noncomputable section

private theorem exactSlope_log_one_le (u : ℕ) :
    1 ≤ Real.logb 2 ((u : ℝ) + 2) :=
  finiteConditionedLog_one_le u

private theorem exactSlope_log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.logb 2 a ≤ Real.logb 2 b :=
  Real.logb_le_logb_of_le (by norm_num) ha hab

/-- Fiedler–Stull (2408.00889), Lemma 34: a full-precision direction
bound gives the orthogonal projection information saving at the same slope,
with logarithmic rather than linear error. -/
theorem fiedlerStull2408_projection_exactSlope (A : Set ℕ) (x : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (Cdir : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ (t : ℕ) (v : PlanePoint), N ≤ t → ‖v‖ = 1 →
      (∀ u : ℕ, σ * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          v (dyadicRadius u) : ℝ)) →
      stullProjectionConditionalInformation A x v t ≤
        finiteFibrePointCost A x t - σ * t + B * Real.logb 2 ((t : ℝ) + 2) := by
  obtain ⟨N₀, hN₀⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x hdim
  obtain ⟨Z, hZ, hDef⟩ := fiedlerStull_profile_deficit A x σ hσ
  obtain ⟨P, hP, hPart⟩ := finiteFibre_partition_sum A
  obtain ⟨C, c, hC, hc, hOr⟩ :=
    euclideanPointOracle_le_conditionalPrecision 2 2 (by norm_num) (by norm_num) A x
  let H : ℝ := Cdir + C + c + σ * N₀
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B : ℝ := finiteFibrePointCost A x 1 + (2 + 2 / σ) * H + 2 * Z + 4 * P
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, max N₀ 1, ?_⟩
  intro t v ht hv hRand
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htN : N₀ ≤ t := (le_max_left _ _).trans ht
  let L : ℝ := Real.logb 2 ((t : ℝ) + 2)
  have hL : 1 ≤ L := exactSlope_log_one_le t
  have hL0 : 0 ≤ L := by linarith
  let δ : ℝ := H * L
  have hδ : 0 ≤ δ := mul_nonneg hH hL0
  have hDimAll (k : ℕ) : σ * (k : ℝ) - σ * N₀ ≤ finiteFibrePointCost A x k := by
    by_cases hk : N₀ ≤ k
    · have hh := hN₀ k hk
      change σ * (k : ℝ) ≤ finiteFibrePointCost A x k at hh
      linarith [mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) N₀)]
    · have hk' : (k : ℝ) ≤ N₀ := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hk))
      have hh := mul_le_mul_of_nonneg_left hk' hσ.le
      have hK : 0 ≤ finiteFibrePointCost A x k := by positivity
      linarith
  have hHL : H ≤ δ := by simpa [δ] using le_mul_of_one_le_right hH hL
  have hHn : σ * (N₀ : ℝ) ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) Cdir]
  have hdir (u : ℕ) (hu : u ≤ t - 1) :
      σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A v x u t := by
    have hut : u ≤ t := by omega
    have h := hOr v u t hut
    simp only [euclideanPointOracle] at h
    have hh := hRand u
    have hlog : Real.logb 2 ((u : ℝ) + 2) ≤ L := stullLocal_log_mono u t hut
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) Cdir)
    have hδ' : (Cdir : ℝ) * L + C * L + c ≤ δ := by
      dsimp [δ, H]
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hL),
        mul_nonneg (mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) N₀)) hL0]
    change _ ≤ finiteFibreConditionCost A v x u t + C * L + c at h
    linarith only [h, hh, hmul, hδ']
  have htarget (k : ℕ) (_hk : 1 ≤ k) (hkt : k ≤ t) :
      σ * (t : ℝ) - δ ≤ finiteFibrePointCost A x k + σ * ((t-k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkt]
    linarith only [hDimAll k, hHL, hHn]
  have hpiece := hDef v 1 t (σ * t) δ hv le_rfl ht1 (by positivity) hδ hdir htarget
  have hKt := hN₀ t htN
  change σ * (t : ℝ) ≤ finiteFibrePointCost A x t at hKt
  rw [max_eq_right (sub_nonneg.mpr hKt)] at hpiece
  have hsum := hPart x v t 1 1 (fun i => if i = 0 then 1 else t)
    ht1 (by simp) (by simp) (by
      intro i hi
      have hi0 : i = 0 := by omega
      simpa [hi0] using ht1)
  simp at hsum
  have hU : finiteFibreAllowance t = L + 1 := rfl
  rw [hU] at hpiece hsum
  have hstart := le_mul_of_one_le_right (show 0 ≤ finiteFibrePointCost A x 1 by positivity) hL
  have hZL := mul_le_mul_of_nonneg_left (show L + 1 ≤ 2 * L by linarith) hZ
  have hPL := mul_le_mul_of_nonneg_left (show L + 1 ≤ 2 * L by linarith) hP
  dsimp only [B]
  change _ ≤ _ - _ + _ * L
  dsimp only [δ] at hpiece
  nlinarith only [hsum, hpiece, hstart, hZL, hPL]

/-- Fiedler–Stull (2408.00889), Lemma 34 as printed, in a stronger form:
the pin dimension is strictly above σ, and (C2) and (C3) hold at σ.
The same σ occurs in (C4); no dimension assumption on y is needed. -/
theorem fiedlerStull2408_lemma34_exactSlope (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc3 : PinnedConditionC4 A x y) :
    FiedlerStull2408C4 A σ x y := by
  classical
  -- geometry
  set e : PlanePoint := pinnedRadialDirection x y with he_def
  set v : PlanePoint := planarRotation e with hv_def
  have he : ‖e‖ = 1 := pinnedRadialDirection_unit x y hxy
  have hv : ‖v‖ = 1 := by rw [hv_def, planarRotation_norm]; exact he
  have hnonzero : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hradial : y - x = ‖y - x‖ • e := by
    rw [he_def, pinnedRadialDirection, smul_smul, mul_inv_cancel₀ hnonzero, one_smul]
  have hinner : inner ℝ v (x - y) = 0 := by
    have hve : inner ℝ v e = 0 := by
      rw [hv_def, real_inner_comm]; exact planarRotation_inner_self e
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, inner_neg_right, hradial, real_inner_smul_right, hve]; simp
  have hprojection : projectionScalar v x = projectionScalar v y := by
    unfold projectionScalar
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact hinner
  obtain ⟨H, hH⟩ := exists_nat_gt (max (|y (0 : Fin 2)|) (|y (1 : Fin 2)|))
  have hY : ∀ j : Fin 2, |y j| ≤ (H : ℝ) := by
    intro j
    fin_cases j
    · exact (le_max_left _ _).trans hH.le
    · exact (le_max_right _ _).trans hH.le
  set N : ℕ := 2 * (H + 2) with hNdef
  have : Nonempty (Fin (pinnedLemma31_gridIndexBound N)) :=
    ⟨⟨0, by unfold pinnedLemma31_gridIndexBound; exact Nat.zero_lt_succ _⟩⟩
  -- constants
  obtain ⟨C2, hC2, hc2⟩ := hc2
  obtain ⟨C3, hC3, R3, hc3⟩ := hc3
  obtain ⟨cq, hq⟩ := pinnedQuarterTurn_precision_compare (oracleJoin A (pointOracle x))
  set Cdir : ℕ := ⌈2 * C2 + 3 * (cq : ℝ)⌉₊ with hCdir
  have hdir : ∀ u : ℕ, σ * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x)) v
        (dyadicRadius u) : ℝ) := by
    intro u
    have h1 := hc2 u
    have h2 := (hq e u).2
    have hL := exactSlope_log_one_le u
    have hc : 2 * C2 + 3 * (cq : ℝ) ≤ Cdir := Nat.le_ceil _
    have hcq : (0 : ℝ) ≤ cq := Nat.cast_nonneg _
    rw [← hv_def] at h2
    nlinarith
  obtain ⟨B, hB, Nt, hExact⟩ := fiedlerStull2408_projection_exactSlope A x hσ hdim Cdir
  obtain ⟨Dsym, hDsym, hsym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry A
    (oracleJoin A (pointOracle x)) (oracle_joins A _) x y (oracle_joins_right A _)
  obtain ⟨cMix, hMix⟩ := conditionalPrecisionComplexityNat_le_gridCode_mixed 2 2
    (by decide) (by decide) A
  obtain ⟨cProj, hProj⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨Dm, hDm, hm⟩ := conditionalPrecisionComplexityNat_mixed_grid_lower_general 2 2
    (by decide) (by decide) A
  let f : Fin (pinnedLemma31_gridIndexBound N) → BitString × ℕ → BitString := fun a sr =>
    pinnedLemma31_gridCode N a (rationalEuclideanJoinCode 2 2 sr.1, sr.2)
  have hf : ∀ a, Computable (f a) := fun a =>
    (pinnedLemma31_gridCode_computable N a).comp
      (((rationalEuclideanJoinCode_computable 2 2).comp Computable.fst).pair Computable.snd)
  obtain ⟨cG, hG⟩ := oracle_condition_precision_finite_cost A f hf
  obtain ⟨cE, hE⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv 2 3
    (by decide) (by decide) A
  let Cb : ℝ := 2 * (Dsym + C3 + Dm) + 18 + |cMix| + (cProj : ℝ) +
    |cChain| + |cG| + |cE| + B + σ * Nt
  have hCb0 : 0 ≤ Cb := by dsimp [Cb]; positivity
  refine ⟨Cb, hCb0, R3, ?_⟩
  intro t r hr htr
  set Lr : ℝ := Real.logb 2 ((r : ℝ) + 2) with hLr
  have hLr1 : 1 ≤ Lr := exactSlope_log_one_le r
  have hLr0 : 0 ≤ Lr := by linarith
  have hK0 : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A e y t r : ℝ) := Nat.cast_nonneg _
  have htr' : (t : ℝ) ≤ r := by exact_mod_cast htr
  rcases lt_or_ge t Nt with hsmall | hbig
  · have htN : (t : ℝ) ≤ Nt := by exact_mod_cast hsmall.le
    have h1 := mul_le_mul_of_nonneg_left htN hσ.le
    have h2 : σ * (Nt : ℝ) ≤ Cb := by dsimp [Cb]; linarith [abs_nonneg cMix, abs_nonneg cChain, abs_nonneg cG, abs_nonneg cE, Nat.cast_nonneg (α := ℝ) cProj]
    have h3 := mul_nonneg hCb0 hLr0
    linarith
  · have hthm := hExact t v hbig hv hdir
    -- symmetry and (C3)
    have hs := hsym t r htr
    have h3 := hc3 r hr
    -- coding chain
    let X := rationalEuclideanVectorCode 2 (realDyadicGrid x t)
    let Y := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
    let E := rationalEuclideanVectorCode 2 (realDyadicGrid e t)
    let Q := rationalEuclideanVectorCode 3 (realDyadicGrid (stullProjectionConditionPoint x v) t)
    have hmix := hMix x y t r htr
    have hproj : (oraclePrefixComplexityNat A X Y : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode E X) Y : ℝ) + cProj := by
      have := hProj (pairCode E X) Y
      rw [decodeSecond_pairCode] at this
      exact_mod_cast this
    have hchain := (hChain Y E X).1
    have hEY := hm e y t r htr
    obtain ⟨a, ha⟩ := pinnedLemma31_grid_cover_mixed y e he H hY t r htr
    have hfa : f a (pairCode Y E, t) = Q := by
      simp only [f, Y, E, Q, rationalEuclideanJoinCode_pair]
      rw [ha, stullProjectionConditionPoint, ← hv_def, hprojection]
    have hcost := hG a X (pairCode Y E) t
    rw [hfa] at hcost
    have hQ := (hE x (stullProjectionConditionPoint x v) t).2
    have hlogt : Real.logb 2 ((t : ℝ) + 2) ≤ Lr :=
      exactSlope_log_mono (by positivity) (by linarith)
    have hlogt1 : Real.logb 2 ((t : ℝ) + 1) ≤ Lr :=
      exactSlope_log_mono (by positivity) (by linarith)
    have hstull : stullProjectionConditionalInformation A x v t =
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
          (stullProjectionConditionPoint x v) t t : ℝ) := rfl
    rw [hstull] at hthm
    simp only [finiteFibrePointCost] at hthm
    have hBLog := mul_le_mul_of_nonneg_left hlogt hB
    have hcbL : (Dsym + C3 + Dm + 18 + B) * Lr +
        (Dsym + C3 + Dm + |cMix| + (cProj : ℝ) + |cChain| + |cG| + |cE|) ≤
        Cb * Lr + Cb := by
      have hA : Dsym + C3 + Dm + 18 + B ≤ Cb := by
        dsimp [Cb]
        linarith [abs_nonneg cMix, abs_nonneg cChain, abs_nonneg cG, abs_nonneg cE,
          Nat.cast_nonneg (α := ℝ) cProj, mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) Nt)]
      have hB' : Dsym + C3 + Dm + |cMix| + (cProj : ℝ) + |cChain| + |cG| + |cE| ≤ Cb := by
        dsimp [Cb]; linarith [mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) Nt)]
      exact add_le_add (mul_le_mul_of_nonneg_right hA hLr0) hB'
    linarith [le_abs_self cMix, le_abs_self cChain, le_abs_self cG, le_abs_self cE]

end

end Kolmogorov.PointToSet
