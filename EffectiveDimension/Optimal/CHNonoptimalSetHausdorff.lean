/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hausdorff dimension of Stull's transfinite set

Oracle monotonicity transfers source randomness to the current indexed
oracle. The uniform three-regime estimate then yields the all-scale lower
point dimension. A single oracle at the least stage gives copied-block or
zero-block upper witnesses for every point. The classical Hausdorff
point-to-set principle identifies the set dimension with the prescribed
slope. Interval estimates needed for the subsequent nonoptimality argument
are also recorded with uniform logarithmic deficiencies.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 19 and 20.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

universe u

/-- Prefix randomness relative to a stronger oracle implies prefix
randomness relative to every oracle it computes. Stull, Lemma 19. -/
theorem stullRelativePrefixRandom_of_turingReducible
    (A R : Set ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom R x)
    (hAR : charOracle A ≤ᵀ charOracle R) :
    IsRelativePrefixRandom A x := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A R hAR
  obtain ⟨hxzero, hxone, C, hC, hLower⟩ := hx
  let D : ℝ := C + (c : ℝ)
  have hcReal : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  refine ⟨hxzero, hxone, D, hD, ?_⟩
  intro r
  have hnat := precisionComplexityNat_le_of_oracleNatComplexity_le
    (euclideanPresentation 1) A R c (fun i => hc (natBits i))
    x (dyadicRadius r) (dyadicRadius_pos r)
  have hprecision :
      (precisionComplexityNat (euclideanPresentation 1) R x
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A x
          (dyadicRadius r) : ℝ) + (c : ℝ) := by
    exact_mod_cast hnat
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  dsimp only [D]
  nlinarith only [hLower r, hprecision, hlog, hcReal]

private theorem stullPointOracle_precision_log {d : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hx : charOracle (pointOracle x) ≤ᵀ charOracle A) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation d) A x
        (dyadicRadius r) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := pointOracle_precision_log x
  obtain ⟨e, he⟩ := oracle_monotonicity (pointOracle x) A hx
  refine ⟨c + (e : ℝ), ?_⟩
  intro r
  have hn := precisionComplexityNat_le_of_oracleNatComplexity_le
    (euclideanPresentation d) (pointOracle x) A e
    (fun i => he (natBits i)) x (dyadicRadius r) (dyadicRadius_pos r)
  have hr :
      (precisionComplexityNat (euclideanPresentation d) A x
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) (pointOracle x) x
        (dyadicRadius r) : ℝ) + (e : ℝ) := by
    exact_mod_cast hn
  linarith only [hr, hc r]

private theorem stullLogarithmicRate_tendsto_zero (c : ℝ) :
    Tendsto (fun r : ℕ =>
      (2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ))
        atTop (𝓝 0) := by
  have hsucc : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun x : ℝ =>
      Real.log x / (x + (-1))) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop
        (1 : ℝ) (-1 : ℝ) 1 one_ne_zero)
  have hratio : Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 1) /
          (((r : ℝ) + 1) + (-1))) atTop (𝓝 0) :=
      hbase.comp hsucc
    simpa only [add_neg_cancel_right] using hcomp
  have h := (hratio.const_mul (2 / Real.log 2)).add
    (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro r
  simp only [Real.logb]
  ring

/-- Any oracle computing an exact point oracle makes both static point
dimensions of that point zero. Stull, Lemma 20. -/
theorem stullPointOracle_pointDimensions_zero {d : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hx : charOracle (pointOracle x) ≤ᵀ charOracle A) :
    (staticPointDimensions (euclideanPresentation d) A x).1 = 0 ∧
      (staticPointDimensions (euclideanPresentation d) A x).2 = 0 := by
  obtain ⟨c, hc⟩ := stullPointOracle_precision_log A x hx
  have hnormalized : ∀ᶠ r : ℕ in atTop,
      normalizedPrecisionComplexity (euclideanPresentation d) A x
        (dyadicRadius r) ≤
      ENNReal.ofReal
        ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation d) A x r hr]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hc r) (Nat.cast_nonneg r))
  have ht : Tendsto (fun r : ℕ => ENNReal.ofReal
      ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal
      (stullLogarithmicRate_tendsto_zero c)
  have hu : (staticPointDimensions
      (euclideanPresentation d) A x).2 = 0 := by
    rw [dimension_along_scales_upper
      (euclideanPresentation d) A x dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div]
    exact le_antisymm
      ((limsup_le_limsup hnormalized).trans ht.limsup_eq.le) bot_le
  have hl : (staticPointDimensions
      (euclideanPresentation d) A x).1 ≤
      (staticPointDimensions (euclideanPresentation d) A x).2 := by
    change liminf _ _ ≤ limsup _ _
    exact liminf_le_limsup
  exact ⟨le_antisymm (hl.trans hu.le) bot_le, hu⟩

private theorem stullHausdorffLog_ratio_tendsto :
    Tendsto (fun r : ℕ =>
      Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun x : ℝ =>
      Real.logb 2 x / (x + (-2))) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul] using
      (Real.tendsto_pow_logb_div_mul_add_atTop
        (b := 2) (1 : ℝ) (-2 : ℝ) 1 one_ne_zero)
  have hcomp : Tendsto (fun r : ℕ =>
      Real.logb 2 ((r : ℝ) + 2) /
        (((r : ℝ) + 2) + (-2))) atTop (𝓝 0) :=
    hbase.comp hshift
  simpa only [add_neg_cancel_right] using hcomp

private theorem stullHausdorffError_ratio_tendsto (C : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ))
      atTop (𝓝 0) := by
  have h := (stullHausdorffLog_ratio_tendsto.const_mul C).add
    (tendsto_const_div_atTop_nhds_zero_nat C)
  convert h using 1
  · funext r
    ring
  · simp

private theorem stullHausdorffBlock_interval {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (N r : ℕ) (hNr : stullBlockStart s N ≤ r) :
    ∃ n : ℕ, N ≤ n ∧ stullBlockStart s n ≤ r ∧
      r < stullBlockStart s (n + 1) := by
  classical
  have hex : ∃ m : ℕ, r < stullBlockStart s m := by
    refine ⟨r, ?_⟩
    have h := stullBlockStart_index_le hs hsone r
    omega
  let m : ℕ := Nat.find hex
  have hm : r < stullBlockStart s m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra h
    have hmN : m ≤ N := by omega
    have hmono := (stullBlockStart_strictMono hs hsone).monotone hmN
    omega
  let n : ℕ := m - 1
  have hnm : n + 1 = m := by dsimp only [n]; omega
  have hnlt : n < Nat.find hex := by change n < m; omega
  have hnstart : stullBlockStart s n ≤ r :=
    le_of_not_gt (Nat.find_min hex hnlt)
  refine ⟨n, by omega, hnstart, ?_⟩
  rw [hnm]
  exact hm

/-- The uniform three-regime estimates imply lower point dimension at
least the prescribed slope. Stull, Lemma 19. -/
theorem stullSplicedPoint_pointDimension_lower {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) (a : α)
    (hRandom : IsRelativePrefixRandom A (X a))
    (hCanonical : HasCanonicalBinaryExpansion
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne (binaryReal
          (stullSplicedBits O (stullBlockStart s)
            (stullBlockEnd s) X a)))).1 := by
  obtain ⟨C, _, hLower⟩ :=
    stullSplicedPoint_precision_lower_bounds
      hs hsone O X A a hRandom hCanonical
  apply pinnedDyadicLowerDimension_of_eventual
  intro ε hε
  by_cases hlarge : s ≤ ε
  · refine ⟨0, ?_⟩
    intro r _
    exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hlarge) (Nat.cast_nonneg r)).trans
      (Nat.cast_nonneg _)
  · have hsmall : ε < s := lt_of_not_ge hlarge
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have ht : 0 ≤ s - δ := by dsimp only [δ]; linarith
    have htone : s - δ ≤ 1 := by linarith only [hsone, hδ]
    have hRatioEvent : ∀ᶠ n : ℕ in atTop,
        s - δ < (stullBlockStart s n : ℝ) /
          (stullBlockEnd s n : ℝ) :=
      (tendsto_order.1 (stullBlock_ratio_tendsto hs hsone)).1
        (s - δ) (by linarith only [hδ])
    have hPreviousEvent : ∀ᶠ n : ℕ in atTop,
        (stullPreviousBlockEnd s n : ℝ) /
          (stullBlockStart s n : ℝ) < δ :=
      (tendsto_order.1
        (stullPreviousBlockEnd_ratio_tendsto hs hsone)).2 δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hRatioEvent.and hPreviousEvent)
    have hErrorEvent : ∀ᶠ r : ℕ in atTop,
        (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < δ :=
      (tendsto_order.1 (stullHausdorffError_ratio_tendsto C)).2 δ hδ
    obtain ⟨M, hM⟩ := eventually_atTop.1 hErrorEvent
    refine ⟨max (stullBlockStart s N) M, ?_⟩
    intro r hr
    have hNr : stullBlockStart s N ≤ r :=
      (le_max_left _ _).trans hr
    have hMr : M ≤ r := (le_max_right _ _).trans hr
    obtain ⟨n, hNn, hnr, hrnext⟩ :=
      stullHausdorffBlock_interval hs hsone N r hNr
    have hindex := stullBlockStart_index_le hs hsone n
    have hab := stullBlockStart_le_end hs hsone n
    have hrone : 1 ≤ r := by omega
    have haPos : (0 : ℝ) < (stullBlockStart s n : ℝ) := by
      exact_mod_cast (stullBlockStart_pos hs hsone n)
    have hbPos : (0 : ℝ) < (stullBlockEnd s n : ℝ) := by
      exact_mod_cast (stullBlockEnd_pos hs hsone n)
    have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hAr : (stullBlockStart s n : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hnr
    have hratioN := (hN n hNn).1
    have hpreviousN := (hN n hNn).2
    have hRatioScaled :
        (s - δ) * (stullBlockEnd s n : ℝ) ≤
          (stullBlockStart s n : ℝ) :=
      (le_div_iff₀ hbPos).1 hratioN.le
    have hPreviousScaled :
        (stullPreviousBlockEnd s n : ℝ) ≤
          δ * (stullBlockStart s n : ℝ) :=
      (div_le_iff₀ haPos).1 hpreviousN.le
    have hPreviousR : (stullPreviousBlockEnd s n : ℝ) ≤
        δ * (r : ℝ) :=
      hPreviousScaled.trans (mul_le_mul_of_nonneg_left hAr hδ.le)
    have hError : C * Real.logb 2 ((r : ℝ) + 2) + C ≤
        δ * (r : ℝ) := (div_le_iff₀ hrPos).1 (hM r hMr).le
    by_cases hrb : r ≤ stullBlockEnd s n
    · have hrbReal : (r : ℝ) ≤ (stullBlockEnd s n : ℝ) := by
        exact_mod_cast hrb
      have hMain : (s - δ) * (r : ℝ) ≤
          (stullBlockStart s n : ℝ) :=
        (mul_le_mul_of_nonneg_left hrbReal ht).trans hRatioScaled
      have hCost := (hLower n r hrone).2.1 hnr hrb
      dsimp only [δ] at hMain hPreviousR hError
      nlinarith only [hCost, hMain, hPreviousR, hError]
    · have hbr : stullBlockEnd s n ≤ r := by omega
      have hbrReal : (stullBlockEnd s n : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hbr
      have hTail : (s - δ) *
          ((r : ℝ) - (stullBlockEnd s n : ℝ)) ≤
          (r : ℝ) - (stullBlockEnd s n : ℝ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right htone (sub_nonneg.mpr hbrReal)
      have hMain : (s - δ) * (r : ℝ) ≤
          (r : ℝ) - ((stullBlockEnd s n : ℝ) -
            (stullBlockStart s n : ℝ)) := by
        nlinarith only [hRatioScaled, hTail]
      have hCost := (hLower n r hrone).2.2 hbr hrnext.le
      rw [Nat.cast_sub hab] at hCost
      dsimp only [δ] at hMain hPreviousR hError
      nlinarith only [hCost, hMain, hPreviousR, hError]

/-- The construction source at a stage is random relative to that
stage's candidate oracle. Stull, Lemma 19. -/
theorem stullConstructionSource_random_current
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    IsRelativePrefixRandom A (stullConstructionSource O A) :=
  stullRelativePrefixRandom_of_turingReducible A
    (stullRandomnessOracle O (fun B => B)
      (stullConstructionSource O) A)
    (stullConstructionSource O A)
    (stullConstructionSource_random O A)
    (stullRandomnessOracle_computes_current O
      (fun B : Set ℕ => B) (stullConstructionSource O) A)

/-- Every constructed point has relative lower point dimension at least
the prescribed slope at its own indexed oracle. Stull, Lemma 19. -/
theorem stullConstructionPoint_dimension_lower {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) A
        (stullConstructionPoint s O A)).1 := by
  simpa only [stullConstructionPoint, stullConstructionReal,
    stullConstructionStream] using
    stullSplicedPoint_pointDimension_lower hs hsone O
      (stullConstructionSource O) A A
      (stullConstructionSource_random_current O A)
      (stullConstructionStream_canonical hs hsone O A)

/-- The real and one-coordinate dimensions of a named construction point
agree. Stull, Lemma 19. -/
theorem stullConstructionReal_dimensions (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (A B : Set ℕ) :
    staticPointDimensions realPresentation A (stullConstructionReal s O B) =
      staticPointDimensions (euclideanPresentation 1) A
        (stullConstructionPoint s O B) := by
  rw [stullConstructionPoint]
  exact (staticPointDimensions_real_euclideanOne A
    (stullConstructionReal s O B)).symm

/-- The auxiliary oracle makes every strictly earlier construction point
have both point dimensions zero. Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_prior_dimension_zero
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ))
    (C A B : Set ℕ) (hBA : O.r B A) :
    (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin C (stullConstructionAuxiliaryOracle s O A))
      (stullConstructionPoint s O B)).1 = 0 := by
  exact (stullPointOracle_pointDimensions_zero _ _
    ((stullConstructionAuxiliaryOracle_computes_priorPoint
      s O A B hBA).trans
      (oracle_joins_right C
        (stullConstructionAuxiliaryOracle s O A)))).1

/-- The auxiliary oracle makes the current splice have lower point
dimension zero along the fresh intervals ending at block starts.
Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_current_dimension_zero
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ))
    (C A : Set ℕ) :
    (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin C (stullConstructionAuxiliaryOracle s O A))
      (stullConstructionPoint s O A)).1 = 0 := by
  have hle := stullCopiedBlock_pointDimension_upper
    (oracleJoin C (stullConstructionAuxiliaryOracle s O A))
    (signedBinaryBit (stullConstructionSource O A 0))
    (stullConstructionAuxiliaryOracle_sourcePrefix_computable_join
      s O C A)
    (stullConstructionStream s O A)
    (stullConstructionStream_canonical hs hsone O A)
    (stullPreviousBlockEnd s) (stullBlockStart s) 0
    (stullBlockStart_tendsto_atTop hs hsone)
    (stullPreviousBlockEnd_ratio_tendsto hs hsone)
    (stullPreviousBlockEnd_le_start hs hsone)
    (fun n i hprev hstart =>
      stullSplicedBits_fresh_before_block hs hsone O
        (stullConstructionSource O) A n i hprev hstart)
  have hz : (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin C (stullConstructionAuxiliaryOracle s O A))
      (stullConstructionPoint s O A)).1 ≤ 0 := by
    simpa only [stullConstructionPoint, stullConstructionReal,
      ENNReal.ofReal_zero] using hle
  exact le_antisymm hz bot_le

/-- One oracle bounds the lower point dimensions of all construction
points by the prescribed slope. Stull, Lemma 19, upper bound. -/
theorem exists_stullConstruction_dimension_upper_oracle {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    ∃ B : Set ℕ, ∀ A : Set ℕ,
      (staticPointDimensions (euclideanPresentation 1) B
        (stullConstructionPoint s O A)).1 ≤ ENNReal.ofReal s := by
  obtain ⟨m, hm⟩ := exists_stullInitialStage O
  refine ⟨stullConstructionAuxiliaryOracle s O m, ?_⟩
  intro A
  let : IsWellOrder (Set ℕ) O.r := O.isWellOrder
  let : LinearOrder (Set ℕ) := IsWellOrder.linearOrder O.r
  rcases lt_trichotomy m A with hma | hma | ham
  · let b : {B : Set ℕ // O.r B A} := ⟨m, hma⟩
    exact stullCopiedBlock_pointDimension_upper
      (stullConstructionAuxiliaryOracle s O m)
      (signedBinaryBit (stullConstructionSource O m 0))
      (stullConstructionAuxiliaryOracle_sourcePrefix_computable s O m)
      (stullConstructionStream s O A)
      (stullConstructionStream_canonical hs hsone O A)
      (stullAssignedBlockStart s O A b)
      (stullAssignedBlockEnd s O A b) s
      (stullAssignedBlockEnd_tendsto hs hsone O A b)
      (stullAssignedBlock_ratio_tendsto hs hsone O A b)
      (fun n => stullBlockStart_le_end hs hsone
        (stullAssignedBlockIndex O A b n))
      (fun n i hleft hright =>
        stullAssignedBlock_copy hs hsone O
          (stullConstructionSource O) A b n i hleft hright)
  · subst A
    exact stullZeroBlock_pointDimension_upper
      (stullConstructionAuxiliaryOracle s O m)
      (stullConstructionStream s O m)
      (stullConstructionStream_canonical hs hsone O m)
      (stullBlockStart s) (stullBlockEnd s) s
      (stullBlockEnd_tendsto_atTop hs hsone)
      (stullBlock_ratio_tendsto hs hsone)
      (stullBlockStart_le_end hs hsone)
      (fun n i hleft hright =>
        stullSplicedBits_schedule_initial hs hsone O
          (stullConstructionSource O) m hm n i ⟨hleft, hright⟩)
  · exact False.elim (hm ⟨A, ham⟩)

/-- The constructed real set has Hausdorff dimension at least the
prescribed slope. Stull, Lemma 19. -/
theorem stullSet_hausdorff_lower {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    ENNReal.ofReal s ≤ _root_.dimH (stullSet s O stullRelativeChoices) := by
  rw [classicalPointToSet realPresentation]
  apply le_iInf
  intro A
  apply le_iSup_of_le (stullConstructionReal s O A)
  apply le_iSup_of_le (stullConstructionReal_mem s O A)
  rw [stullConstructionReal_dimensions s O A A]
  exact stullConstructionPoint_dimension_lower hs hsone O A

/-- The constructed real set has Hausdorff dimension at most the
prescribed slope. Stull, Lemma 19. -/
theorem stullSet_hausdorff_upper {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    _root_.dimH (stullSet s O stullRelativeChoices) ≤ ENNReal.ofReal s := by
  obtain ⟨B, hB⟩ := exists_stullConstruction_dimension_upper_oracle
    hs hsone O
  apply (hausdorffLeSupPointDimension realPresentation
    (stullSet s O stullRelativeChoices) B).trans
  apply iSup₂_le
  intro x hx
  rw [stullSet_eq_range] at hx
  rcases hx with ⟨A, rfl⟩
  rw [stullConstructionReal_dimensions s O B A]
  exact hB A

/-- The Hausdorff dimension of Stull's constructed set is the prescribed
slope. Stull, Lemma 19. -/
theorem stullSet_hausdorffDimension {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    _root_.dimH (stullSet s O stullRelativeChoices) = ENNReal.ofReal s :=
  le_antisymm (stullSet_hausdorff_upper hs hsone O)
    (stullSet_hausdorff_lower hs hsone O)

private theorem stullConditionalOracle_mono
    (A R : Set ℕ) (hAR : charOracle A ≤ᵀ charOracle R) :
    ∃ c : ℕ, ∀ u v : BitString,
      oraclePrefixComplexityNat R u v ≤
        oraclePrefixComplexityNat A u v + c := by
  have hA := exists_optimalOraclePrefix_spec A
  have hR := exists_optimalOraclePrefix_spec R
  have hdec : IsDecompressorIn (charOracle R)
      (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAR
  obtain ⟨c, hc⟩ := hR.2.2 (optimalOraclePrefix A) hdec hA.2.1
  refine ⟨c, ?_⟩
  intro u v
  apply ENat.natCast_le_natCast.mp
  simp only [Nat.cast_add, oraclePrefixComplexity_coe]
  exact hc u v

/-- A stronger oracle can supply a conditional word at its own
conditional description cost. Stull, Lemma 20. -/
theorem stullConditionalOracle_cost
    (A R : Set ℕ) (hAR : charOracle A ≤ᵀ charOracle R) :
    ∃ c : ℕ, ∀ u v : BitString,
      oracleComplexity R u ≤ oraclePrefixComplexityNat A u v +
        oracleComplexity R v + c := by
  obtain ⟨cmono, hmono⟩ := stullConditionalOracle_mono A R hAR
  obtain ⟨cremove, hremove⟩ := oracle_conditional_remove_short_info R
  obtain ⟨cmap, hmap⟩ :=
    oracle_condition_map_le R decodeSecond decodeSecond_computable
  refine ⟨cmono + cremove + cmap, ?_⟩
  intro u v
  have hm := hmono u v
  have hr := hremove u [] v
  have hp : oraclePrefixComplexityNat R u (pairCode [] v) ≤
      oraclePrefixComplexityNat R u v + cmap := by
    simpa only [decodeSecond_pairCode] using hmap u (pairCode [] v)
  change oraclePrefixComplexityNat R u [] ≤
    oraclePrefixComplexityNat A u v + oracleComplexity R v +
      (cmono + cremove + cmap)
  omega

private def stullAppendWords (xs : List BitString) : BitString :=
  xs.getD 0 [] ++ xs.getD 1 []

private theorem stullAppendWords_computable :
    Computable stullAppendWords := by
  have hleft := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 0)).to_comp
  have hright := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 1)).to_comp
  have h := Primrec.list_append.to_comp.comp hleft hright
  exact h.of_eq fun _ => rfl

/-- Every interval of a relatively random source has complexity at least
its length up to one uniform logarithmic deficiency. Stull, Lemma 20. -/
theorem stullRelativeRandom_interval_lower
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, a ≤ b →
      (b : ℝ) - (a : ℝ) - C * Real.logb 2 ((b : ℝ) + 2) - C ≤
        (oracleComplexity A
          ((binaryPrefix (signedBinaryBit (x 0)) b).drop a) : ℝ) := by
  obtain ⟨crandom, hcrandom, hrandom⟩ :=
    stullRelativeRandom_binaryPrefix_lower A x hx
  obtain ⟨cliteral, hliteral⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cappend, happend⟩ := oracle_tuple_bounds_composition A 2
    (fun xs => Part.some (stullAppendWords xs))
    stullAppendWords_computable.partrecIn
  let C : ℝ := crandom + |cliteral| + (cappend : ℝ) + 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b hab
  have htake : (binaryPrefix (signedBinaryBit (x 0)) b).take a =
      binaryPrefix (signedBinaryBit (x 0)) a := by
    unfold binaryPrefix
    rw [← List.map_take, List.take_range, Nat.min_eq_left hab]
  have heq : stullAppendWords
      [binaryPrefix (signedBinaryBit (x 0)) a,
        (binaryPrefix (signedBinaryBit (x 0)) b).drop a] =
      binaryPrefix (signedBinaryBit (x 0)) b := by
    change binaryPrefix (signedBinaryBit (x 0)) a ++
      (binaryPrefix (signedBinaryBit (x 0)) b).drop a = _
    rw [← htake, List.take_append_drop]
  have hrun : binaryPrefix (signedBinaryBit (x 0)) b ∈
      Part.some (stullAppendWords
        [binaryPrefix (signedBinaryBit (x 0)) a,
          (binaryPrefix (signedBinaryBit (x 0)) b).drop a]) := by
    rw [heq]
    exact Part.mem_some _
  have hn := happend
    [binaryPrefix (signedBinaryBit (x 0)) a,
      (binaryPrefix (signedBinaryBit (x 0)) b).drop a]
    (binaryPrefix (signedBinaryBit (x 0)) b) (by simp) hrun
  have hreal :
      (oracleComplexity A (binaryPrefix (signedBinaryBit (x 0)) b) : ℝ) ≤
        (oracleComplexity A (binaryPrefix (signedBinaryBit (x 0)) a) : ℝ) +
          (oracleComplexity A
            ((binaryPrefix (signedBinaryBit (x 0)) b).drop a) : ℝ) +
          (cappend : ℝ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at hn
    exact_mod_cast hn
  have hhead := hliteral (binaryPrefix (signedBinaryBit (x 0)) a)
  rw [binaryPrefix_length] at hhead
  have hlog : Real.logb 2 ((a : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show a + 1 ≤ b + 2 by omega)
  have hL : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hcoeff : crandom + 2 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cliteral,
      Nat.cast_nonneg (α := ℝ) cappend]
  have hconst : crandom + cliteral + (cappend : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cliteral]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hL
  linarith only [hrandom b, hreal, hhead, hlog, hscale, hconst]

private def stullComputableInterval (f : ℕ → BitString)
    (xs : List BitString) : BitString :=
  (f (decodeBits (xs.getD 1 []))).drop (decodeBits (xs.getD 0 []))

private theorem stullComputableInterval_computable
    (R : Set ℕ) (f : ℕ → BitString)
    (hf : ComputableIn {charOracle R} f) :
    ComputableIn {charOracle R} (stullComputableInterval f) := by
  have hleft := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 0)).to_comp)
  have hright := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 1)).to_comp)
  have hvalue := hf.comp hright.computableIn
  have hdrop : Computable
      (fun q : ℕ × BitString => q.2.drop q.1) := by
    have h := Primrec.list_drop.to_comp.comp
      (Computable.fst : Computable (@Prod.fst ℕ BitString))
      (Computable.snd : Computable (@Prod.snd ℕ BitString))
    exact h.of_eq fun _ => rfl
  have h := hdrop.computableIn.comp (hleft.computableIn.pair hvalue)
  exact h.of_eq fun _ => rfl

/-- Intervals in an oracle-computable prefix sequence have uniform
logarithmic description cost. Stull, Lemma 20. -/
theorem stullComputablePrefix_interval_upper
    (R : Set ℕ) (f : ℕ → BitString)
    (hf : ComputableIn {charOracle R} f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, a ≤ b →
      (oracleComplexity R ((f b).drop a) : ℝ) ≤
        4 * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨ccompose, hcompose⟩ := oracle_tuple_bounds_composition R 2
    (fun xs => Part.some (stullComputableInterval f xs))
    (stullComputableInterval_computable R f hf).partrecIn
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound R
  refine ⟨2 * |clog| + (ccompose : ℝ), by positivity, ?_⟩
  intro a b hab
  have heq : stullComputableInterval f [natBits a, natBits b] =
      (f b).drop a := by
    simp [stullComputableInterval, natBits, decodeBits_natBits]
  have hrun : (f b).drop a ∈
      Part.some (stullComputableInterval f [natBits a, natBits b]) := by
    rw [heq]
    exact Part.mem_some _
  have hn := hcompose [natBits a, natBits b] ((f b).drop a)
    (by simp) hrun
  have hnNat :
      oracleComplexity R ((f b).drop a) ≤
        oracleComplexity R (natBits a) +
          oracleComplexity R (natBits b) + ccompose := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] using hn
  have hr : (oracleComplexity R ((f b).drop a) : ℝ) ≤
      (oracleNatComplexity R a : ℝ) +
        (oracleNatComplexity R b : ℝ) + (ccompose : ℝ) := by
    dsimp only [oracleNatComplexity]
    exact_mod_cast hnNat
  have ha := hlog a
  have hb := hlog b
  have hla : Real.logb 2 ((a : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show a + 1 ≤ b + 2 by omega)
  have hlb : Real.logb 2 ((b : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hlaScaled :
      2 * Real.logb 2 ((a : ℝ) + 1) ≤
        2 * Real.logb 2 ((b : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hla (by norm_num)
  have hlbScaled :
      2 * Real.logb 2 ((b : ℝ) + 1) ≤
        2 * Real.logb 2 ((b : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlb (by norm_num)
  have hclogBound : 2 * clog ≤ 2 * |clog| :=
    mul_le_mul_of_nonneg_left (le_abs_self clog) (by norm_num)
  linarith only [hr, ha, hb, hlaScaled, hlbScaled, hclogBound]

private theorem stullLog_nat_add_one (n : ℕ) :
    Real.logb 2 ((n : ℝ) + 1) ≤ (n : ℝ) := by
  have hpow : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        simp only [pow_succ]
        omega
  have hreal : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow
  calc
    Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal
    _ = (n : ℝ) := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring

/-- The logarithm of a finite word's oracle complexity is bounded by
the logarithm of any upper bound on its length. Stull, Lemma 20. -/
theorem stullWordComplexity_log_bound (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : BitString) (b : ℕ), w.length ≤ b →
      Real.logb 2 ((oracleComplexity A w : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cliteral, hliteral⟩ := oracleComplexity_le_length_add_log A
  let M : ℝ := |cliteral| + 4
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨|Real.logb 2 M|, abs_nonneg _, ?_⟩
  intro w b hwb
  have hlit := hliteral w
  have hlog := stullLog_nat_add_one w.length
  have hlen : (w.length : ℝ) ≤ (b : ℝ) := by exact_mod_cast hwb
  have hlinear : (oracleComplexity A w : ℝ) ≤
      3 * (b : ℝ) + cliteral := by linarith only [hlit, hlog, hlen]
  have hprod : (oracleComplexity A w : ℝ) + 1 ≤
      M * ((b : ℝ) + 2) := by
    dsimp only [M]
    have hnonneg := mul_nonneg (abs_nonneg cliteral)
      (Nat.cast_nonneg (α := ℝ) b)
    nlinarith only [hlinear, hnonneg, abs_nonneg cliteral,
      le_abs_self cliteral, Nat.cast_nonneg (α := ℝ) b]
  have hbound := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (oracleComplexity A w : ℝ) + 1) hprod
  rw [Real.logb_mul (ne_of_gt hM) (by positivity)] at hbound
  linarith only [hbound, le_abs_self (Real.logb 2 M)]

end Kolmogorov.PointToSet
