/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStull2408ProjectionPartition
import EffectiveDimension.Projections.FiedlerStull2408ProjectionIntervals
import EffectiveDimension.Projections.FiniteFibreSeparateCentres

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- The direction-information bound survives ceiling rounding of a real
interval, with one extra logarithmic unit (Fiedler–Stull, Proposition 17).
Only monotonicity of the precision information is needed. -/
private theorem rounded_direction_information
    (H : ℕ → ℝ) (hH : Monotone H)
    {σ C a b : ℝ} {i j : ℕ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbj : b ≤ (j : ℝ))
    (hspan : ((j - i : ℕ) : ℝ) < b - a + 1)
    (hDir : ∀ s : ℕ, (s : ℝ) ≤ b - a →
      σ * (s : ℝ) - C * Real.logb 2 (b + 2) ≤ H s) :
    ∀ s : ℕ, s ≤ j - i →
      σ * (s : ℝ) - (C + 1) * Real.logb 2 ((j : ℝ) + 2) ≤ H s := by
  have hlog : Real.logb 2 (b + 2) ≤ Real.logb 2 ((j : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num)
      (by linarith only [hb]) (by linarith only [hbj])
  have hlog1 : 1 ≤ Real.logb 2 ((j : ℝ) + 2) :=
    finiteConditionedLog_one_le j
  have hCLog := mul_le_mul_of_nonneg_left hlog hC
  intro s hs
  have hsR : (s : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hs
  by_cases hsmall : (s : ℝ) ≤ b - a
  · have hbase := hDir s hsmall
    rw [add_mul, one_mul]
    linarith only [hbase, hCLog, hlog1]
  · have hsne : s ≠ 0 := by
      intro hz
      subst s
      exact hsmall (by simpa only [Nat.cast_zero] using sub_nonneg.mpr hab)
    have hspos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hsne
    have hPrev : ((s - 1 : ℕ) : ℝ) ≤ b - a := by
      rw [Nat.cast_sub hspos, Nat.cast_one]
      linarith only [hsR, hspan]
    have hbase := (hDir (s - 1) hPrev).trans (hH (Nat.sub_le s 1))
    have hcomp :
        σ * (s : ℝ) - (C + 1) * Real.logb 2 ((j : ℝ) + 2) ≤
          σ * ((s - 1 : ℕ) : ℝ) - C * Real.logb 2 (b + 2) := by
      rw [Nat.cast_sub hspos, Nat.cast_one, add_mul, one_mul, mul_sub, mul_one]
      have hσlog : σ ≤ Real.logb 2 ((j : ℝ) + 2) := by
        calc
          σ ≤ σ * Real.logb 2 ((j : ℝ) + 2) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog1 hσ.le
          _ ≤ Real.logb 2 ((j : ℝ) + 2) := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hσ1 (zero_le_one.trans hlog1)
      linarith only [hCLog, hσlog]
    exact hcomp.trans hbase

/-- On the rounded interval, the yellow and teal inequalities for the
interpolated profile imply the corresponding self-information inequalities
up to a common logarithmic allowance (Fiedler–Stull, Proposition 17). -/
private theorem rounded_colour_self_costs (A : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      let g := fun s => rinterpolate (pinnedDistancePrecisionProfile A x) s / σ
      (Yellow g a b → ∀ s : ℕ, ⌈a⌉₊ ≤ s → s ≤ ⌈b⌉₊ →
        σ * ((s - ⌈a⌉₊ : ℕ) : ℝ) - E * finiteFibreAllowance ⌈b⌉₊ ≤
          finiteFibreConditionCost A x x s ⌈a⌉₊) ∧
      (Teal g a b → ∀ s : ℕ, ⌈a⌉₊ ≤ s → s ≤ ⌈b⌉₊ →
        finiteFibreConditionCost A x x ⌈b⌉₊ s ≤
          σ * ((⌈b⌉₊ - s : ℕ) : ℝ) + E * finiteFibreAllowance ⌈b⌉₊) := by
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A x
  obtain ⟨L, hCoarse⟩ :=
    precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨U, hU, hSelfChain⟩ := finiteFibre_self_chain_lower A x
  let E : ℝ := P + |L| + σ + U
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  refine ⟨E, hE, ?_⟩
  intro a b ha hab
  let i : ℕ := ⌈a⌉₊
  let j : ℕ := ⌈b⌉₊
  let V : ℝ := finiteFibreAllowance j
  let K : ℕ → ℝ := pinnedDistancePrecisionProfile A x
  let f : ℝ → ℝ := rinterpolate K
  let g : ℝ → ℝ := fun s => f s / σ
  change (Yellow g a b → ∀ s : ℕ, i ≤ s → s ≤ j →
    σ * ((s - i : ℕ) : ℝ) - E * V ≤ finiteFibreConditionCost A x x s i) ∧
    (Teal g a b → ∀ s : ℕ, i ≤ s → s ≤ j →
      finiteFibreConditionCost A x x j s ≤ σ * ((j - s : ℕ) : ℝ) + E * V)
  have hb : 0 ≤ b := ha.trans hab
  have hij : i ≤ j := Nat.ceil_mono hab
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb
  have hVone : 1 ≤ V := by
    change 1 ≤ finiteConditionedLog j + 1
    linarith only [finiteConditionedLog_one_le j]
  have hVnonneg : 0 ≤ V := le_trans (by norm_num) hVone
  have hAllowMono : finiteFibreAllowance i ≤ V :=
    add_le_add (stullLocal_log_mono i j hij) (le_rfl (a := (1 : ℝ)))
  have hRa := (hRound a ha).2
  have hRb := (hRound b hb).2
  change K i - f a ≤ P * finiteFibreAllowance i at hRa
  change K j - f b ≤ P * V at hRb
  have hRa' : K i - f a ≤ P * V :=
    hRa.trans (mul_le_mul_of_nonneg_left hAllowMono hP)
  have hmono := rinterpolate_monotoneOn (pinnedDistancePrecisionProfile_monotone A x)
  have hfmin (s : ℕ) : f (min (s : ℝ) b) ≤ K s := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h := hmono (le_min hs0 hb) hs0 (min_le_left (s : ℝ) b)
    rw [rinterpolate_natCast] at h
    exact h
  have hgEq (z : ℝ) : g z - z = (f z - σ * z) / σ := by
    dsimp only [g]
    apply (eq_div_iff hσ.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hσ.ne']
    ring
  have hYellowBudget : P * V + L + σ ≤ E * V := by
    have hAbsMul : |L| ≤ |L| * V := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hVone (abs_nonneg L)
    have hSigmaMul : σ ≤ σ * V := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hVone hσ.le
    have hUV := mul_nonneg hU hVnonneg
    dsimp only [E]
    nlinarith only [le_abs_self L, hAbsMul, hSigmaMul, hUV]
  have hTealBudget : P * V + U * V ≤ E * V := by
    have hE' : P + U ≤ E := by
      dsimp only [E]
      linarith only [abs_nonneg L, hσ]
    have h := mul_le_mul_of_nonneg_right hE' hVnonneg
    rw [add_mul] at h
    exact h
  have hzmem (s : ℕ) (his : i ≤ s) : min (s : ℝ) b ∈ Icc a b := by
    have hsi : (i : ℝ) ≤ (s : ℝ) := by exact_mod_cast his
    exact ⟨le_min (hai.trans hsi) hab, min_le_right _ _⟩
  constructor
  · intro hY s his hsj
    let z : ℝ := min (s : ℝ) b
    have hsJ : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast hsj
    have hColor := hY (hzmem s his)
    change g a - a ≤ g z - z at hColor
    rw [hgEq a, hgEq z] at hColor
    have hSlope := (div_le_div_iff_of_pos_right hσ).mp hColor
    have hInfo := hCoarse x s i
    change K s ≤ K i + finiteFibreConditionCost A x x s i + L at hInfo
    have hLen : (s : ℝ) - (i : ℝ) ≤ z - a + 1 := by
      rcases le_total (s : ℝ) b with hs | hs
      · dsimp only [z]
        rw [min_eq_left hs]
        linarith only [hai]
      · dsimp only [z]
        rw [min_eq_right hs]
        linarith only [hai, hsJ, hjb]
    have hLen' := mul_le_mul_of_nonneg_left hLen hσ.le
    have hMin : f z ≤ K s := hfmin s
    rw [Nat.cast_sub his]
    nlinarith only [hInfo, hRa', hMin, hSlope, hLen', hYellowBudget]
  · intro hT s his hsj
    let z : ℝ := min (s : ℝ) b
    have hsJ : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast hsj
    have hColor := hT (hzmem s his)
    change g b - b ≤ g z - z at hColor
    rw [hgEq b, hgEq z] at hColor
    have hSlope := (div_le_div_iff_of_pos_right hσ).mp hColor
    have hLen : b - z ≤ (j : ℝ) - (s : ℝ) := by
      rcases le_total (s : ℝ) b with hs | hs
      · dsimp only [z]
        rw [min_eq_left hs]
        linarith only [hbj]
      · dsimp only [z]
        rw [min_eq_right hs]
        linarith only [hsJ]
    have hLen' := mul_le_mul_of_nonneg_left hLen hσ.le
    have hUpper := hSelfChain s j hsj
    change K s + finiteFibreConditionCost A x x j s ≤ K j + U * V at hUpper
    have hMin : f z ≤ K s := hfmin s
    rw [Nat.cast_sub hsj]
    nlinarith only [hUpper, hRb, hMin, hSlope, hLen', hTealBudget]

/-- Proposition 17 of Fiedler–Stull, arXiv:2408.00889v2, for real
intervals and separate-centre finite-fibre complexity at ceiling precisions.
Fix the oracle `A`, point `x`, slope `0 < σ ≤ 1`, logarithmic coefficient
`C ≥ 0`, and tolerance `ε > 0`. There is a threshold `R` depending only
on these data, uniformly over unit directions `e` and real endpoints
`0 < a < b` with `R ≤ b`. Assume that the precision complexity of `e`
relative to `oracleJoin A (pointOracle x)` at every natural precision
`s ≤ b - a` is at least `σ * s - C * Real.logb 2 (b + 2)`.
For the interpolated precision profile of `x` divided by `σ`, a yellow
interval has reconstruction cost at most the minimum of the rounded
self-information cost minus `σ * (b - a)` and the real length `b - a`,
plus `ε * b`. A teal interval has reconstruction cost at most `ε * b`.
Both implications hold independently under the same direction hypothesis
and right-endpoint threshold. -/
theorem fiedlerStull2408_proposition17
    (A : Set ℕ) (x : PlanePoint) {σ C ε : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (a b : ℝ),
      ‖e‖ = 1 → 0 < a → a < b → (R : ℝ) ≤ b →
      (∀ s : ℕ, (s : ℝ) ≤ b-a →
        σ * (s : ℝ) - C * Real.logb 2 (b+2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      let g := fun s => rinterpolate (pinnedDistancePrecisionProfile A x) s / σ
      (Yellow g a b →
        (finiteFibreSeparateComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤
          min (finiteFibreConditionCost A x x ⌈b⌉₊ ⌈a⌉₊ - σ*(b-a)) (b-a)
            + ε*b) ∧
      (Teal g a b →
        (finiteFibreSeparateComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤ ε*b) := by
  obtain ⟨E, -, hSelf⟩ := rounded_colour_self_costs A x σ hσ
  obtain ⟨J, -, hNormal⟩ := fiedlerStull2408_lemma16 A x
  obtain ⟨Q, -, hSeparate⟩ := finiteFibre_separate_le_joint A
  let δ : ℝ := ε * σ / 28
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hCdir : 0 ≤ C + 1 := by linarith only [hC]
  obtain ⟨R14, h14⟩ :=
    fiedlerStull2408_lemma14 A x σ hσ hσ1 (C + 1) δ hCdir hδ
  obtain ⟨R15, h15⟩ :=
    fiedlerStull2408_lemma15 A x σ hσ hσ1 (C + 1) δ hCdir hδ
  obtain ⟨Rself, hSelfLog⟩ :=
    eventually_logarithmic_precision_bound E δ hδ
  obtain ⟨Rlength, hLengthLog⟩ :=
    eventually_logarithmic_precision_bound (J + Q + 1) (ε / 4) (by positivity)
  let Rsmall : ℕ := max 1 ⌈2 / ε⌉₊
  let R : ℕ := max Rsmall (max Rself (max Rlength (max R14 R15)))
  refine ⟨R, ?_⟩
  intro e a b he ha hab hR hDir
  let i : ℕ := ⌈a⌉₊
  let j : ℕ := ⌈b⌉₊
  let V : ℝ := finiteFibreAllowance j
  let g : ℝ → ℝ := fun s => rinterpolate (pinnedDistancePrecisionProfile A x) s / σ
  change (Yellow g a b →
    (finiteFibreSeparateComplexityNat A x e j i : ℝ) ≤
      min (finiteFibreConditionCost A x x j i - σ * (b - a)) (b - a) + ε * b) ∧
    (Teal g a b → (finiteFibreSeparateComplexityNat A x e j i : ℝ) ≤ ε * b)
  have hb : 0 ≤ b := ha.le.trans hab.le
  have hij : i ≤ j := Nat.ceil_mono hab.le
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hia : (i : ℝ) < a + 1 := Nat.ceil_lt_add_one ha.le
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb
  have hDiff : ((j - i : ℕ) : ℝ) < b - a + 1 := by
    rw [Nat.cast_sub hij]
    linarith only [hjb, hai]
  have hDiff' : b - a ≤ ((j - i : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hij]
    linarith only [hia, hbj]
  have hRsmallLe : Rsmall ≤ R := Nat.le_max_left _ _
  have hRsmallb : (Rsmall : ℝ) ≤ b := by
    have h : (Rsmall : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRsmallLe
    exact h.trans hR
  have hOneB : (1 : ℝ) ≤ b := by
    have hn : 1 ≤ Rsmall := Nat.le_max_left _ _
    have hr : (1 : ℝ) ≤ (Rsmall : ℝ) := by exact_mod_cast hn
    exact hr.trans hRsmallb
  have hRatio : 2 / ε ≤ b := by
    have hn : ⌈2 / ε⌉₊ ≤ Rsmall := Nat.le_max_right _ _
    have hr : (⌈2 / ε⌉₊ : ℝ) ≤ (Rsmall : ℝ) := by exact_mod_cast hn
    exact (Nat.le_ceil (2 / ε)).trans (hr.trans hRsmallb)
  have hTwo : (2 : ℝ) ≤ ε * b := by
    simpa only [mul_comm b ε] using (div_le_iff₀ hε).mp hRatio
  have hj2 : (j : ℝ) ≤ 2 * b := by linarith only [hjb, hOneB]
  have hSigmaError : σ ≤ ε * b / 2 := by linarith only [hTwo, hσ1]
  have hQuarter : (ε / 4) * (j : ℝ) ≤ ε * b / 2 := by
    have h := mul_le_mul_of_nonneg_left hj2 hε.le
    linarith only [h]
  have hHalfNonneg : 0 ≤ ε * b / 2 := by positivity
  have hRj : R ≤ j := by
    exact_mod_cast hR.trans hbj
  change max Rsmall (max Rself (max Rlength (max R14 R15))) ≤ j at hRj
  simp only [max_le_iff] at hRj
  obtain ⟨-, hRselfj, hRlengthj, hR14j, hR15j⟩ := hRj
  have hVone : 1 ≤ V := by
    change 1 ≤ finiteConditionedLog j + 1
    linarith only [finiteConditionedLog_one_le j]
  have hSelfBudget : E * V ≤ δ * (j : ℝ) := by
    change E * (Real.logb 2 ((j : ℝ) + 2) + 1) ≤ _
    rw [mul_add, mul_one]
    exact hSelfLog j hRselfj
  have hLengthBudget : (J + Q + 1) * V ≤ (ε / 4) * (j : ℝ) := by
    change (J + Q + 1) * (Real.logb 2 ((j : ℝ) + 2) + 1) ≤ _
    rw [mul_add, mul_one]
    exact hLengthLog j hRlengthj
  let H : ℕ → ℝ := fun s =>
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)
  have hH : Monotone H := by
    intro s t hst
    change (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) e (dyadicRadius t) : ℝ)
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2
      (oracleJoin A (pointOracle x)) e s t hst
  have hDirInteger := rounded_direction_information H hH hσ hσ1 hC
    hab.le hb hbj hDiff hDir
  obtain ⟨hYellow, hTeal⟩ := hSelf a b ha.le hab.le
  have hNormalBound := hNormal e i j he hij
  change (fibreConditionalComplexityNat A x e j i : ℝ) ≤
    ((j - i : ℕ) : ℝ) + J * V at hNormalBound
  have hSeparateBound := hSeparate x e j i
  change (finiteFibreSeparateComplexityNat A x e j i : ℝ) ≤
    (fibreConditionalComplexityNat A x e j i : ℝ) + Q * V at hSeparateBound
  have hLengthA :
      (finiteFibreSeparateComplexityNat A x e j i : ℝ) ≤ b - a + ε * b := by
    nlinarith only [hNormalBound, hSeparateBound, hDiff, hVone,
      hLengthBudget, hQuarter, hHalfNonneg]
  have hDelta : 7 * δ / σ = ε / 4 := by
    apply (div_eq_iff hσ.ne').2
    dsimp only [δ]
    ring
  have hDeltaEq : 7 * δ * (j : ℝ) / σ = (ε / 4) * (j : ℝ) := by
    calc
      7 * δ * (j : ℝ) / σ = (7 * δ / σ) * (j : ℝ) := by ring
      _ = (ε / 4) * (j : ℝ) := by rw [hDelta]
  constructor
  · intro hY
    have hYself (s : ℕ) (his : i ≤ s) (hsj : s ≤ j) :
        σ * ((s - i : ℕ) : ℝ) - δ * (j : ℝ) ≤
          finiteFibreConditionCost A x x s i := by
      have h := hYellow hY s his hsj
      change σ * ((s - i : ℕ) : ℝ) - E * V ≤
        finiteFibreConditionCost A x x s i at h
      linarith only [h, hSelfBudget]
    have hYbound := h14 e i j he hij hR14j hDirInteger hYself
    rw [hDeltaEq] at hYbound
    have hSpan := mul_le_mul_of_nonneg_left hDiff' hσ.le
    have hYestimate :
        (finiteFibreSeparateComplexityNat A x e j i : ℝ) ≤
          finiteFibreConditionCost A x x j i - σ * (b - a) + ε * b := by
      linarith only [hYbound, hSpan, hSigmaError, hQuarter]
    rw [min_def]
    split
    · exact hYestimate
    · exact hLengthA
  · intro hT
    have hTself (s : ℕ) (his : i ≤ s) (hsj : s ≤ j) :
        finiteFibreConditionCost A x x j s ≤
          σ * ((j - s : ℕ) : ℝ) + δ * (j : ℝ) := by
      have h := hTeal hT s his hsj
      change finiteFibreConditionCost A x x j s ≤
        σ * ((j - s : ℕ) : ℝ) + E * V at h
      linarith only [h, hSelfBudget]
    have hTbound := h15 e i j he hij hR15j hDirInteger hTself
    rw [hDeltaEq] at hTbound
    linarith only [hTbound, hQuarter, hHalfNonneg]

end

end Kolmogorov.PointToSet
