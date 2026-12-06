/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.EpochMask
import EffectiveDimension.Optimal.DilutionScale

/-!
# Counting positions of the alternating epoch mask

The number `M r` of mask positions below `r` stays between `α r` and `β r` up
to an error of order `(log r)^2`, equals the copy count of the epoch rate at the
epoch boundaries, and therefore oscillates between the lower rate `α` and the
upper rate `β`.

Reference: D. M. Stull (2022), Lemma 37, construction of points with
prescribed lower and upper dimensions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators
open Filter

/-- The square of the logarithm is eventually below any linear rate.
Stull (2022), Lemma 37. -/
theorem logb_sq_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (Real.logb 2 ((r : ℝ) + 2)) ^ 2 ≤ ε * (r : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < ε * (Real.log 2) ^ 2 / 2 := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hc
  have ht : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hlo, eventually_ge_atTop 2] with r hr hr2
  have hr' : (Real.log ((r : ℝ) + 2)) ^ 2 ≤
      ε * (Real.log 2) ^ 2 / 2 * ((r : ℝ) + 2) := by
    have h := hr
    simp only [Real.norm_eq_abs, id] at h
    rwa [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity)] at h
  have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  rw [Real.logb, div_pow, div_le_iff₀ (by positivity)]
  nlinarith only [hr', hr2', hl2, hε, sq_nonneg (Real.log 2)]

/-- A multiple of the squared logarithm is eventually below any linear rate.
Stull (2022), Lemma 37. -/
theorem logb_sq_error_eventually (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      C * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 ≤ ε * (r : ℝ) := by
  have hC : 0 ≤ |C| := abs_nonneg C
  have h1 := logb_sq_eventually (ε / (2 * (|C| + 1))) (by positivity)
  have h2 := dilution_logError_eventually (2 * |C|) (ε / 2) (by positivity)
  filter_upwards [h1, h2] with r hr1 hr2
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsq : |C| * (Real.logb 2 ((r : ℝ) + 2)) ^ 2 ≤ ε / 2 * (r : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left hr1 hC
    have h4 : |C| * (ε / (2 * (|C| + 1)) * (r : ℝ)) ≤ ε / 2 * (r : ℝ) := by
      have : |C| / (|C| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h5 : |C| * (ε / (2 * (|C| + 1))) = ε / 2 * (|C| / (|C| + 1)) := by
        field_simp
      calc |C| * (ε / (2 * (|C| + 1)) * (r : ℝ))
          = (|C| * (ε / (2 * (|C| + 1)))) * (r : ℝ) := by ring
        _ = ε / 2 * (|C| / (|C| + 1)) * (r : ℝ) := by rw [h5]
        _ ≤ ε / 2 * 1 * (r : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hr0
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 2 * (r : ℝ) := by ring
    linarith only [h3, h4]
  have hCle : C * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 ≤
      |C| * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  nlinarith only [hCle, hsq, hr2, hL, hC]

/-- The mask count increases by one at mask positions.
Stull (2022), Lemma 37. -/
theorem maskOnCount_succ (m : ℕ → Bool) (r : ℕ) :
    maskOnCount m (r + 1) = maskOnCount m r + (if m r then 1 else 0) := by
  simp only [maskOnCount, List.range_succ, List.filter_append,
    List.length_append]
  cases h : m r <;> simp [h]

/-- The mask count is at most the number of positions.
Stull (2022), Lemma 37. -/
theorem maskOnCount_le (m : ℕ → Bool) (r : ℕ) : maskOnCount m r ≤ r := by
  unfold maskOnCount
  calc ((List.range r).filter m).length ≤ (List.range r).length :=
        List.length_filter_le _ _
    _ = r := by simp

/-- On one epoch, the mask count differs from the count of the epoch rate by
a constant. Stull (2022), Lemma 37. -/
theorem epochMask_interval (α β : ℝ) (i a b : ℕ)
    (ha : epochStart i ≤ a) (hab : a ≤ b) (hb : b ≤ epochStart (i + 1)) :
    maskOnCount (epochMask α β) b + dilutionCount (epochRate α β i) a =
      maskOnCount (epochMask α β) a + dilutionCount (epochRate α β i) b := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro _; rfl
  | succ b hab ih =>
    intro hb
    have hep : epoch b = i :=
      epoch_eq_of_mem (ha.trans hab) (lt_of_lt_of_le (Nat.lt_succ_self b) hb)
    have := ih (by omega)
    rw [maskOnCount_succ, dilutionCount_succ, epochMask_eq_of_epoch hep]
    split_ifs <;> omega

/-- The count bounds of the dyadic-block copying hold uniformly in the rate
among the two rates. Stull (2022), Lemma 37. -/
theorem epochRate_count_bounds (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j r : ℕ),
      epochRate α β j * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (dilutionCount (epochRate α β j) r : ℝ) ∧
      (dilutionCount (epochRate α β j) r : ℝ) ≤
        epochRate α β j * (r : ℝ) := by
  obtain ⟨Ca, hCa0, hCa⟩ := dilutionCount_rate_bounds α hα0 hα1
  obtain ⟨Cb, hCb0, hCb⟩ := dilutionCount_rate_bounds β hβ0 hβ1
  refine ⟨Ca + Cb, add_nonneg hCa0 hCb0, ?_⟩
  intro j r
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have h1 := mul_nonneg hCa0 hL
  have h2 := mul_nonneg hCb0 hL
  unfold epochRate
  split_ifs
  · have := hCa r
    constructor <;> nlinarith only [this.1, this.2, h1, h2, hCa0, hCb0]
  · have := hCb r
    constructor <;> nlinarith only [this.1, this.2, h1, h2, hCa0, hCb0]

/-- The mask count stays within `C (log r + 1)^2` of the interval `[α r, β r]`.
Stull (2022), Lemma 37. -/
theorem epochMask_count_bounds (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      α * (r : ℝ) - C * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 ≤
        (maskOnCount (epochMask α β) r : ℝ) ∧
      (maskOnCount (epochMask α β) r : ℝ) ≤
        β * (r : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 := by
  have hβ0 : 0 ≤ β := hα0.trans hαβ
  obtain ⟨C0, hC0, hrate⟩ :=
    epochRate_count_bounds α β hα0 (hαβ.trans hβ1) hβ0 hβ1
  have hlo : ∀ j, α ≤ epochRate α β j := by
    intro j; unfold epochRate; split_ifs <;> linarith only [hαβ]
  have hhi : ∀ j, epochRate α β j ≤ β := by
    intro j; unfold epochRate; split_ifs <;> linarith only [hαβ]
  have hLnn : ∀ r : ℕ, 0 ≤ Real.logb 2 ((r : ℝ) + 2) := fun r =>
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hLmono : ∀ r r' : ℕ, r ≤ r' →
      Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 ((r' : ℝ) + 2) := by
    intro r r' h
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
    have : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast h
    linarith only [this]
  have hstart1 : epochStart 1 = 4 := by norm_num [epochStart]
  -- lower bound
  have hLow : ∀ i r : ℕ, r ≤ epochStart (i + 1) →
      α * (r : ℝ) - 4 - (i : ℝ) *
        (C0 * Real.logb 2 ((r : ℝ) + 2) + C0) ≤
      (maskOnCount (epochMask α β) r : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro r hr
      rw [hstart1] at hr
      have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hM : (0 : ℝ) ≤ (maskOnCount (epochMask α β) r : ℝ) :=
        Nat.cast_nonneg _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      nlinarith only [hr', hr0, hM, hα0, hαβ, hβ1]
    | succ i ih =>
      intro r hr
      by_cases hrT : r ≤ epochStart (i + 1)
      · have h := ih r hrT
        have hE : 0 ≤ C0 * Real.logb 2 ((r : ℝ) + 2) + C0 :=
          add_nonneg (mul_nonneg hC0 (hLnn r)) hC0
        push_cast
        nlinarith only [h, hE]
      · have hTr : epochStart (i + 1) ≤ r := le_of_lt (not_le.mp hrT)
        have hint := epochMask_interval α β (i + 1) (epochStart (i + 1)) r
          le_rfl hTr hr
        have hintR : (maskOnCount (epochMask α β) r : ℝ) +
            (dilutionCount (epochRate α β (i + 1)) (epochStart (i + 1)) : ℝ) =
            (maskOnCount (epochMask α β) (epochStart (i + 1)) : ℝ) +
            (dilutionCount (epochRate α β (i + 1)) r : ℝ) := by
          exact_mod_cast hint
        have hIH := ih (epochStart (i + 1)) le_rfl
        obtain ⟨hb1, hb2⟩ := hrate (i + 1) r
        obtain ⟨hc1, hc2⟩ := hrate (i + 1) (epochStart (i + 1))
        have hTrR : ((epochStart (i + 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hTr
        have hLT := hLmono _ _ hTr
        have hs := hlo (i + 1)
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have h1 := mul_le_mul_of_nonneg_left
          (show C0 * Real.logb 2 (((epochStart (i + 1) : ℕ) : ℝ) + 2) + C0 ≤
            C0 * Real.logb 2 ((r : ℝ) + 2) + C0 by nlinarith only [hLT, hC0])
          hi0
        have h2 := mul_nonneg (sub_nonneg.mpr hs)
          (sub_nonneg.mpr hTrR)
        push_cast
        nlinarith only [hintR, hIH, hb1, hb2, hc1, hc2, h1, h2]
  have hUp : ∀ i r : ℕ, r ≤ epochStart (i + 1) →
      (maskOnCount (epochMask α β) r : ℝ) ≤
        β * (r : ℝ) + 4 + (i : ℝ) *
          (C0 * Real.logb 2 ((r : ℝ) + 2) + C0) := by
    intro i
    induction i with
    | zero =>
      intro r hr
      rw [hstart1] at hr
      have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hM : (maskOnCount (epochMask α β) r : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast maskOnCount_le _ r
      simp only [Nat.cast_zero, zero_mul, add_zero]
      nlinarith only [hr', hr0, hM, hβ0, hβ1]
    | succ i ih =>
      intro r hr
      by_cases hrT : r ≤ epochStart (i + 1)
      · have h := ih r hrT
        have hE : 0 ≤ C0 * Real.logb 2 ((r : ℝ) + 2) + C0 :=
          add_nonneg (mul_nonneg hC0 (hLnn r)) hC0
        push_cast
        nlinarith only [h, hE]
      · have hTr : epochStart (i + 1) ≤ r := le_of_lt (not_le.mp hrT)
        have hint := epochMask_interval α β (i + 1) (epochStart (i + 1)) r
          le_rfl hTr hr
        have hintR : (maskOnCount (epochMask α β) r : ℝ) +
            (dilutionCount (epochRate α β (i + 1)) (epochStart (i + 1)) : ℝ) =
            (maskOnCount (epochMask α β) (epochStart (i + 1)) : ℝ) +
            (dilutionCount (epochRate α β (i + 1)) r : ℝ) := by
          exact_mod_cast hint
        have hIH := ih (epochStart (i + 1)) le_rfl
        obtain ⟨hb1, hb2⟩ := hrate (i + 1) r
        obtain ⟨hc1, hc2⟩ := hrate (i + 1) (epochStart (i + 1))
        have hTrR : ((epochStart (i + 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hTr
        have hLT := hLmono _ _ hTr
        have hs := hhi (i + 1)
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have h1 := mul_le_mul_of_nonneg_left
          (show C0 * Real.logb 2 (((epochStart (i + 1) : ℕ) : ℝ) + 2) + C0 ≤
            C0 * Real.logb 2 ((r : ℝ) + 2) + C0 by nlinarith only [hLT, hC0])
          hi0
        have h2 := mul_nonneg (sub_nonneg.mpr hs)
          (sub_nonneg.mpr hTrR)
        have hE : 0 ≤ C0 * Real.logb 2 ((r : ℝ) + 2) + C0 :=
          add_nonneg (mul_nonneg hC0 (hLnn r)) hC0
        have hE' : C0 * Real.logb 2 (((epochStart (i + 1) : ℕ) : ℝ) + 2) + C0 ≤
            C0 * Real.logb 2 ((r : ℝ) + 2) + C0 := by
          nlinarith only [hLT, hC0]
        push_cast
        nlinarith only [hintR, hIH, hb1, hb2, hc1, hc2, h1, h2, hE']
  refine ⟨C0 + 4, by linarith only [hC0], ?_⟩
  intro r
  have hr := (lt_epochStart_epoch_succ r).le
  have hep := epoch_le_logb r
  have hL := hLnn r
  have hLow' := hLow (epoch r) r hr
  have hUp' := hUp (epoch r) r hr
  have hE : 0 ≤ C0 * Real.logb 2 ((r : ℝ) + 2) + C0 :=
    add_nonneg (mul_nonneg hC0 hL) hC0
  have hprod := mul_le_mul_of_nonneg_right hep hE
  have hbig : 4 + Real.logb 2 ((r : ℝ) + 2) *
      (C0 * Real.logb 2 ((r : ℝ) + 2) + C0) ≤
      (C0 + 4) * (Real.logb 2 ((r : ℝ) + 2) + 1) ^ 2 := by
    nlinarith only [hL, hC0, sq_nonneg (Real.logb 2 ((r : ℝ) + 2)),
      mul_nonneg hC0 hL, mul_nonneg hL hL]
  constructor
  · linarith only [hLow', hprod, hbig]
  · linarith only [hUp', hprod, hbig]

/-- Asymptotic profile of a count function against the rates `α ≤ β`.
Stull (2022), Lemma 37. -/
structure MaskProfile (α β : ℝ) (M : ℕ → ℕ) : Prop where
  lower_eventually : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r : ℕ in atTop, (α - ε) * (r : ℝ) ≤ (M r : ℝ)
  upper_eventually : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r : ℕ in atTop, (M r : ℝ) ≤ (β + ε) * (r : ℝ)
  lower_frequently : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ r : ℕ in atTop, (M r : ℝ) ≤ (α + ε) * (r : ℝ)
  upper_frequently : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ r : ℕ in atTop, (β - ε) * (r : ℝ) ≤ (M r : ℝ)

/-- The alternating epoch mask has lower rate `α` and upper rate `β`.
Stull (2022), Lemma 37. -/
theorem epochMask_profile (α β : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) :
    MaskProfile α β (maskOnCount (epochMask α β)) := by
  have hβ0 : 0 ≤ β := hα0.trans hαβ
  obtain ⟨C, hC, hcount⟩ := epochMask_count_bounds α β hα0 hαβ hβ1
  obtain ⟨C0, hC0, hrate⟩ :=
    epochRate_count_bounds α β hα0 (hαβ.trans hβ1) hβ0 hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards [logb_sq_error_eventually C ε hε] with r hr
    have := (hcount r).1
    nlinarith only [this, hr]
  · intro ε hε
    filter_upwards [logb_sq_error_eventually C ε hε] with r hr
    have := (hcount r).2
    nlinarith only [this, hr]
  · intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    set k : ℕ := N + ⌈1 / ε⌉₊ with hk
    set i : ℕ := 2 * k with hi
    have hrate_i : epochRate α β i = α := by
      have hpar : i % 2 = 0 := by omega
      simp [epochRate, hpar]
    have hTi : (i : ℝ) < (epochStart i : ℝ) := by
      exact_mod_cast lt_epochStart i
    have hik : (1 / ε : ℝ) ≤ (i : ℝ) := by
      have h1 : (1 / ε : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈1 / ε⌉₊ ≤ i := by omega
      have h3 : (⌈1 / ε⌉₊ : ℝ) ≤ (i : ℝ) := by exact_mod_cast h2
      linarith only [h1, h3]
    refine ⟨epochStart (i + 1), ?_, ?_⟩
    · have h1 : i < epochStart (i + 1) :=
        lt_of_lt_of_le (lt_epochStart i)
          (epochStart_mono (Nat.le_succ i))
      omega
    · have hint := epochMask_interval α β i (epochStart i) (epochStart (i + 1))
        le_rfl (epochStart_mono (Nat.le_succ i)) le_rfl
      have hintR : (maskOnCount (epochMask α β) (epochStart (i + 1)) : ℝ) +
          (dilutionCount (epochRate α β i) (epochStart i) : ℝ) =
          (maskOnCount (epochMask α β) (epochStart i) : ℝ) +
          (dilutionCount (epochRate α β i) (epochStart (i + 1)) : ℝ) := by
        exact_mod_cast hint
      have hM : (maskOnCount (epochMask α β) (epochStart i) : ℝ) ≤
          (epochStart i : ℝ) := by
        exact_mod_cast maskOnCount_le _ _
      have hc := (hrate i (epochStart (i + 1))).2
      have hcnn : (0 : ℝ) ≤ (dilutionCount (epochRate α β i) (epochStart i) : ℝ) :=
        Nat.cast_nonneg _
      rw [hrate_i] at hc hintR hcnn
      have hsq : ((epochStart (i + 1) : ℕ) : ℝ) =
          (epochStart i : ℝ) ^ 2 := by
        rw [epochStart_succ]; push_cast; ring
      have hTpos : (1 / ε : ℝ) ≤ (epochStart i : ℝ) := by linarith only [hik, hTi]
      have hεT : 1 ≤ ε * (epochStart i : ℝ) := by
        have := mul_le_mul_of_nonneg_left hTpos hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      have hTnn : (0 : ℝ) ≤ (epochStart i : ℝ) := Nat.cast_nonneg _
      have hεR : (epochStart i : ℝ) ≤ ε * ((epochStart (i + 1) : ℕ) : ℝ) := by
        rw [hsq]
        nlinarith only [hεT, hTnn]
      linarith only [hintR, hM, hc, hcnn, hεR]
  · intro ε hε
    obtain ⟨N0, hN0⟩ := eventually_atTop.1
      (dilution_logError_eventually C0 (ε / 2) (by positivity))
    rw [Filter.frequently_atTop]
    intro N
    set k : ℕ := N + N0 + ⌈2 / ε⌉₊ with hk
    set i : ℕ := 2 * k + 1 with hi
    have hrate_i : epochRate α β i = β := by
      have hpar : ¬ (i % 2 = 0) := by omega
      simp [epochRate, hpar]
    have hTi : (i : ℝ) < (epochStart i : ℝ) := by
      exact_mod_cast lt_epochStart i
    have hik : (2 / ε : ℝ) ≤ (i : ℝ) := by
      have h1 : (2 / ε : ℝ) ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈2 / ε⌉₊ ≤ i := by omega
      have h3 : (⌈2 / ε⌉₊ : ℝ) ≤ (i : ℝ) := by exact_mod_cast h2
      linarith only [h1, h3]
    have hr1 : i < epochStart (i + 1) :=
      lt_of_lt_of_le (lt_epochStart i) (epochStart_mono (Nat.le_succ i))
    refine ⟨epochStart (i + 1), by omega, ?_⟩
    have hint := epochMask_interval α β i (epochStart i) (epochStart (i + 1))
      le_rfl (epochStart_mono (Nat.le_succ i)) le_rfl
    have hintR : (maskOnCount (epochMask α β) (epochStart (i + 1)) : ℝ) +
        (dilutionCount (epochRate α β i) (epochStart i) : ℝ) =
        (maskOnCount (epochMask α β) (epochStart i) : ℝ) +
        (dilutionCount (epochRate α β i) (epochStart (i + 1)) : ℝ) := by
      exact_mod_cast hint
    have hM : (0 : ℝ) ≤ (maskOnCount (epochMask α β) (epochStart i) : ℝ) :=
      Nat.cast_nonneg _
    have hc := (hrate i (epochStart (i + 1))).1
    have hc2 := (hrate i (epochStart i)).2
    rw [hrate_i] at hc hc2 hintR
    have hE := hN0 (epochStart (i + 1)) (by omega)
    have hsq : ((epochStart (i + 1) : ℕ) : ℝ) =
        (epochStart i : ℝ) ^ 2 := by
      rw [epochStart_succ]; push_cast; ring
    have hTpos : (2 / ε : ℝ) ≤ (epochStart i : ℝ) := by linarith only [hik, hTi]
    have hεT : 2 ≤ ε * (epochStart i : ℝ) := by
      have := mul_le_mul_of_nonneg_left hTpos hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have hTnn : (0 : ℝ) ≤ (epochStart i : ℝ) := Nat.cast_nonneg _
    have hβT : β * (epochStart i : ℝ) ≤ (epochStart i : ℝ) := by
      nlinarith only [hβ1, hTnn]
    have hεR : (epochStart i : ℝ) ≤
        ε / 2 * ((epochStart (i + 1) : ℕ) : ℝ) := by
      rw [hsq]
      nlinarith only [hεT, hTnn]
    linarith only [hintR, hM, hc, hc2, hE, hβT, hεR]

end Kolmogorov.PointToSet
