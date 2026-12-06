/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLimitFacts

/-!
# The profile contract of the limit point

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. The real-valued information
inequalities of the limit point are rounded to natural-number errors that grow linearly in the
stage number (the logarithmic terms are bounded by their arguments), and the arithmetic
conditions of the profile contract hold from a stage depending only on the constant `E`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- The binary logarithm of `x + 1` is at most `x`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem logb_succ_le (x : ℕ) : Real.logb 2 ((x : ℝ) + 1) ≤ (x : ℝ) := by
  have h : ((x : ℝ) + 1) ≤ 2 ^ x := by
    have := Nat.lt_two_pow_self (n := x)
    exact_mod_cast this
  calc Real.logb 2 ((x : ℝ) + 1) ≤ Real.logb 2 (2 ^ x) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = x := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp

/-- A positive real below `2^M` has binary logarithm at most `M`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem logb_le_of_le_two_pow (x : ℝ) (M : ℕ) (hx0 : 0 < x) (hx : x ≤ 2 ^ M) :
    Real.logb 2 x ≤ M := by
  calc Real.logb 2 x ≤ Real.logb 2 (2 ^ M) :=
        Real.logb_le_logb_of_le (by norm_num) hx0 hx
    _ = M := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp

/-- A linear lower bound for powers of two. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem two_pow_mul_le (k j : ℕ) : 2 ^ j * (k + 1) ≤ 2 ^ (k + j) := by
  have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  calc 2 ^ j * (k + 1) ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul_left _ h
    _ = 2 ^ (k + j) := by rw [← pow_add]; ring_nf

/-- A linear lower bound for large powers of two. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem pow_ge_linear (M : ℕ) (hM : 10 ≤ M) : 1024 * (M - 9) ≤ 2 ^ M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h := two_pow_mul_le j 10
  have h2 : 2 ^ 10 = 1024 := by norm_num
  rw [h2] at h
  have : 10 + j - 9 = j + 1 := by omega
  rw [this, show 10 + j = j + 10 by omega]
  exact h

/-- The scale of stage `n` is at least `2^(n+10)`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem stageScale_ge_pow (n : ℕ) : 2 ^ (n + 10) ≤ stageScale n := by
  unfold stageScale
  exact (Nat.lt_two_pow_self (n := 2 ^ (n + 10))).le

private theorem contract_stage_at (A : Set ℕ) (C₁ C₃ : ℕ) (c : ∀ m, StageCentre (m + 1))
    (y : PlanePoint) (hpar : ∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m))
    (hgood : ∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) C₁ C₃)
    (E : ℝ)
    (hf : ∀ k : ℕ,
      (∀ u, stageCeiling (c k).L ≤ u → u ≤ stageScale (k + 1 + 1) →
          (limitProfile A y (stageCeiling (c k).L) : ℝ) +
              2 * ((u - stageCeiling (c k).L : ℕ) : ℝ) ≤
            limitProfile A y u + 2 * Real.logb 2 ((k : ℝ) + 2) + E) ∧
        (limitProfile A y ((c (k + 1)).L - 1) ≤
          oracleNatComplexity A (ratVecCode (c (k + 1)).P)) ∧
        ((oracleNatComplexity A (ratVecCode (c (k + 1)).P) : ℝ) ≤
          limitProfile A y ((c (k + 1)).L - 1) + 2 * Real.logb 2 ((k : ℝ) + 3) + E) ∧
        (∀ u, (c (k + 1)).L ≤ u →
          (oracleNatComplexity A (ratVecCode (c (k + 1)).P) : ℝ) + stageLog (k + 1 + 1) +
              ((min (2 * (u - (c (k + 1)).L)) (2 * stageWidth (c (k + 1)).L) : ℕ) : ℝ) ≤
            limitProfile A y u + 2 * Real.logb 2 ((k : ℝ) + 3) + E) ∧
        ((limitProfile A y (stageCeiling (c (k + 1)).L) : ℝ) ≤
          oracleNatComplexity A (ratVecCode (c (k + 1)).P) + 2 * stageWidth (c (k + 1)).L +
            2 * Real.logb 2 (((c (k + 1)).L : ℝ) + 1) + E) ∧
        (∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius (c (k + 1)).L →
          ∃ r : ℕ, dist ((euclideanPresentation 2).ι r) y <
              dyadicRadius (stageCeiling (c (k + 1)).L) ∧
            (oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
              (euclideanCanonicalIndex 2 q) : ℝ) ≤
              2 * stageWidth (c (k + 1)).L + 2 * Real.logb 2 ((k : ℝ) + 3) + E))
    (k : ℕ) (hk : ⌈E⌉₊ ≤ k) :
    ProfileContractStage (limitProfile A y) (c (k + 1)).L (stageScale (k + 1 + 1))
      (stageCeiling (c k).L) (2 * (k + 1 + 3) + ⌈E⌉₊)
      (2 * (stageLog (k + 1 + 1) + 1) + ⌈E⌉₊)
      (oracleNatComplexity A (ratVecCode (c (k + 1)).P)) (stageLog (k + 1 + 1)) := by
  obtain ⟨hfill, hb, hc, hd, he, -⟩ := hf k
  have hg := hgood (k + 1)
  have hEle : E ≤ (⌈E⌉₊ : ℝ) := Nat.le_ceil E
  have hlog2 : Real.logb 2 ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by
    have h := logb_succ_le (k + 1)
    have e : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [e] at h
    push_cast at h
    linarith
  have hlog3 : Real.logb 2 ((k : ℝ) + 3) ≤ (k : ℝ) + 2 := by
    have h := logb_succ_le (k + 2)
    have e : (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 := by push_cast; ring
    rw [e] at h
    push_cast at h
    linarith
  have hmlo := hg.marker_lo
  have hmhi := hg.marker_hi
  have hm2048 : 2048 ≤ stageScale (k + 1 + 1) := stageScale_ge _ (by omega)
  have hpow1 : 2048 * (k + 1) ≤ 2 ^ (k + 1 + 10) := by
    have h := two_pow_mul_le k 11
    have e1 : k + 11 = k + 1 + 10 := by omega
    rw [e1] at h
    simpa using h
  have hsm : 2 ^ (k + 1 + 10) ≤ stageScale (k + 1) := stageScale_ge_pow (k + 1)
  have hLk : stageScale (k + 1) ≤ (c k).L := by have := (hgood k).marker_lo; omega
  have hLceil : (c k).L ≤ stageCeiling (c k).L := by unfold stageCeiling; omega
  have hjump : 4096 * (k + 1) ≤ stageLog (k + 1 + 1) := by
    have h := two_pow_mul_le k 12
    have e1 : k + 12 = k + 1 + 1 + 10 := by omega
    rw [e1] at h
    unfold stageLog
    simpa using h
  have hMge : 10 ≤ stageLog (k + 1 + 1) := by omega
  have hlin := pow_ge_linear _ hMge
  have hsc : stageScale (k + 1 + 1) = 2 ^ stageLog (k + 1 + 1) := stageScale_eq _
  refine
    { marker_upper := hmlo
      marker_lower := hmhi.le
      scale_large := by omega
      previous_small := (hpar (k + 1)).small
      slack_small := by omega
      jump_large := by omega
      ceiling_slack_small := by omega
      filler := ?_
      marker_value := ?_
      free_block := ?_
      ceiling_value := ?_ }
  · intro u hu1 hu2
    have h := hfill u hu1 hu2
    have hr : (limitProfile A y (stageCeiling (c k).L) : ℝ) +
        2 * ((u - stageCeiling (c k).L : ℕ) : ℝ) ≤
        (limitProfile A y u : ℝ) + ((2 * (k + 1 + 3) + ⌈E⌉₊ : ℕ) : ℝ) := by
      push_cast; linarith
    have hr' : limitProfile A y (stageCeiling (c k).L) + 2 * (u - stageCeiling (c k).L) ≤
        limitProfile A y u + (2 * (k + 1 + 3) + ⌈E⌉₊) := by exact_mod_cast hr
    exact hr'
  · refine ⟨hb, ?_⟩
    have hr : (oracleNatComplexity A (ratVecCode (c (k + 1)).P) : ℝ) ≤
        (limitProfile A y ((c (k + 1)).L - 1) : ℝ) + ((2 * (k + 1 + 3) + ⌈E⌉₊ : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  · intro u hu
    have h := hd u hu
    have e : ((2 * (k + 1 + 3) + ⌈E⌉₊ : ℕ) : ℝ) = 2 * ((k : ℝ) + 1 + 3) + ⌈E⌉₊ := by
      push_cast; ring
    have hr : (oracleNatComplexity A (ratVecCode (c (k + 1)).P) : ℝ) + stageLog (k + 1 + 1) +
        ((min (2 * (u - (c (k + 1)).L)) (2 * stageWidth (c (k + 1)).L) : ℕ) : ℝ) ≤
        (limitProfile A y u : ℝ) + ((2 * (k + 1 + 3) + ⌈E⌉₊ : ℕ) : ℝ) := by
      rw [e]; linarith
    exact_mod_cast hr
  · have hL1 : ((c (k + 1)).L : ℝ) + 1 ≤ 2 ^ (stageLog (k + 1 + 1) + 1) := by
      have h : (c (k + 1)).L + 1 ≤ 2 ^ (stageLog (k + 1 + 1) + 1) := by
        rw [pow_succ, ← hsc]; omega
      exact_mod_cast h
    have hlog := logb_le_of_le_two_pow _ _ (by positivity) hL1
    have hlog' : Real.logb 2 (((c (k + 1)).L : ℝ) + 1) ≤ (stageLog (k + 1 + 1) : ℝ) + 1 := by
      have e1 : ((stageLog (k + 1 + 1) + 1 : ℕ) : ℝ) = (stageLog (k + 1 + 1) : ℝ) + 1 := by
        push_cast; ring
      rw [e1] at hlog
      exact hlog
    have e : ((2 * (stageLog (k + 1 + 1) + 1) + ⌈E⌉₊ : ℕ) : ℝ) =
        2 * ((stageLog (k + 1 + 1) : ℝ) + 1) + ⌈E⌉₊ := by
      push_cast; ring
    have hr : (limitProfile A y (stageCeiling (c (k + 1)).L) : ℝ) ≤
        (oracleNatComplexity A (ratVecCode (c (k + 1)).P) : ℝ) + 2 * stageWidth (c (k + 1)).L +
          ((2 * (stageLog (k + 1 + 1) + 1) + ⌈E⌉₊ : ℕ) : ℝ) := by
      rw [e]; linarith
    exact_mod_cast hr

/-- The limit point of the nested marker stages satisfies the profile contract at every
stage after some `N₀`, and at every such stage every sufficiently good condition has a
description of the fine centre of length at most the block length plus the stage slack. -/
theorem exists_limit_contract (A : Set ℕ) :
    ∃ (y : PlanePoint) (L κ e e' lam : ℕ → ℕ) (N₀ : ℕ),
      (∀ n, N₀ ≤ n → ProfileContractStage (limitProfile A y) (L n) (stageScale (n + 1))
        (stageCeiling (L (n - 1))) (e n) (e' n) (κ n) (lam n)) ∧
      (∀ n, N₀ ≤ n → ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius (L n) →
        ∃ r : ℕ, dist ((euclideanPresentation 2).ι r) y < dyadicRadius (stageCeiling (L n)) ∧
          oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
            (euclideanCanonicalIndex 2 q) ≤ 2 * stageWidth (L n) + e n) := by
  obtain ⟨C₁, C₃, c, y, hpar, hgood, hball⟩ := exists_stage_limit A
  obtain ⟨E, hE0, hE⟩ := limit_facts A C₁ C₃
  have hf := hE c y hpar hgood hball
  refine ⟨y, fun n => (c n).L, fun n => oracleNatComplexity A (ratVecCode (c n).P),
    fun n => 2 * (n + 3) + ⌈E⌉₊, fun n => 2 * (stageLog (n + 1) + 1) + ⌈E⌉₊,
    fun n => stageLog (n + 1), ⌈E⌉₊ + 1, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact contract_stage_at A C₁ C₃ c y hpar hgood E hf k (by omega)
  · intro n hn q hq
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, hr, hK⟩ := (hf k).2.2.2.2.2 q hq
    refine ⟨r, hr, ?_⟩
    have hEle : E ≤ (⌈E⌉₊ : ℝ) := Nat.le_ceil E
    have hlog3 : Real.logb 2 ((k : ℝ) + 3) ≤ (k : ℝ) + 2 := by
      have h := logb_succ_le (k + 2)
      have e : (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 := by push_cast; ring
      rw [e] at h
      push_cast at h
      linarith
    have hr' : (oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
        (euclideanCanonicalIndex 2 q) : ℝ) ≤
        ((2 * stageWidth (c (k + 1)).L + (2 * (k + 1 + 3) + ⌈E⌉₊) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr'

/-- The profile contract of every good nested chain of stages holds from a stage `E + 1` that
depends only on the oracle and the two grid constants, with parameters given by explicit formulas
in the chain. Fiedler–Stull (2309.11701), Lemma 28, strict saturation. -/
theorem limit_contract_of_chain (A : Set ℕ) (C₁ C₃ : ℕ) :
    ∃ E : ℕ, ∀ (c : ∀ m, StageCentre (m + 1)) (y : PlanePoint),
      (∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m)) →
      (∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) C₁ C₃) →
      (∀ m, dist y ((euclideanPresentation 2).ι (ratVecCode (c m).R)) ≤
        dyadicRadius (stageCeiling (c m).L + 2)) →
      (∀ n, E + 1 ≤ n → ProfileContractStage (limitProfile A y) (c n).L (stageScale (n + 1))
        (stageCeiling (c (n - 1)).L) (2 * (n + 3) + E) (2 * (stageLog (n + 1) + 1) + E)
        (oracleNatComplexity A (ratVecCode (c n).P)) (stageLog (n + 1))) ∧
      (∀ n, E + 1 ≤ n → ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y <
          dyadicRadius (c n).L →
        ∃ r : ℕ, dist ((euclideanPresentation 2).ι r) y <
            dyadicRadius (stageCeiling (c n).L) ∧
          oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
            (euclideanCanonicalIndex 2 q) ≤ 2 * stageWidth (c n).L + (2 * (n + 3) + E)) := by
  obtain ⟨E, hE0, hE⟩ := limit_facts A C₁ C₃
  refine ⟨⌈E⌉₊, fun c y hpar hgood hball => ?_⟩
  have hf := hE c y hpar hgood hball
  refine ⟨fun n hn => ?_, fun n hn q hq => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact contract_stage_at A C₁ C₃ c y hpar hgood E hf k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, hr, hK⟩ := (hf k).2.2.2.2.2 q hq
    refine ⟨r, hr, ?_⟩
    have hEle : E ≤ (⌈E⌉₊ : ℝ) := Nat.le_ceil E
    have hlog3 : Real.logb 2 ((k : ℝ) + 3) ≤ (k : ℝ) + 2 := by
      have h := logb_succ_le (k + 2)
      have e : (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 := by push_cast; ring
      rw [e] at h
      push_cast at h
      linarith
    have hr' : (oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 r)
        (euclideanCanonicalIndex 2 q) : ℝ) ≤
        ((2 * stageWidth (c (k + 1)).L + (2 * (k + 1 + 3) + ⌈E⌉₊) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr'

end

end Kolmogorov.PointToSet
