/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedLemmas23and24
import EffectiveDimension.Distance.FiedlerStull2408Lemma22

/-!
# Fiedler–Stull (2408.00889), §4: slope-σ yellow and teal pieces

* `FiedlerStull2408C4`: condition (C4), `K^A_{t,r}(e | y) ≥ σ t - O(log r)` with
  `e = (y - x)/|y - x|`.
* `fiedlerStull2408_corollary25`: Lemma 21 with the direction hypothesis supplied by
  (C4) (slope-σ Corollary 25): on a σ-yellow `[t, r]` with `r ≤ 2t`,
  `K^{A,x}_{r,r,t}(y | |x - y|, y) ≤ K^A_{r,t}(y | y) - σ (r - t) + ε r`; on a σ-teal one,
  `≤ ε r`.
* `fiedlerStull2408YellowReconstruction`: on a σ-yellow piece the three-precision cost is
  bounded both by the profile increment minus `σ (b - a)` and, by Lemma 22, by `b - a`.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- An integer interval `[a, b]` is σ-yellow for the profile `f` if `f` grows at
slope at least `σ` from `a`. Fiedler–Stull (2408.00889), §3.2. -/
def PinnedSigmaYellow (σ : ℝ) (f : ℕ → ℝ) (a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ s : ℕ, a ≤ s → s ≤ b → σ * ((s : ℝ) - a) ≤ f s - f a

/-- An integer interval `[a, b]` is σ-teal for the profile `f` if `f` grows at
slope at most `σ` into `b`. Fiedler–Stull (2408.00889), §3.2. -/
def PinnedSigmaTeal (σ : ℝ) (f : ℕ → ℝ) (a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ s : ℕ, a ≤ s → s ≤ b → f b - f s ≤ σ * ((b : ℝ) - s)

/-- Condition (C4) of Fiedler–Stull (2408.00889), §4.1:
`K^A_{t,r}(e | y) ≥ σ t - O(log r)` for all large `r` and `t ≤ r`, with
`e = (y - x)/|y - x|`. -/
def FiedlerStull2408C4 (A : Set ℕ) (σ : ℝ) (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ t r : ℕ, R ≤ r → t ≤ r →
    σ * (t : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y t r : ℝ)

/-- (C4) for the opposite direction `(x - y)/|x - y|`, with the logarithm absorbed. -/
theorem fiedlerStull2408C4_opposite_lower {A : Set ℕ} {σ : ℝ} {x y : PlanePoint}
    (hC4 : FiedlerStull2408C4 A σ x y) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ s r : ℕ, s ≤ r → R ≤ r →
      σ * (s : ℝ) - δ * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ) := by
  obtain ⟨C, hC, R₀, h⟩ := hC4
  obtain ⟨D, hD, hneg⟩ := conditionalPrecisionComplexityNat_neg_le A
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound (C + D) δ hδ
  refine ⟨max R₀ R₁, fun s r hsr hr => ?_⟩
  have h1 := h s r (le_trans (le_max_left _ _) hr) hsr
  have h2 := hneg (pinnedOppositeRadialDirection x y) y s r
  have hnn : -(pinnedOppositeRadialDirection x y) = pinnedRadialDirection x y := by
    simp [pinnedOppositeRadialDirection]
  rw [hnn] at h2
  have h3 := hR₁ r (le_trans (le_max_right _ _) hr)
  have hLs : Real.logb 2 ((s : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have : (s : ℝ) ≤ r := by exact_mod_cast hsr
          linarith)
  have hLr : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hDL := mul_le_mul_of_nonneg_left hLs hD
  nlinarith

/-- **Fiedler–Stull (2408.00889), Lemma 21 under (C4)** (slope-σ Corollary 25). -/
theorem fiedlerStull2408_corollary25 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ t r : ℕ, t ≤ r → r ≤ 2 * t → R ≤ r →
      (PinnedSigmaYellow σ (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
            σ * ((r : ℝ) - t) + ε * r⌋₊ : ENat)) ∧
      (PinnedSigmaTeal σ (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊ε * r⌋₊ : ENat)) := by
  intro ε hε
  obtain ⟨ε', hε'0, hε'1⟩ := exists_rat_btwn (show (0 : ℝ) < ε * σ / 7 by positivity)
  have hε' : 0 < ε' := by exact_mod_cast hε'0
  have hε'R : (0 : ℝ) < ε' := hε'0
  obtain ⟨Rm, hmix⟩ := fiedlerStull2408C4_opposite_lower hC4 ((ε' : ℝ) / 2) (by positivity)
  obtain ⟨R23, h23⟩ := stull_pinned_lemma23_slope A x y hxy ε' hε'
  obtain ⟨R24, h24⟩ := stull_pinned_lemma24_slope A x y hxy ε' hε'
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cU, hcU, hU⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨c0, hc0⟩ :=
    stullThreePrecisionComplexity_diagonal_bounded (oracleJoin A (pointOracle x))
  obtain ⟨Rl, hRl⟩ := eventually_logarithmic_precision_bound (cU + |cL| + c0)
    (ε' : ℝ) hε'R
  refine ⟨max (max Rm Rl) (max R23 R24), ?_⟩
  intro t r htr hrt hR
  have hRm : Rm ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRl' : Rl ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR23 : R23 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR24 : R24 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hlog := hRl r hRl'
  set Lr := Real.logb 2 ((r : ℝ) + 2)
  have hL0 : 0 ≤ Lr :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hp1 : 0 ≤ |cL| * Lr := mul_nonneg (abs_nonneg _) hL0
  have hp2 : 0 ≤ (c0 : ℝ) * Lr := mul_nonneg (Nat.cast_nonneg _) hL0
  have hp3 : 0 ≤ cU * Lr := mul_nonneg hcU hL0
  have hexp : (cU + |cL| + (c0 : ℝ)) * Lr = cU * Lr + |cL| * Lr + c0 * Lr := by ring
  have hcabs : cL ≤ |cL| := le_abs_self cL
  have hcabs0 : 0 ≤ |cL| := abs_nonneg cL
  have hc00 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcost : 7 * (ε' : ℝ) * r / σ ≤ ε * r := by
    rw [div_le_iff₀ hσ]
    nlinarith
  rcases Nat.eq_or_lt_of_le htr with heq | hlt
  · subst heq
    have hbound := hc0 y (dist x y) t t
    have hc0r : (c0 : ℝ) ≤ ε * t := by
      have : (ε' : ℝ) ≤ ε := by
        have : ε * σ / 7 ≤ ε := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith
        linarith
      nlinarith
    have hc0floor : c0 ≤ ⌊ε * t⌋₊ := Nat.le_floor hc0r
    refine ⟨fun _ => hbound.trans (ENat.natCast_le_natCast.mpr (hc0floor.trans ?_)),
      fun _ => hbound.trans (ENat.natCast_le_natCast.mpr hc0floor)⟩
    apply Nat.floor_le_floor
    have : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A y y t t : ℝ) := Nat.cast_nonneg _
    simp
  · have hI : ∀ s : ℕ, s ≤ r - t → σ * (s : ℝ) - (ε' : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ) := by
      intro s hs
      have := hmix s r (le_trans hs (Nat.sub_le r t)) hRm
      linarith
    refine ⟨fun hY => ?_, fun hT => ?_⟩
    · have hII : ∀ s : ℕ, t ≤ s → s ≤ r → σ * ((s : ℝ) - t) - (ε' : ℝ) * r ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s t : ℝ) := by
        intro s hts hsr
        have hy := hY.2 s hts hsr
        have hc := hL y s t
        simp only [pinnedDistancePrecisionProfile] at hy
        linarith
      have h := h23 σ t r hσ hσ1 hlt hrt hR23 hI hII
      refine h.trans (ENat.natCast_le_natCast.mpr (Nat.floor_le_floor ?_))
      linarith
    · have hII : ∀ s : ℕ, t ≤ s → s ≤ r →
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s : ℝ) ≤
            σ * ((r : ℝ) - s) + (ε' : ℝ) * r := by
        intro s hts hsr
        have ht := hT.2 s hts hsr
        have hu := hU r s hsr
        simp only [pinnedDistancePrecisionProfile] at ht
        linarith
      have h := h24 σ t r hσ hσ1 hlt hrt hR24 hI hII
      exact h.trans (ENat.natCast_le_natCast.mpr (Nat.floor_le_floor hcost))

/-- The σ-yellow pieces (Fiedler–Stull 2408.00889, Lemmas 21 and 22): the three-precision
cost of `[a, b]` is at most `(F b - σ b) - (F a - σ a) + δ b` and at most `b - a + δ b`,
where `F` is the precision profile of `y`. -/
theorem fiedlerStull2408YellowReconstruction (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ, a ≤ b → b ≤ 2 * a → R ≤ a →
      PinnedSigmaYellow σ (pinnedDistancePrecisionProfile A y) a b →
      ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ (pinnedDistancePrecisionProfile A y b - σ * b) -
          (pinnedDistancePrecisionProfile A y a - σ * a) + δ * (b : ℝ) ∧
        (M : ℝ) ≤ ((b : ℝ) - a) + δ * (b : ℝ) := by
  intro δ hδ
  obtain ⟨R₀, h25⟩ := fiedlerStull2408_corollary25 A x y hxy hσ hσ1 hC4 (δ / 2) (by positivity)
  obtain ⟨cU, _hcU, hU⟩ := precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound cU (δ / 2) (by positivity)
  obtain ⟨R₂, h22⟩ := fiedlerStull2408_lemma22 A x y hxy hδ
  refine ⟨max (max R₀ R₁) R₂, ?_⟩
  intro a b hab hba hR hY
  have hRb : max (max R₀ R₁) R₂ ≤ b := hR.trans hab
  have hdec := (h25 a b hab hba (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRb)).1 hY
  have htriv := h22 a b (le_trans (le_max_right _ _) hR) hab
  set arg : ℝ := (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y b a : ℝ) -
    σ * ((b : ℝ) - a) + δ / 2 * b with harg
  set m₁ := ⌊arg⌋₊
  set m₂ := ⌊((b : ℝ) - a) + δ * b⌋₊
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm₁ : (m₁ : ℝ) ≤ (pinnedDistancePrecisionProfile A y b - σ * b) -
      (pinnedDistancePrecisionProfile A y a - σ * a) + δ * (b : ℝ) := by
    have hu := hU b a hab
    have hlog := hR₁ b (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRb)
    have hyb := hY.2 b hab le_rfl
    unfold pinnedDistancePrecisionProfile at hyb ⊢
    by_cases hneg : arg < 0
    · simp only [m₁]
      rw [Nat.floor_of_nonpos hneg.le]
      push_cast
      nlinarith
    · push Not at hneg
      have hfl := Nat.floor_le hneg
      simp only [m₁]
      nlinarith
  have hm₂ : (m₂ : ℝ) ≤ ((b : ℝ) - a) + δ * (b : ℝ) :=
    Nat.floor_le (by nlinarith)
  rcases le_total m₁ m₂ with h | h
  · refine ⟨m₁, hdec, hm₁, ?_⟩
    have : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast h
    linarith
  · refine ⟨m₂, htriv, ?_, hm₂⟩
    have : (m₂ : ℝ) ≤ m₁ := by exact_mod_cast h
    linarith

end

end Kolmogorov.PointToSet
