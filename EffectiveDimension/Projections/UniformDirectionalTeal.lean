/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalYellow

/-!
# Uniform teal projection-local estimates

The teal cap estimate of Stull, Lemma 15, applies uniformly to
green intervals and to the initial precision piece. Shared coding
and endpoint estimates are supplied by the yellow projection module.

References: Stull, Theorem 13, Section 3.3; Lemma 15;
Lutz--Lutz (2018), Theorem 3 and Appendix A.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Topology Computability RealInnerProductSpace

noncomputable section

/-- Teal interval information has one coefficient before the
direction and all precisions, including green intervals and a zero
left endpoint. Stull, Lemma 15 and Theorem 13, Section 3.3. -/
theorem stullProjection_teal_interval_uniform
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ (t a b : ℕ) (v : PlanePoint),
        a ≤ b → b - a ≤ t →
        ‖v‖ = 1 → StullDirectionRandom A x C t v →
        PinnedDistanceTealInterval
          (pinnedDistancePrecisionProfile A x) a b →
        stullProjectionCanonicalLocalInformation A x v b a ≤
          7 * θ * (b : ℝ) +
            d * Real.logb 2 ((b : ℝ) + 2) + d := by
  obtain ⟨q, hq, hqθ, hqSmall⟩ :=
    stullLocal_rational_tolerance θ hθ
  obtain ⟨Dg, hDg, hg⟩ :=
    stullProjection_canonicalLocalInformation_le_fibre A
  obtain ⟨Do, hDo, ho⟩ :=
    stullLocal_canonical_le_profile A
  obtain ⟨Dz, hDz, hz⟩ :=
    stullLocal_zero_to_one A
  obtain ⟨Df, hDf, Nf, hNf, hf⟩ :=
    stullDirectional_fibreTeal_random A x C q hq
  obtain ⟨Dp, hDp, hpCost⟩ :=
    stullProjection_fibreCapParametersCost A x q
  let N : ℕ := Nf + 10
  obtain ⟨B, hB, hSmall⟩ := stullLocal_small_outputs A x N
  let E : ℝ := Dg + Df + Dp + Dz
  let d : ℝ := 20 + E + Do + B + (N : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hEd : E ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hDo, hB, hN]
  have hDod : Do ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hE, hB, hN]
  have hBd : B ≤ d := by
    dsimp only [d]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [hE, hDo, hN]
  refine ⟨d, hd, ?_⟩
  intro t a b v hab hWidth hv hRandom hTeal
  have hLb := stullLocal_log_nonneg b
  have hbR0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hθBudget : 0 ≤ 7 * θ * (b : ℝ) := by positivity
  have hBudgetAt :=
    stullLocal_tolerance_budget θ q hθ hqθ b b le_rfl
  have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (le_of_lt hq)
  have hqbNonneg : 0 ≤ (q : ℝ) * (b : ℝ) :=
    mul_nonneg hqNonneg hbR0
  by_cases hShort : b < N
  · have hAt := hSmall b (by omega) v a
    have hErr := stullLocal_error_mono B d hBd b
    have hBL : 0 ≤ B * Real.logb 2 ((b : ℝ) + 2) := mul_nonneg hB hLb
    linarith only [hAt, hErr, hθBudget, hBL]
  · have hbN : N ≤ b := by omega
    have hb : 0 < b := by dsimp [N] at hbN; omega
    have hNfAt : Nf ≤ b := by dsimp [N] at hbN; omega
    by_cases hCap :
        pinnedDistancePrecisionProfile A x b -
          3 * (q : ℝ) * (b : ℝ) ≤ 0
    · have hProfile :=
        stullDirectional_teal_nonpositive_profile
          A x q b hCap
      have hOut := ho x v b a
      have hErr := stullLocal_error_mono Do d hDod b
      linarith only [hOut, hProfile, hErr, hBudgetAt, hqbNonneg]
    · have hCapPos :
          0 < pinnedDistancePrecisionProfile A x b -
            3 * (q : ℝ) * (b : ℝ) :=
        lt_of_not_ge hCap
      let η : ℚ := stullLocal_teal_rate A x q b
      have hTarget := stullLocal_teal_rate_target A x q b hb
      have hEtaProduct : 0 ≤ (η : ℝ) * (b : ℝ) := by
        rw [hTarget]
        exact le_of_lt hCapPos
      have hEta : 0 ≤ η :=
        stullLocal_rate_nonneg η b hb hEtaProduct
      let a' : ℕ := max 1 a
      have ha' : 1 ≤ a' := by dsimp [a']; omega
      have hab' : a' ≤ b := by dsimp [a']; omega
      have haa' : a ≤ a' := by dsimp [a']; omega
      have hWidth' : b - a' ≤ t := by omega
      have hTeal' :
          PinnedDistanceTealInterval
            (pinnedDistancePrecisionProfile A x) a' b := by
        refine ⟨hab', ?_⟩
        intro s hs hsb
        exact hTeal.2 s (haa'.trans hs) hsb
      have hFibreAt := hf η t a' b v
        hNfAt ha' hab' hWidth' hv hRandom hEta hTeal' hTarget
      have hParAt := (hpCost a' b ha' hab').2 η hTarget
      have hGridAt := hg x v b a' hab'
      have hCanon :
          stullProjectionCanonicalLocalInformation A x v b a ≤
            (fibreConditionalComplexityNat A x v b a' : ℝ) +
            Dg * Real.logb 2 ((b : ℝ) + 2) + Dg + Dz := by
        by_cases haZero : a = 0
        · have ha'Eq : a' = 1 := by dsimp [a']; omega
          have hZeroAt := hz x v b
          rw [ha'Eq] at hGridAt
          rw [haZero, ha'Eq]
          linarith only [hZeroAt, hGridAt]
        · have haPos : 1 ≤ a := by omega
          have ha'Eq : a' = a := by dsimp [a']; omega
          rw [ha'Eq] at hGridAt
          rw [ha'Eq]
          linarith only [hGridAt, hDz]
      have hRaw :
          stullProjectionCanonicalLocalInformation A x v b a ≤
            6 * (q : ℝ) * (b : ℝ) +
            E * Real.logb 2 ((b : ℝ) + 2) + E := by
        dsimp only [E]
        have hZeroSlack :
            0 ≤ Dz * Real.logb 2 ((b : ℝ) + 2) :=
          mul_nonneg hDz hLb
        linarith only [hCanon, hFibreAt, hParAt, hZeroSlack]
      have hErr := stullLocal_error_mono E d hEd b
      linarith only [hRaw, hErr, hBudgetAt, hqbNonneg]

/-- Teal local information for every unit direction satisfying the
specified partial randomness, including green and initial pieces.
Stull, Lemma 15 and Theorem 13, Section 3.3. -/
theorem stullDirectional_teal_local
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ)
    (θ : ℝ) (hθ : 0 < θ) :
    StullDirectionalTealLocal A x M C θ := by
  obtain ⟨d, hd, hInterval⟩ :=
    stullProjection_teal_interval_uniform A x C θ hθ
  refine ⟨d, hd, 0, ?_⟩
  intro r t v P bad hr hv htr hCr hRandom i hi hbad hTeal
  have hab : P.endpoint i ≤ P.endpoint (i + 1) :=
    (P.strict i hi).le
  have hwidth := P.width i hi
  have hbr : P.endpoint (i + 1) ≤ r :=
    P.upper (i + 1) (by omega)
  have hIntervalAt :=
    hInterval t (P.endpoint i) (P.endpoint (i + 1)) v
      hab hwidth hv hRandom hTeal
  have hBudget :=
    mul_le_mul_of_nonneg_left
      (show ((P.endpoint (i + 1) : ℝ) ≤ (r : ℝ)) by
        exact_mod_cast hbr)
      (by positivity : (0 : ℝ) ≤ 7 * θ)
  have hError :=
    mul_le_mul_of_nonneg_left
      (stullLocal_log_mono (P.endpoint (i + 1)) r hbr) hd
  linarith only [hIntervalAt, hBudget, hError]

end

end Kolmogorov.PointToSet
