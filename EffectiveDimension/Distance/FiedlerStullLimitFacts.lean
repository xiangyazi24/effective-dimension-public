/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLimitProfile

/-!
# Information inequalities of the limit point

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. At every stage of the nested chain,
the integer profile of the limit point satisfies the filler inequality above the parent
precision, the marker value inequality at the marker level, the marker jump above it and the
ceiling inequality, all with one constant `E` and logarithmic terms in the stage number. For
every centre within `2^(-L)` of the limit point the fine centre has small conditional
complexity.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- The radius `2^(-(p+2))` is below `2^(-p)`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem dyadicRadius_add_two_lt (p : ℕ) : dyadicRadius (p + 2) < dyadicRadius p := by
  have h := dyadicRadius_pos' p
  have : dyadicRadius (p + 2) = dyadicRadius p / 4 := by
    unfold dyadicRadius; rw [pow_add]; norm_num; ring
  linarith

/-- The canonical index of a centre has the same centre. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem ι_canonical_eq (q : ℕ) :
    (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 q) =
      (euclideanPresentation 2).ι q := by
  exact euclideanCanonicalIndex_center 2 q

/-- Every scale from stage one on is at least `2048`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem stageScale_ge (n : ℕ) (hn : 1 ≤ n) : 2048 ≤ stageScale n := by
  rw [stageScale_eq]
  have h1 : 2048 ≤ stageLog n := by
    unfold stageLog
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2048 ≤ stageLog n := h1
    _ ≤ 2 ^ stageLog n := Nat.lt_two_pow_self.le

/-- The information inequalities of the stages of the chain, with one constant. -/
theorem limit_facts (A : Set ℕ) (C₁ C₃ : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (c : ∀ m, StageCentre (m + 1)) (y : PlanePoint),
      (∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m)) →
      (∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) C₁ C₃) →
      (∀ m, dist y ((euclideanPresentation 2).ι (ratVecCode (c m).R)) ≤
        dyadicRadius (stageCeiling (c m).L + 2)) →
      ∀ k : ℕ,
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
              2 * stageWidth (c (k + 1)).L + 2 * Real.logb 2 ((k : ℝ) + 3) + E) := by
  obtain ⟨Cf, hCf⟩ := stage_info_filler A C₁
  obtain ⟨Cc, hCc⟩ := stage_info_coarse A
  obtain ⟨Cm, hCm⟩ := stage_info_marker A C₃
  obtain ⟨Cu, hCu⟩ := stage_plain_complexity_upper A
  obtain ⟨Cd, hCd⟩ := stage_info_conditional A
  have hCf' := le_abs_self Cf
  have hCc' := le_abs_self Cc
  have hCm' := le_abs_self Cm
  have hCu' := le_abs_self Cu
  have hCd' := le_abs_self Cd
  have hCf0 := abs_nonneg Cf
  have hCc0 := abs_nonneg Cc
  have hCm0 := abs_nonneg Cm
  have hCu0 := abs_nonneg Cu
  have hCd0 := abs_nonneg Cd
  refine ⟨|Cf| + |Cc| + |Cm| + |Cu| + |Cd| + 10, by positivity, ?_⟩
  intro c y hpar hgood hball k
  have hn : 1 ≤ k + 1 + 1 := by omega
  have hg := hgood (k + 1)
  obtain ⟨hL, hk⟩ := hg.sizes hn
  have hbk := hball (k + 1)
  have hlog3 : ((k + 1 + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu1 hu2
    rw [show stageCeiling (c k).L = chainParentP c (k + 1) from rfl] at hu1 ⊢
    obtain ⟨q, hq, hFq⟩ := exists_limitProfile_attained A y u
    have hsmall : 10000 * chainParentP c (k + 1) ≤ stageScale (k + 1 + 1) :=
      (hpar (k + 1)).small
    have hM : 2048 ≤ stageScale (k + 1 + 1) := stageScale_ge _ hn
    have hpm : chainParentP c (k + 1) ≤ stageScale (k + 1 + 1) := by omega
    have hdec : ∀ q' : ℕ, (∀ t, |stageVec q' t - chainParentR c (k + 1) t| <
        5 / 4 * (2 : ℚ)⁻¹ ^ chainParentP c (k + 1)) →
        ∃ a : ℕ, a < 4 ∧ decodeFine (4 * (k + 1 + 1 - 1) + a) q' = chainParentR c (k + 1) :=
      fun q' hq' => (hgood k).decode_next (by omega) q' hq'
    have hF := hCf (k + 1 + 1) (chainParentR c (k + 1)) (chainParentP c (k + 1)) (c (k + 1))
      C₃ hg hn hpm hdec y hbk u hu1 q hq
    have hdist : dist ((euclideanPresentation 2).ι (ratVecCode (chainParentR c (k + 1)))) y <
        dyadicRadius (chainParentP c (k + 1)) := by
      rw [dist_comm]
      exact lt_of_le_of_lt (hball k) (dyadicRadius_add_two_lt _)
    have hFp := limitProfile_le A y (chainParentP c (k + 1))
      (ratVecCode (chainParentR c (k + 1))) hdist
    have hmin : 2 * (u - chainParentP c (k + 1)) ≤
        min (2 * (u - chainParentP c (k + 1)))
          (2 * (stageScale (k + 1 + 1) - chainParentP c (k + 1) - 5)) + 10 := by
      have h1 : 2 * (u - chainParentP c (k + 1)) ≤ 2 * (u - chainParentP c (k + 1)) :=
        le_refl _
      have h2 : 2 * (u - chainParentP c (k + 1)) ≤
          2 * (stageScale (k + 1 + 1) - chainParentP c (k + 1) - 5) + 10 := by omega
      rcases le_total (2 * (u - chainParentP c (k + 1)))
          (2 * (stageScale (k + 1 + 1) - chainParentP c (k + 1) - 5)) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hlog : ((k + 1 + 1 - 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
      have : k + 1 + 1 - 1 = k + 1 := by omega
      rw [this]; push_cast; ring
    rw [hlog] at hF
    have hFpr : (limitProfile A y (chainParentP c (k + 1)) : ℝ) ≤
        oracleNatComplexity A (ratVecCode (chainParentR c (k + 1))) := by exact_mod_cast hFp
    have hminr : (2 * ((u - chainParentP c (k + 1) : ℕ) : ℝ)) ≤
        ((min (2 * (u - chainParentP c (k + 1)))
          (2 * (stageScale (k + 1 + 1) - chainParentP c (k + 1) - 5)) : ℕ) : ℝ) + 10 := by
      have : (((2 * (u - chainParentP c (k + 1)) : ℕ)) : ℝ) ≤
          (((min (2 * (u - chainParentP c (k + 1)))
            (2 * (stageScale (k + 1 + 1) - chainParentP c (k + 1) - 5)) + 10 : ℕ)) : ℝ) := by
        exact_mod_cast hmin
      push_cast at this ⊢
      linarith
    have hFqr : (limitProfile A y u : ℝ) = oracleNatComplexity A q := by exact_mod_cast hFq
    linarith
  · have hL1 : 1 ≤ (c (k + 1)).L := by have := (c (k + 1)).hLlow; omega
    have hd := (c (k + 1)).dist_coarse_lt hk hbk hL1
    rw [dist_comm] at hd
    exact limitProfile_le A y _ _ hd
  · obtain ⟨q, hq, hFq⟩ := exists_limitProfile_attained A y ((c (k + 1)).L - 1)
    have h := hCc (k + 1 + 1) (chainParentR c (k + 1)) (chainParentP c (k + 1)) (c (k + 1))
      C₁ C₃ hg hn y hbk q hq
    rw [hlog3] at h
    have hFqr : (limitProfile A y ((c (k + 1)).L - 1) : ℝ) = oracleNatComplexity A q := by
      exact_mod_cast hFq
    linarith
  · intro u hu
    obtain ⟨q, hq, hFq⟩ := exists_limitProfile_attained A y u
    have h := hCm (k + 1 + 1) (chainParentR c (k + 1)) (chainParentP c (k + 1)) (c (k + 1))
      C₁ hg hn y hbk u hu q hq
    rw [hlog3] at h
    have hFqr : (limitProfile A y u : ℝ) = oracleNatComplexity A q := by exact_mod_cast hFq
    linarith
  · have hdist : dist ((euclideanPresentation 2).ι (ratVecCode (c (k + 1)).R)) y <
        dyadicRadius (stageCeiling (c (k + 1)).L) := by
      rw [dist_comm]
      exact lt_of_le_of_lt hbk (dyadicRadius_add_two_lt _)
    have hF := limitProfile_le A y _ _ hdist
    have hFr : (limitProfile A y (stageCeiling (c (k + 1)).L) : ℝ) ≤
        oracleNatComplexity A (ratVecCode (c (k + 1)).R) := by exact_mod_cast hF
    have h := hCu (k + 1 + 1) (c (k + 1))
    linarith
  · intro q hq
    refine ⟨ratVecCode (c (k + 1)).R, ?_, ?_⟩
    · rw [dist_comm]
      exact lt_of_le_of_lt hbk (dyadicRadius_add_two_lt _)
    · have hq' : dist ((euclideanPresentation 2).ι (euclideanCanonicalIndex 2 q)) y <
          dyadicRadius (c (k + 1)).L := by rw [ι_canonical_eq]; exact hq
      have hcan : euclideanCanonicalIndex 2 q = ratVecCode (stageVec q) := rfl
      have hcanR : euclideanCanonicalIndex 2 (ratVecCode (c (k + 1)).R) =
          ratVecCode (c (k + 1)).R := by
        show ratVecCode (stageVec (ratVecCode (c (k + 1)).R)) = _
        rw [stageVec_ratVecCode]
      have h := hCd (k + 1 + 1) (chainParentR c (k + 1)) (chainParentP c (k + 1)) (c (k + 1))
        C₁ C₃ hg hn y hbk (euclideanCanonicalIndex 2 q) hq'
      rw [hlog3] at h
      rw [hcanR]
      exact_mod_cast (by
        unfold oracleConditionalIndexComplexity
        linarith : (oracleConditionalIndexComplexity A (ratVecCode (c (k + 1)).R)
          (euclideanCanonicalIndex 2 q) : ℝ) ≤ 2 * stageWidth (c (k + 1)).L +
            2 * Real.logb 2 ((k : ℝ) + 3) + (|Cf| + |Cc| + |Cm| + |Cu| + |Cd| + 10))

end

end Kolmogorov.PointToSet
