/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracle
import EffectiveDimension.Optimal.DilutionScale

/-!
# Capping a planar point's oracle complexity

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, arXiv:2509.05211v2, Lemma 5.
The removal debit in (iv) is the positive part of the excess complexity,
correcting the printed removal debit.
-/

namespace Kolmogorov.PointToSet.Cholak

open Filter

/-- Lemma 5 relative to an arbitrary base oracle. The single family `D` is
given by the threshold advice. The removal estimate allows independent
dimensions and precisions for the queried point and the condition. -/
theorem cholak_lemma5 (A : Set ℕ) (z : PlanePoint) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice 2 (by decide) A z η r)) ∧
      (∀ m : ℕ, 0 < m → CapOracleClauses m 2 A z D (fun _ => True)) ∧
      CapOracleRetentionClause 2 A z D ∧
      (∀ (n m : ℕ), 0 < n → 0 < m → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (η : ℝ), 0 ≤ η → ∀ (r : ℕ) (u : EuclideanSpace ℝ (Fin n))
          (w : EuclideanSpace ℝ (Fin m)) (s t : ℕ),
          (uConditionalPrecisionComplexityNat n m A u w s t : ℝ) ≤
            uConditionalPrecisionComplexityNat n m (oracleJoin A (D η r)) u w s t +
              max 0 ((uPrecisionComplexityNat 2 A z r : ℝ) - η * r) +
              C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  refine ⟨capOracle 2 (by decide) A z, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨C, hC, h⟩ := (capOracle_all_clauses m 2 hm (by decide) A z).1
    exact ⟨C, hC, fun η hη r =>
      ⟨(h η hη r).1, (h η hη r).2.1, (h η hη r).2.2.1, trivial⟩⟩
  · exact fun B c => capOracle_retention_log 2 (by decide) A B z c
  · intro n m hn hm
    obtain ⟨C, hC, h⟩ := capOracle_removal n m 2 hn hm (by decide) A z
    exact ⟨C, hC, h⟩

/-- At cap height one and the origin, the untruncated right hand side in
the printed clause (iv) is eventually negative for any family satisfying (ii). -/
theorem cholak_lemma5_printed_fourth_false (A : Set ℕ) (D : ℕ → Set ℕ) (C E : ℝ)
    (hpres : ∀ r : ℕ,
      (uConditionalPrecisionComplexityNat 2 2 (oracleJoin A (D r))
        (0 : PlanePoint) 0 r r : ℝ) ≤
        (uConditionalPrecisionComplexityNat 2 2 A (0 : PlanePoint) 0 r r : ℝ) +
          E * Real.logb 2 ((r : ℝ) + 2) + E) :
    ∀ᶠ r : ℕ in atTop,
      ¬ ((uConditionalPrecisionComplexityNat 2 2 A (0 : PlanePoint) 0 r r : ℝ) ≤
        (uConditionalPrecisionComplexityNat 2 2 (oracleJoin A (D r))
          (0 : PlanePoint) 0 r r : ℝ) +
          (uPrecisionComplexityNat 2 A (0 : PlanePoint) r : ℝ) - (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  let q : Fin 2 → ℚ := fun _ => 0
  have hq : rationalEuclideanPoint q = (0 : PlanePoint) := by
    ext j
    simp [q]
  obtain ⟨a, ha⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison 2 A
  obtain ⟨b, hb⟩ := exists_uConditionalPrecisionComplexityNat_comparison
    2 2 (by decide) (by decide) A
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat
    2 2 (by decide) (by decide) A
  let K : ℕ := oracleComplexity A (rationalEuclideanVectorCode 2 q)
  let M : ℕ := K + a + (K + b + c)
  have hbound (r : ℕ) :
      (uConditionalPrecisionComplexityNat 2 2 A (0 : PlanePoint) 0 r r : ℝ) +
        (uPrecisionComplexityNat 2 A (0 : PlanePoint) r : ℝ) ≤ M := by
    have hK := euclideanPrecisionComplexity_le_rationalVectorCode A 2 (0 : PlanePoint) r q
      (by rw [hq, dist_self]; exact dyadicRadius_pos r)
    have hU := (ha (0 : PlanePoint) r).1
    have hUC := (hb (0 : PlanePoint) (0 : PlanePoint) r r).1
    have hO := hc (0 : PlanePoint) (0 : PlanePoint) r
    change _ ≤ K at hK
    have hN : uConditionalPrecisionComplexityNat 2 2 A (0 : PlanePoint) 0 r r +
        uPrecisionComplexityNat 2 A (0 : PlanePoint) r ≤ M := by
      dsimp only [M]
      omega
    exact_mod_cast hN
  filter_upwards [dilution_logError_eventually (C + E) (1 / 2) (by norm_num),
    eventually_gt_atTop (2 * M)] with r hlog hr hprinted
  have hr' : 2 * (M : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hnonneg : 0 ≤ (uConditionalPrecisionComplexityNat 2 2 A
      (0 : PlanePoint) 0 r r : ℝ) := Nat.cast_nonneg _
  rw [add_mul] at hlog
  linarith only [hprinted, hpres r, hnonneg, hbound r, hlog, hr']

end Kolmogorov.PointToSet.Cholak
