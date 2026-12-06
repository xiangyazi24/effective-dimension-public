/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Projections.RetainRow

/-!
# Capping oracle, clause (iii) (retention), in the uniform model

If `K^{A,B}_r(x) ≥ K^A_r(x) − O(log r)` then `K^{A,B,D}_r(x) ≥ K^{A,D}_r(x) − O(log r)` for the
capping oracle `D = capOracle n hn A x η r` (Lutz–Stull, arXiv:1711.02124v2, the retention step
labelled "Lemma 3.5" in the library; Fiedler–Stull, arXiv:2411.16001v2, Lemma 7(3); Stull,
arXiv:2207.12501v2, Lemma 11(iii)).

`capOracle_retention` is the slack form for any oracle `B` computing `A`: a slack `s ≥ 0` in the
hypothesis costs `s` in the conclusion. `capOracle_retention_join` takes `B = A ⊕ B'`, and
`capOracle_retention_log` is the printed form with logarithmic slack.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- **Capping oracle, clause (iii), slack form, uniform model.** For oracles `A ≤_T B` there is
a constant `C`, depending only on `n`, `A`, `B` and `x`, such that for every `η ≥ 0`, every slack
`s ≥ 0` and every `r`: if `K^B_r(x) ≥ K^A_r(x) − s` then
`K^{B,D}_r(x) ≥ K^{A,D}_r(x) − s − C log₂(r+2) − C` with `D = capOracle n hn A x η r`. -/
theorem capOracle_retention (n : ℕ) (hn : 0 < n) (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ s : ℝ, 0 ≤ s → ∀ r : ℕ,
      (uPrecisionComplexityNat n A x r : ℝ) - s ≤ uPrecisionComplexityNat n B x r →
        (uPrecisionComplexityNat n (oracleJoin B (capOracle n hn A x η r)) x r : ℝ) ≥
          uPrecisionComplexityNat n (oracleJoin A (capOracle n hn A x η r)) x r - s -
            C * Real.logb 2 ((r : ℝ) + 2) - C := by
  obtain ⟨Cr, hCr0, hRet⟩ := advisedCap_retention_at n hn A B hAB x
  obtain ⟨cA, hcA⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison n A
  obtain ⟨cB, hcB⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison n B
  obtain ⟨uA, huA⟩ := exists_uPrecisionComplexityNat_advised_comparison n A
  obtain ⟨uB, huB⟩ := exists_uPrecisionComplexityNat_advised_comparison n B
  obtain ⟨ci, hci⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n A
  set K0 : ℕ := precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius 0) with hK0
  refine ⟨Cr + cA + cB + uA + uB + ci + K0, by positivity, fun η hη s hs r hhyp => ?_⟩
  set σ := advisedCapAdvice n hn A x η r with hσ
  have hD : capOracle n hn A x η r = finiteAdviceOracle σ := rfl
  rw [hD]
  have hRetR := hRet η
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hAD : (uPrecisionComplexityNat n (oracleJoin A (finiteAdviceOracle σ)) x r : ℝ) ≤
      advisedPrecisionComplexityNat n A x r σ + uA := by exact_mod_cast (huA σ x r).1
  have hBD : (advisedPrecisionComplexityNat n B x r σ : ℝ) ≤
      uPrecisionComplexityNat n (oracleJoin B (finiteAdviceOracle σ)) x r + uB := by
    exact_mod_cast (huB σ x r).2
  have hcoef : (0 : ℝ) ≤ (Cr + cA + cB + uA + uB + ci + K0 : ℝ) * L := by positivity
  have hcoef' : (0 : ℝ) ≤ (cA + cB + uA + uB + ci + K0 : ℝ) * L := by positivity
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hprec : precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) = K0 := by
      rw [hr]
    have h0 := hci σ x r
    rw [hprec] at h0
    have h0R : (advisedPrecisionComplexityNat n A x r σ : ℝ) ≤ K0 + ci := by exact_mod_cast h0
    have hnn : (0 : ℝ) ≤ uPrecisionComplexityNat n (oracleJoin B (finiteAdviceOracle σ)) x r :=
      Nat.cast_nonneg _
    linarith
  · have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    set ε : ℝ := (s + cA + cB) / r with hε
    have hεr : ε * r = s + cA + cB := by rw [hε]; field_simp
    have hA2 : (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) ≤
        uPrecisionComplexityNat n A x r + cA := by exact_mod_cast (hcA x r).2
    have hB1 : (uPrecisionComplexityNat n B x r : ℝ) ≤
        precisionComplexityNat (euclideanPresentation n) B x (dyadicRadius r) + cB := by
      exact_mod_cast (hcB x r).1
    have hlib : (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) -
        ε * r ≤ precisionComplexityNat (euclideanPresentation n) B x (dyadicRadius r) := by
      rw [hεr]; linarith
    have hconc := hRetR ε hη r hlib
    rw [← hσ, hεr] at hconc
    have hcoefR : (0 : ℝ) ≤ Cr * L := by positivity
    linarith

/-- **Capping oracle, clause (iii), with `B = A ⊕ B'`.** The oracle `(A, B')` of the prints is
the join `A ⊕ B'`; no reducibility hypothesis is needed. The constant depends on `n`, `A`, `B'`,
`x` only. -/
theorem capOracle_retention_join (n : ℕ) (hn : 0 < n) (A B' : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ s : ℝ, 0 ≤ s → ∀ r : ℕ,
      (uPrecisionComplexityNat n A x r : ℝ) - s ≤
          uPrecisionComplexityNat n (oracleJoin A B') x r →
        (uPrecisionComplexityNat n (oracleJoin (oracleJoin A B') (capOracle n hn A x η r))
            x r : ℝ) ≥
          uPrecisionComplexityNat n (oracleJoin A (capOracle n hn A x η r)) x r - s -
            C * Real.logb 2 ((r : ℝ) + 2) - C :=
  capOracle_retention n hn A (oracleJoin A B') (oracle_joins A B') x

/-- **Capping oracle, clause (iii), printed form, uniform model.** For every oracle `B'` and
every hypothesis constant `c` there is a constant `C`, depending only on `n`, `A`, `B'`, `x` and
`c`, such that for every `η ≥ 0` and every `r`: if
`K^{A,B'}_r(x) ≥ K^A_r(x) − c log₂(r+2) − c` then
`K^{A,B',D}_r(x) ≥ K^{A,D}_r(x) − C log₂(r+2) − C` with `D = capOracle n hn A x η r`. -/
theorem capOracle_retention_log (n : ℕ) (hn : 0 < n) (A B' : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ r : ℕ,
      (uPrecisionComplexityNat n (oracleJoin A B') x r : ℝ) ≥
          uPrecisionComplexityNat n A x r - c * Real.logb 2 ((r : ℝ) + 2) - c →
        (uPrecisionComplexityNat n (oracleJoin (oracleJoin A B') (capOracle n hn A x η r))
            x r : ℝ) ≥
          uPrecisionComplexityNat n (oracleJoin A (capOracle n hn A x η r)) x r -
            C * Real.logb 2 ((r : ℝ) + 2) - C := by
  obtain ⟨C, hC0, hRet⟩ := capOracle_retention_join n hn A B' x
  refine ⟨C + |c|, by positivity, fun η hη r hhyp => ?_⟩
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hcL : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL
  have hs : 0 ≤ |c| * L + |c| := by positivity
  have h := hRet η hη (|c| * L + |c|) hs r (by linarith [le_abs_self c])
  have hexp : (C + |c|) * L = C * L + |c| * L := by ring
  linarith

end Kolmogorov.PointToSet
