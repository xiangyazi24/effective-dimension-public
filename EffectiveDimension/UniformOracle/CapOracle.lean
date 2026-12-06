/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleProfile
import EffectiveDimension.UniformOracle.CapOraclePointOracle
import EffectiveDimension.UniformOracle.CapOracleRetention
import EffectiveDimension.UniformOracle.CapOracleRemoval

/-!
# The capping lemmas in oracle form, uniform model

One statement per paper lemma:

* `lutzStull_capLemma_uniformOracle`: Lutz–Stull, arXiv:1711.02124v2, capping lemma (library
  label "Lemma 3.4"; arXiv HTML Lemma 8), clauses (i), (ii-a), (ii-b);
* `lutzStull_capRetention_uniformOracle`: the retention step (library label "Lemma 3.5");
* `fiedlerStull_lemma7_uniformOracle`: Fiedler–Stull, arXiv:2411.16001v2, Lemma 7, all four parts;
* `stullPinned_lemma11_uniformOracle`: Stull, arXiv:2207.12501v2, Lemma 11, all four parts.

Each gives a family of oracles `D η r` (the finite advice oracle of the cap advice, so `D`
depends only on `A`, `n`, `x`, `η`, `r`), and the constants are quantified before `η` and `r`,
hence before `D`. All complexities, including the base-oracle ones, are in the uniform model.
-/

namespace Kolmogorov.PointToSet

/-- The clauses (i), (ii-a), (ii-b), (iv) of the capping lemma for one oracle family `D`, with a
common constant quantified before `η` and `r`. -/
def CapOracleClauses (m n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n))
    (D : ℝ → ℕ → Set ℕ) (withRemoval : Prop → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ r : ℕ,
    -- (i) profile
    (∀ t : ℕ, t ≤ r →
      |(uPrecisionComplexityNat n (oracleJoin A (D η r)) x t : ℝ) -
          min (η * r) (uPrecisionComplexityNat n A x t : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
    -- (ii-a) conditional preservation
    (∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℕ),
      |(uConditionalPrecisionComplexityNat m n (oracleJoin A (D η r)) y x t r : ℝ) -
          (uConditionalPrecisionComplexityNat m n A y x t r : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
    -- (ii-b) point-oracle preservation
    (∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℕ),
      |(uPrecisionComplexityNat m (oracleJoin (oracleJoin A (pointOracle x)) (D η r)) y t : ℝ) -
          (uPrecisionComplexityNat m (oracleJoin A (pointOracle x)) y t : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
    -- (iv) removal, positive-part reading (when requested)
    withRemoval (∀ (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) (t : ℕ),
      (uConditionalPrecisionComplexityNat n m A u w r t : ℝ) ≤
        uConditionalPrecisionComplexityNat n m (oracleJoin A (D η r)) u w r t +
          max 0 ((uPrecisionComplexityNat n A x r : ℝ) - η * r) +
          C * Real.logb 2 ((r : ℝ) + 2) + C)

/-- Clause (iii) of the capping lemma, printed form: for every oracle `B` and hypothesis
constant `c` there is a constant chosen before `η` and `r`. -/
def CapOracleRetentionClause (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n))
    (D : ℝ → ℕ → Set ℕ) : Prop :=
  ∀ (B : Set ℕ) (c : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ r : ℕ,
    (uPrecisionComplexityNat n (oracleJoin A B) x r : ℝ) ≥
        uPrecisionComplexityNat n A x r - c * Real.logb 2 ((r : ℝ) + 2) - c →
      (uPrecisionComplexityNat n (oracleJoin (oracleJoin A B) (D η r)) x r : ℝ) ≥
        uPrecisionComplexityNat n (oracleJoin A (D η r)) x r -
          C * Real.logb 2 ((r : ℝ) + 2) - C

/-- The capping lemma with all four parts, for the oracle family `capOracle`. -/
theorem capOracle_all_clauses (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    CapOracleClauses m n A x (capOracle n hn A x) id ∧
      CapOracleRetentionClause n A x (capOracle n hn A x) := by
  refine ⟨?_, fun B c => capOracle_retention_log n hn A B x c⟩
  obtain ⟨C₁, hC₁, h₁⟩ := capOracle_profile n hn A x
  obtain ⟨C₂, hC₂, h₂⟩ := capOracle_conditional m n hm hn A x
  obtain ⟨C₃, hC₃, h₃⟩ := capOracle_pointOracle m n hn A x
  obtain ⟨C₄, hC₄, h₄⟩ := capOracle_removal n m n hn hm hn A x
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun η hη r => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := capLogScale_nonneg r
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      a * Real.logb 2 ((r : ℝ) + 2) + a ≤ b * Real.logb 2 ((r : ℝ) + 2) + b :=
    fun ha hab => add_le_add (mul_le_mul_of_nonneg_right hab hL) hab
  refine ⟨fun t ht => (h₁ η hη r t ht).trans (hmono hC₁ (by linarith)),
    fun y t => (h₂ η hη y t r).trans (hmono hC₂ (by linarith)),
    fun y t => (h₃ η hη y t r).trans (hmono hC₃ (by linarith)), ?_⟩
  intro u w t
  have h := h₄ η hη r u w r t
  have := hmono hC₄ (show C₄ ≤ C₁ + C₂ + C₃ + C₄ by linarith)
  linarith

/-- **Lutz–Stull, arXiv:1711.02124v2, capping lemma ("Lemma 3.4"; arXiv Lemma 8), oracle form in
the uniform model.** There is an oracle family `D η r`, depending only on `A`, `n`, `x`, `η`,
`r`, such that clauses (i), (ii-a) and (ii-b) hold with one constant chosen before `η`, `r` and
`D`. The print has no base oracle (take `A = ∅`) and `η ∈ ℚ ∩ [0, dim x]`; here `A` is arbitrary
and `η` any real `≥ 0`. -/
theorem lutzStull_capLemma_uniformOracle (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice n hn A x η r)) ∧
      CapOracleClauses m n A x D (fun _ => True) := by
  refine ⟨capOracle n hn A x, fun _ _ => rfl, ?_⟩
  obtain ⟨C, hC, h⟩ := (capOracle_all_clauses m n hm hn A x).1
  exact ⟨C, hC, fun η hη r =>
    ⟨(h η hη r).1, (h η hη r).2.1, (h η hη r).2.2.1, trivial⟩⟩

/-- **Lutz–Stull, arXiv:1711.02124v2, retention after capping ("Lemma 3.5"), oracle form in the
uniform model.** For the same oracle family, if `K^{A,B}_r(x) ≥ K^A_r(x) − c log₂(r+2) − c` then
`K^{A,B,D}_r(x) ≥ K^{A,D}_r(x) − C log₂(r+2) − C`, with `C` depending on `n`, `A`, `x`, `B`, `c`
only. The slack form `capOracle_retention` also covers the `εr` hypothesis. -/
theorem lutzStull_capRetention_uniformOracle (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice n hn A x η r)) ∧
      CapOracleRetentionClause n A x D :=
  ⟨capOracle n hn A x, fun _ _ => rfl, fun B c => capOracle_retention_log n hn A B x c⟩

/-- **Fiedler–Stull, arXiv:2411.16001v2, Lemma 7, oracle form in the uniform model.** One oracle
family `D η r = D(A, n, r, x, η)` satisfies (1) the profile, (2) conditional and point-oracle
preservation, (3) retention, (4) removal (positive-part reading), with constants chosen before
`η`, `r` and `D`. -/
theorem fiedlerStull_lemma7_uniformOracle (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice n hn A x η r)) ∧
      CapOracleClauses m n A x D id ∧ CapOracleRetentionClause n A x D :=
  ⟨capOracle n hn A x, fun _ _ => rfl, capOracle_all_clauses m n hm hn A x⟩

/-- **Stull, arXiv:2207.12501v2, Lemma 11, oracle form in the uniform model.** The same four
clauses as Fiedler–Stull Lemma 7. The print has `x ∈ ℝ²` and no base oracle; this statement is
relativized to an arbitrary `A` (take `A = ∅`, `n = 2` for the print). -/
theorem stullPinned_lemma11_uniformOracle (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice n hn A x η r)) ∧
      CapOracleClauses m n A x D id ∧ CapOracleRetentionClause n A x D :=
  fiedlerStull_lemma7_uniformOracle m n hm hn A x

end Kolmogorov.PointToSet
