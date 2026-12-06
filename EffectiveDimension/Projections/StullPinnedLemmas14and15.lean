/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreBudget
import EffectiveDimension.Projections.FiniteFibreSeparateCentres
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Projections.StullPinnedLemma4

/-!
# Stull, pinned distances, Lemmas 14 and 15 (printed approximate hypotheses)

Stull, "Pinned Distance Sets Using Effective Dimension" (arXiv:2207.12501v2), Section 3.1.
Fix `x ∈ ℝ²`, `C ∈ ℕ`, `ε > 0`, and let `r` be large (depending on `ε`).

* **Lemma 14.** If (i) `K^x_s(e) ≥ s − C log r` for all `s ≤ r − t`, and (ii)
  `K_{s,t}(x) ≥ s − t − εr` for all `t ≤ s ≤ r`, then
  `K_{r,r,t}(x | p_e x, e, x) ≤ K_{r,t}(x | x) − (r − t) + 7εr`.
* **Lemma 15.** If (i) holds and (ii') `K_{r,s}(x) ≤ r − s + εr` for all `t ≤ s ≤ r`, then
  `K_{r,r,t}(x | p_e x, e, x) ≤ 7εr`.

Here `K_{r,r,t}(x | p_e x, e, x)` is the complexity of `x` at precision `r` given `p_e x`
and `e` at precision `r` and `x` at precision `t` (`finiteFibreSeparateComplexityNat`).
Everything is relativized to a base oracle `A`; `A = ∅` is the print.
The statement was read from a web fetch of the arXiv PDF, whose text drops minus signs;
they were restored from context.

Route: (i) gives the finite-conditioned direction hypothesis through the point-oracle
comparison `euclideanPointOracle_le_conditionalPrecision`; the budgeted yellow/teal estimate
`finiteFibre_yellow_teal_budget` with slack `γ = εr` gives the bound with `2εr` (yellow) or
`εr` (teal) plus `O(log r)`, which is below `7εr` for large `r`.
-/

namespace Kolmogorov.PointToSet

private theorem spl_dir (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (e : PlanePoint) (t r : ℕ), 1 ≤ r →
      (∀ s : ℕ, s ≤ r - t →
        (s : ℝ) - C * Real.logb 2 (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      ∀ u : ℕ, u ≤ r - t →
        1 * (u : ℝ) - c * finiteFibreAllowance r ≤ finiteFibreConditionCost A e x u r := by
  obtain ⟨C', c', hC', hc', hP⟩ :=
    euclideanPointOracle_le_conditionalPrecision 2 2 (by norm_num) (by norm_num) A x
  refine ⟨C + C' + c', by positivity, ?_⟩
  intro e t r hr hI u hu
  have h1 := hI u hu
  have h2 := hP e u r (le_trans hu (Nat.sub_le r t))
  simp only [euclideanPointOracle] at h2
  have hlog : Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr) (by linarith)
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hCN : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hU : finiteFibreAllowance r = Real.logb 2 ((r : ℝ) + 2) + 1 := rfl
  have hcost : finiteFibreConditionCost A e x u r =
      (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A e x u r : ℝ) := rfl
  rw [hU, hcost]
  have hClog := mul_le_mul_of_nonneg_left hlog hCN
  nlinarith

/-- **Stull (2022), Lemma 14** (yellow intervals, printed approximate hypotheses). -/
theorem stull_pinned_lemma14 (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → 1 ≤ t → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t →
        (s : ℝ) - C * Real.logb 2 (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        (s : ℝ) - t - ε * r ≤ finiteFibreConditionCost A x x s t) →
      (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤
        finiteFibreConditionCost A x x r t - ((r : ℝ) - t) + 7 * ε * r := by
  obtain ⟨c, hc, hDir⟩ := spl_dir A x C
  obtain ⟨D, hD, hB⟩ := finiteFibre_yellow_teal_budget A x 1 c one_pos hc
  obtain ⟨S, hS, hSep⟩ := finiteFibre_separate_le_joint A
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (D + S) ε hε
  refine ⟨max R 1, ?_⟩
  intro e t r he ht htr hr hI hII
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hεr : 0 ≤ ε * r := by positivity
  obtain ⟨hY, -⟩ := hB e t r (finiteFibreAllowance r) (ε * r) he ht htr le_rfl hεr
    (hDir e t r hr1 hI)
  have hY' := hY (fun s hts hsr => by
    have h := hII s hts hsr
    have hcast : ((s - t : ℕ) : ℝ) = (s : ℝ) - t := by
      rw [Nat.cast_sub hts]
    rw [hcast]; linarith)
  have hsep := hSep x e r t
  have hlog := hR r (le_trans (le_max_left _ _) hr)
  have hcast : ((r - t : ℕ) : ℝ) = (r : ℝ) - t := by rw [Nat.cast_sub htr]
  rw [hcast] at hY'
  have hU : finiteFibreAllowance r = Real.logb 2 ((r : ℝ) + 2) + 1 := rfl
  have hUeq : (D + S) * finiteFibreAllowance r =
      (D + S) * Real.logb 2 ((r : ℝ) + 2) + (D + S) := by rw [hU]; ring
  nlinarith

/-- **Stull (2022), Lemma 15** (teal intervals, printed approximate hypotheses). -/
theorem stull_pinned_lemma15 (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → 1 ≤ t → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t →
        (s : ℝ) - C * Real.logb 2 (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        finiteFibreConditionCost A x x r s ≤ (r : ℝ) - s + ε * r) →
      (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤ 7 * ε * r := by
  obtain ⟨c, hc, hDir⟩ := spl_dir A x C
  obtain ⟨D, hD, hB⟩ := finiteFibre_yellow_teal_budget A x 1 c one_pos hc
  obtain ⟨S, hS, hSep⟩ := finiteFibre_separate_le_joint A
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (D + S) ε hε
  refine ⟨max R 1, ?_⟩
  intro e t r he ht htr hr hI hII
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hεr : 0 ≤ ε * r := by positivity
  obtain ⟨-, hT⟩ := hB e t r (finiteFibreAllowance r) (ε * r) he ht htr le_rfl hεr
    (hDir e t r hr1 hI)
  have hT' := hT (fun s hts hsr => by
    have h := hII s hts hsr
    have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - s := by rw [Nat.cast_sub hsr]
    rw [hcast]; linarith)
  have hsep := hSep x e r t
  have hlog := hR r (le_trans (le_max_left _ _) hr)
  have hU : finiteFibreAllowance r = Real.logb 2 ((r : ℝ) + 2) + 1 := rfl
  have hUeq : (D + S) * finiteFibreAllowance r =
      (D + S) * Real.logb 2 ((r : ℝ) + 2) + (D + S) := by rw [hU]; ring
  nlinarith

/-- Yellow interval `[t, r]` for `f(s) = K^A_s(x)`: `f(c) − f(t) ≥ c − t` for `t ≤ c ≤ r`. -/
def StullYellowInterval (A : Set ℕ) (x : PlanePoint) (t r : ℕ) : Prop :=
  ∀ c : ℕ, t ≤ c → c ≤ r →
    ((c : ℝ) - t) ≤
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius c) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius t) : ℝ)

/-- Teal interval `[t, r]` for `f(s) = K^A_s(x)`: `f(r) − f(c) ≤ r − c` for `t ≤ c ≤ r`. -/
def StullTealInterval (A : Set ℕ) (x : PlanePoint) (t r : ℕ) : Prop :=
  ∀ c : ℕ, t ≤ c → c ≤ r →
    (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius c) : ℝ) ≤
      (r : ℝ) - c

/-- **Stull (2022), Corollary 16.** Under (i), a yellow interval `[t, r]` gives
`K_{r,r,t}(x | p_e x, e, x) ≤ K_{r,t}(x | x) − (r − t) + εr`, and a teal interval gives
`K_{r,r,t}(x | p_e x, e, x) ≤ εr`, for all sufficiently large `r`. -/
theorem stull_pinned_corollary16 (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℕ),
      ‖e‖ = 1 → 1 ≤ t → t ≤ r → R ≤ r →
      (∀ s : ℕ, s ≤ r - t →
        (s : ℝ) - C * Real.logb 2 (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius s) : ℝ)) →
      (StullYellowInterval A x t r →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤
          finiteFibreConditionCost A x x r t - ((r : ℝ) - t) + ε * r) ∧
      (StullTealInterval A x t r →
        (finiteFibreSeparateComplexityNat A x e r t : ℝ) ≤ ε * r) := by
  intro ε hε
  have hε7 : 0 < ε / 7 := by positivity
  obtain ⟨R14, h14⟩ := stull_pinned_lemma14 A x C (ε / 7) hε7
  obtain ⟨R15, h15⟩ := stull_pinned_lemma15 A x C (ε / 7) hε7
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cU, hcU, hU⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A x
  obtain ⟨R1, hR1⟩ :=
    eventually_logarithmic_precision_bound (cU + |cL|) (ε / 7) hε7
  refine ⟨max (max R14 R15) R1, ?_⟩
  intro e t r he ht htr hr hI
  have hr14 : R14 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr15 : R15 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr1 : R1 ≤ r := le_trans (le_max_right _ _) hr
  have hlog := hR1 r hr1
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have habs : 0 ≤ |cL| := abs_nonneg cL
  have hcLabs : cL ≤ |cL| := le_abs_self cL
  refine ⟨fun hY => ?_, fun hT => ?_⟩
  · have h := h14 e t r he ht htr hr14 hI (fun s hts hsr => by
      have hy := hY s hts hsr
      have hl := hL x s t
      have hcost : finiteFibreConditionCost A x x s t =
          (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A x x s t : ℝ) :=
        rfl
      rw [hcost]
      nlinarith)
    nlinarith
  · have h := h15 e t r he ht htr hr15 hI (fun s hts hsr => by
      have hte := hT s hts hsr
      have hu := hU r s hsr
      have hcost : finiteFibreConditionCost A x x r s =
          (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A x x r s : ℝ) :=
        rfl
      rw [hcost]
      nlinarith)
    nlinarith

end Kolmogorov.PointToSet
