/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracle

/-!
# Failure of universally quantified signed cap removal

Fiedler–Stull (arXiv:2408.00889v2), Lemma 9(iv).
At the zero point and cap level one, the non-removal clauses imply
that the universally quantified signed removal inequality fails.
This concerns the unrestricted cap-level domain, not a formulation
restricted to levels below the dimension of the capped point.
-/

namespace Kolmogorov.PointToSet

open Filter Asymptotics
open scoped ENNReal Computability

noncomputable section

/-- A fixed rational name of zero gives a uniform bound on its precision
complexity, as needed for the zero-point obstruction to unrestricted
signed removal in Fiedler–Stull, arXiv:2408.00889v2, Lemma 9(iv). -/
private theorem uniform_zero_precision_bounded :
    ∃ B : ℕ, ∀ r : ℕ,
      (uPrecisionComplexityNat 2 (∅ : Set ℕ) (0 : PlanePoint) r : ℝ) ≤ B := by
  let i : ℕ := @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) 0
  have hzero : (euclideanPresentation 2).ι i = (0 : PlanePoint) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext j
    simp [euclideanPresentation, i]
  let B : ℕ := uK (∅ : Set ℕ) (natBits (euclideanCanonicalIndex 2 i)) []
  refine ⟨B, fun r => ?_⟩
  have hi : dist ((euclideanPresentation 2).ι i) (0 : PlanePoint) <
      dyadicRadius r := by
    rw [hzero, dist_self]
    exact dyadicRadius_pos r
  have hprec : uPrecisionComplexity 2 (∅ : Set ℕ) (0 : PlanePoint) r ≤
      (B : ENat) := by
    unfold uPrecisionComplexity
    exact iInf₂_le_of_le i hi le_rfl
  have hnat : uPrecisionComplexityNat 2 (∅ : Set ℕ) (0 : PlanePoint) r ≤ B := by
    simpa only [uPrecisionComplexityNat, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hprec (ENat.natCast_ne_top B)
  exact_mod_cast hnat

/-- For Fiedler–Stull (arXiv:2408.00889v2), Lemma 9(iv), the signed
removal estimate on the unrestricted nonnegative cap-level domain fails
at zero, cap level one, and equal precisions. For every oracle family
satisfying the non-removal clauses and every nonnegative logarithmic
error constant, violations occur at arbitrarily large precisions. -/
theorem fiedlerStull2408_lemma9_signed_counterexample
    (D : ℝ → ℕ → Set ℕ)
    (hD : CapOracleClauses 2 2 (∅ : Set ℕ)
      (0 : PlanePoint) D (fun _ => True)) :
    ∀ C : ℝ, 0 ≤ C → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ 1 ≤ r ∧
      (uConditionalPrecisionComplexityNat 2 2 (∅ : Set ℕ)
        (0 : PlanePoint) (0 : PlanePoint) r r : ℝ) >
      (uConditionalPrecisionComplexityNat 2 2
        (oracleJoin (∅ : Set ℕ) (D 1 r))
        (0 : PlanePoint) (0 : PlanePoint) r r : ℝ) +
      (uPrecisionComplexityNat 2 (∅ : Set ℕ) (0 : PlanePoint) r : ℝ) -
      (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₀, hC₀, hclauses⟩ := hD
  obtain ⟨B, hB⟩ := uniform_zero_precision_bounded
  intro C hC R
  let M : ℝ := C + C₀ + (B : ℝ) + 1
  have hM : 0 < M := by
    dsimp [M]
    linarith only [hC, hC₀, Nat.cast_nonneg (α := ℝ) B]
  have hlog : Real.logb (2 : ℝ) =o[atTop] id :=
    Real.isLittleO_logb_id_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((isLittleO_iff.mp hlog)
    (show 0 < 1 / (4 * M) from one_div_pos.mpr (mul_pos (by norm_num) hM)))
  let r : ℕ := max (max R 2) (max ⌈T⌉₊ ⌈4 * M⌉₊)
  have hRr : R ≤ r := le_trans (le_max_left R 2) (le_max_left _ _)
  have hr₂ : 2 ≤ r := le_trans (le_max_right R 2) (le_max_left _ _)
  have hTr : ⌈T⌉₊ ≤ r :=
    le_trans (le_max_left _ ⌈4 * M⌉₊) (le_max_right _ _)
  have hMr : ⌈4 * M⌉₊ ≤ r :=
    le_trans (le_max_right ⌈T⌉₊ _) (le_max_right _ _)
  have hr₂' : (2 : ℝ) ≤ r := by exact_mod_cast hr₂
  have hTr' : T ≤ (r : ℝ) := Nat.ceil_le.mp hTr
  have hMr' : 4 * M ≤ (r : ℝ) := Nat.ceil_le.mp hMr
  have harg : 0 ≤ (r : ℝ) + 2 := by linarith only [hr₂']
  have hargT : T ≤ (r : ℝ) + 2 := by linarith only [hTr']
  have hsmall : |Real.logb 2 ((r : ℝ) + 2)| ≤
      (1 / (4 * M)) * ((r : ℝ) + 2) := by
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg harg] using
      hT ((r : ℝ) + 2) hargT
  have hlogle : Real.logb 2 ((r : ℝ) + 2) ≤ ((r : ℝ) + 2) / (4 * M) := by
    calc
      _ ≤ |Real.logb 2 ((r : ℝ) + 2)| := le_abs_self _
      _ ≤ (1 / (4 * M)) * ((r : ℝ) + 2) := hsmall
      _ = ((r : ℝ) + 2) / (4 * M) := by ring
  have hscaled := (le_div_iff₀ (show 0 < 4 * M by positivity)).mp hlogle
  have hscaled' : M * Real.logb 2 ((r : ℝ) + 2) ≤ ((r : ℝ) + 2) / 4 := by
    nlinarith only [hscaled]
  have hcoeff : C + C₀ ≤ M := by
    dsimp [M]
    linarith only [Nat.cast_nonneg (α := ℝ) B]
  have hprod := mul_le_mul_of_nonneg_right hcoeff (capLogScale_nonneg r)
  have hconst : (B : ℝ) + C + C₀ ≤ M := by
    dsimp [M]
    linarith
  have hbudget :
      (B : ℝ) + (C + C₀) * Real.logb 2 ((r : ℝ) + 2) + C + C₀ <
        (r : ℝ) := by
    calc
      _ ≤ M + M * Real.logb 2 ((r : ℝ) + 2) := by
        linarith only [hprod, hconst]
      _ ≤ M + ((r : ℝ) + 2) / 4 := by
        exact add_le_add_right hscaled' M
      _ < (r : ℝ) := by linarith only [hMr', hr₂']
  rw [add_mul] at hbudget
  have hpres := (abs_le.mp ((hclauses 1 (by norm_num) r).2.1
    (0 : PlanePoint) r)).2
  have hbound := hB r
  refine ⟨r, hRr, by omega, ?_⟩
  linarith only [hpres, hbound, hbudget]

end

end Kolmogorov.PointToSet
