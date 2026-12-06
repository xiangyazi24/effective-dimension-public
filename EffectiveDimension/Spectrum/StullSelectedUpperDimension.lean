/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Dimension.Mayordomo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper dimension from selected precisions

Stull (2022), arXiv:2102.00134v3, Proposition 17.
A cofinal collection of selected copy-block precisions whose
complexity rates approach one plus the copying fraction suffices
for the upper bound on lower effective dimension.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability
open Kolmogorov.Gale (natRate liminf_natRate_le_of_frequently_linear_slack)

noncomputable section

/-- Stull (2022), Proposition 17, conditional on the intended
near-target selection in Lemma 15. For the actual point on the line,
eventually having a selected precision strictly above each copy cut
with normalized complexity within 1/j of 1+s implies that its lower
effective dimension is at most 1+s. Existence of a selected stream
for the general original fixed-cut construction remains open;
this theorem does not assert that existence or an all-precision
lower bound. -/
theorem stull2102_proposition17_of_selected_precisions
    (a b x s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (hmono : StrictMono h)
    (hNear : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → 0 < j →
      ∃ r : ℕ, slopeCopyCut s h j < r ∧ r ≤ h j ∧
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) -
          (1+s) * (r : ℝ)| < (r : ℝ) / (j : ℝ)) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 ≤ ENNReal.ofReal (1+s) := by
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r)
  have hindex : ∀ j : ℕ, j ≤ h j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hj : h j < h (j + 1) :=
          hmono (Nat.lt_succ_self j)
        omega
  obtain ⟨J, hSelect⟩ := hNear
  have hFrequent (u : ℝ) (hu : 1 + s < u) :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) ≤ u * (r : ℝ) := by
    refine frequently_atTop.2 ?_
    intro R
    have hgap : 0 < u - (1 + s) := sub_pos.mpr hu
    obtain ⟨M, hM⟩ := exists_nat_gt ((R : ℝ) / s)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (u - (1 + s)))
    let j : ℕ := max (max J 1) (max M N)
    have hjJ : J ≤ j := by
      dsimp only [j]
      omega
    have hjpos : 0 < j := by
      dsimp only [j]
      omega
    have hjM : M ≤ j := by
      dsimp only [j]
      omega
    have hjN : N ≤ j := by
      dsimp only [j]
      omega
    have hMh : (M : ℝ) ≤ (h j : ℝ) := by
      exact_mod_cast (hjM.trans (hindex j))
    have hscaled : (R : ℝ) < (h j : ℝ) * s :=
      (div_lt_iff₀ hs.1).mp (hM.trans_le hMh)
    have hcut : R ≤ slopeCopyCut s h j := by
      unfold slopeCopyCut
      apply Nat.le_floor
      simpa only [mul_comm (h j : ℝ) s] using hscaled.le
    have hjreal : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos
    have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjN
    have hprod : (1 : ℝ) < (j : ℝ) * (u - (1 + s)) :=
      (div_lt_iff₀ hgap).mp (hN.trans_le hNj)
    have hrecip : (1 : ℝ) / (j : ℝ) < u - (1 + s) :=
      (div_lt_iff₀ hjreal).2 (by
        rw [mul_comm]
        exact hprod)
    have hcoeff : 1 + s + 1 / (j : ℝ) ≤ u := by
      linarith only [hrecip]
    obtain ⟨r, hrstart, _, hclose⟩ := hSelect j hjJ hjpos
    change |(f r : ℝ) - (1 + s) * (r : ℝ)| <
      (r : ℝ) / (j : ℝ) at hclose
    have hcost : (f r : ℝ) - (1 + s) * (r : ℝ) <
        (r : ℝ) / (j : ℝ) := (abs_lt.mp hclose).2
    have hupper : (f r : ℝ) ≤ (1 + s + 1 / (j : ℝ)) * (r : ℝ) := by
      calc
        (f r : ℝ) ≤ (r : ℝ) / (j : ℝ) + (1 + s) * (r : ℝ) :=
          (sub_lt_iff_lt_add.mp hcost).le
        _ = (1 + s + 1 / (j : ℝ)) * (r : ℝ) := by ring
    have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    exact ⟨r, hcut.trans hrstart.le,
      hupper.trans (mul_le_mul_of_nonneg_right hcoeff hrnonneg)⟩
  have hRate : liminf (natRate f) atTop ≤ ENNReal.ofReal (1 + s) := by
    apply liminf_natRate_le_of_frequently_linear_slack f (1 + s) 0
    intro u hu
    simpa only [add_zero] using hFrequent u hu
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞)) atTop =
        liminf (fun r : ℕ => natRate f (r + 1)) atTop := rfl
    _ = liminf (natRate f) atTop := liminf_nat_add _ 1
    _ ≤ ENNReal.ofReal (1 + s) := hRate

end

end Kolmogorov.PointToSet
