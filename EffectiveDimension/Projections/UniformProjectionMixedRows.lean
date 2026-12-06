/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformBootstrapPremises

/-! # Rounding: keep green accounting separate from the local interval color -/

namespace Kolmogorov.PointToSet

open scoped Topology

noncomputable section

/-- For applying the exact local rows, use yellow on a rounded green
interval. The green tag is retained by the bootstrap partition. -/
def stullRoundedLocalColor (colors : ℕ → StullBootstrapColor) (i : ℕ) :
    StullBootstrapColor :=
  if colors i = .green then .yellow else colors i

/-- Exact yellow/teal local estimates apply to the recolored partition. -/
theorem stullRoundedLocalColor_admissible
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hy : ∀ i : ℕ, i < P.pieces →
      colors i ≠ .teal →
      PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i+1)))
    (ht : ∀ i : ℕ, i < P.pieces →
      colors i = .teal →
      PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i+1))) :
    StullPrecisionIntervalColors A x P (stullRoundedLocalColor colors) := by
  intro i hi
  cases h : colors i with
  | yellow => simpa [stullRoundedLocalColor, h] using hy i hi (by simp [h])
  | teal => simpa [stullRoundedLocalColor, h] using ht i hi h
  | green => simpa [stullRoundedLocalColor, h] using hy i hi (by simp [h])

/-- Move the (at most γ) excess of recolored green pieces into the
per-piece cost tolerance. Green length is untouched. -/
def stullBootstrapRows_of_rounded_colors
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (H η κ γ χ : ℝ) (hγ : 0 ≤ γ)
    (hChain : H ≤ (∑ i ∈ Finset.range P.pieces,
      stullProjectionBadContribution A x P
        (stullPrecisionBadTag (stullRoundedLocalColor colors)) i) + χ)
    (hSelf : ∀ i : ℕ, i < P.pieces →
      stullProjectionBadContribution A x P
        (stullPrecisionBadTag (stullRoundedLocalColor colors)) i ≤
      (P.toBootstrap (stullPrecisionAffineProfile A x)
        (stullRoundedLocalColor colors)).badContribution i + η)
    (hGrowth : ∀ i : ℕ, i < P.pieces →
      (P.toBootstrap (stullPrecisionAffineProfile A x) colors).increment i ≤
        2 * (P.toBootstrap (stullPrecisionAffineProfile A x) colors).length i + κ)
    (hGreen : ∀ i : ℕ, i < P.pieces → colors i = .green →
      |(P.toBootstrap (stullPrecisionAffineProfile A x) colors).increment i -
        (P.toBootstrap (stullPrecisionAffineProfile A x) colors).length i| ≤ γ) :
    StullBootstrapRows (P.toBootstrap (stullPrecisionAffineProfile A x) colors)
      H (η + γ) κ γ χ := by
  let B := P.toBootstrap (stullPrecisionAffineProfile A x) colors
  have hPointwise : ∀ i : ℕ, i < P.pieces →
      stullProjectionBadContribution A x P
        (stullPrecisionBadTag (stullRoundedLocalColor colors)) i ≤
      B.badContribution i + (η + γ) := by
    intro i hi
    refine (hSelf i hi).trans ?_
    change (if stullRoundedLocalColor colors i = .yellow then
        B.increment i - B.length i else 0) + η ≤
      (if colors i = .yellow then B.increment i - B.length i else 0) + (η + γ)
    cases hc : colors i with
    | yellow => simp [stullRoundedLocalColor, hc, hγ]
    | teal => simp [stullRoundedLocalColor, hc, hγ]
    | green =>
      have hg := (abs_le.mp (hGreen i hi hc)).2
      simp [stullRoundedLocalColor, hc]
      linarith
  refine {
    cost := fun i => B.badContribution i + (η + γ)
    chain := ?_
    yellow := ?_
    teal := ?_
    green := ?_
    growth := hGrowth
    green_increment := hGreen
  }
  · exact hChain.trans (add_le_add
      (Finset.sum_le_sum (fun i hi => hPointwise i (Finset.mem_range.mp hi))) le_rfl)
  · intro i _ hc
    change B.color i = .yellow at hc
    change B.badContribution i + (η + γ) ≤ B.increment i - B.length i + (η + γ)
    simp [StullBootstrapPartition.badContribution, hc]
  · intro i _ hc
    change B.color i = _ at hc
    simp [StullBootstrapPartition.badContribution, hc]
  · intro i _ hc
    change B.color i = _ at hc
    simp [StullBootstrapPartition.badContribution, hc]

end

end Kolmogorov.PointToSet
