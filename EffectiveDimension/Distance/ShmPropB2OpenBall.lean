/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmPropB2Printed
import Mathlib.Tactic.Tauto

/-! # Shmerkin, Proposition B.2 with open-ball plates

The conclusion is unchanged if the plates are clipped to the open unit
ball. Boundary pins need no excluded plate, and boundary points in the
support of the second measure remain in the compact retained relation.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- An open-ball plate in Shmerkin, Proposition B.2. -/
def shmOpenPlate {d : ℕ} (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d))
    (r : ℝ) : Set (ShmPoint d) :=
  shmPlaneTube p U r ∩ ball 0 1

/-- The literal conclusion of Shmerkin, Proposition B.2 with plates
clipped to the open unit ball. -/
def ShmB2OpenBallConclusion {d : ℕ} (k : ℕ) (μ ν : Measure (ShmPoint d))
    (κ α η δ : ℝ) : Prop :=
  ∃ (E : Set (ShmPoint d)) (P : ShmPoint d → Set (ShmPoint d)),
    E ⊆ μ.support ∧ IsCompact E ∧ μ Eᶜ ≤ ENNReal.ofReal (δ ^ (κ * α / 2)) ∧
    IsCompact {z : ShmPoint d × ShmPoint d | z.1 ∈ E ∧ z.2 ∈ ν.support \ P z.1} ∧
    (∀ x ∈ E, P x = ∅ ∨ ∃ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)),
      Module.finrank ℝ U = k ∧ x ∈ shmOpenPlate p U (δ ^ (η / 2)) ∧
      P x = shmOpenPlate p U (δ ^ (η / 2))) ∧
    ∀ x ∈ E, ∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)),
      Module.finrank ℝ U = k → x ∈ shmOpenPlate p U δ →
      (shmOpenPlate p U δ ∩ (ν.support \ P x)).Nonempty →
      ν (shmOpenPlate p U δ) ≤ ENNReal.ofReal (δ ^ η)

private theorem shmB2_openBall_of_closedBall {d k : ℕ} {μ ν : Measure (ShmPoint d)}
    {κ α η δ : ℝ} (hνB : ν (closedBall 0 1)ᶜ = 0)
    (h : ShmB2Conclusion k μ ν κ α η δ) :
    ShmB2OpenBallConclusion k μ ν κ α η δ := by
  classical
  obtain ⟨E, P, hEs, hEc, hEm, hRel, hP, hW⟩ := h
  let B : Set (ShmPoint d) := ball 0 1
  let P' : ShmPoint d → Set (ShmPoint d) := fun x => if x ∈ B then P x ∩ B else ∅
  have hνc : IsCompact ν.support := (isCompact_closedBall 0 1).of_isClosed_subset
    Measure.isClosed_support (Measure.support_subset_of_isClosed isClosed_closedBall
      (mem_ae_iff.mpr hνB))
  have hBc : IsClosed Bᶜ := isOpen_ball.isClosed_compl
  refine ⟨E, P', hEs, hEc, hEm, ?_, ?_, ?_⟩
  · let R : Set (ShmPoint d × ShmPoint d) :=
      {z | z.1 ∈ E ∧ z.2 ∈ ν.support \ P z.1}
    have hEq : {z : ShmPoint d × ShmPoint d | z.1 ∈ E ∧ z.2 ∈ ν.support \ P' z.1} =
        (R ∪ E ×ˢ (ν.support \ B)) ∪ (E \ B) ×ˢ ν.support := by
      ext z
      change (z.1 ∈ E ∧ z.2 ∈ ν.support ∧ z.2 ∉ P' z.1) ↔
        ((z.1 ∈ E ∧ z.2 ∈ ν.support ∧ z.2 ∉ P z.1) ∨
          (z.1 ∈ E ∧ z.2 ∈ ν.support ∧ z.2 ∉ B)) ∨
          ((z.1 ∈ E ∧ z.1 ∉ B) ∧ z.2 ∈ ν.support)
      by_cases hx : z.1 ∈ B <;> by_cases hy : z.2 ∈ B <;>
        simp [P', hx, hy] <;> tauto
    rw [hEq]
    have hRc : IsCompact R := hRel
    exact (hRc.union (hEc.prod (hνc.inter_right hBc))).union
      ((hEc.inter_right hBc).prod hνc)
  · intro x hx
    by_cases hxB : x ∈ B
    · rcases hP x hx with hp | ⟨p, U, hU, hxP, hp⟩
      · left
        simp [P', hxB, hp]
      · right
        refine ⟨p, U, hU, ⟨hxP.1, hxB⟩, ?_⟩
        rw [show P' x = P x ∩ B by simp [P', hxB], hp]
        ext z
        constructor
        · rintro ⟨⟨hzT, _⟩, hzB⟩
          exact ⟨hzT, hzB⟩
        · rintro ⟨hzT, hzB⟩
          exact ⟨⟨hzT, ball_subset_closedBall hzB⟩, hzB⟩
    · left
      simp [P', hxB]
  · intro x hx p U hU hxW hmeet
    have hxB : x ∈ B := hxW.2
    have hsub : shmOpenPlate p U δ ⊆ shmPlate p U δ :=
      fun _ hz => ⟨hz.1, ball_subset_closedBall hz.2⟩
    obtain ⟨y, hyW, hyS, hyNot⟩ := hmeet
    have hyP : y ∉ P x := by
      intro hy
      apply hyNot
      simpa only [P', ite_eq_left hxB] using (show y ∈ P x ∩ B from ⟨hy, hyW.2⟩)
    exact (measure_mono hsub).trans
      (hW x hx p U hU (hsub hxW) ⟨y, hsub hyW, hyS, hyP⟩)

/-- Shmerkin, Proposition B.2, with the alternative open-unit-ball convention
for plates. The measures may still be concentrated on the closed unit ball,
which is a weaker hypothesis than concentration on the open unit ball. -/
theorem shm_prop_B2_openBall {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (d k : ℕ), 1 ≤ k → k < d →
      ∀ (η Cμ Cν : ℝ), η ≤ η₀ → 0 < Cμ → 0 < Cν →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ (μ ν : Measure (ShmPoint d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
            μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
            (∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k - 1 →
              ∀ r : ℝ, 0 < r → r ≤ 1 →
                μ (shmPlaneTube p U r) ≤ ENNReal.ofReal (Cμ * r ^ α)) →
            (∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k - 1 →
              ν (shmPlaneTube p U δ) ≤ ENNReal.ofReal (Cν * δ ^ κ)) →
            ShmB2OpenBallConclusion k μ ν κ α η δ := by
  obtain ⟨η₀, hη₀, hη⟩ := shm_prop_B2_printed hκ hα
  refine ⟨η₀, hη₀, ?_⟩
  intro d k hk hkd η Cμ Cν hη' hCμ hCν
  obtain ⟨δ₀, hδ₀, hδ⟩ := hη d k hk hkd η Cμ Cν hη' hCμ hCν
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ0 hδle μ ν _ _ hμB hνB hμ hν
  exact shmB2_openBall_of_closedBall hνB (hδ δ hδ0 hδle μ ν hμB hνB hμ hν)

end Kolmogorov.PointToSet
