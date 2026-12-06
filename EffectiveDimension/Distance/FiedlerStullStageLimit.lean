/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageChain

/-!
# The nested marker stages and their limit point

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. Starting from the parent `(0, 0)` the
existence of a good stage at every admissible parent produces, by dependent choice, a sequence
of stage centres `c m` of stage number `m + 1`, each good over the fine centre and ceiling of
the previous one. The closed balls of radius `2^(-(k+2))` around the fine centres are nested,
compact and nonempty, so they have a common point `y`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology

noncomputable section

/-- The fine centre of the previous stage, or the zero vector before the first stage. -/
def chainParentR (c : ∀ m, StageCentre (m + 1)) : ℕ → (Fin 2 → ℚ)
  | 0 => fun _ => 0
  | m + 1 => (c m).R

/-- The ceiling of the previous stage, or zero before the first stage. -/
def chainParentP (c : ∀ m, StageCentre (m + 1)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageCeiling (c m).L

/-- Dependent choice of the good stages along admissible parents. -/
theorem exists_stage_chain (A : Set ℕ) :
    ∃ (C₁ C₃ : ℕ) (c : ∀ m, StageCentre (m + 1)),
      (∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m)) ∧
      ∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) C₁ C₃ := by
  obtain ⟨C₁, C₃, hex⟩ := exists_stage_good A
  have hstep : ∀ (m : ℕ) (s : (Fin 2 → ℚ) × ℕ), ParentOK (m + 1) s.1 s.2 →
      ∃ c : StageCentre (m + 1), StageGood A (m + 1) s.1 s.2 c C₁ C₃ :=
    fun m s hs => hex (m + 1) (by omega) s.1 s.2 hs
  choose cc hcc using hstep
  have hinv0 : ParentOK (0 + 1) (fun _ : Fin 2 => (0 : ℚ)) 0 := by
    refine ⟨fun t => ⟨0, by simp⟩, ?_⟩
    simp
  let S : (m : ℕ) → {s : (Fin 2 → ℚ) × ℕ // ParentOK (m + 1) s.1 s.2} := fun m =>
    Nat.rec (⟨((fun _ => 0 : Fin 2 → ℚ), 0), hinv0⟩ :
        {s : (Fin 2 → ℚ) × ℕ // ParentOK (0 + 1) s.1 s.2})
      (fun m sm => ⟨((cc m sm.1 sm.2).R, stageCeiling (cc m sm.1 sm.2).L),
        (hcc m sm.1 sm.2).parentOK_next (by omega)⟩) m
  let c : ∀ m, StageCentre (m + 1) := fun m => cc m (S m).1 (S m).2
  have hR : ∀ m, chainParentR c m = (S m).1.1 := by
    intro m; cases m <;> rfl
  have hP : ∀ m, chainParentP c m = (S m).1.2 := by
    intro m; cases m <;> rfl
  refine ⟨C₁, C₃, c, fun m => ?_, fun m => ?_⟩
  · rw [hR, hP]; exact (S m).2
  · rw [hR, hP]; exact hcc m (S m).1 (S m).2

/-- The nested stages have a common point. -/
theorem exists_stage_limit (A : Set ℕ) :
    ∃ (C₁ C₃ : ℕ) (c : ∀ m, StageCentre (m + 1)) (y : PlanePoint),
      (∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m)) ∧
      (∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) C₁ C₃) ∧
      ∀ m, dist y ((euclideanPresentation 2).ι (ratVecCode (c m).R)) ≤
        dyadicRadius (stageCeiling (c m).L + 2) := by
  obtain ⟨C₁, C₃, c, hpar, hgood⟩ := exists_stage_chain A
  let B : ℕ → Set PlanePoint := fun m =>
    Metric.closedBall ((euclideanPresentation 2).ι (ratVecCode (c m).R))
      (dyadicRadius (stageCeiling (c m).L + 2))
  have hnest : ∀ m, B (m + 1) ⊆ B m := by
    intro m y hy
    have hy' : dist y ((euclideanPresentation 2).ι (ratVecCode (c (m + 1)).R)) ≤
        dyadicRadius (stageCeiling (c (m + 1)).L + 2) := hy
    have hn := (hgood (m + 1)).nested (by omega) (by
      have := (hpar (m + 1)).small
      show chainParentP c (m + 1) ≤ stageScale (m + 1 + 1)
      omega) hy'
    exact hn
  have hne : ∀ m, (B m).Nonempty := fun m =>
    ⟨_, Metric.mem_closedBall_self (by unfold dyadicRadius; positivity)⟩
  have hcomp : IsCompact (B 0) := isCompact_closedBall _ _
  have hclosed : ∀ m, IsClosed (B m) := fun m => Metric.isClosed_closedBall
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hnest
    hne hcomp hclosed
  exact ⟨C₁, C₃, c, y, hpar, hgood, fun m => Set.mem_iInter.mp hy m⟩

end

end Kolmogorov.PointToSet
