/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DaviesBlocks
import EffectiveDimension.Projections.DaviesPrecision
import EffectiveDimension.Optimal.CHNonoptimalSet
import EffectiveDimension.Kakeya.SegmentGeometry
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Euclidean.RelativeRandomReal

/-!
# Stage data for the transfinite construction of Davies-type sets

The index set consists of pairs (oracle, direction), where the direction ranges
over the closed interval `[-1,1]`. At each stage a point of the plane is built
from a real number random relative to the oracle of that stage, and from the
digit-window corrections of the directions assigned to odd blocks.

Reference: R. O. Davies (1979); D. M. Stull, *Optimal Oracles for
Point-to-Set Principles*, Theorem 29 and Lemmas 30-31.
-/

open Filter

namespace Kolmogorov.PointToSet

/-- Stages are pairs of an oracle and a slope in `[-1,1]`. -/
abbrev DaviesIndex : Type := Set ℕ × Set.Icc (-1 : ℝ) 1

/-- Under the continuum hypothesis the index type has size at most `ℵ₁`. -/
theorem daviesIndex_card_le (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    Cardinal.mk DaviesIndex ≤ Cardinal.aleph 1 := by
  have h1 : Cardinal.mk (Set ℕ) = Cardinal.continuum := Cardinal.mk_set_nat
  have h2 : Cardinal.mk (Set.Icc (-1 : ℝ) 1) ≤ Cardinal.continuum :=
    (Cardinal.mk_set_le _).trans Cardinal.mk_real.le
  have h3 : Cardinal.mk DaviesIndex ≤ Cardinal.continuum := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, h1]
    calc
      Cardinal.continuum * Cardinal.mk (Set.Icc (-1 : ℝ) 1) ≤
          Cardinal.continuum * Cardinal.continuum := mul_le_mul' le_rfl h2
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  exact h3.trans (by rw [← Cardinal.mk_real, CH])

/-- The first coordinate chosen at a stage: a real number in `[0,1)` that is
random relative to the oracle component of the stage. -/
noncomputable def daviesX (α : DaviesIndex) : ℝ :=
  (Classical.choose (exists_relative_prefix_random α.1)) 0

/-- The stage coordinate lies in `[0,1)` and is relatively random. -/
theorem daviesX_spec (α : DaviesIndex) :
    0 ≤ daviesX α ∧ daviesX α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) α.1
          (euclideanOne (daviesX α)) (dyadicRadius r) : ℝ) := by
  have h := Classical.choose_spec (exists_relative_prefix_random α.1)
  have he : euclideanOne (daviesX α) =
      Classical.choose (exists_relative_prefix_random α.1) := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl
  rw [he]
  exact h

/-- The block directions of a stage: odd blocks copy the predecessor
enumeration, even blocks are free. -/
noncomputable def daviesDirections (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) (n : ℕ) : Option ℝ :=
  if n % 2 = 1 then
    (stullPredecessorRepeat O α (n / 2)).map (fun b => ((b.1.2 : Set.Icc (-1 : ℝ) 1) : ℝ))
  else none

/-- Directions are slopes of absolute value at most one. -/
theorem daviesDirections_abs_le (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) (n : ℕ) (t : ℝ) (h : daviesDirections O α n = some t) :
    |t| ≤ 1 := by
  unfold daviesDirections at h
  by_cases hn : n % 2 = 1
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact abs_le.2 ⟨b.1.2.2.1, b.1.2.2.2⟩
  · simp [hn] at h

/-- Even blocks carry no direction. -/
theorem daviesDirections_even (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) (n : ℕ) (hn : n % 2 = 0) : daviesDirections O α n = none := by
  have h : ¬ n % 2 = 1 := by omega
  simp [daviesDirections, h]

/-- Every earlier stage direction is assigned to infinitely many odd blocks. -/
theorem daviesDirections_often (O : CountablePredecessorOrder DaviesIndex)
    (α β : DaviesIndex) (hβ : O.r β α) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n % 2 = 1 ∧ daviesDirections O α n = some ((β.2 : Set.Icc (-1 : ℝ) 1) : ℝ) := by
  obtain ⟨m, hm, hmβ⟩ := stullPredecessorRepeat_often O α ⟨β, hβ⟩ N
  refine ⟨2 * m + 1, by omega, by omega, ?_⟩
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [daviesDirections, h1, h2, hmβ]

/-- The second coordinate of a stage point. -/
noncomputable def daviesSecond (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) : ℝ :=
  daviesZ (daviesX α) (daviesDirections O α)

/-- The plane point of a stage. -/
noncomputable def daviesPoint (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) : EuclideanSpace ℝ (Fin 2) :=
  kakeyaPlanePoint (daviesX α) (daviesSecond O α)

/-- The set of all stage points. -/
noncomputable def daviesSet (O : CountablePredecessorOrder DaviesIndex) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (daviesPoint O)

/-- Inner product with a plane vector in coordinates. -/
theorem inner_kakeyaPlanePoint (e : EuclideanSpace ℝ (Fin 2)) (x z : ℝ) :
    inner ℝ e (kakeyaPlanePoint x z) = e 0 * x + e 1 * z := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Kolmogorov.PointToSet
