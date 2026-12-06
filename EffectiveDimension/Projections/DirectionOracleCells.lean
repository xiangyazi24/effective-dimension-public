/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionAveragedMass
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith

/-!
# Finite oracle queries on Euclidean directions

Lutz--Stull, Projection Theorems Using Effective Dimension,
Theorem 4.4.

The graph of the least-index Cauchy name is Borel. Its finite
cylinders determine bounded oracle computations. These facts apply
to the explicit bounded evaluator, without any uniformity assumption
on the selection of optimal oracle machines.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped Topology ENNReal

/-- Characterization of the least-index Cauchy name by the chosen
open ball and all preceding excluded balls.
Lutz--Stull, Theorem 4.4, finite oracle queries. -/
theorem directionPointIndex_eq_iff {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ) :
    euclideanPointIndex x r = i ↔
      x ∈ Metric.ball ((euclideanPresentation n).ι i) (dyadicRadius r) ∧
        ∀ j < i,
          x ∉ Metric.ball ((euclideanPresentation n).ι j) (dyadicRadius r) := by
  classical
  have hex : ∃ j : ℕ,
      x ∈ Metric.ball ((euclideanPresentation n).ι j) (dyadicRadius r) :=
    Metric.denseRange_iff.mp (euclideanPresentation n).dense
      x (dyadicRadius r) (dyadicRadius_pos r)
  change Nat.find hex = i ↔ _
  constructor
  · intro hi
    rw [← hi]
    exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (Nat.find_le hi)
    by_contra hn
    exact hmin _ (lt_of_not_ge hn) (Nat.find_spec hex)

/-- Each individual point-oracle query is a Borel set of Euclidean
points; negative answers to earlier ball tests are retained.
Lutz--Stull, Theorem 4.4, oracle-query measurability. -/
theorem directionPointOracle_query_measurable (n k : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | k ∈ pointOracle x} := by
  classical
  let r := (Nat.unpair k).1
  let i := (Nat.unpair k).2
  have heq :
      {x : EuclideanSpace ℝ (Fin n) | k ∈ pointOracle x} =
        Metric.ball ((euclideanPresentation n).ι i) (dyadicRadius r) ∩
          ⋂ j : Fin i,
            (Metric.ball ((euclideanPresentation n).ι j.val) (dyadicRadius r))ᶜ := by
    ext x
    change i = euclideanPointIndex x r ↔ _
    rw [eq_comm, directionPointIndex_eq_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨hi, fun j => hj j.val j.isLt⟩
    · rintro ⟨hi, hj⟩
      exact ⟨hi, fun j h => hj ⟨j, h⟩⟩
  rw [heq]
  exact Metric.isOpen_ball.measurableSet.inter
    (MeasurableSet.iInter fun _ => Metric.isOpen_ball.measurableSet.compl)

/-- Agreement with a finite initial segment of a characteristic
oracle. Lutz--Stull, Theorem 4.4, oracle cylinders. -/
def directionOracleCylinder (n t : ℕ) (A : Set ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ k < t, k ∈ pointOracle x ↔ k ∈ A}

/-- Every finite oracle cylinder is Borel, including cylinders that
meet the boundaries of the rational balls.
Lutz--Stull, Theorem 4.4, oracle cylinders. -/
theorem directionOracleCylinder_measurable (n t : ℕ) (A : Set ℕ) :
    MeasurableSet (directionOracleCylinder n t A) := by
  classical
  have heq : directionOracleCylinder n t A =
      ⋂ k : Fin t,
        (if k.val ∈ A then
          {x : EuclideanSpace ℝ (Fin n) | k.val ∈ pointOracle x}
        else
          {x : EuclideanSpace ℝ (Fin n) | k.val ∈ pointOracle x}ᶜ) := by
    ext x
    simp only [directionOracleCylinder, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k
      by_cases hk : k.val ∈ A
      · simp only [hk, ↓reduceIte]
        exact (h k.val k.isLt).2 hk
      · simp only [hk, ↓reduceIte]
        exact fun hx => hk ((h k.val k.isLt).1 hx)
    · intro h k hk
      have hm := h ⟨k, hk⟩
      by_cases ha : k ∈ A
      · simp only [ha, ↓reduceIte] at hm
        exact ⟨fun _ => ha, fun _ => hm⟩
      · simp only [ha, ↓reduceIte] at hm
        exact ⟨fun hx => False.elim (hm hx), fun hx => False.elim (ha hx)⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  split_ifs
  · exact directionPointOracle_query_measurable n k.val
  · exact (directionPointOracle_query_measurable n k.val).compl

private theorem directionFindSome_congr {α β : Type*}
    (l : List α) (f g : α → Option β)
    (h : ∀ a ∈ l, f a = g a) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change ([a] ++ l).findSome? f = ([a] ++ l).findSome? g
      simp only [List.findSome?_append, List.findSome?_singleton, ha, hl]

/-- Bounded oracle evaluation at stage t only inspects membership
of natural numbers strictly below t. Lutz--Stull, Theorem 4.4,
finite-computation locality. -/
theorem directionOracleStage_eq_of_prefix
    (A B : Set ℕ) (t c i : ℕ)
    (h : ∀ k < t, k ∈ A ↔ k ∈ B) :
    oracleStage A t c i = oracleStage B t c i := by
  classical
  unfold oracleStage
  apply directionFindSome_congr
  intro j hj
  have hjt : j < t := List.mem_range.mp hj
  have heq :
      (List.range (Nat.unpair j).1).map
          (fun k => if k ∈ A then (1 : ℕ) else 0) =
        (List.range (Nat.unpair j).1).map
          (fun k => if k ∈ B then (1 : ℕ) else 0) := by
    apply List.map_congr_left
    intro k hk
    have hkt : k < t :=
      (List.mem_range.mp hk).trans_le (Nat.unpair_left_le j) |>.trans hjt
    by_cases ha : k ∈ A
    · simp only [ha, (h k hkt).1 ha, ↓reduceIte]
    · simp only [ha, (show k ∉ B from fun hb => ha ((h k hkt).2 hb)),
        ↓reduceIte]
  rw [heq]

private def directionFiniteOracle {t : ℕ} (b : Fin t → Bool) : Set ℕ :=
  {k | ∃ hk : k < t, b ⟨k, hk⟩ = true}

/-- The output event of any fixed bounded oracle evaluator is Borel
as a set of direction parameters. This uses only finitely many
oracle queries, not a choice of a shortest program.
Lutz--Stull, Theorem 4.4, measurable finite computations. -/
theorem directionOracleStage_output_measurable
    (n t c i v : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      oracleStage (pointOracle x) t c i = some v} := by
  classical
  let S : Set (Fin t → Bool) :=
    {b | oracleStage (directionFiniteOracle b) t c i = some v}
  have heq :
      {x : EuclideanSpace ℝ (Fin n) |
        oracleStage (pointOracle x) t c i = some v} =
      ⋃ b : S, directionOracleCylinder n t (directionFiniteOracle b.val) := by
    ext x
    constructor
    · intro hx
      let b : Fin t → Bool := fun k => decide (k.val ∈ pointOracle x)
      have hb : ∀ k < t, k ∈ pointOracle x ↔ k ∈ directionFiniteOracle b := by
        intro k hk
        constructor
        · intro h
          exact ⟨hk, decide_eq_true h⟩
        · rintro ⟨_, h⟩
          exact of_decide_eq_true h
      have hstage := directionOracleStage_eq_of_prefix
        (pointOracle x) (directionFiniteOracle b) t c i hb
      have hbS : b ∈ S := hstage.symm.trans hx
      exact Set.mem_iUnion.mpr ⟨⟨b, hbS⟩, hb⟩
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      exact (directionOracleStage_eq_of_prefix (pointOracle x)
        (directionFiniteOracle b.val) t c i hb).trans b.property
  rw [heq]
  exact MeasurableSet.iUnion fun b =>
    directionOracleCylinder_measurable n t (directionFiniteOracle b.val)

/-- The point oracle uniquely determines the Euclidean point.
Lutz--Stull, Theorem 4.4, representation of directions. -/
theorem directionPointOracle_injective (n : ℕ) :
    Function.Injective (pointOracle (d := n)) := by
  intro x y h
  by_contra hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨r, hr⟩ := exists_dyadicRadius_lt
    (show 0 < dist x y / 2 by positivity)
  have hm : Nat.pair r (euclideanPointIndex x r) ∈ pointOracle x :=
    (pointOracle_graph x r _).2 rfl
  rw [h] at hm
  have hi := (pointOracle_graph y r _).1 hm
  have hx := euclideanPointIndex_spec x r
  have hy := euclideanPointIndex_spec y r
  change dist ((euclideanPresentation n).ι (euclideanPointIndex x r)) x <
      dyadicRadius r at hx
  change dist ((euclideanPresentation n).ι (euclideanPointIndex y r)) y <
      dyadicRadius r at hy
  rw [← hi] at hy
  have ht := dist_triangle x
    ((euclideanPresentation n).ι (euclideanPointIndex x r)) y
  rw [dist_comm x ((euclideanPresentation n).ι (euclideanPointIndex x r))] at ht
  linarith only [hr, hx, hy, ht]

end Kolmogorov.PointToSet
