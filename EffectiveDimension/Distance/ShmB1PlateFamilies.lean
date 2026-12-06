/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmB1PlateGeometry
import EffectiveDimension.Distance.ShmPlateSelection

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Shmerkin, Lemma B.3: select a finite family of heavy measurable sets
from an arbitrary indexed family; every heavy set has a large overlap. -/
theorem shm_maximal_heavy_family {X I : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] (A : I → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (Q : I → Prop)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ F : Finset I, (F.card : ℝ) * a ≤ 2 ∧
      (∀ i ∈ F, Q i ∧ ENNReal.ofReal a ≤ ν (A i)) ∧
      ∀ i, Q i → ENNReal.ofReal a ≤ ν (A i) →
        ∃ j ∈ F, ENNReal.ofReal (a ^ 2 / 4) < ν (A i ∩ A j) := by
  classical
  obtain ⟨F, hcard, hheavy, hmax⟩ :=
    shm_exists_heavy_family ν (fun i : {i // Q i} => A i.val)
      (fun i => hA i.val) ha ha1
  let e : {i // Q i} ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F.map e, by simpa using hcard, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨j.property, hheavy j hj⟩
  · intro i hQi hi
    obtain ⟨j, hj, hbig⟩ := hmax ⟨i, hQi⟩ hi
    exact ⟨j.val, Finset.mem_map.2 ⟨j, hj, rfl⟩, hbig⟩

end Kolmogorov.PointToSet
