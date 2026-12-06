/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import EffectiveDimension.Gauge.GaugedPackingTail
import EffectiveDimension.Gauge.GaugedPackingReverse
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gauged upper box dimension and packing covers

The gauged upper box dimension is the critical positive parameter
for finiteness of the upper limit of the covering number multiplied
by the gauge weight.

The unrestricted packing-to-covering implications from
Lutz–Lutz–Mayordomo, Lemma 2.3(i), do not hold for arbitrary metric
spaces when packing weights use actual ball diameters. A discrete metric space gives a counterexample. A geometric lower-diameter hypothesis is required.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X]

/-- A finite family of centers whose open half-scale balls cover
the set. Lutz–Lutz–Mayordomo (2023), Section 2. -/
def IsDiameterCover (E : Set X) (δ : ℝ) (F : Finset X) : Prop :=
  E ⊆ ⋃ x ∈ (F : Set X), Metric.ball x (δ / 2)

/-- The least cardinality of a finite family of open balls of radius
δ/2 covering E. Lutz–Lutz–Mayordomo (2023), Section 2. -/
noncomputable def gaugedCoveringNumber (E : Set X) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ F : Finset X, ⨅ (_ : IsDiameterCover E δ F),
    (F.card : ℝ≥0∞)

/-- The upper box dimension associated with a gauge family, with
the critical infimum taken over strictly positive gauge indices.
Lutz–Lutz–Mayordomo (2023), Section 2. -/
noncomputable def gaugedUpperBoxDimension
    (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : limsup
      (fun δ : ℝ => gaugedCoveringNumber E δ *
        (φ.gaugeAt s).weight (ENNReal.ofReal δ))
      (𝓝[>] 0) < ⊤), ENNReal.ofReal s.1

/-- Cross-parameter doubling at scale two. The constant and the
small-radius threshold may depend on s and t.
Lutz–Lutz–Mayordomo (2023), Lemma 2.3(i). -/
def GaugeScaleDoubling (φ : GaugeFamily) : Prop :=
  ∀ s t : PositiveGaugeIndex, s.1 < t.1 →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        (φ.gaugeAt t).weight (ENNReal.ofReal (2 * δ)) ≤
          C * (φ.gaugeAt s).weight (ENNReal.ofReal δ)

end Kolmogorov.PointToSet
