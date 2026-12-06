/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionTheorem13
import EffectiveDimension.Distance.RadialAngularDual
import EffectiveDimension.Distance.FiedlerStull2408ADRegular
import EffectiveDimension.Projections.LineSupported

/-! # The empty-set obstruction to the printed robust projection proposition -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- The finite union of radius-`δ` balls in O'Regan–Shmerkin–Wang,
Proposition 5.2, using the closed-ball convention. -/
def oswPlanarBallUnion (δ : ℝ) (E : Set PlanePoint) : Prop :=
  ∃ s : Finset PlanePoint, E = ⋃ c ∈ s, closedBall c δ

/-- The printed planar `(δ, β, K)`-set condition of O'Regan–Shmerkin–Wang,
Proposition 5.2. The empty union is allowed by the definition. -/
def oswPlanarDeltaSet (δ β K : ℝ) (E : Set PlanePoint) : Prop :=
  oswPlanarBallUnion δ E ∧
    ∀ x ∈ E, ∀ r : ℝ, δ ≤ r →
      volume (E ∩ ball x r) ≤ ENNReal.ofReal (K * r ^ β) * volume E

/-- The directional measure hypothesis of O'Regan–Shmerkin–Wang,
Proposition 5.2, in the ambient Euclidean plane. Borel probabilities
on this space are Radon. -/
def oswCircleMeasure (κ K : ℝ) (ν : Measure PlanePoint) : Prop :=
  IsProbabilityMeasure ν ∧ ν.support ⊆ sphere 0 1 ∧
    ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r →
      ν (ball x r) ≤ ENNReal.ofReal (K * r ^ κ)

/-- O'Regan–Shmerkin–Wang, Proposition 5.2, as printed, with a universal
constant and parameter-dependent exponents and scale cutoff. -/
def OSWProposition52Printed : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ α β κ : ℝ, 0 < α → α < 2 → 0 < β → 0 < κ →
      ∃ η ε δ₀ : ℝ, 0 < ε ∧ 10 * ε < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∀ (ν : Measure PlanePoint) (E : Set PlanePoint),
            oswCircleMeasure κ (δ ^ (-ε)) ν →
            E ⊆ ball 0 (δ ^ (-ε)) →
            oswPlanarDeltaSet δ β (δ ^ (-ε)) E →
            volume E ≤ ENNReal.ofReal (δ ^ (2 - α)) →
            ∃ (Θ : Set PlanePoint) (F : Set PlanePoint),
              Θ ⊆ ν.support ∧ ENNReal.ofReal (1 - δ ^ ε) < ν Θ ∧
              oswPlanarBallUnion δ F ∧ F ⊆ E ∧
              ENNReal.ofReal (δ ^ (C * η)) * volume E < volume F ∧
              ∀ θ ∈ Θ, ∀ G ⊆ F, oswPlanarBallUnion δ G →
                ENNReal.ofReal (δ ^ ε) * volume F < volume G →
                ENNReal.ofReal (δ ^ (-η)) * volume E ^ (1 / 2 : ℝ) <
                  volume (projectionImage θ G)

private theorem exists_circle_measure :
    ∃ K : ℝ, ∃ ν : Measure PlanePoint,
      oswCircleMeasure 1 K ν := by
  have hm : radialAngularMeasure univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  have hp : 0 < radialAngularMeasure univ := by rw [hm]; positivity
  have hf : radialAngularMeasure univ ≠ ⊤ := by rw [hm]; exact ENNReal.ofReal_ne_top
  obtain ⟨hprob, hb⟩ := radialAngularMeasure_frostman.normalized hp hf
  let ν : Measure PlanePoint := (radialAngularMeasure univ)⁻¹ • radialAngularMeasure
  refine ⟨4 * Real.pi / (radialAngularMeasure univ).toReal, ν, hprob, ?_, ?_⟩
  · apply Measure.support_subset_of_isClosed isClosed_sphere
    rw [mem_ae_iff]
    change ((radialAngularMeasure univ)⁻¹ • radialAngularMeasure)
      (sphere (0 : PlanePoint) 1)ᶜ = 0
    rw [Measure.smul_apply, smul_eq_mul, radialAngularMeasure_sphere_compl, mul_zero]
  · intro x _ r hr
    simpa [ν] using hb.bound x r hr

/-- O'Regan–Shmerkin–Wang, Proposition 5.2, admits an empty planar set
with an actual admissible circle probability at arbitrarily small scales. -/
theorem osw_prop52_empty_instance {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ (δ : ℝ) (ν : Measure PlanePoint),
      0 < δ ∧ δ < δ₀ ∧ oswCircleMeasure 1 (δ ^ (-ε)) ν ∧
      (∅ : Set PlanePoint) ⊆ ball 0 (δ ^ (-ε)) ∧
      oswPlanarDeltaSet δ 1 (δ ^ (-ε)) ∅ ∧
      volume (∅ : Set PlanePoint) ≤ ENNReal.ofReal (δ ^ (2 - (1 : ℝ))) := by
  obtain ⟨K, ν, hprob, hs, hb⟩ := exists_circle_measure
  obtain ⟨d, hd, _, hK⟩ := eventually_le_rpow_neg K hε
  let δ := min d δ₀ / 2
  have hδ : 0 < δ := half_pos (lt_min hd hδ₀)
  have hδd : δ < d := (half_lt_self (lt_min hd hδ₀)).trans_le (min_le_left _ _)
  have hδδ₀ : δ < δ₀ := (half_lt_self (lt_min hd hδ₀)).trans_le (min_le_right _ _)
  refine ⟨δ, ν, hδ, hδδ₀, ⟨hprob, hs, ?_⟩, empty_subset _, ?_, by simp⟩
  · intro x hx r hr
    exact (hb x hx r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hK δ hδ hδd) (Real.rpow_nonneg hr.le _)))
  · exact ⟨⟨∅, by simp⟩, by simp⟩

/-- O'Regan–Shmerkin–Wang, Proposition 5.2, as printed is false: its
strict lower bound for the area of `F` requires nonempty `E`. -/
theorem osw_prop52_printed_false : ¬ OSWProposition52Printed := by
  rintro ⟨C, _, h⟩
  obtain ⟨η, ε, δ₀, hε, _, hδ₀, _, hstep⟩ :=
    h 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ, ν, hδ, hsmall, hν, hbd, hE, harea⟩ := osw_prop52_empty_instance hε hδ₀
  obtain ⟨Θ, F, _, _, _, hF, hmass, _⟩ :=
    hstep δ hδ hsmall ν ∅ hν hbd hE harea
  have hFe : F = ∅ := subset_empty_iff.mp hF
  simp [hFe] at hmass

end Kolmogorov.PointToSet
