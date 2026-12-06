/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedFrostmanWitness

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal Computability

/-- A finite-measure coding oracle may be chosen above any prescribed
base, before the arbitrary pin. This is the measure-information row
used to obtain C4 on both Frostman restrictions simultaneously. -/
def PinnedFiniteMeasureRetention : Prop :=
  ∀ (μ : Measure PlanePoint) [IsFiniteMeasure μ] (A : Set ℕ),
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ x : PlanePoint, ∀ᵐ y ∂μ, PinnedConditionC4 B x y

/-- Normalization reduces all finite measures to probability measures.
The zero measure has no obstruction, and scaling by a nonzero constant
does not change which sets are co-null. -/
theorem pinnedFiniteMeasureRetention_of_probabilityMeasure
    (h : ∀ (μ : Measure PlanePoint), μ Set.univ ≤ 1 → ∀ A : Set ℕ,
      ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
        ∀ x : PlanePoint, ∀ᵐ y ∂μ, PinnedConditionC4 B x y) :
    PinnedFiniteMeasureRetention := by
  intro μ inst A
  by_cases hzero : μ = 0
  · exact h μ (by simp [hzero]) A
  · let c : ℝ≥0∞ := (μ Set.univ)⁻¹
    have hmass : μ Set.univ ≠ 0 := fun he => hzero (Measure.measure_univ_eq_zero.mp he)
    have hfinite : μ Set.univ ≠ ⊤ := (measure_lt_top μ _).ne
    have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr hfinite
    let ν : Measure PlanePoint := c • μ
    have hν : ν Set.univ = 1 := by
      change (c • μ) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hmass hfinite
    obtain ⟨B, hAB, hB⟩ := h ν hν.le A
    have hμν : μ ≪ ν := Measure.absolutelyContinuous_smul hc
    exact ⟨B, hAB, fun x => hμν.ae_le (hB x)⟩

/-- Code the sum of the two Frostman measures above any compact-cover
oracle. A co-null set for the sum is co-null for each summand. -/
theorem pinnedFrostmanRetention_of_finiteMeasure
    (h : PinnedFiniteMeasureRetention) : PinnedFrostmanRetention := by
  intro K t hK m₀ m₁
  obtain ⟨A, hA⟩ := isCompact_exists_effectivelyCompactIn hK
  let μ := m₀.measure + m₁.measure
  let _ : IsFiniteMeasure m₀.measure := m₀.finite
  let _ : IsFiniteMeasure m₁.measure := m₁.finite
  let _ : IsFiniteMeasure μ := inferInstance
  obtain ⟨B, hAB, hB⟩ := h μ A
  refine ⟨B, hA.monoOracle hAB, fun x => ?_⟩
  refine ⟨?_, ?_⟩
  · have h₀ : m₀.measure ≤ μ := by
      intro s
      change m₀.measure s ≤ (m₀.measure + m₁.measure) s
      rw [Measure.add_apply]
      exact le_add_right le_rfl
    exact (ae_mono h₀) (hB x)
  · have h₁ : m₁.measure ≤ μ := by
      intro s
      change m₁.measure s ≤ (m₀.measure + m₁.measure) s
      rw [Measure.add_apply]
      exact le_add_left le_rfl
    exact (ae_mono h₁) (hB x)

end Kolmogorov.PointToSet
