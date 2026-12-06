/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RelativeSemimeasureDomination
import EffectiveDimension.Projections.SpherePointDimension
import EffectiveDimension.Projections.SphereEquator
import KolmogorovMathlib.AlgorithmicRandomness.LowerSemicomputableFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Averaged oracle-program mass on spherical directions

Lutz--Stull, "Projection Theorems Using Effective Dimension", Theorem 4.4.

**Scope:** This module proves the rational-cut criterion only under an
explicit computable approximation hypothesis; it does not produce the actual
sphere-integral approximation from least-index oracle query cells.
This is conditional and weaker than the required printed theorem.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Computability

/-- Hausdorff surface measure restricted to the unit sphere.
Lutz--Stull, Theorem 4.4. -/
noncomputable def directionSurfaceMeasure (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)

/-- The Kraft weight of a shortest program relative to a direction's
point oracle. Lutz--Stull, Theorem 4.4. -/
noncomputable def directionOracleMass {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n)) (w : BitString) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity (pointOracle e) w

/-- The averaged direction-relative Kraft weight.
Lutz--Stull, Theorem 4.4, integral argument. -/
noncomputable def directionAveragedMass (n : ℕ) (w : BitString) : ℝ≥0∞ :=
  ∫⁻ e, directionOracleMass e w ∂directionSurfaceMeasure n

/-- Every direction-relative shortest-program weight is at most one.
Lutz--Stull, Theorem 4.4. -/
theorem directionOracleMass_le_one {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n)) (w : BitString) :
    directionOracleMass e w ≤ 1 := by
  unfold directionOracleMass
  have hbase : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
  exact pow_le_one₀ (by positivity) hbase

/-- The average is bounded by the surface mass of the whole sphere.
Lutz--Stull, Theorem 4.4. -/
theorem directionAveragedMass_le_total (n : ℕ) (w : BitString) :
    directionAveragedMass n w ≤ directionSurfaceMeasure n Set.univ := by
  unfold directionAveragedMass
  calc
    (∫⁻ e, directionOracleMass e w ∂directionSurfaceMeasure n) ≤
        ∫⁻ _e, (1 : ℝ≥0∞) ∂directionSurfaceMeasure n :=
      lintegral_mono (fun e => directionOracleMass_le_one e w)
    _ = directionSurfaceMeasure n Set.univ := by simp

/-- The radius-one cap centered at the origin has the entire unit sphere
as a boundary comparison set; nullity requires a degenerate-case exception.
Lutz--Stull, Theorem 4.4. -/
theorem directionOriginCapBoundary (n : ℕ) :
    {e : EuclideanSpace ℝ (Fin n) |
      e ∈ Metric.sphere 0 1 ∧ dist e 0 = 1} =
        Metric.sphere 0 1 := by
  ext e
  simp only [Set.mem_ofPred_eq, Metric.mem_sphere, and_self]

private def directionMassCutTest (q : ℕ × BitString → ℚ)
    (p : (BitString × ℚ) × ℕ) : Bool :=
  decide (p.1.2 < q (p.2, p.1.1))

private def directionMassCutSearch (q : ℕ × BitString → ℚ)
    (p : BitString × ℚ) : Part ℕ :=
  Nat.rfind (fun k => Part.some (directionMassCutTest q (p, k)))

/-- If the strict rational lower cuts of the actual averaged mass are
exhausted by one computable sequence of inner rational estimates, the
averaged mass is lower semicomputable in the empty oracle.
The geometric existence of these inner estimates is not asserted.
Lutz--Stull, Theorem 4.4. -/
theorem directionAveragedMass_lowerSemicomputable_of_rationalApproximations
    (n : ℕ) (q : ℕ × BitString → ℚ) (hq : Computable q)
    (hcut : ∀ (w : BitString) (t : ℚ),
      (t : ℝ) < (directionAveragedMass n w).toReal ↔
        ∃ k : ℕ, t < q (k, w)) :
    IsLowerSemicomputableIn (∅ : Set ℕ)
      (fun w : BitString => (directionAveragedMass n w).toReal) := by
  have htest : Computable (directionMassCutTest q) := by
    have hf : Computable
        (fun p : (BitString × ℚ) × ℕ => p.1) := Computable.fst
    have hw := (Computable.fst :
      Computable (@Prod.fst BitString ℚ)).comp hf
    have ht := (Computable.snd :
      Computable (@Prod.snd BitString ℚ)).comp hf
    have hk : Computable
        (fun p : (BitString × ℚ) × ℕ => p.2) := Computable.snd
    have hqvalue := hq.comp (hk.pair hw)
    have hcompare := Computable₂.comp Kolmogorov.computable₂_ratLt ht hqvalue
    exact hcompare.of_eq (fun _ => rfl)
  have hsearch : PartrecIn {charOracle (∅ : Set ℕ)}
      (directionMassCutSearch q) := by
    have htestIn := htest.computableIn
      (O := {charOracle (∅ : Set ℕ)})
    have h := PartrecIn.rfind (O := {charOracle (∅ : Set ℕ)})
      (htestIn.partrecIn.to₂ (O := {charOracle (∅ : Set ℕ)}))
    exact h.of_eq (fun _ => rfl)
  change IsREIn (∅ : Set ℕ)
    (fun p : BitString × ℚ =>
      (p.2 : ℝ) < (directionAveragedMass n p.1).toReal)
  refine ⟨directionMassCutSearch q, hsearch, ?_⟩
  intro p
  change (p.2 : ℝ) < (directionAveragedMass n p.1).toReal ↔
    (directionMassCutSearch q p).Dom
  rw [hcut p.1 p.2]
  unfold directionMassCutSearch
  refine Iff.trans ?_ Nat.rfind_dom.symm
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · simpa [directionMassCutTest] using hk
    · intro m hm
      exact ⟨⟩
  · rintro ⟨k, hk, _⟩
    exact ⟨k, by simpa [directionMassCutTest] using hk⟩

end Kolmogorov.PointToSet
