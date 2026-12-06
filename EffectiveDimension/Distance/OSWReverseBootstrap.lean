/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripSeed
import EffectiveDimension.Distance.OSWBootstrapParameters
import EffectiveDimension.Distance.OSWBootstrapMass
import Mathlib.MeasureTheory.Measure.Prod

/-! # Conditional assembly of the finite reverse strip bootstrap -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- The strip estimate on every pin fibre of a good relation. A single
constant works for all pins, unit directions and positive half-widths. -/
def OSWRelationStripBound (ν : Measure PlanePoint) (s : ℝ)
    (S : Set (PlanePoint × PlanePoint)) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
    ν ({y | (x, y) ∈ S} ∩ pinLineTube x e r) ≤ ENNReal.ofReal (K * r ^ s)

/-- On bounded support, the Frostman seed certifies every relation for
every smaller nonnegative exponent, at all positive widths. -/
theorem FrostmanBallBound.oswRelationStripBound
    {ν : Measure PlanePoint} {p : ℝ≥0} {C R s : ℝ}
    (hν : FrostmanBallBound ν p C) (hp : 1 < p)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hs : 0 ≤ s) (hsp : s ≤ (p : ℝ) - 1) (S : Set (PlanePoint × PlanePoint)) :
    OSWRelationStripBound ν s S := by
  obtain ⟨K,hK,h⟩ := hν.pinLineTube_le_all_radii hp hR hsupp
  let M : ℝ := C * (R + 1) ^ (p : ℝ)
  have hC := hν.constant_pos
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨max K M, hK.trans_le (le_max_left _ _), ?_⟩
  intro x e he r hr
  by_cases hr₁ : r ≤ 1
  · refine (measure_mono inter_subset_right).trans ((h x e he r hr).trans ?_)
    exact ENNReal.ofReal_le_ofReal (calc
      K * r ^ ((p : ℝ) - 1) ≤ K * r ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hsp) hK.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left K M) (Real.rpow_nonneg hr.le _))
  · have hall : ν univ ≤ ν (ball (0 : PlanePoint) (R + 1)) := by
      apply measure_mono_ae
      filter_upwards [hsupp] with y hy _
      exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
    calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ ≤ ν (ball (0 : PlanePoint) (R + 1)) := hall
      _ ≤ ENNReal.ofReal M := hν.bound 0 _ (by positivity)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * r ^ s := mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (le_of_not_ge hr₁) hs) hM.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right K M) (Real.rpow_nonneg hr.le _))

/-- Conditional reverse bootstrap on an arbitrary measurable initial
relation (in particular a measurable product of bounded supports).
Only the one-step loss-controlled strip improvement is assumed. -/
theorem exists_osw_reverse_relation
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : ℝ≥0} {q C R threshold : ℝ}
    (hν : FrostmanBallBound ν p C) (hp : 1 < p) (hq : 0 < q)
    (hpq : (p : ℝ) + q ≤ 2)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (G : Set (PlanePoint × PlanePoint)) (hG : MeasurableSet G)
    (hthreshold : threshold < (μ.prod ν).real G)
    (hstep : ∀ s t : ℝ, (p : ℝ) - 1 ≤ s → t ≤ q + ((p : ℝ) - 1) / 2 →
      0 < t - s → t - s ≤ ((p : ℝ) - 1) / 32 →
      ∀ S ⊆ G, MeasurableSet S → OSWRelationStripBound ν s S →
        ∀ loss : ℝ, 0 < loss →
          ∃ T ⊆ S, MeasurableSet T ∧ OSWRelationStripBound ν t T ∧
            (μ.prod ν).real S - loss ≤ (μ.prod ν).real T) :
    q < q + ((p : ℝ) - 1) / 2 ∧
      ∃ T ⊆ G, MeasurableSet T ∧
        OSWRelationStripBound ν (q + ((p : ℝ) - 1) / 2) T ∧
        threshold < (μ.prod ν).real T := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let σ : ℝ := (p : ℝ) - 1
  let α : ℝ := q + σ / 2
  let η : ℝ := σ / 32
  have hα : 0 ≤ α := by dsimp [α, σ]; linarith
  refine ⟨(osw_reverse_target_range hp' hpq).1, ?_⟩
  change ∃ T ⊆ G, MeasurableSet T ∧ OSWRelationStripBound ν α T ∧
    threshold < (μ.prod ν).real T
  rcases osw_reverse_schedule (p := (p : ℝ)) (q := q) hp' with hskip | ⟨N,_,hN,hschedule⟩
  · exact ⟨G, subset_rfl, hG, hν.oswRelationStripBound hp hR hsupp hα hskip G, hthreshold⟩
  · let s (k : ℕ) : ℝ := min α (σ+(k:ℝ)*η)
    have hstart : 0 ≤ s 0 ∧ s 0 ≤ σ := by
      simp only [s, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨le_min hα (by dsimp [σ]; linarith), min_le_right _ _⟩
    let Good (k : ℕ) (S : Set (PlanePoint × PlanePoint)) : Prop :=
      S ⊆ G ∧ OSWRelationStripBound ν (s k) S
    have hGood : Good 0 G := ⟨subset_rfl,
      hν.oswRelationStripBound hp hR hsupp hstart.1 hstart.2 G⟩
    obtain ⟨T,hTG,hmT,hGT,hGTmass⟩ :=
      exists_relation_after_steps_above (μ.prod ν) N threshold Good G hG hGood hthreshold (by
        intro k hk S hmS hGS loss hloss
        obtain ⟨hs,ht,hinc,hinc'⟩ := hschedule k hk
        obtain ⟨T,hTS,hmT,hT,hMass⟩ :=
          hstep (s k) (s (k+1)) hs ht hinc hinc' S hGS.1 hmS hGS.2 loss hloss
        exact ⟨T,hTS,hmT,⟨hTS.trans hGS.1,hT⟩,hMass⟩)
    have heq : s N = α := hN
    exact ⟨T,hTG,hmT,heq ▸ hGT.2,hGTmass⟩

end Kolmogorov.PointToSet
