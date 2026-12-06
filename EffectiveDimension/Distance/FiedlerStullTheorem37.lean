/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenRadialEnergy
import EffectiveDimension.Distance.PinnedRadialExceptional
import EffectiveDimension.Distance.RadialArcLengthFinite
import EffectiveDimension.Distance.RadialBadCentre
import EffectiveDimension.Euclidean.Presentation

/-!
# Fiedler–Stull (arXiv:2309.11701), Theorem 37

Localizing a finite-energy measure to a countable family of compact balls
allows Orponen's exterior-pin theorem to be applied at each pin to pieces
avoiding that pin. The union of the pieces covers the punctured plane, and
finite energy rules out a mass at the pin. The exact failure locus of
absolute continuity then gives the common exceptional set at all
subcritical exponents.

The positive arc-length assertion in Theorem 37 holds outside this
exceptional set, including at pins in the support.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Restriction can only decrease Riesz energy. -/
theorem rieszEnergy_restrict_le (μ : Measure PlanePoint) (s : ℝ) (K : Set PlanePoint) :
    rieszEnergy (μ.restrict K) s ≤ rieszEnergy μ s := by
  unfold rieszEnergy
  exact lintegral_mono' Measure.restrict_le_self fun _ =>
    lintegral_mono' Measure.restrict_le_self le_rfl

private theorem lintegral_eq_top_of_atom (μ : Measure PlanePoint) {x : PlanePoint}
    (hx : μ {x} ≠ 0) {f : PlanePoint → ℝ≥0∞} (hf : f x = ⊤) :
    (∫⁻ y, f y ∂μ) = ⊤ := by
  apply top_unique
  calc
    ⊤ = ∫⁻ _ in ({x} : Set PlanePoint), (⊤ : ℝ≥0∞) ∂μ := by
      rw [setLIntegral_const, ENNReal.top_mul hx]
    _ = ∫⁻ y in ({x} : Set PlanePoint), f y ∂μ := by
      apply setLIntegral_congr_fun (measurableSet_singleton x)
      intro y hy
      rw [mem_singleton_iff.mp hy, hf]
    _ ≤ ∫⁻ y, f y ∂μ := setLIntegral_le_lintegral _ _

/-- Positive-exponent finite Riesz energy forces all singleton masses to vanish. -/
theorem singleton_null_of_rieszEnergy_finite {μ : Measure PlanePoint} {s : ℝ}
    (hs : 0 < s) (henergy : rieszEnergy μ s < ⊤) (x : PlanePoint) :
    μ {x} = 0 := by
  by_contra hx
  apply henergy.ne
  unfold rieszEnergy
  apply lintegral_eq_top_of_atom μ hx
  exact lintegral_eq_top_of_atom μ hx (rieszEnergy_kernel_self s hs x)

/-- Closed balls with centres in the fixed countable dense presentation
and rational radii. -/
private def radialLocalBall (i : ℕ × ℚ) : Set PlanePoint :=
  Metric.closedBall ((euclideanPresentation 2).ι i.1) (i.2 : ℝ)

private theorem exists_radialLocalBall_avoiding {x y : PlanePoint} (hy : y ≠ x) :
    ∃ i : ℕ × ℚ, y ∈ radialLocalBall i ∧ x ∉ radialLocalBall i := by
  have hd : 0 < dist y x := dist_pos.mpr hy
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (euclideanPresentation 2).dense
    y (dist y x / 3) (by positivity)
  let c := (euclideanPresentation 2).ι n
  have hnear : dist y c < dist y x / 3 := by
    simpa only [c, dist_comm] using hn
  have hdist : dist y c < dist x c := by
    have htri := dist_triangle y c x
    rw [dist_comm c x] at htri
    linarith
  obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn hdist
  exact ⟨(n, r), Metric.mem_closedBall.mpr hyr.le,
    fun h => (not_le_of_gt hrx) (Metric.mem_closedBall.mp h)⟩

/-- At one finite energy exponent, the dimension bound for the exceptional
set applies to all pins of any finite planar measure. -/
theorem orponen_radial_exceptional_energy_all_pins
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] {t : ℝ≥0}
    (henergy : rieszEnergy μ t < ⊤) (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - (t : ℝ)) ∧
      ∀ x ∉ B, radialPushforward μ x ≪ planarArcLength := by
  classical
  have hsupp (i : ℕ × ℚ) : (μ.restrict (radialLocalBall i)).support ⊆ radialLocalBall i := by
    intro y hy
    simpa only [radialLocalBall, Metric.isClosed_closedBall.closure_eq] using
      (Measure.support_restrict_subset hy).1
  have hex (i : ℕ × ℚ) :=
    orponen_radial_exceptional_energy (μ.restrict (radialLocalBall i))
      ((isCompact_closedBall _ _).of_isClosed_subset Measure.isClosed_support (hsupp i))
      ((rieszEnergy_restrict_le μ t (radialLocalBall i)).trans_lt henergy) ht₁ ht₂
  choose B hBmeas hBdim hBac using hex
  refine ⟨⋃ i, B i, MeasurableSet.iUnion hBmeas, ?_, ?_⟩
  · rw [dimH_iUnion]
    exact iSup_le hBdim
  · intro x hx
    refine Measure.AbsolutelyContinuous.mk fun S hS hSnull => ?_
    rw [radialPushforward_apply hS]
    let P := pinnedRadialDirection x ⁻¹' S
    let I := {i : ℕ × ℚ // x ∉ radialLocalBall i}
    have hcover : P ⊆ {x} ∪ ⋃ i : I, P ∩ radialLocalBall i.1 := by
      intro y hy
      by_cases hxy : y = x
      · exact Or.inl (mem_singleton_iff.mpr hxy)
      · obtain ⟨i, hi, hxi⟩ := exists_radialLocalBall_avoiding hxy
        exact Or.inr (mem_iUnion.mpr ⟨⟨i, hxi⟩, hy, hi⟩)
    have hpiece (i : I) : μ (P ∩ radialLocalBall i.1) = 0 := by
      have hgood := hBac i.1 x (fun h =>
        h.elim (fun hB => hx (mem_iUnion.mpr ⟨i.1, hB⟩)) (fun hK => i.2 (hsupp i.1 hK)))
      have hnull := radial_preimage_measure_zero hgood hS hSnull
      rwa [Measure.restrict_apply (pinnedRadialDirection_measurable x hS)] at hnull
    have hxnull := singleton_null_of_rieszEnergy_finite (zero_lt_one.trans ht₁) henergy x
    exact measure_mono_null hcover (measure_union_null hxnull (measure_iUnion_null hpiece))

/-- Subcritical energy bounds on a single measure control the dimension of its
entire radial absolute-continuity failure locus. -/
theorem dimH_radial_non_ac_le_of_energy
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] {s : ℝ} (hs : 1 < s) (hs₂ : s ≤ 2)
    (henergy : ∀ t : ℝ, 1 < t → t < s → rieszEnergy μ t < ⊤) :
    dimH {x : PlanePoint | ¬ radialPushforward μ x ≪ planarArcLength} ≤
      ENNReal.ofReal (2 - s) := by
  apply radial_dimension_bound_at_exponent hs
  intro t ht hts
  let u : ℝ≥0 := ⟨t, (zero_lt_one.trans ht).le⟩
  obtain ⟨B, _, hBdim, hBac⟩ :=
    orponen_radial_exceptional_energy_all_pins μ (t := u)
      (henergy t ht hts) ht (hts.le.trans hs₂)
  have hsub : {x : PlanePoint | ¬ radialPushforward μ x ≪ planarArcLength} ⊆ B := by
    intro x hx
    by_contra hxB
    exact hx (hBac x hxB)
  exact (dimH_mono hsub).trans hBdim

/-- Fiedler–Stull, Theorem 37 with positivity asserted outside the exceptional
set. The target measure is concentrated on `Y` and has finite energy at
every strictly subcritical exponent greater than one. The radial image
uses the domain `Y \ {x}` of the radial projection at the pin. -/
theorem fiedlerStullTheorem37
    (Y : Set PlanePoint) (hs : 1 < (dimH Y).toReal)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hY : μ Yᶜ = 0)
    (henergy : ∀ t : ℝ, 1 < t → t < (dimH Y).toReal → rieszEnergy μ t < ⊤) :
    ∃ G : Set PlanePoint, MeasurableSet G ∧ dimH G ≤ ENNReal.ofReal (2 - (dimH Y).toReal) ∧
      ∀ x ∉ G, radialPushforward μ x ≪ planarArcLength ∧
        0 < Measure.hausdorffMeasure 1 (pinnedRadialDirection x '' (Y \ {x})) := by
  classical
  have hdim : dimH Y ≤ (2 : ℝ≥0∞) := by
    calc
      dimH Y ≤ dimH (univ : Set PlanePoint) := dimH_mono (subset_univ Y)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hs₂ : (dimH Y).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hdim
  let G := {x : PlanePoint | ¬ radialPushforward μ x ≪ planarArcLength}
  refine ⟨G, (measurableSet_radial_ac μ planarArcLength).compl,
    dimH_radial_non_ac_le_of_energy μ hs hs₂ henergy, ?_⟩
  intro x hx
  have hac : radialPushforward μ x ≪ planarArcLength := by
    by_contra h
    exact hx h
  obtain ⟨t, ht, hts⟩ := exists_between hs
  have hxnull := singleton_null_of_rieszEnergy_finite (zero_lt_one.trans ht) (henergy t ht hts) x
  have hsub : (Y \ {x})ᶜ ⊆ Yᶜ ∪ {x} := by
    intro y hy
    by_cases hyY : y ∈ Y
    · exact Or.inr (by by_contra hyx; exact hy ⟨hyY, hyx⟩)
    · exact Or.inl hyY
  have hfull : μ (Y \ {x})ᶜ = 0 :=
    measure_mono_null hsub (measure_union_null hY hxnull)
  exact ⟨hac, radial_image_has_positive_measure hμ hfull hac⟩

end

end Kolmogorov.PointToSet
