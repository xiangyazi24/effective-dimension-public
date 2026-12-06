/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanAddressRectangles
import EffectiveDimension.Distance.FiedlerStull2408Theorem44
import EffectiveDimension.Projections.SphereFairSampler

/-!
# Lifting a planar Frostman measure to a translated quadtree

For Fiedler–Stull, arXiv:2309.11701, Lemma 39, restrict one Frostman
measure to a positive-mass half-open unit square and normalize. Coordinate
binary expansions provide a measurable inverse there. Cylinder diameters
give the required upper bounds on all finite marginals.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Quadtree FrostmanDyadic MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

private def halfOpenUnitSquare (z : Fin 2 → ℤ) : Set PlanePoint :=
  {x | ∀ j, x j - (z j : ℝ) ∈ Ico 0 1}

private theorem measurableSet_halfOpenUnitSquare (z : Fin 2 → ℤ) :
    MeasurableSet (halfOpenUnitSquare z) := by
  have he : halfOpenUnitSquare z = ⋂ j, {x : PlanePoint | x j - (z j : ℝ) ∈ Ico 0 1} := by
    ext x
    simp [halfOpenUnitSquare]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).sub continuous_const).measurable))

private theorem exists_halfOpenUnitSquare_pos {μ : Measure PlanePoint} (h : μ ≠ 0) :
    ∃ z, 0 < μ (halfOpenUnitSquare z) := by
  by_contra! hz
  have hU : (⋃ z, halfOpenUnitSquare z) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨fun i => ⌊x i⌋, fun j => ?_⟩
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one (x j)]⟩
  exact h (Measure.measure_univ_eq_zero.mp (hU ▸ measure_iUnion_null fun z => le_antisymm (hz z) bot_le))

private def frostmanBoolDigit (b : Bool) : Fin 2 := if b then 1 else 0

private theorem ofDigits_frostmanBoolDigit (w : CantorSeq) :
    Real.ofDigits (fun k => frostmanBoolDigit (w k)) = cantorReal w := by
  apply tsum_congr
  intro k
  cases h : w k <;> simp [Real.ofDigitsTerm, frostmanBoolDigit, h, one_div]

private def frostmanSquareAddress (z : Fin 2 → ℤ) (x : PlanePoint) : Address :=
  fun k => pair (frostmanBoolDigit (sphereRealBits (x 0 - z 0) k))
    (frostmanBoolDigit (sphereRealBits (x 1 - z 1) k))

private theorem measurable_frostmanSquareAddress (z : Fin 2 → ℤ) : Measurable (frostmanSquareAddress z) := by
  apply Measurable.of_eval
  intro k
  have hm (i : Fin 2) : Measurable (fun x : PlanePoint => sphereRealBits (x i - z i) k) :=
    (measurable_pi_apply k).comp (sphereRealBits_measurable.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).sub continuous_const).measurable))
  have hg : Measurable (fun b : Bool × Bool => pair (frostmanBoolDigit b.1) (frostmanBoolDigit b.2)) :=
    measurable_of_countable _
  exact hg.comp ((hm 0).prodMk (hm 1))

/-- Translating the quadtree map preserves continuity. -/
theorem continuous_frostmanTranslatedPoint (z : Fin 2 → ℤ) : Continuous (frostmanTranslatedPoint z) :=
  continuous_const.add continuous_coded

private theorem frostmanSquareAddress_rightInverse (z : Fin 2 → ℤ) {x : PlanePoint}
    (hx : x ∈ halfOpenUnitSquare z) :
    frostmanTranslatedPoint z (frostmanSquareAddress z x) = x := by
  ext j
  change (z j : ℝ) + Real.ofDigits _ = x j
  have hbits (i : Fin 2) := sphereCantorReal_realBits (x i - z i) (hx i)
  fin_cases j <;> simp [frostmanSquareAddress, ofDigits_frostmanBoolDigit, hbits]

/-- A nonzero planar witness admits a symbolic probability lift inside one
integer translate. Its image stays on the source and every cylinder has a
uniform power-law upper bound. -/
theorem FrostmanMeasureWitness.exists_address_lift {K : Set PlanePoint} {t : ℝ≥0}
    (m : FrostmanMeasureWitness K t) (hK : IsClosed K) :
    ∃ (z : Fin 2 → ℤ) (ν : Measure Address), IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν, frostmanTranslatedPoint z a ∈ K) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ w : Word, ν (wordCell w) ≤ ENNReal.ofReal (C * side w.1 ^ (t : ℝ)) := by
  let _ : IsFiniteMeasure m.measure := m.finite
  obtain ⟨z, hz⟩ := exists_halfOpenUnitSquare_pos m.nonzero
  let S := halfOpenUnitSquare z
  let μ := (m.measure S)⁻¹ • m.measure.restrict S
  obtain ⟨hprob, hgrowth⟩ := m.growth.normalizedRestrict hz (measure_ne_top _ _)
  let _ : IsProbabilityMeasure μ := hprob
  let f := frostmanSquareAddress z
  let p := frostmanTranslatedPoint z
  have hf : Measurable f := measurable_frostmanSquareAddress _
  have hp : Measurable p := (continuous_frostmanTranslatedPoint _).measurable
  have hμac : μ ≪ m.measure.restrict S := by
    intro U hU
    simp [μ, Measure.smul_apply, hU]
  have hs : ∀ᵐ x ∂μ, x ∈ S := hμac.ae_le (ae_restrict_mem (measurableSet_halfOpenUnitSquare z))
  have hk : ∀ᵐ x ∂μ, x ∈ K :=
    (hμac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).ae_le
      (mem_ae_iff.mpr m.supported)
  have hid : (p ∘ f) =ᵐ[μ] id := hs.mono (fun _ hx => frostmanSquareAddress_rightInverse z hx)
  have him : (μ.map f).map p = μ := by
    rw [Measure.map_map hp hf, Measure.map_congr hid, Measure.map_id]
  refine ⟨z, μ.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hprob, ?_,
    (m.constant / (m.measure S).toReal) * 3 ^ (t : ℝ), mul_pos hgrowth.constant_pos (by positivity), ?_⟩
  · exact (ae_map_iff hf.aemeasurable (hK.measurableSet.preimage hp)).mpr
      ((hid.and hk).mono (fun x h => by
        have h1 : p (f x) = x := h.1
        show p (f x) ∈ K
        rw [h1]
        exact h.2))
  · intro w
    let c := p (extend w)
    have hsub : wordCell w ⊆ p ⁻¹' Metric.ball c (3 * side w.1) := by
      intro a ha
      have h := coded_dist_le_of_mem_wordCell ha (extend_mem w)
      change dist (_ + coded a) (_ + coded (extend w)) < _
      rw [dist_add_left]
      linarith [side_pos w.1]
    calc
      _ ≤ μ.map f (p ⁻¹' Metric.ball c (3 * side w.1)) := measure_mono hsub
      _ = μ (Metric.ball c (3 * side w.1)) := by
        rw [← Measure.map_apply hp Metric.isOpen_ball.measurableSet, him]
      _ ≤ _ := (hgrowth.bound c _ (mul_pos (by norm_num) (side_pos _))).trans_eq (by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (side_pos _).le, mul_assoc])

end

end Kolmogorov.PointToSet
