/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereRationalChart
import EffectiveDimension.Products.InterleavedBinaryWords
import KolmogorovMathlib.MonotoneComplexity.Omega.NullRealCantor
import KolmogorovMathlib.MonotoneComplexity.Dimension.DyadicEndpoint.MapTotality
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Fair binary sampling of Euclidean parameter cubes

The one-dimensional law is proved using the interval representation
of a probability on Cantor space. The joint law is obtained by
reindexing independent Bernoulli coordinates. Lutz--Stull, Theorem 4.4. -/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

private theorem fairTree : IsContinuousTreeSemimeasure (cantorMass uniformMeasure) :=
  (isLowerSemicomputableContinuousSemimeasure_of_isComputableMeasure
    isComputableMeasure_uniform).1

/-- The interval representation of a real in the half-open unit
interval as a fair binary sequence. Outside the interval the map
uses the totalized stream convention. -/
def sphereRealBits (x : ℝ) : CantorSeq :=
  bitStreamToCantor (treeIcoStream fairTree x)

/-- The interval representation is measurable. -/
theorem sphereRealBits_measurable : Measurable sphereRealBits :=
  measurable_bitStreamToCantor.comp (measurable_treeIcoStream fairTree)

private theorem sphereRealBits_stream_infinite (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ w : CantorSeq, treeIcoStream fairTree x = BitStream.infinite w := by
  cases h : treeIcoStream fairTree x with
  | finite p =>
      obtain ⟨q, hlen, hq⟩ := exists_length_eq_mem_treeIco uniformMeasure hx (p.length+1)
      have hm : treeIcoStream fairTree x ∈ bitStreamCylinder q :=
        (mem_bitStreamCylinder_treeIcoStream fairTree q x).mpr (Or.inr hq)
      rw [h] at hm
      have hle := (mem_bitStreamCylinder_finite.mp hm).length_le
      omega
  | infinite w => exact ⟨w, rfl⟩

/-- On the unit interval the preimage of a binary cylinder is
precisely its half-open interval. -/
theorem sphereRealBits_mem_cylinder (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (p : BitString) :
    sphereRealBits x ∈ cantorCylinder p ↔
      x ∈ treeIco (cantorMass uniformMeasure) p := by
  obtain ⟨w, hw⟩ := sphereRealBits_stream_infinite x hx
  have he := mem_bitStreamCylinder_treeIcoStream fairTree p x
  rw [hw, mem_bitStreamCylinder_infinite] at he
  have he' : sphereRealBits x = w := by
    unfold sphereRealBits
    rw [hw]
    rfl
  rw [he']
  change IsCantorPrefix p w ↔ _
  rw [he]
  change p = [] ∨ x ∈ treeIco (cantorMass uniformMeasure) p ↔ _
  constructor
  · rintro (rfl | hp)
    · rwa [treeIco_nil fairTree]
    · exact hp
  · exact Or.inr

/-- Lebesgue probability on the half-open unit interval is sent
to fair binary measure by the interval representation. -/
theorem sphereRealBits_map :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map sphereRealBits = uniformMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp⟩
  apply cantorMeasure_unique
  intro p
  have hset : sphereRealBits ⁻¹' cantorCylinder p ∩ Set.Ico (0 : ℝ) 1 =
      treeIco (cantorMass uniformMeasure) p := by
    ext x
    constructor
    · intro hx
      exact (sphereRealBits_mem_cylinder x hx.2 p).mp hx.1
    · intro hx
      have hsub := treeIco_prefix_subset fairTree (List.nil_prefix (l := p))
      rw [treeIco_nil fairTree] at hsub
      exact ⟨(sphereRealBits_mem_cylinder x (hsub hx) p).mpr hx, hsub hx⟩
  rw [cantorMass, Measure.map_apply sphereRealBits_measurable
      (measurableSet_cantorCylinder p),
    Measure.restrict_apply' measurableSet_Ico, hset, treeIco, Real.volume_Ico,
    add_sub_cancel_left]
  exact ENNReal.ofReal_toReal (fairTree.ne_top p)

/-- The binary-series map is measurable. -/
theorem sphereCantorReal_measurable : Measurable Kolmogorov.cantorReal := by
  refine measurable_of_tendsto_metrizable
    (f := fun n w => ∑ i ∈ Finset.range n, bitTerm w i) ?_ ?_
  · intro n
    apply Finset.measurable_sum
    intro i _
    unfold bitTerm
    have h : MeasurableSet {w : CantorSeq | w i = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply i)
    exact Measurable.ite h measurable_const measurable_const
  · apply tendsto_pi_nhds.mpr
    intro w
    rw [cantorReal_eq_tsum_bitTerm]
    exact (summable_bitTerm w).hasSum.tendsto_sum_nat

/-- Binary evaluation inverts the interval representation on
the half-open unit interval. -/
theorem sphereCantorReal_realBits (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Kolmogorov.cantorReal (sphereRealBits x) = x := by
  let w := sphereRealBits x
  have hbound (n : ℕ) : |Kolmogorov.cantorReal w - x| ≤ (2 : ℝ)⁻¹ ^ n := by
    let p := cantorPrefix w n
    have hp : w ∈ cantorCylinder p := by
      change IsCantorPrefix (cantorPrefix w n) w
      rw [isCantorPrefix_iff_cantorPrefix_eq, cantorPrefix_length]
    have h1 := (sphereRealBits_mem_cylinder x hx p).mp hp
    rw [cantorMass_uniformMeasure_eq_lengthMeasure] at h1
    have h2 := cantorReal_mem_binaryClosedInterval w n
    change Kolmogorov.cantorReal w ∈ binaryClosedInterval p at h2
    rw [treeIco, Set.mem_Ico] at h1
    rw [binaryClosedInterval, Set.mem_Icc] at h2
    have hlen : (lengthMeasure p).toReal = (2 : ℝ)⁻¹ ^ n := by
      rw [lengthMeasure_toReal, show p.length = n from cantorPrefix_length w n]
    rw [hlen] at h1 h2
    exact abs_le.mpr ⟨by linarith only [h1.2, h2.1],
      by linarith only [h1.1, h2.2]⟩
  by_contra hn
  have hp : 0 < |Kolmogorov.cantorReal w - x| :=
    abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hp
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact (not_lt_of_ge (hbound n)) hn'

/-- A fair binary real is uniformly distributed on the unit interval. -/
theorem sphereCantorReal_map :
    uniformMeasure.map Kolmogorov.cantorReal =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [← sphereRealBits_map, Measure.map_map sphereCantorReal_measurable
    sphereRealBits_measurable]
  have he : Kolmogorov.cantorReal ∘ sphereRealBits =ᵐ[
      volume.restrict (Set.Ico (0 : ℝ) 1)] id := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ico] with x hx
    exact sphereCantorReal_realBits x hx
  rw [Measure.map_congr he, Measure.map_id]

/-- The unit-cube probability equals the finite product of the
one-dimensional interval probabilities. -/
theorem sphereParameterMeasure_eq_pi (d : ℕ) :
    sphereParameterMeasure d =
      Measure.pi (fun _ : Fin d => volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [sphereParameterMeasure, Measure.restrict_apply' (sphereParameterCube_measurable d)]
  have he : (Set.univ.pi s) ∩ sphereParameterCube d =
      Set.univ.pi (fun i => s i ∩ Set.Ico (0 : ℝ) 1) := by
    ext u
    simp only [sphereParameterCube, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [he]
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
      (Set.univ.pi (fun i => s i ∩ Set.Ico (0 : ℝ) 1)) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.restrict_apply' measurableSet_Ico]

/-- Split a fair bit stream into d+1 streams, with coordinate zero
reserved for the program. -/
def sphereStreamSplit (d : ℕ) (b : CantorSeq) (i : Fin (d+1)) (k : ℕ) : Bool :=
  b ((d+1)*k+i.val)

private theorem sphereStreamIndex_injective (d : ℕ) :
    Function.Injective (fun p : Fin (d+1) × ℕ => (d+1)*p.2+p.1.val) := by
  intro p q h
  have h' : (d+1)*p.2+p.1.val = (d+1)*q.2+q.1.val := h
  have hmod (i : Fin (d+1)) (k : ℕ) : ((d+1)*k+i.val) % (d+1) = i.val := by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt i.isLt]
  have hi : ((d+1)*p.2+p.1.val) % (d+1) = ((d+1)*q.2+q.1.val) % (d+1) := by rw [h']
  rw [hmod, hmod] at hi
  have hk : (d+1)*p.2 = (d+1)*q.2 := by omega
  exact Prod.ext (Fin.ext hi) (mul_left_cancel₀ (by omega : d+1 ≠ 0) hk)

/-- The splitting map is measurable. -/
theorem sphereStreamSplit_measurable (d : ℕ) :
    Measurable (sphereStreamSplit d) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro k
  exact measurable_pi_apply ((d+1)*k+i.val)

private theorem sphereStreamSplit_map_infinitePi (d : ℕ)
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (sphereStreamSplit d) =
      Measure.pi (fun _ : Fin (d+1) => Measure.infinitePi (fun _ : ℕ => ν)) := by
  let f : CantorSeq → (Fin (d+1) × ℕ → Bool) :=
    fun b p => b ((d+1)*p.2+p.1.val)
  let c := MeasurableEquiv.curry (Fin (d+1)) ℕ Bool
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro p
    exact measurable_pi_apply ((d+1)*p.2+p.1.val)
  have hmap : (Measure.infinitePi (fun _ : ℕ => ν)).map f =
      Measure.infinitePi (fun _ : Fin (d+1) × ℕ => ν) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
      (sphereStreamIndex_injective d)
  have hc : (Measure.infinitePi (fun _ : Fin (d+1) × ℕ => ν)).map c =
      Measure.infinitePi (fun _ : Fin (d+1) => Measure.infinitePi (fun _ : ℕ => ν)) :=
    Measure.infinitePi_map_curry (fun (_ : Fin (d+1)) (_ : ℕ) => ν)
  change (Measure.infinitePi (fun _ : ℕ => ν)).map (c ∘ f) = _
  rw [← Measure.map_map c.measurable hf, hmap, hc, Measure.infinitePi_eq_pi]

/-- The d+1 extracted streams have the product of fair binary laws. -/
theorem sphereStreamSplit_map (d : ℕ) :
    uniformMeasure.map (sphereStreamSplit d) =
      Measure.pi (fun _ : Fin (d+1) => uniformMeasure) := by
  unfold uniformMeasure bernoulliMeasure
  exact sphereStreamSplit_map_infinitePi d _

/-- The independent program stream and rationally parametrized
direction are sampled by a single fair sequence. -/
def sphereChartSampler (d : ℕ) (a : Fin d → ℤ) (b : CantorSeq) :
    EuclideanSpace ℝ (Fin (d+1)) × CantorSeq :=
  (sphereTranslatedChart d a (fun i => Kolmogorov.cantorReal (sphereStreamSplit d b i.succ)),
    sphereStreamSplit d b 0)

/-- Coordinatewise binary evaluation followed by the rational chart
has exactly the chart law. -/
theorem sphereChartSampler_coordinates (d : ℕ) (a : Fin d → ℤ) :
    MeasurePreserving (fun b : Fin d → CantorSeq =>
      sphereTranslatedChart d a (fun i => Kolmogorov.cantorReal (b i)))
      (Measure.pi (fun _ : Fin d => uniformMeasure)) (sphereChartLaw d a) := by
  have hcoord : MeasurePreserving
      (fun b : Fin d → CantorSeq => fun i => Kolmogorov.cantorReal (b i))
      (Measure.pi (fun _ : Fin d => uniformMeasure)) (sphereParameterMeasure d) := by
    rw [sphereParameterMeasure_eq_pi]
    exact measurePreserving_pi _ _ (fun _ =>
      ⟨sphereCantorReal_measurable, sphereCantorReal_map⟩)
  have hchart : MeasurePreserving (sphereTranslatedChart d a)
      (sphereParameterMeasure d) (sphereChartLaw d a) :=
    ⟨(sphereTranslatedChart_differentiable d a).continuous.measurable, rfl⟩
  exact hchart.comp hcoord

/-- Separating the head coordinate from the tail coordinates of the
product of fair binary laws. -/
theorem sphereHeadTail_measurePreserving (d : ℕ) :
    MeasurePreserving
      (fun x : Fin (d+1) → CantorSeq => (x 0, fun i : Fin d => x i.succ))
      (Measure.pi (fun _ : Fin (d+1) => uniformMeasure))
      (uniformMeasure.prod (Measure.pi (fun _ : Fin d => uniformMeasure))) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => uniformMeasure) 0

/-- The sampler's joint law is exactly the product of the direction
law and the independent fair program law. -/
theorem sphereChartSampler_measurePreserving (d : ℕ) (a : Fin d → ℤ) :
    MeasurePreserving (sphereChartSampler d a) uniformMeasure
      ((sphereChartLaw d a).prod uniformMeasure) := by
  have hs : MeasurePreserving (sphereStreamSplit d) uniformMeasure
      (Measure.pi (fun _ : Fin (d+1) => uniformMeasure)) :=
    ⟨sphereStreamSplit_measurable d, sphereStreamSplit_map d⟩
  have hp := sphereHeadTail_measurePreserving d
  have hswap : MeasurePreserving Prod.swap
      (uniformMeasure.prod (Measure.pi (fun _ : Fin d => uniformMeasure)))
      ((Measure.pi (fun _ : Fin d => uniformMeasure)).prod uniformMeasure) :=
    Measure.measurePreserving_swap
  let f : (Fin d → CantorSeq) → EuclideanSpace ℝ (Fin (d+1)) :=
    fun b => sphereTranslatedChart d a (fun i => Kolmogorov.cantorReal (b i))
  have hf : MeasurePreserving f (Measure.pi (fun _ : Fin d => uniformMeasure))
      (sphereChartLaw d a) := sphereChartSampler_coordinates d a
  have hpost : MeasurePreserving (Prod.map f (@id CantorSeq))
      ((Measure.pi (fun _ : Fin d => uniformMeasure)).prod uniformMeasure)
      ((sphereChartLaw d a).prod uniformMeasure) := by
    refine ⟨hf.measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ hf.measurable measurable_id,
      hf.map_eq, Measure.map_id]
  have hall := hpost.comp (hswap.comp (hp.comp hs))
  have hfun : (Prod.map f (@id CantorSeq) ∘ Prod.swap ∘
      (fun x : Fin (d+1) → CantorSeq => (x 0, fun i : Fin d => x i.succ)) ∘
      sphereStreamSplit d) = sphereChartSampler d a := by
    funext b
    rfl
  rw [hfun] at hall
  exact hall

end

end Kolmogorov.PointToSet
