/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LutzStullLineDimension
import EffectiveDimension.Line.FurstenbergDirectionDimension
import EffectiveDimension.Projections.DirectionOracleCells
import EffectiveDimension.Projections.DirectionHausdorffDeficiency
import EffectiveDimension.UniformOracle.FiniteAdvice

/-!
# Counterexample to the Section 3 restatement of Theorem 1

For arXiv:1612.00143v3, the oracle of an observed point makes the
left-hand side zero. A pair of conull conditions makes both terms in
the printed minimum at least one, using the shear `b ↦ a*x+b`.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem measurableSet_charPrefix_eq {X : Type*} [MeasurableSpace X]
    (O : X → Set ℕ) (hO : ∀ k, MeasurableSet {x | k ∈ O x})
    (u : ℕ) (w : List ℕ) : MeasurableSet {x | charPrefix (O x) u = w} := by
  classical
  by_cases hw : w.length = u
  · have hidx (j : Fin u) : j.val < w.length := by simpa only [hw] using j.isLt
    have heq : {x | charPrefix (O x) u = w} =
        ⋂ j : Fin u, {x | (if j.val ∈ O x then (1 : ℕ) else 0) = w[j.val]'(hidx j)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hx j
        have hj : j.val < (charPrefix (O x) u).length := by simp
        rw [← getElem_charPrefix (O x) u j.val hj]
        subst w
        rfl
      · intro hx
        apply List.ext_getElem (by simpa using hw.symm)
        intro j hj _
        rw [getElem_charPrefix (O x) u j hj]
        exact hx ⟨j, by simpa using hj⟩
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    by_cases h₁ : w[j.val]'(hidx j) = 1
    · simpa [h₁] using hO j.val
    · by_cases h₀ : w[j.val]'(hidx j) = 0
      · have hnegative : {x | (if j.val ∈ O x then (1 : ℕ) else 0) = w[j.val]'(hidx j)} =
            {x | j.val ∈ O x}ᶜ := by
          ext x
          by_cases hx : j.val ∈ O x <;> simp [h₀, hx]
        rw [hnegative]
        exact (hO j.val).compl
      · have hnone : {x | (if j.val ∈ O x then (1 : ℕ) else 0) = w[j.val]'(hidx j)} = ∅ := by
          ext x
          by_cases hx : j.val ∈ O x <;> simp [hx, Ne.symm h₁, Ne.symm h₀]
        rw [hnone]
        exact MeasurableSet.empty
  · have hnone : {x | charPrefix (O x) u = w} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      intro hx
      exact hw (by simpa using (congrArg List.length hx).symm)
    rw [hnone]
    exact MeasurableSet.empty

private theorem measurableSet_uniformOracle_output {X : Type*} [MeasurableSpace X]
    (O : X → Set ℕ) (hO : ∀ k, MeasurableSet {x | k ∈ O x}) (p v : BitString) :
    MeasurableSet {x | v ∈ uniformOraclePrefix (O x) (p, [])} := by
  have heq : {x | v ∈ uniformOraclePrefix (O x) (p, [])} =
      ⋃ u : ℕ, ⋃ w : List ℕ, ⋃ (_ : uApprox w (p, []) = some v),
        {x | charPrefix (O x) u = w} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := uApprox_complete (O x) (p, []) v hx
      exact ⟨u, charPrefix (O x) u, hu u le_rfl, rfl⟩
    · rintro ⟨u, w, hw, hpref⟩
      rw [← hpref] at hw
      exact uApprox_sound (O x) u (p, []) v hw
  rw [heq]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun _ => measurableSet_charPrefix_eq O hO u w

private def FullPrecisionDeficiency (O : Set ℕ) (z : RealPoint) : Prop :=
  ∃ C : ℕ, ∀ (r i : ℕ) (p : BitString),
    dist ((euclideanPresentation 1).ι i) z < dyadicRadius r →
    natBits i ∈ uniformOraclePrefix O (p, []) → r ≤ p.length + C

private theorem measurableSet_fullPrecisionDeficiency {X : Type*} [MeasurableSpace X]
    (O : X → Set ℕ) (hO : ∀ k, MeasurableSet {x | k ∈ O x})
    (f : X → RealPoint) (hf : Measurable f) :
    MeasurableSet {x | FullPrecisionDeficiency (O x) (f x)} := by
  have heq : {x | FullPrecisionDeficiency (O x) (f x)} =
      ⋃ C : ℕ, (⋃ r : ℕ, ⋃ i : ℕ, ⋃ p : BitString, ⋃ (_ : p.length + C < r),
        {x | f x ∈ Metric.ball ((euclideanPresentation 1).ι i) (dyadicRadius r)} ∩
          {x | natBits i ∈ uniformOraclePrefix (O x) (p, [])})ᶜ := by
    ext x
    simp only [FullPrecisionDeficiency, mem_ofPred_eq, mem_iUnion, mem_compl_iff, mem_inter_iff]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro ⟨r, i, p, hlt, hi, hp⟩
      exact (not_lt_of_ge (hC r i p (by rwa [dist_comm]) hp)) hlt
    · rintro ⟨C, hC⟩
      refine ⟨C, fun r i p hi hp => le_of_not_gt fun hlt => ?_⟩
      exact hC ⟨r, i, p, hlt, by rwa [Metric.mem_ball, dist_comm], hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    (Metric.isOpen_ball.measurableSet.preimage hf).inter
      (measurableSet_uniformOracle_output O hO p (natBits i))).compl

private theorem fullPrecisionDeficiency_ae (O : Set ℕ) :
    ∀ᵐ z : RealPoint ∂(volume : Measure RealPoint), FullPrecisionDeficiency O z := by
  let P := euclideanPresentation 1
  have ha := ae_boundedDyadicPrecisionDeficiency P O 1
  simp only [Nat.cast_one, one_mul] at ha
  have haVol : ∀ᵐ z : RealPoint ∂(volume : Measure RealPoint),
      ∃ D : ℕ, ∀ r : ℕ, r ≤ precisionComplexityNat P O z (dyadicRadius r) + D := by
    rw [ae_iff] at ha ⊢
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1,
      Measure.euclideanHausdorffMeasure_def (X := RealPoint) 1,
      Measure.smul_apply]
    have hzero : (Measure.hausdorffMeasure ((1 : ℕ) : ℝ) : Measure RealPoint)
        {z | ¬ ∃ D : ℕ, ∀ r : ℕ, r ≤ precisionComplexityNat P O z (dyadicRadius r) + D} = 0 := by
      simpa only [Nat.cast_one] using ha
    rw [hzero, smul_zero]
  obtain ⟨c, hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison O
  filter_upwards [haVol] with z ⟨D, hD⟩
  refine ⟨c + D, fun r i p hi hp => ?_⟩
  have hmin : precisionComplexityNat P O z (dyadicRadius r) ≤ oracleNatComplexity O i := by
    have h : precisionComplexity P O z (dyadicRadius r) ≤ (oracleNatComplexity O i : ENat) :=
      iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have hcost : uK O (natBits i) [] ≤ p.length := by
    apply ENat.natCast_le_natCast.mp
    rw [uK_coe]
    exact KP_le_programLength_of_produces hp
  have hcmp : oracleNatComplexity O i ≤ uK O (natBits i) [] + c := (hc (natBits i) []).2
  have hD' := hD r
  omega

private theorem fullPrecisionDeficiency_dimension (O : Set ℕ) (z : RealPoint)
    (hz : FullPrecisionDeficiency O z) :
    (1 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 1) O z).1 := by
  let P := euclideanPresentation 1
  obtain ⟨D, hD⟩ := hz
  obtain ⟨c, hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison O
  have hbound (r : ℕ) : r ≤ precisionComplexityNat P O z (dyadicRadius r) + (c + D) := by
    obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained P O z (dyadicRadius r) (dyadicRadius_pos r)
    obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top O (natBits i) [])
    rw [← uK_coe] at hlen
    have hpLen : p.length = uK O (natBits i) [] := by exact_mod_cast hlen
    have hcmp : uK O (natBits i) [] ≤ oracleNatComplexity O i + c := (hc (natBits i) []).1
    have hD' := hD r i p hi hp
    have hminNat : precisionComplexityNat P O z (dyadicRadius r) = oracleNatComplexity O i := by
      simp only [precisionComplexityNat, hmin, ENat.toNat_natCast]
    omega
  let f (n : ℕ) : ℝ≥0∞ := (precisionComplexityNat P O z (dyadicRadius (n + 1)) : ℝ≥0∞) /
    ((n + 1 : ℕ) : ℝ≥0∞)
  let e (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((c + D : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat ((c + D : ℕ) : ℝ)).comp
      (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
    simpa only [e, Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  rw [staticPointDimension_dyadic_succ_liminf]
  change (1 : ℝ≥0∞) ≤ liminf f atTop
  calc
    (1 : ℝ≥0∞) = liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := (liminf_const _).symm
    _ ≤ liminf (fun n => f n + e n) atTop := by
      apply liminf_le_liminf
      · exact Eventually.of_forall fun n => by
          have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          dsimp only [f, e]
          simp only [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ← ENNReal.add_div]
          apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
            (Or.inl (ENNReal.natCast_ne_top _))).2
          rw [one_mul, ← Nat.cast_add]
          exact_mod_cast hbound (n + 1)
      · isBoundedDefault
      · isBoundedDefault
    _ = liminf f atTop := ENNReal.liminf_add_of_right_tendsto_zero he f

private theorem lineParameters_measurable {X : Type*} [MeasurableSpace X]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => lineParameters (f x) (g x)) := by
  let F : X → Fin 2 → ℝ := fun x i => lineParameters (f x) (g x) i
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · change Measurable (fun x => lineParameters (f x) (g x) (0 : Fin 2))
      simpa only [lineParameters_zero] using hf
    · change Measurable (fun x => lineParameters (f x) (g x) (1 : Fin 2))
      simpa only [lineParameters_one] using hg
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hF

private theorem measurableSet_pointOracle_query {X : Type*} [MeasurableSpace X]
    {p : X → PlanePoint} (hp : Measurable p) (k : ℕ) :
    MeasurableSet {w | k ∈ pointOracle (p w)} :=
  (directionPointOracle_query_measurable 2 k).preimage hp

private theorem ae_ae_swap_line {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {p : X → Y → Prop}
    (hm : MeasurableSet {w : X × Y | p w.1 w.2})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y := by
  have hp : ∀ᵐ w ∂(μ.prod ν), p w.1 w.2 := (Measure.ae_prod_iff_ae_ae hm).2 h
  have hs : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  exact (Measure.ae_prod_iff_ae_ae (hm.preimage hs.measurable)).1 (hs.quasiMeasurePreserving.ae hp)

private theorem firstCoordinate_measurable : Measurable (fun x : RealPoint => x 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable

private theorem oneCoordinate (z : RealPoint) : euclideanOne (z 0) = z := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

private theorem exists_independent_line_coordinates :
    ∃ a b x : ℝ,
      FullPrecisionDeficiency (lineParameterOracle ∅ a b) (euclideanOne x) ∧
      FullPrecisionDeficiency (pointOracle (linePoint a b x)) (euclideanOne a) := by
  let μ : Measure RealPoint := volume
  let Pa (a b : RealPoint) := lineParameters (a 0) (b 0)
  let Oa (a b : RealPoint) := oracleJoin (∅ : Set ℕ) (pointOracle (Pa a b))
  let Ob (x y : RealPoint) := pointOracle (Pa x y)
  have hPa : Measurable (fun w : (RealPoint × RealPoint) × RealPoint => Pa w.1.1 w.1.2) :=
    lineParameters_measurable (firstCoordinate_measurable.comp (measurable_fst.comp measurable_fst))
      (firstCoordinate_measurable.comp (measurable_snd.comp measurable_fst))
  have hm₁ : MeasurableSet {w : (RealPoint × RealPoint) × RealPoint |
      FullPrecisionDeficiency (Oa w.1.1 w.1.2) w.2} := by
    apply measurableSet_fullPrecisionDeficiency _ _ _ measurable_snd
    intro k
    by_cases hk : k % 2 = 0
    · simp [Oa, mem_oracleJoin_of_even hk]
    · simpa only [Oa, mem_oracleJoin_of_odd hk] using measurableSet_pointOracle_query hPa (k / 2)
  have h₁ : ∀ᵐ x ∂μ, ∀ᵐ w ∂(μ.prod μ), FullPrecisionDeficiency (Oa w.1 w.2) x :=
    ae_ae_swap_line hm₁ (Eventually.of_forall fun w => fullPrecisionDeficiency_ae (Oa w.1 w.2))
  have h₂ (x : RealPoint) : ∀ᵐ w ∂(μ.prod μ),
      FullPrecisionDeficiency (Ob x (euclideanOne (w.1 0 * x 0) + w.2)) w.1 := by
    have hm₂ : MeasurableSet {w : RealPoint × RealPoint | FullPrecisionDeficiency (Ob x w.1) w.2} :=
      measurableSet_fullPrecisionDeficiency (fun w : RealPoint × RealPoint => Ob x w.1)
        (measurableSet_pointOracle_query (lineParameters_measurable measurable_const
          (firstCoordinate_measurable.comp measurable_fst))) Prod.snd measurable_snd
    have hsw : ∀ᵐ a ∂μ, ∀ᵐ y ∂μ, FullPrecisionDeficiency (Ob x y) a :=
      ae_ae_swap_line hm₂ (Eventually.of_forall fun y => fullPrecisionDeficiency_ae (Ob x y))
    have hm₃ : MeasurableSet {w : RealPoint × RealPoint |
        FullPrecisionDeficiency (Ob x (euclideanOne (w.1 0 * x 0) + w.2)) w.1} := by
      apply measurableSet_fullPrecisionDeficiency _ _ _ measurable_fst
      intro k
      have hsecond : Measurable (fun w : RealPoint × RealPoint => w.1 0 * x 0 + w.2 0) :=
        ((firstCoordinate_measurable.comp measurable_fst).mul_const _).add
          (firstCoordinate_measurable.comp measurable_snd)
      exact measurableSet_pointOracle_query (lineParameters_measurable measurable_const hsecond) k
    apply (Measure.ae_prod_iff_ae_ae hm₃).2
    filter_upwards [hsw] with a ha
    exact (measurePreserving_add_left μ (euclideanOne (a 0 * x 0))).quasiMeasurePreserving.ae ha
  obtain ⟨x, hx⟩ := h₁.exists
  have hμ : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
  have hprod : μ.prod μ ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, ← Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero hμ hμ
  obtain ⟨w, hw₁, hw₂⟩ := @Filter.Eventually.exists (RealPoint × RealPoint) _
    (ae (μ.prod μ)) (ae_neBot.mpr hprod) (hx.and (h₂ x))
  exact ⟨w.1 0, w.2 0, x 0, by rwa [oneCoordinate], by rwa [oneCoordinate]⟩

/-- The §3 restatement of Theorem 1 is false when its final term omits
the base oracle. The oracle of the line point itself suffices. -/
theorem lutzStull1612_theorem1_counterexample :
    ∃ (A : Set ℕ) (a b x : ℝ),
      (staticPointDimensions (euclideanPresentation 2) A (linePoint a b x)).1 <
        conditionalPointDimension A (euclideanOne x) (lineParameters a b) +
          min (staticPointDimensions (euclideanPresentation 2) A (lineParameters a b)).1
            (staticPointDimensions (euclideanPresentation 1)
              (lineParameterOracle ∅ a b) (euclideanOne x)).1 := by
  obtain ⟨a, b, x, hx, ha⟩ := exists_independent_line_coordinates
  let A := pointOracle (linePoint a b x)
  have ha' := fullPrecisionDeficiency_dimension A (euclideanOne a) ha
  have hx' := fullPrecisionDeficiency_dimension (lineParameterOracle ∅ a b) (euclideanOne x) hx
  have hparam := ha'.trans (slope_dimension_le_lineParameters A a b)
  have hpoint : (staticPointDimensions (euclideanPresentation 2) A (linePoint a b x)).1 = 0 := by
    apply le_antisymm _ bot_le
    exact (euclidean_lower_relative_dimension_le_upper 2 A (linePoint a b x)).trans_eq
      (pointOracle_staticPointDimensions_upper_zero (linePoint a b x))
  refine ⟨A, a, b, x, ?_⟩
  rw [hpoint]
  exact (by norm_num : (0 : ℝ≥0∞) < 1).trans_le
    ((le_min hparam hx').trans (le_add_of_nonneg_left bot_le))

end Kolmogorov.PointToSet
