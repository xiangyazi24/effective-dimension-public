/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedCovers
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import KolmogorovMathlib.Oracle.KraftChaitin
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gauged point dimensions and oracle coding of Hausdorff covers

The lower gauged point information is formed from the optimal oracle
prefix complexity of ideal-point indices. Summably coded covers give
one oracle uniformly bounding the point dimensions of every member
of a set.

References: Lutz--Lutz--Mayordomo (2023), Theorem 4.1;
the Kraft--Chaitin argument for the achieving-oracle inequality.
-/

namespace Kolmogorov.PointToSet

open Filter TopologicalSpace
open scoped Topology ENNReal Computability

variable {X : Type*} [MetricSpace X]

/-- Oracle-prefix information mass at radius δ for one gauge
parameter. Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
noncomputable def gaugedPointMass
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex) (δ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (precisionComplexityNat P A x δ) *
    (φ.gaugeAt s).weight (ENNReal.ofReal δ)

/-- Vanishing lower information mass along arbitrarily fine
positive radii. Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
def GaugedPointZero
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex) : Prop :=
  Filter.liminf (gaugedPointMass P φ A x s)
      (𝓝[>] (0 : ℝ)) = 0

/-- Critical index of lower oracle-prefix point information.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
noncomputable def gaugedPointDimension
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : GaugedPointZero P φ A x s),
      ENNReal.ofReal s.1

/-- Information mass for the logarithmic gauge
λ_s(r)=(log₂(2/r))^(-s) near zero.
Lutz--Lutz--Mayordomo (2023), Section 4. -/
noncomputable def logarithmicPointMass
    (P : Presentation X) (A : Set ℕ) (x : X)
    (s : PositiveGaugeIndex) (δ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (precisionComplexityNat P A x δ) *
    logarithmicWeight s (ENNReal.ofReal δ)

/-- Critical zero index of lower logarithmic oracle-prefix
information. Lutz--Lutz--Mayordomo (2023), Section 4. -/
noncomputable def logarithmicPointDimension
    (P : Presentation X) (A : Set ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : Filter.liminf (logarithmicPointMass P A x s)
      (𝓝[>] (0 : ℝ)) = 0),
      ENNReal.ofReal s.1

/-- A gauge family with logarithmic weights yields the same
lower point dimension as the logarithmic definition.
Lutz--Lutz--Mayordomo (2023), Section 4. -/
theorem logarithmicPointDimension_eq_gauged
    (P : Presentation X) (φ : GaugeFamily)
    (hφ : ∀ s : PositiveGaugeIndex,
      (φ.gaugeAt s).weight = logarithmicWeight s)
    (A : Set ℕ) (x : X) :
    logarithmicPointDimension P A x =
      gaugedPointDimension P φ A x := by
  unfold logarithmicPointDimension gaugedPointDimension
  apply iInf_congr
  intro s
  have hm :
      logarithmicPointMass P A x s =
        gaugedPointMass P φ A x s := by
    funext δ
    simp only [logarithmicPointMass, gaugedPointMass, hφ s]
  simp only [GaugedPointZero]
  rw [← hm]

/-- A vanishing mass test bounds the critical lower point
dimension by its gauge parameter.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedPointDimension_le_of_zero
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex)
    (h : GaugedPointZero P φ A x s) :
    gaugedPointDimension P φ A x ≤ ENNReal.ofReal s.1 := by
  unfold gaugedPointDimension
  exact iInf_le_of_le s (iInf_le _ h)

/-- Positive radii converging to zero with vanishing point
information imply the full-filter liminf-zero test.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedPointZero_of_tendsto
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex)
    (radii : ℕ → ℝ)
    (hr : Tendsto radii atTop (𝓝[>] (0 : ℝ)))
    (hm : Tendsto
      (fun n : ℕ => gaugedPointMass P φ A x s (radii n))
      atTop (𝓝 (0 : ℝ≥0∞))) :
    GaugedPointZero P φ A x s := by
  unfold GaugedPointZero
  have hle :
      Filter.liminf (gaugedPointMass P φ A x s)
          (𝓝[>] (0 : ℝ)) ≤
        Filter.liminf
          (fun n : ℕ => gaugedPointMass P φ A x s (radii n))
          atTop :=
    hr.liminf_le_liminf_comp
  exact le_antisymm (hle.trans_eq hm.liminf_eq) bot_le

/-- A positive rational lies between an extended-real index
and any strictly larger extended-real index.
Lutz--Lutz--Mayordomo (2023), rational gauge parameters. -/
private theorem positive_rational_between_ennreal
    {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ, 0 < q ∧ a < ENNReal.ofReal (q : ℝ) ∧
      ENNReal.ofReal (q : ℝ) ≤ b := by
  have ha : a ≠ ⊤ := hab.ne_top
  by_cases hb : b = ⊤
  · have hlarge : a.toReal < a.toReal + 1 := by linarith
    obtain ⟨q, hq, _⟩ := exists_rat_btwn hlarge
    have hqpos : (0 : ℝ) < (q : ℝ) :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hq
    refine ⟨q, by exact_mod_cast hqpos, ?_, by rw [hb]; exact le_top⟩
    rw [← ENNReal.ofReal_toReal ha]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hq
  · have hreal : a.toReal < b.toReal :=
      (ENNReal.toReal_lt_toReal ha hb).mpr hab
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hreal
    have hqpos : (0 : ℝ) < (q : ℝ) :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hqa
    refine ⟨q, by exact_mod_cast hqpos, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal ha]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by positivity)).mpr hqa
    · exact ENNReal.ofReal_le_of_le_toReal hqb.le

/-- Zero information at all positive rational gauge indices
above a bound gives the exact critical dimension bound.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedPointDimension_le_of_rational_zero
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (H : ℝ≥0∞)
    (h : ∀ s : PositiveGaugeIndex,
      (∃ q : ℚ, (q : ℝ) = s.1) →
      H < ENNReal.ofReal s.1 →
      GaugedPointZero P φ A x s) :
    gaugedPointDimension P φ A x ≤ H := by
  by_cases htop : H = ⊤
  · rw [htop]
    exact le_top
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hy
  obtain ⟨q, hq, hHq, hqy⟩ := positive_rational_between_ennreal hy
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let s : PositiveGaugeIndex := ⟨(q : ℝ), hqreal⟩
  have hz : GaugedPointZero P φ A x s := h s ⟨q, rfl⟩ hHq
  exact (gaugedPointDimension_le_of_zero P φ A x s hz).trans hqy

/-- An ideal center inside the approximation ball bounds
precision complexity by its oracle-prefix complexity.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedPrecisionComplexity_le_center
    (P : Presentation X) (A : Set ℕ) (x : X)
    (δ : ℝ) (i : ℕ)
    (hi : dist (P.ι i) x < δ) :
    precisionComplexityNat P A x δ ≤ oracleNatComplexity A i := by
  have h :
      precisionComplexity P A x δ ≤
        (oracleNatComplexity A i : ℕ∞) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

/-- A short oracle description of an ideal center bounds the
gauged information mass at its approximation radius.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedPointMass_le_of_code
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex)
    (δ : ℝ) (i length overhead r : ℕ)
    (hi : dist (P.ι i) x < δ)
    (hcomplex : oracleNatComplexity A i ≤ length + overhead)
    (hweight :
      (2 : ℝ≥0∞) ^ length *
        (φ.gaugeAt s).weight (ENNReal.ofReal δ) ≤
        ((2 : ℝ≥0∞)⁻¹) ^ r) :
    gaugedPointMass P φ A x s δ ≤
      (2 : ℝ≥0∞) ^ overhead * ((2 : ℝ≥0∞)⁻¹) ^ r := by
  have hprec :
      precisionComplexityNat P A x δ ≤ length + overhead :=
    (gaugedPrecisionComplexity_le_center P A x δ i hi).trans hcomplex
  unfold gaugedPointMass
  calc
    (2 : ℝ≥0∞) ^ (precisionComplexityNat P A x δ) *
        (φ.gaugeAt s).weight (ENNReal.ofReal δ) ≤
      (2 : ℝ≥0∞) ^ (length + overhead) *
        (φ.gaugeAt s).weight (ENNReal.ofReal δ) := by
          exact mul_le_mul'
            (pow_le_pow_right₀
              (by norm_num : (1 : ℝ≥0∞) ≤ 2) hprec) le_rfl
    _ = (2 : ℝ≥0∞) ^ overhead *
        ((2 : ℝ≥0∞) ^ length *
          (φ.gaugeAt s).weight (ENNReal.ofReal δ)) := by
          rw [pow_add]
          ac_rfl
    _ ≤ (2 : ℝ≥0∞) ^ overhead *
        ((2 : ℝ≥0∞)⁻¹) ^ r :=
      mul_le_mul' le_rfl hweight

/-- Positive radii bounded above by inverse dyadic powers
converge to zero through positive values.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem tendsto_gauged_radii
    (radii : ℕ → ℝ)
    (hr : ∀ n, 0 < radii n ∧
      radii n ≤ ((2 : ℝ)⁻¹) ^ n) :
    Tendsto radii atTop (𝓝[>] (0 : ℝ)) := by
  have hpow : Tendsto
      (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hzero : Tendsto radii atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hpow
    · exact Eventually.of_forall (fun n => (hr n).1.le)
    · exact Eventually.of_forall (fun n => (hr n).2)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hzero, Eventually.of_forall
      (fun n => Set.mem_Ioi.mpr (hr n).1)⟩

/-- Every total optional prefix-code request stream is computable
from one characteristic oracle encoding its entire table.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem exists_oracle_computable_gauged_requests
    (req : ℕ → Option (BitString × ℕ)) :
    ∃ A : Set ℕ, ComputableIn {charOracle A} req := by
  classical
  let v : ℕ → ℕ → ℤ := fun n _ =>
    (Encodable.encode (req n) : ℤ)
  obtain ⟨A, _, _, hv⟩ :=
    oracle_joins_tables ∅ (fun _ => ∅) v
  have hcode : ComputableIn {charOracle A}
      (fun n => Encodable.encode (req n)) := by
    have h := (ComputableReals.primrec_intToNat.to_comp.computableIn).comp
      (hv.comp (Computable.id.pair (Computable.const 0)).computableIn)
    simpa only [v, Int.toNat_natCast, id_eq] using h
  have hreq : ComputableIn {charOracle A} req := by
    have hd : Computable
        (fun n : ℕ =>
          (Encodable.decode (α := Option (BitString × ℕ)) n).getD none) :=
      Computable.option_getD Computable.decode (Computable.const none)
    exact (hd.computableIn.comp hcode).of_eq
      (fun n => by simp)
  exact ⟨A, hreq⟩

/-- One countable stream of ideal-center descriptions serves
all rational parameters above a Hausdorff threshold, with total
Kraft mass at most one eighth.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
structure SummableGaugedCoverStream
    (P : Presentation X) (φ : GaugeFamily)
    (E : Set X) (H : ℝ≥0∞) where
  requests : ℕ → Option (BitString × ℕ)
  mass_le_eighth : oracleRequestMass requests ≤ (1 / 8 : ℝ≥0∞)
  approximates :
    ∀ s : PositiveGaugeIndex,
      (∃ q : ℚ, (q : ℝ) = s.1) →
      H < ENNReal.ofReal s.1 →
      ∀ x ∈ E,
        ∃ radii : ℕ → ℝ,
        ∃ center stage length : ℕ → ℕ,
          (∀ r : ℕ, 0 < radii r ∧
            radii r ≤ ((2 : ℝ)⁻¹) ^ r) ∧
          (∀ r : ℕ, dist (P.ι (center r)) x < radii r) ∧
          (∀ r : ℕ,
            requests (stage r) =
              some (natBits (center r), length r)) ∧
          (∀ r : ℕ,
            (2 : ℝ≥0∞) ^ (length r) *
              (φ.gaugeAt s).weight (ENNReal.ofReal (radii r)) ≤
              ((2 : ℝ≥0∞)⁻¹) ^ r)

/-- One summable request stream produces an oracle uniformly
bounding all lower gauged point dimensions of the set.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem SummableGaugedCoverStream.achievingOracle
    (P : Presentation X) (φ : GaugeFamily)
    (E : Set X) (H : ℝ≥0∞)
    (h : SummableGaugedCoverStream P φ E H) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, gaugedPointDimension P φ A x) ≤ H := by
  classical
  obtain ⟨A, hcomp⟩ :=
    exists_oracle_computable_gauged_requests h.requests
  have hmass : oracleRequestMass h.requests ≤ 1 :=
    h.mass_le_eighth.trans (by norm_num : (1 / 8 : ℝ≥0∞) ≤ 1)
  obtain ⟨c, hc⟩ :=
    oracle_kraftChaitin_bound A h.requests hcomp hmass
  refine ⟨A, ?_⟩
  apply iSup₂_le
  intro x hx
  apply gaugedPointDimension_le_of_rational_zero P φ A x H
  intro s hsrat hsH
  obtain ⟨radii, center, stage, length, hr, hdist, hreq, hweight⟩ :=
    h.approximates s hsrat hsH x hx
  have hr0 : Tendsto radii atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_gauged_radii radii hr
  have hlimBase :
      Tendsto (fun r : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ r)
        atTop (𝓝 (0 : ℝ≥0∞)) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
  have hlimBound :
      Tendsto
        (fun r : ℕ =>
          (2 : ℝ≥0∞) ^ c * ((2 : ℝ≥0∞)⁻¹) ^ r)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hmul := ENNReal.Tendsto.const_mul hlimBase
      (Or.inr (by simp : (2 : ℝ≥0∞) ^ c ≠ ⊤))
    simpa only [mul_zero] using hmul
  have hbound (r : ℕ) :
      gaugedPointMass P φ A x s (radii r) ≤
        (2 : ℝ≥0∞) ^ c * ((2 : ℝ≥0∞)⁻¹) ^ r := by
    have hk : oracleNatComplexity A (center r) ≤ length r + c := by
      simpa only [oracleNatComplexity] using
        (hc (stage r) (natBits (center r))
          (length r) (hreq r))
    exact gaugedPointMass_le_of_code P φ A x s
      (radii r) (center r) (length r) c r
      (hdist r) hk (hweight r)
  have hlim : Tendsto
      (fun r : ℕ => gaugedPointMass P φ A x s (radii r))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlimBound
    · exact Eventually.of_forall (fun r => bot_le)
    · exact Eventually.of_forall hbound
  exact gaugedPointZero_of_tendsto P φ A x s
    radii hr0 hlim

/-- A summable cover stream at the Hausdorff critical index
gives an achieving oracle independent of the choice of gauge
parameter. Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedHausdorff_achieving_of_coverStream
    [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (h : SummableGaugedCoverStream P φ E
      (gaugedHausdorffDimension φ E)) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, gaugedPointDimension P φ A x) ≤
        gaugedHausdorffDimension φ E :=
  SummableGaugedCoverStream.achievingOracle
    P φ E (gaugedHausdorffDimension φ E) h

/-- Logarithmic weights inherit the achieving inequality from
the same summable stream of ideal-center descriptions.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem logarithmicHausdorff_achieving_of_coverStream
    [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily)
    (hlog : ∀ s : PositiveGaugeIndex,
      (φ.gaugeAt s).weight = logarithmicWeight s)
    (E : Set X)
    (h : SummableGaugedCoverStream P φ E
      (gaugedHausdorffDimension φ E)) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, logarithmicPointDimension P A x) ≤
        gaugedHausdorffDimension φ E := by
  obtain ⟨A, hA⟩ :=
    gaugedHausdorff_achieving_of_coverStream P φ E h
  refine ⟨A, ?_⟩
  have hdim (x : X) :
      logarithmicPointDimension P A x =
        gaugedPointDimension P φ A x :=
    logarithmicPointDimension_eq_gauged P φ hlog A x
  calc
    (⨆ x ∈ E, logarithmicPointDimension P A x) =
        (⨆ x ∈ E, gaugedPointDimension P φ A x) := by
      simp_rw [hdim]
    _ ≤ _ := hA

/-- The empty set has gauged dimension zero for any oracle.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedHausdorff_achieving_empty
    [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily) :
    ∃ A : Set ℕ,
      (⨆ x ∈ (∅ : Set X), gaugedPointDimension P φ A x) ≤
        gaugedHausdorffDimension φ (∅ : Set X) := by
  refine ⟨∅, ?_⟩
  simp

/-- Infinite gauged Hausdorff dimension imposes no restriction
on an achieving oracle.
Lutz--Lutz--Mayordomo (2023), Theorem 4.1. -/
theorem gaugedHausdorff_achieving_top
    [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily) (E : Set X)
    (h : gaugedHausdorffDimension φ E = ⊤) :
    ∃ A : Set ℕ,
      (⨆ x ∈ E, gaugedPointDimension P φ A x) ≤
        gaugedHausdorffDimension φ E := by
  refine ⟨∅, ?_⟩
  rw [h]
  exact le_top

end Kolmogorov.PointToSet
