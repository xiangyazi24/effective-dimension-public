/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup

/-!
# Jump gauges and actual-diameter packing

The journal jump of the power gauge is ψ_s(d) = 2^(-d^(-s))
at positive finite d, and ψ_s(0) = 0. Packing weights the actual
extended diameters of disjoint open balls; the covering number uses
open balls with their specified numerical radii.

Reference: Lutz, Lutz and Mayordomo (2023), Theorem 5.2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

variable {Y : Type*} [MetricSpace Y]

/-- The jump of θ_s(d)=d^s, including zero diameter and a
finite extension at infinite diameter.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpPowerWeight (s : ℝ) (d : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if d = 0 then 0 else if d = ⊤ then 1 else
    ENNReal.ofReal ((2 : ℝ) ^ (-(d.toReal ^ (-s))))

/-- Zero diameter has zero jump weight.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpPowerWeight_zero (s : ℝ) :
    jumpPowerWeight s 0 = 0 := by
  simp [jumpPowerWeight]

/-- The value assigned at extended infinite diameter is one.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpPowerWeight_top (s : ℝ) :
    jumpPowerWeight s ⊤ = 1 := by
  simp [jumpPowerWeight]

/-- The positive-finite branch is precisely the journal jump.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpPowerWeight_of_pos_finite
    (s : ℝ) (d : ℝ≥0∞) (hd : d ≠ 0) (hfinite : d ≠ ⊤) :
    jumpPowerWeight s d =
      ENNReal.ofReal ((2 : ℝ) ^ (-(d.toReal ^ (-s)))) := by
  simp [jumpPowerWeight, hd, hfinite]

/-- Jump weights are antitone in the exponent only on
diameters bounded by one.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpPowerWeight_antitone_exponent
    {s t : ℝ} (hst : s ≤ t) {d : ℝ≥0∞} (hd : d ≤ 1) :
    jumpPowerWeight t d ≤ jumpPowerWeight s d := by
  by_cases hzero : d = 0
  · simp [hzero]
  have hfinite : d ≠ ⊤ :=
    (lt_of_le_of_lt hd ENNReal.one_lt_top).ne
  have hpos : 0 < d.toReal := ENNReal.toReal_pos hzero hfinite
  have hone : d.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono
      (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hd
    simpa using h
  have hpow : d.toReal ^ (-s) ≤ d.toReal ^ (-t) :=
    Real.rpow_le_rpow_of_exponent_ge hpos hone (by linarith)
  have hexp :
      (2 : ℝ) ^ (-(d.toReal ^ (-t))) ≤
        (2 : ℝ) ^ (-(d.toReal ^ (-s))) :=
    Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hpow)
  rw [jumpPowerWeight_of_pos_finite t d hzero hfinite,
    jumpPowerWeight_of_pos_finite s d hzero hfinite]
  exact ENNReal.ofReal_le_ofReal hexp

/-- The infimum of extended cardinalities of sets of centers
whose open balls of numerical radius ε cover the target set.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def openBallCoveringNumber (S : Set Y) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ C : Set Y, ⨅ (_ : S ⊆ ⋃ c ∈ C, Metric.ball c ε),
    (C.encard : ℝ≥0∞)

/-- Open-ball covering numbers are monotone under inclusion.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem openBallCoveringNumber_mono
    {S T : Set Y} (hST : S ⊆ T) (ε : ℝ) :
    openBallCoveringNumber S ε ≤ openBallCoveringNumber T ε := by
  unfold openBallCoveringNumber
  refine le_iInf fun C => le_iInf fun hC => ?_
  exact iInf_le_of_le C (iInf_le _ (hST.trans hC))

/-- The open-ball covering number of the empty set is zero.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem openBallCoveringNumber_empty (ε : ℝ) :
    openBallCoveringNumber (∅ : Set Y) ε = 0 := by
  refine le_antisymm ?_ bot_le
  unfold openBallCoveringNumber
  exact iInf_le_of_le (∅ : Set Y)
    (iInf_le_of_le (Set.empty_subset _) (by simp))

/-- The supremum of jump weights of disjoint open balls centered
in S, with actual extended diameter at most ofReal δ.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpActualDiameterPackingContent
    (S : Set Y) (s δ : ℝ) : ℝ≥0∞ :=
  ⨆ F : Set (Y × ℝ),
    ⨆ (_ : IsDisjointMetricBallFamily S F ∧
      ∀ a ∈ F,
        Metric.ediam (Metric.ball a.1 a.2) ≤ ENNReal.ofReal δ),
      ∑' a : F,
        jumpPowerWeight s (Metric.ediam (Metric.ball a.val.1 a.val.2))

/-- Infimum of actual-diameter jump packing contents
over strictly positive cutoffs.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpActualDiameterPackingPremeasure
    (S : Set Y) (s : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ (_ : 0 < δ),
    jumpActualDiameterPackingContent S s δ

/-- The countable-cover regularization of the jump premeasure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpActualDiameterPackingOuterMeasure
    (S : Set Y) (s : ℝ) : ℝ≥0∞ :=
  ⨅ Z : ℕ → Set Y, ⨅ (_ : S ⊆ ⋃ j, Z j),
    ∑' j, jumpActualDiameterPackingPremeasure (Z j) s

/-- Critical exponent for zero actual-diameter jump premeasure,
without countable regularization.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpActualDiameterPackingPremeasureDimension
    (S : Set Y) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 < s),
    ⨅ (_ : jumpActualDiameterPackingPremeasure S s = 0),
      ENNReal.ofReal s

/-- Critical exponent for zero countably regularized
actual-diameter jump packing outer measure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpActualDiameterPackingDimension
    (S : Set Y) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 < s),
    ⨅ (_ : jumpActualDiameterPackingOuterMeasure S s = 0),
      ENNReal.ofReal s

/-- The jump upper Minkowski dimension uses an open-ball
covering number and jump weight at the same numerical radius.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def jumpUpperMinkowskiDimension
    (S : Set Y) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 < s),
    ⨅ (_ :
      limsup (fun ε : ℝ =>
        openBallCoveringNumber S ε *
          jumpPowerWeight s (ENNReal.ofReal ε))
        (𝓝[>] (0 : ℝ)) = 0),
      ENNReal.ofReal s

/-- Packing content increases with the actual-diameter cutoff.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingContent_mono_cutoff
    (S : Set Y) (s : ℝ) {δ ε : ℝ} (hδε : δ ≤ ε) :
    jumpActualDiameterPackingContent S s δ ≤
      jumpActualDiameterPackingContent S s ε := by
  unfold jumpActualDiameterPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have hFε : IsDisjointMetricBallFamily S F ∧
      ∀ a ∈ F,
        Metric.ediam (Metric.ball a.1 a.2) ≤ ENNReal.ofReal ε := by
    refine ⟨hF.1, ?_⟩
    intro a ha
    exact (hF.2 a ha).trans (ENNReal.ofReal_le_ofReal hδε)
  exact le_iSup_of_le F (le_iSup_of_le hFε le_rfl)

/-- Packing content increases on passing to larger target sets.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingContent_mono
    {S T : Set Y} (hST : S ⊆ T) (s δ : ℝ) :
    jumpActualDiameterPackingContent S s δ ≤
      jumpActualDiameterPackingContent T s δ := by
  unfold jumpActualDiameterPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have hFT : IsDisjointMetricBallFamily T F ∧
      ∀ a ∈ F,
        Metric.ediam (Metric.ball a.1 a.2) ≤ ENNReal.ofReal δ := by
    refine ⟨⟨hF.1.1, ?_, hF.1.2.2⟩, hF.2⟩
    intro a ha
    exact ⟨hST (hF.1.2.1 a ha).1, (hF.1.2.1 a ha).2⟩
  exact le_iSup_of_le F (le_iSup_of_le hFT le_rfl)

/-- Jump packing content is antitone in the exponent
whenever the cutoff is at most one.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingContent_antitone_exponent
    (S : Set Y) {s t δ : ℝ} (hst : s ≤ t) (hδ : δ ≤ 1) :
    jumpActualDiameterPackingContent S t δ ≤
      jumpActualDiameterPackingContent S s δ := by
  unfold jumpActualDiameterPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have hdiam (a : F) :
      Metric.ediam (Metric.ball a.val.1 a.val.2) ≤ 1 :=
    (hF.2 a.val a.property).trans
      (by simpa using (ENNReal.ofReal_le_ofReal hδ))
  have hsum :
      (∑' a : F,
        jumpPowerWeight t (Metric.ediam (Metric.ball a.val.1 a.val.2))) ≤
      ∑' a : F,
        jumpPowerWeight s (Metric.ediam (Metric.ball a.val.1 a.val.2)) :=
    ENNReal.tsum_le_tsum
      (fun a => jumpPowerWeight_antitone_exponent hst (hdiam a))
  exact le_iSup_of_le F (le_iSup_of_le hF hsum)

/-- Jump packing premeasure is monotone under set inclusion.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingPremeasure_mono
    {S T : Set Y} (hST : S ⊆ T) (s : ℝ) :
    jumpActualDiameterPackingPremeasure S s ≤
      jumpActualDiameterPackingPremeasure T s := by
  unfold jumpActualDiameterPackingPremeasure
  refine le_iInf fun δ => le_iInf fun hδ => ?_
  exact iInf_le_of_le δ (iInf_le_of_le hδ
    (jumpActualDiameterPackingContent_mono hST s δ))

/-- Small cutoffs make the jump packing premeasure
antitone in the exponent for arbitrary metric spaces.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingPremeasure_antitone_exponent
    (S : Set Y) {s t : ℝ} (hst : s ≤ t) :
    jumpActualDiameterPackingPremeasure S t ≤
      jumpActualDiameterPackingPremeasure S s := by
  unfold jumpActualDiameterPackingPremeasure
  refine le_iInf fun δ => le_iInf fun hδ => ?_
  have hpos : 0 < min δ 1 := lt_min hδ (by norm_num)
  calc
    (⨅ ρ : ℝ, ⨅ (_ : 0 < ρ),
      jumpActualDiameterPackingContent S t ρ) ≤
        jumpActualDiameterPackingContent S t (min δ 1) :=
      iInf_le_of_le (min δ 1) (iInf_le _ hpos)
    _ ≤ jumpActualDiameterPackingContent S s (min δ 1) :=
      jumpActualDiameterPackingContent_antitone_exponent S hst
        (min_le_right δ 1)
    _ ≤ jumpActualDiameterPackingContent S s δ :=
      jumpActualDiameterPackingContent_mono_cutoff S s
        (min_le_left δ 1)

/-- Countable-cover jump outer measure increases under inclusion.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingOuterMeasure_mono
    {S T : Set Y} (hST : S ⊆ T) (s : ℝ) :
    jumpActualDiameterPackingOuterMeasure S s ≤
      jumpActualDiameterPackingOuterMeasure T s := by
  unfold jumpActualDiameterPackingOuterMeasure
  refine le_iInf fun Z => le_iInf fun hZ => ?_
  exact iInf_le_of_le Z (iInf_le _ (hST.trans hZ))

/-- Jump outer measure is antitone in its exponent.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingOuterMeasure_antitone_exponent
    (S : Set Y) {s t : ℝ} (hst : s ≤ t) :
    jumpActualDiameterPackingOuterMeasure S t ≤
      jumpActualDiameterPackingOuterMeasure S s := by
  unfold jumpActualDiameterPackingOuterMeasure
  refine le_iInf fun Z => le_iInf fun hZ => ?_
  exact iInf_le_of_le Z
    (iInf_le_of_le hZ
      (ENNReal.tsum_le_tsum (fun j =>
        jumpActualDiameterPackingPremeasure_antitone_exponent (Z j) hst)))

/-- Empty target sets have no positive-radius packing balls
with centers in the target.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpActualDiameterPackingContent_empty
    (s δ : ℝ) :
    jumpActualDiameterPackingContent (∅ : Set Y) s δ = 0 := by
  refine le_antisymm ?_ bot_le
  unfold jumpActualDiameterPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have hFempty : F = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha => (hF.1.2.1 a ha).1
  simp [hFempty]

/-- The empty set has zero jump packing premeasure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpActualDiameterPackingPremeasure_empty (s : ℝ) :
    jumpActualDiameterPackingPremeasure (∅ : Set Y) s = 0 := by
  refine le_antisymm ?_ bot_le
  unfold jumpActualDiameterPackingPremeasure
  exact iInf_le_of_le (1 : ℝ)
    (iInf_le_of_le one_pos
      (jumpActualDiameterPackingContent_empty s 1).le)

/-- The outer measure is no larger than the premeasure,
using the single nonempty member of a countable cover.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingOuterMeasure_le_premeasure
    (S : Set Y) (s : ℝ) :
    jumpActualDiameterPackingOuterMeasure S s ≤
      jumpActualDiameterPackingPremeasure S s := by
  let Z : ℕ → Set Y := fun j => if j = 0 then S else ∅
  have hcover : S ⊆ ⋃ j, Z j := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simpa [Z] using hx
  calc
    jumpActualDiameterPackingOuterMeasure S s ≤
        ∑' j : ℕ, jumpActualDiameterPackingPremeasure (Z j) s := by
      unfold jumpActualDiameterPackingOuterMeasure
      exact iInf_le_of_le Z (iInf_le _ hcover)
    _ = jumpActualDiameterPackingPremeasure S s := by
      rw [tsum_eq_single 0 (fun j hj => by
        simp [Z, hj, jumpActualDiameterPackingPremeasure_empty])]
      simp [Z]

/-- Jump packing dimension is the infimum of positive
exponents having zero outer measure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingDimension_eq_zero_outer
    (S : Set Y) :
    jumpActualDiameterPackingDimension S =
      ⨅ s : ℝ, ⨅ (_ : 0 < s),
        ⨅ (_ : jumpActualDiameterPackingOuterMeasure S s = 0),
          ENNReal.ofReal s :=
  rfl

/-- The premeasure critical exponent uses zero premeasure,
not zero outer measure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingPremeasureDimension_eq_zero_pre
    (S : Set Y) :
    jumpActualDiameterPackingPremeasureDimension S =
      ⨅ s : ℝ, ⨅ (_ : 0 < s),
        ⨅ (_ : jumpActualDiameterPackingPremeasure S s = 0),
          ENNReal.ofReal s :=
  rfl

/-- The outer packing critical index does not exceed
the premeasure critical index.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingDimension_le_premeasureDimension
    (S : Set Y) :
    jumpActualDiameterPackingDimension S ≤
      jumpActualDiameterPackingPremeasureDimension S := by
  unfold jumpActualDiameterPackingDimension
    jumpActualDiameterPackingPremeasureDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hz => ?_
  have hzero : jumpActualDiameterPackingOuterMeasure S s = 0 :=
    le_antisymm
      ((jumpActualDiameterPackingOuterMeasure_le_premeasure S s).trans
        (le_of_eq hz)) bot_le
  exact iInf_le_of_le s
    (iInf_le_of_le hs (iInf_le _ hzero))

/-- Jump packing dimension is monotone under set inclusion.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingDimension_mono
    {S T : Set Y} (hST : S ⊆ T) :
    jumpActualDiameterPackingDimension S ≤
      jumpActualDiameterPackingDimension T := by
  unfold jumpActualDiameterPackingDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hz => ?_
  have hzero : jumpActualDiameterPackingOuterMeasure S s = 0 :=
    le_antisymm
      ((jumpActualDiameterPackingOuterMeasure_mono hST s).trans
        (le_of_eq hz)) bot_le
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le _ hzero))

/-- Jump upper Minkowski dimension is monotone under inclusion
for the open-ball numerical-radius convention.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpUpperMinkowskiDimension_mono
    {S T : Set Y} (hST : S ⊆ T) :
    jumpUpperMinkowskiDimension S ≤
      jumpUpperMinkowskiDimension T := by
  unfold jumpUpperMinkowskiDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hz => ?_
  have hlim :
      limsup (fun ε : ℝ =>
        openBallCoveringNumber S ε *
          jumpPowerWeight s (ENNReal.ofReal ε)) (𝓝[>] (0 : ℝ)) ≤
      limsup (fun ε : ℝ =>
        openBallCoveringNumber T ε *
          jumpPowerWeight s (ENNReal.ofReal ε)) (𝓝[>] (0 : ℝ)) := by
    refine limsup_le_limsup
      (Filter.Eventually.of_forall (fun ε =>
        mul_le_mul' (openBallCoveringNumber_mono hST ε) le_rfl))
      (by isBoundedDefault) (by isBoundedDefault)
  have hzero :
      limsup (fun ε : ℝ =>
        openBallCoveringNumber S ε *
          jumpPowerWeight s (ENNReal.ofReal ε)) (𝓝[>] (0 : ℝ)) = 0 :=
    le_antisymm (hlim.trans (le_of_eq hz)) bot_le
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le _ hzero))

/-- The empty set has zero jump outer measure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpActualDiameterPackingOuterMeasure_empty (s : ℝ) :
    jumpActualDiameterPackingOuterMeasure (∅ : Set Y) s = 0 := by
  refine le_antisymm ?_ bot_le
  unfold jumpActualDiameterPackingOuterMeasure
  refine iInf_le_of_le (fun _ : ℕ => (∅ : Set Y)) <|
    iInf_le_of_le (Set.empty_subset _) ?_
  simp

/-- If every positive exponent is admissible, its
extended-real critical infimum is zero.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
private theorem jumpPositiveCriticalIndex_zero {P : ℝ → Prop}
    (hP : ∀ s : ℝ, 0 < s → P s) :
    (⨅ s : ℝ, ⨅ (_ : 0 < s),
      ⨅ (_ : P s), ENNReal.ofReal s) = 0 := by
  refine le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  rw [zero_add]
  calc
    (⨅ s : ℝ, ⨅ (_ : 0 < s),
      ⨅ (_ : P s), ENNReal.ofReal s) ≤
        ENNReal.ofReal (ε : ℝ) :=
      iInf_le_of_le (ε : ℝ)
        (iInf_le_of_le hεpos (iInf_le_of_le (hP _ hεpos) le_rfl))
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- The empty set has zero premeasure critical exponent.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpActualDiameterPackingPremeasureDimension_empty :
    jumpActualDiameterPackingPremeasureDimension (∅ : Set Y) = 0 := by
  unfold jumpActualDiameterPackingPremeasureDimension
  exact jumpPositiveCriticalIndex_zero
    (fun s _ => jumpActualDiameterPackingPremeasure_empty s)

/-- The empty set has zero actual-diameter jump packing dimension.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpActualDiameterPackingDimension_empty :
    jumpActualDiameterPackingDimension (∅ : Set Y) = 0 := by
  unfold jumpActualDiameterPackingDimension
  exact jumpPositiveCriticalIndex_zero
    (fun s _ => jumpActualDiameterPackingOuterMeasure_empty s)

/-- A countable union has zero outer jump packing measure
if every piece has zero jump packing premeasure.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem jumpActualDiameterPackingOuterMeasure_iUnion_eq_zero_of_premeasure
    (Z : ℕ → Set Y) (s : ℝ)
    (hZ : ∀ j, jumpActualDiameterPackingPremeasure (Z j) s = 0) :
    jumpActualDiameterPackingOuterMeasure (⋃ j, Z j) s = 0 := by
  refine le_antisymm ?_ bot_le
  calc
    jumpActualDiameterPackingOuterMeasure (⋃ j, Z j) s ≤
        ∑' j, jumpActualDiameterPackingPremeasure (Z j) s := by
      unfold jumpActualDiameterPackingOuterMeasure
      exact iInf_le_of_le Z (iInf_le _ (Set.Subset.rfl))
    _ = 0 := by simp [hZ]

/-- The empty set has zero jump upper Minkowski dimension.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
@[simp] theorem jumpUpperMinkowskiDimension_empty :
    jumpUpperMinkowskiDimension (∅ : Set Y) = 0 := by
  unfold jumpUpperMinkowskiDimension
  apply jumpPositiveCriticalIndex_zero
  intro s hs
  simp only [openBallCoveringNumber_empty, zero_mul]
  simp_rw [← ENNReal.bot_eq_zero]
  exact Filter.limsup_const_bot

end Kolmogorov.PointToSet
