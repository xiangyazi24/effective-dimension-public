/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import KolmogorovMathlib.PointToSet.Conformal.Defs

/-!
# Specified-radius gauged packing measures

Lutz, Lutz and Mayordomo (2023), Theorem 5.2 is false when a packing ball is cut off and
weighted by its actual diameter. The repaired statement uses packings by decorated
centre/radius pairs: countably many pairs `(z, R)` with centre `z` in the target set,
`0 < R ≤ δ`, pairwise disjoint open balls `B(z, R)`, and cost `g(2R)`.

This module defines the content, premeasure, countable outer measure and critical exponent
of that convention for an arbitrary gauge, together with their elementary monotonicity
properties. The gauge `g` enters only through `g.weight (ofReal (2 * R))`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

variable {Y : Type*} [MetricSpace Y]

/-- Specified-radius packing content at cutoff `δ`: the supremum of `∑ g(2R)` over countable
families of pairwise disjoint open balls `B(z, R)` with centres in `Z` and `0 < R ≤ δ`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
noncomputable def radiusPackingContent (g : Gauge) (Z : Set Y) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ F : Set (Y × ℝ), ⨆ (_ : IsMetricPacking Z δ F),
    ∑' a : F, g.weight (ENNReal.ofReal (2 * a.1.2))

/-- Specified-radius packing premeasure: the infimum of the contents over positive cutoffs.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
noncomputable def radiusPackingPremeasure (g : Gauge) (Z : Set Y) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ (_ : 0 < δ), radiusPackingContent g Z δ

/-- Specified-radius packing outer measure: countable-cover regularization of the premeasure.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
noncomputable def radiusPackingOuterMeasure (g : Gauge) (Z : Set Y) : ℝ≥0∞ :=
  ⨅ U : ℕ → Set Y, ⨅ (_ : Z ⊆ ⋃ n, U n), ∑' n, radiusPackingPremeasure g (U n)

/-- Specified-radius packing dimension of a gauge family: the critical index at which the
specified-radius packing outer measure vanishes.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
noncomputable def radiusPackingDimension (φ : GaugeFamily) (Z : Set Y) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex, ⨅ (_ : radiusPackingOuterMeasure (φ.gaugeAt s) Z = 0),
    ENNReal.ofReal s.1

/-- Any specified-radius packing bounds the content from below.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem tsum_le_radiusPackingContent (g : Gauge) {Z : Set Y} {δ : ℝ} {F : Set (Y × ℝ)}
    (hF : IsMetricPacking Z δ F) :
    ∑' a : F, g.weight (ENNReal.ofReal (2 * a.1.2)) ≤ radiusPackingContent g Z δ :=
  le_iSup₂_of_le F hF le_rfl

/-- Content increases with the cutoff.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingContent_mono_cutoff (g : Gauge) (Z : Set Y) {δ ε : ℝ} (h : δ ≤ ε) :
    radiusPackingContent g Z δ ≤ radiusPackingContent g Z ε := by
  refine iSup₂_le fun F hF => ?_
  exact tsum_le_radiusPackingContent g ⟨hF.1, fun a ha => (hF.2 a ha).trans h⟩

/-- Content increases with the target set.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingContent_mono_set (g : Gauge) {Z W : Set Y} (h : Z ⊆ W) (δ : ℝ) :
    radiusPackingContent g Z δ ≤ radiusPackingContent g W δ := by
  refine iSup₂_le fun F hF => ?_
  refine tsum_le_radiusPackingContent g ⟨⟨hF.1.1, fun a ha => ?_, hF.1.2.2⟩, hF.2⟩
  exact ⟨h (hF.1.2.1 a ha).1, (hF.1.2.1 a ha).2⟩

/-- The premeasure is bounded by the content at every positive cutoff.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingPremeasure_le_content (g : Gauge) (Z : Set Y) {δ : ℝ} (hδ : 0 < δ) :
    radiusPackingPremeasure g Z ≤ radiusPackingContent g Z δ :=
  iInf₂_le δ hδ

/-- The premeasure increases with the target set.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingPremeasure_mono (g : Gauge) {Z W : Set Y} (h : Z ⊆ W) :
    radiusPackingPremeasure g Z ≤ radiusPackingPremeasure g W :=
  le_iInf₂ fun δ hδ =>
    (radiusPackingPremeasure_le_content g Z hδ).trans (radiusPackingContent_mono_set g h δ)

/-- The outer measure increases with the target set.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingOuterMeasure_mono (g : Gauge) {Z W : Set Y} (h : Z ⊆ W) :
    radiusPackingOuterMeasure g Z ≤ radiusPackingOuterMeasure g W :=
  le_iInf₂ fun U hU => iInf₂_le_of_le U (h.trans hU) le_rfl

/-- The outer measure is at most the premeasure.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingOuterMeasure_le_premeasure (g : Gauge) (Z : Set Y) :
    radiusPackingOuterMeasure g Z ≤ radiusPackingPremeasure g Z := by
  classical
  have hempty : radiusPackingPremeasure g (∅ : Set Y) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (radiusPackingPremeasure_le_content g (∅ : Set Y) one_pos).trans ?_
    refine iSup₂_le fun F hF => ?_
    have hFe : F = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => (hF.1.2.1 a ha).1
    simp [hFe]
  let U : ℕ → Set Y := fun n => if n = 0 then Z else ∅
  refine iInf₂_le_of_le U (fun z hz => Set.mem_iUnion.mpr ⟨0, by simpa [U] using hz⟩) ?_
  rw [tsum_eq_single 0 (fun n hn => by simp [U, hn, hempty])]
  simp [U]

/-- A set whose premeasure is zero at index `s` has zero outer measure.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingOuterMeasure_eq_zero_of_premeasure (g : Gauge) {Z : Set Y}
    (h : radiusPackingPremeasure g Z = 0) : radiusPackingOuterMeasure g Z = 0 :=
  le_antisymm ((radiusPackingOuterMeasure_le_premeasure g Z).trans h.le) bot_le

/-- The dimension is at most every index at which the outer measure vanishes.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingDimension_le_of_outerMeasure_eq_zero (φ : GaugeFamily) {Z : Set Y}
    {s : PositiveGaugeIndex} (h : radiusPackingOuterMeasure (φ.gaugeAt s) Z = 0) :
    radiusPackingDimension φ Z ≤ ENNReal.ofReal s.1 :=
  iInf₂_le_of_le s h le_rfl

/-- The packing dimension increases with the target set.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem radiusPackingDimension_mono (φ : GaugeFamily) {Z W : Set Y} (h : Z ⊆ W) :
    radiusPackingDimension φ Z ≤ radiusPackingDimension φ W :=
  le_iInf₂ fun _ hs =>
    radiusPackingDimension_le_of_outerMeasure_eq_zero φ
      (le_antisymm ((radiusPackingOuterMeasure_mono _ h).trans hs.le) bot_le)

end Kolmogorov.PointToSet
