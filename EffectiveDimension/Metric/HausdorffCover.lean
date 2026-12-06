/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.Cylinder
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# From cylinder covers to metric Hausdorff measure

The ambient metric is `PiNat.metricSpace`. The cylinder-cover null predicate
and its weights come from KolmogorovMathlib. A cylinder-null set has zero
Hausdorff measure in the first-difference metric, which bounds the metric
Hausdorff dimension by the cylinder Hausdorff dimension.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric MeasureTheory
open scoped ENNReal NNReal

local instance : MetricSpace CantorSeq := PiNat.metricSpace

/-- For positive exponents, arbitrarily small upstream cylinder-cover cost
implies zero Mathlib Hausdorff measure in the first-difference metric. -/
theorem hausdorffMeasure_eq_zero_of_isAlphaNull
    {α : ℝ} (hα : 0 < α) {E : Set CantorSeq} (hE : IsAlphaNull α E) :
    MeasureTheory.Measure.hausdorffMeasure α E = 0 := by
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [ENNReal.bot_eq_zero, zero_add]
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  obtain ⟨c, hc0, hcr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let η : ℝ := min (ε : ℝ) ((c : ℝ) ^ α)
  have hη : 0 < η := lt_min hεR (Real.rpow_pos_of_pos hc α)
  obtain ⟨I, hcover, hmass⟩ := hE η hη
  let t : ℕ → Set CantorSeq := fun k => (I k).elim ∅ cantorCylinder
  have hcost : (∑' k, Metric.ediam (t k) ^ α) < ENNReal.ofReal η := by
    simpa only [t, ← coverAlphaMass_eq_ediam_rpow hα] using hmass
  have hηc : ENNReal.ofReal η ≤ (c : ℝ≥0∞) ^ α := by
    calc
      ENNReal.ofReal η ≤ ENNReal.ofReal ((c : ℝ) ^ α) :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (c : ℝ) ^ α :=
        (ENNReal.ofReal_rpow_of_pos (p := α) hc).symm
      _ = (c : ℝ≥0∞) ^ α := by rw [ENNReal.ofReal_coe_nnreal]
  have hdiam : ∀ k, Metric.ediam (t k) ≤ r := by
    intro k
    apply le_trans _ hcr.le
    apply (ENNReal.rpow_le_rpow_iff hα).mp
    exact (ENNReal.le_tsum k).trans (hcost.le.trans hηc)
  refine iInf_le_of_le t (iInf_le_of_le hcover (iInf_le_of_le hdiam ?_))
  calc
    (∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ α)
        ≤ ∑' k, Metric.ediam (t k) ^ α :=
      ENNReal.tsum_le_tsum fun _ => iSup_le fun _ => le_rfl
    _ ≤ ENNReal.ofReal η := hcost.le
    _ ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- A positive cylinder-null exponent bounds Mathlib's metric dimension.
The right-hand side uses `ENNReal.ofReal` explicitly. -/
theorem dimH_le_of_isAlphaNull
    {α : ℝ} (hα : 0 < α) {E : Set CantorSeq} (hE : IsAlphaNull α E) :
    dimH E ≤ ENNReal.ofReal α := by
  have hz := hausdorffMeasure_eq_zero_of_isAlphaNull hα hE
  have hbound := dimH_le_of_hausdorffMeasure_ne_top
    (d := (⟨α, hα.le⟩ : ℝ≥0)) (s := E) (by
      change MeasureTheory.Measure.hausdorffMeasure α E ≠ ⊤
      rw [hz]
      exact ENNReal.zero_ne_top)
  convert hbound using 1
  exact ENNReal.ofReal_eq_coe_nnreal hα.le

/-- The genuine metric dimension is bounded by the imported cylinder-cover
dimension. Finiteness is proved before passing through `ENNReal.toReal`. -/
theorem dimH_le_ofReal_cylinderHausdorffDim (E : Set CantorSeq) :
    dimH E ≤ ENNReal.ofReal (Kolmogorov.hausdorffDim E) := by
  have htwo : IsAlphaNull (2 : ℝ) E :=
    (isEffectiveAlphaNull_of_one_lt (by norm_num : (1 : ℝ) < 2) E).isAlphaNull
  have hnonempty : {α : ℝ | 0 < α ∧ IsAlphaNull α E}.Nonempty :=
    ⟨2, by norm_num, htwo⟩
  have hfinite : dimH E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (dimH_le_of_isAlphaNull (by norm_num : (0 : ℝ) < 2) htwo)
  have hreal : (dimH E).toReal ≤ Kolmogorov.hausdorffDim E := by
    apply le_csInf hnonempty
    intro α hα
    exact ENNReal.toReal_le_of_le_ofReal hα.1.le
      (dimH_le_of_isAlphaNull hα.1 hα.2)
  calc
    dimH E = ENNReal.ofReal (dimH E).toReal := (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal (Kolmogorov.hausdorffDim E) := ENNReal.ofReal_le_ofReal hreal

end

end EffectiveDimension.CantorMetric
