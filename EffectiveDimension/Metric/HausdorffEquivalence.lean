/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.CylinderHull
import EffectiveDimension.Metric.HausdorffCover

/-!
# Metric and cylinder Hausdorff dimension agree

Arbitrary positive-diameter sets are replaced by exact cylinder hulls. Empty
sets use `none`, while singleton sets receive a summable positive error budget.
This avoids imposing measurability or deleting zero-diameter cover elements.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric MeasureTheory
open scoped ENNReal NNReal

local instance hausdorffEquivalenceMetric : MetricSpace CantorSeq := PiNat.metricSpace

theorem iSup_nonempty_ediam_rpow (S : Set CantorSeq) {α : ℝ} (hα : 0 < α) :
    (⨆ _ : S.Nonempty, Metric.ediam S ^ α) = Metric.ediam S ^ α := by
  rcases Set.eq_empty_or_nonempty S with rfl | hS
  · simp [ENNReal.zero_rpow_of_pos hα]
  · exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup_of_le hS le_rfl)

/-- Native Hausdorff-nullity gives upstream cylinder-nullity. Singleton cover
elements receive the geometric budget `ε/2 * 2^(-(n+1))`. -/
theorem isAlphaNull_of_hausdorffMeasure_eq_zero
    {α : ℝ} (hα : 0 < α) {E : Set CantorSeq}
    (hE : MeasureTheory.Measure.hausdorffMeasure α E = 0) : IsAlphaNull α E := by
  classical
  intro ε hε
  have hεhalf : (0 : ℝ) < ε / 2 := by positivity
  let C : ℝ≥0∞ :=
    ⨅ (t : ℕ → Set CantorSeq) (_ : E ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ α
  have hCle : C ≤ MeasureTheory.Measure.hausdorffMeasure α E := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1 : ℝ≥0∞) (le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1) le_rfl)
  have hClt : C < ENNReal.ofReal (ε / 2) := by
    rw [hE] at hCle
    exact hCle.trans_lt (ENNReal.ofReal_pos.mpr hεhalf)
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hClt
  obtain ⟨hcover, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨_, hsum⟩ := iInf_lt_iff.mp ht
  have hsum' : (∑' n, Metric.ediam (t n) ^ α) < ENNReal.ofReal (ε / 2) := by
    simpa only [iSup_nonempty_ediam_rpow _ hα] using hsum
  let δ : ℕ → ℝ := fun n => ε / 2 * (1 / 2 : ℝ) ^ (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  choose I hIcover hIcost using fun n =>
    exists_optional_cylinder_cover_cost_le_add (t n) hα (hδ n)
  have hbudget : (∑' n, ENNReal.ofReal (δ n)) = ENNReal.ofReal (ε / 2) := by
    simp_rw [δ, ENNReal.ofReal_mul hεhalf.le,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp_rw [hhalf]
    rw [ENNReal.tsum_mul_left]
    have hgeom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
      simpa using tsum_inv_two_pow_shift 0
    rw [hgeom, mul_one]
  refine ⟨I, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨n, hIcover n hn⟩
  · calc
      (∑' n, coverAlphaMass α (I n))
          ≤ ∑' n, (Metric.ediam (t n) ^ α + ENNReal.ofReal (δ n)) :=
        ENNReal.tsum_le_tsum hIcost
      _ = (∑' n, Metric.ediam (t n) ^ α) + ENNReal.ofReal (ε / 2) := by
        rw [ENNReal.tsum_add, hbudget]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hsum'
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hεhalf.le hεhalf.le]
        congr 1
        ring

/-- Positive-exponent cylinder-nullity is exactly metric Hausdorff-nullity. -/
theorem isAlphaNull_iff_hausdorffMeasure_eq_zero
    {α : ℝ} (hα : 0 < α) (E : Set CantorSeq) :
    IsAlphaNull α E ↔ MeasureTheory.Measure.hausdorffMeasure α E = 0 :=
  ⟨hausdorffMeasure_eq_zero_of_isAlphaNull hα,
    isAlphaNull_of_hausdorffMeasure_eq_zero hα⟩

/-- The imported real cylinder dimension agrees with native metric Hausdorff
dimension after explicit conversion to `ENNReal`. This holds for arbitrary sets. -/
theorem dimH_eq_ofReal_cylinderHausdorffDim (E : Set CantorSeq) :
    dimH E = ENNReal.ofReal (Kolmogorov.hausdorffDim E) := by
  have hfinite : dimH E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (dimH_le_ofReal_cylinderHausdorffDim E)
  refine le_antisymm (dimH_le_ofReal_cylinderHausdorffDim E) ?_
  have hreal : Kolmogorov.hausdorffDim E ≤ (dimH E).toReal := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro d hd
    have hdpos : 0 < d := lt_of_le_of_lt ENNReal.toReal_nonneg hd
    let q : NNReal := ⟨d, hdpos.le⟩
    have hdim : dimH E < (q : ENNReal) := by
      rw [ENNReal.coe_nnreal_eq]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hd
    have hz := hausdorffMeasure_of_dimH_lt hdim
    have hnull : IsAlphaNull d E := isAlphaNull_of_hausdorffMeasure_eq_zero hdpos hz
    exact csInf_le (bddBelow_alphaSet E) ⟨hdpos, hnull⟩
  calc
    ENNReal.ofReal (Kolmogorov.hausdorffDim E) ≤ ENNReal.ofReal (dimH E).toReal :=
      ENNReal.ofReal_le_ofReal hreal
    _ = dimH E := ENNReal.ofReal_toReal hfinite

end

end EffectiveDimension.CantorMetric
