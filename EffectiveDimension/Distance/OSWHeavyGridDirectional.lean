/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWHeavyGrid

/-! # Directional bounds from the surviving target section -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Classical
open scoped ENNReal BigOperators

/-- The nearby weight sum uses only the surviving target section at the given
pin. Heavy selection and its weights are still defined using the original
target measure. The restriction changes none of those strip weights. -/
theorem sum_oswHeavyGridStrip_near_le_of_restrict
    (ν : Measure (ℝ×ℝ)) [SFinite ν] {G : Set (PlanePoint × (ℝ×ℝ))}
    (hG : MeasurableSet G) {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞} (I : Finset ℤ)
    (hI : I ⊆ oswDyadicSlopeIndices k) (hg : 0 < g) (hW : 0 ≤ W)
    (hscale : 2*(W*(1/2:ℝ)^k) ≤ g) (x : PlanePoint) (c ρ : ℝ)
    (hr : (1/2:ℝ)^k ≤ ρ) (hnear : ∀ i ∈ I, |oswGridSlope k i-c| ≤ ρ)
    (b : ℝ≥0∞)
    (hmass : (ν.restrict (Prod.mk x ⁻¹' G))
      (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ b) :
    (∑ i ∈ I, stripSectionWeight ν (oswHeavyGridStrip ν G R A g W k h i) x) ≤
      ((⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 : ℕ) : ℝ≥0∞) * b := by
  let E := oswHeavyGridStrip ν G R A g W k h
  let ν' := ν.restrict (Prod.mk x ⁻¹' G)
  have hE (i : ℤ) : MeasurableSet (E i) :=
    measurableSet_oswHeavyGridStrip ν hG R A g W k h i
  have hw (i : ℤ) : stripSectionWeight ν' (E i) x = stripSectionWeight ν (E i) x := by
    change (ν.restrict (Prod.mk x ⁻¹' G)) (Prod.mk x ⁻¹' E i) = ν (Prod.mk x ⁻¹' E i)
    rw [Measure.restrict_apply (measurable_prodMk_left (hE i)),
      inter_eq_left.mpr (fun y hy => hy.1.1)]
  calc
    _ = ∑ i ∈ I, stripSectionWeight ν' (E i) x :=
      Finset.sum_congr rfl (fun i _ => (hw i).symm)
    _ ≤ _ := by
      refine sum_stripSectionWeight_le_of_near_slopes ν' E I x (x.ofLp 0,x.ofLp 1)
        id measurable_id c W R ((1/2:ℝ)^k) ρ (oswGridSlope k) _ b hW hr
          (fun i _ => hE i) hnear ?_ ?_ hmass
      · intro i _ y hy
        have hz : (x,y) ∈ oswGridStrip G R A g W k i := hy.1
        refine ⟨?_, oswGridSlope k i, ?_, hz.2.2.2.2.2⟩
        · change |y.1-x.ofLp 0| ≤ 2*R
          exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add hz.2.2.1 hz.2.1)
        · rw [sub_self, abs_zero]
          positivity
      · exact oswHeavyGridStrip_overlap_le ν G I hI hg hscale x

end Kolmogorov.PointToSet
