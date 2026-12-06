/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith

/-!
# Hausdorff content for the two-ball argument

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Section 4. Unrestricted Hausdorff content is an outer measure
and is positive at each positive exponent strictly below Hausdorff dimension.
This permits the two-ball argument for arbitrary direction sets and sections.
The argument supports Lutz–Stull, arXiv:1612.00143v3, Theorem 11.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Unrestricted Hausdorff content with cost `diameter ^ q`.
Molter–Rela, arXiv:1009.0481, Section 4. -/
noncomputable def molterRelaHausdorffContent
    (X : Type*) [EMetricSpace X] (q : ℝ) : OuterMeasure X :=
  OuterMeasure.boundedBy (fun s : Set X => ediam s ^ q)

/-- One set is a valid unrestricted Hausdorff cover of itself.
Molter–Rela, arXiv:1009.0481, Section 4, content estimates. -/
theorem molterRelaHausdorffContent_le_ediam {X : Type*} [EMetricSpace X]
    (q : ℝ) (E : Set X) : molterRelaHausdorffContent X q E ≤ ediam E ^ q :=
  OuterMeasure.boundedBy_le E

/-- A closed ball of radius `r` has Hausdorff content at most `(2r)^q`.
Molter–Rela, arXiv:1009.0481, Section 4, content estimates. -/
theorem molterRelaHausdorffContent_closedBall_le {X : Type*} [MetricSpace X]
    (q : ℝ) (hq : 0 ≤ q) (x : X) (r : ℝ) :
    molterRelaHausdorffContent X q (closedBall x r) ≤ (ENNReal.ofReal (2 * r)) ^ q := by
  apply (molterRelaHausdorffContent_le_ediam q _).trans
  apply ENNReal.rpow_le_rpow _ hq
  refine ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hy' := mem_closedBall.mp hy
  have hz' := mem_closedBall.mp hz
  have hdist := dist_triangle y x z
  rw [dist_comm x z] at hdist
  linarith only [hy', hz', hdist]

/-- For positive exponents, a zero-cost unrestricted Hausdorff cover can
be made to have arbitrarily small diameter. Thus its content is positive
when the exponent is strictly below the dimension of the set.
Molter–Rela, arXiv:1009.0481, Section 4. -/
theorem molterRelaHausdorffContent_pos_of_dimH_lt {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (q : ℝ≥0) (hq : 0 < q) (E : Set X) (hd : (q : ℝ≥0∞) < dimH E) :
    0 < molterRelaHausdorffContent X q E := by
  classical
  have hq' : 0 < (q : ℝ) := hq
  by_contra h
  have hzero : molterRelaHausdorffContent X q E = 0 :=
    le_antisymm (le_of_not_gt h) bot_le
  have hHausdorff : Measure.hausdorffMeasure q E = ⊤ := hausdorffMeasure_of_lt_dimH hd
  have hHausdorff_le : Measure.hausdorffMeasure q E ≤ 0 := by
    rw [Measure.hausdorffMeasure_apply]
    refine iSup_le fun R => iSup_le fun hR => ?_
    let A : ℝ≥0∞ := ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ R), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (q : ℝ)
    change A ≤ 0
    by_contra hA
    have hApos : 0 < A := lt_of_not_ge hA
    have hRpow : 0 < R ^ (q : ℝ) := ENNReal.rpow_pos_of_nonneg hR hq'.le
    have hcontent : molterRelaHausdorffContent X q E < min A (R ^ (q : ℝ)) := by
      rw [hzero]
      exact lt_min hApos hRpow
    rw [molterRelaHausdorffContent, OuterMeasure.boundedBy_apply] at hcontent
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hcontent
    obtain ⟨hCover, hsum⟩ := iInf_lt_iff.mp ht
    have hsmall (n : ℕ) : ediam (t n) ≤ R := by
      rcases Set.eq_empty_or_nonempty (t n) with hEmpty | hNonempty
      · rw [hEmpty, ediam_empty]
        exact bot_le
      · have hterm : ediam (t n) ^ (q : ℝ) ≤
            ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ (q : ℝ) :=
          calc
            _ ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ (q : ℝ) :=
              le_iSup (fun _ : (t n).Nonempty => ediam (t n) ^ (q : ℝ)) hNonempty
            _ ≤ _ := ENNReal.le_tsum (f := fun k : ℕ =>
              ⨆ _ : (t k).Nonempty, ediam (t k) ^ (q : ℝ)) n
        have hlt := hterm.trans_lt (hsum.trans_le (min_le_right _ _))
        exact ((ENNReal.rpow_lt_rpow_iff hq').mp hlt).le
    have hLe : A ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (q : ℝ) :=
      iInf_le_of_le t (iInf_le_of_le hCover (iInf_le _ hsmall))
    exact (not_lt_of_ge hLe) (hsum.trans_le (min_le_left _ _))
  rw [hHausdorff] at hHausdorff_le
  exact ENNReal.top_ne_zero (le_antisymm hHausdorff_le bot_le)

end Kolmogorov.PointToSet
