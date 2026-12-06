/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import EffectiveDimension.Distance.QuadtreePlanarCoding
import EffectiveDimension.Distance.MetricFrostmanBallBound
import EffectiveDimension.Hamel.CantorSlice

/-!
# Critical Hausdorff mass of the planar fibres

For Stull, arXiv:2207.12501v2, Lemma 30, push forward two independent
fair binary streams. Each quadtree word specifies every digit of the
first stream and every free digit of the second. The bounded discrepancy
in the free-digit count gives a Frostman bound at the critical exponent.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set MeasureTheory FrostmanDyadic Quadtree
open scoped ENNReal

noncomputable section

private def bitDigit (b : Bool) : Fin 2 := if b then 1 else 0

private theorem bitDigit_injective : Function.Injective bitDigit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitDigit]

private def squareAddress (w : CantorSeq) (p : CantorSeq × CantorSeq) : Address :=
  fun i => pair (bitDigit (p.1 i)) (bitDigit (pinnedSquareFibreDigits w p.2 i))

private theorem ofDigits_bitDigit (u : CantorSeq) :
    Real.ofDigits (fun i => bitDigit (u i)) = cantorReal u := by
  apply tsum_congr
  intro i
  cases h : u i <;> simp [Real.ofDigitsTerm, bitDigit, h, one_div]

private theorem squareAddress_point (w : CantorSeq) (p : CantorSeq × CantorSeq) :
    coded (squareAddress w p) = pinnedSquareFibrePoint w p.1 p.2 := by
  ext i
  fin_cases i <;> simp [coded, squareAddress, pinnedSquareFibrePoint, ofDigits_bitDigit]

private abbrev squareLaw := Kolmogorov.uniformMeasure.prod Kolmogorov.uniformMeasure

private theorem squareWord_mass (w : CantorSeq) (v : Word) :
    squareLaw (squareAddress w ⁻¹' wordCell v) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (v.1 + pinnedSquareFreeCount (pinnedSquareTarget w) v.1) := by
  classical
  rcases (squareAddress w ⁻¹' wordCell v).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · simp [h]
  let D := pinnedSquareFreePositions (pinnedSquareTarget w) v.1
  let U := Set.pi ((Finset.range v.1 : Finset ℕ) : Set ℕ) (fun i => {b.1 i})
  let V := Set.pi (D : Set ℕ) (fun i => {b.2 i})
  have hsub : squareAddress w ⁻¹' wordCell v ⊆ U ×ˢ V := by
    intro p hp
    have eqdigit (i : ℕ) (hi : i < v.1) :
        squareAddress w p i = squareAddress w b i :=
      (hp ⟨i, hi⟩).trans (hb ⟨i, hi⟩).symm
    constructor
    · intro i hi
      apply bitDigit_injective
      simpa [squareAddress] using congrArg (fun e => digit e 0) (eqdigit i (Finset.mem_range.mp hi))
    · intro i hi
      obtain ⟨hr, hns, hf⟩ := Finset.mem_filter.mp (show i ∈ D from hi)
      apply bitDigit_injective
      simpa [squareAddress, pinnedSquareFibreDigits, hns, hf] using
        congrArg (fun e => digit e 1) (eqdigit i (Finset.mem_range.mp hr))
  exact (measure_mono hsub).trans_eq (by
    rw [Measure.prod_prod, uniformMeasure_finiteCoordinates, uniformMeasure_finiteCoordinates,
      Finset.card_range, pinnedSquareFreePositions_card, pow_add])

private theorem squareWord_weight (w : CantorSeq) (n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (n + pinnedSquareFreeCount (pinnedSquareTarget w) n) ≤
      ENNReal.ofReal (8 * side n ^ (1 + pinnedSquareDensity w)) := by
  let d := pinnedSquareDensity w
  let k := pinnedSquareFreeCount (pinnedSquareTarget w) n
  have hk : (n : ℝ) * (1+d) - 3 ≤ ((n+k : ℕ) : ℝ) := by
    push_cast
    have H := (pinnedSquareTarget_discrepancy w n).2
    dsimp [d, k]
    nlinarith only [H]
  have he : ((2 : ℝ)⁻¹) ^ (n+k) ≤ 8 * side n ^ (1+d) := by
    calc
      _ = ((2:ℝ)⁻¹) ^ ((n+k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((2:ℝ)⁻¹) ^ ((n : ℝ) * (1+d) - 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk
      _ = _ := by
        rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2⁻¹), Real.rpow_natCast_mul (by norm_num)]
        norm_num [side, one_div]; ring
  have e := ENNReal.ofReal_le_ofReal he
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat] using e

/-- The fixed-parameter fibre in the compactness example for Stull's Lemma 30
has positive Hausdorff measure at one plus its free-digit density. -/
theorem hausdorffMeasure_pinnedSquareParameterFibre_pos (w : CantorSeq) :
    0 < Measure.hausdorffMeasure (1 + pinnedSquareDensity w) (pinnedSquareParameterFibre w) := by
  classical
  let s := 1 + pinnedSquareDensity w
  have hs : 0 < s := by
    have h := (cantorReal_mem_Icc w).1
    dsimp [s, pinnedSquareDensity]
    linarith
  let f (p : CantorSeq × CantorSeq) := pinnedSquareFibrePoint w p.1 p.2
  have hf : Continuous f := continuous_pinnedSquareFibrePoint.comp
    (continuous_const.prodMk continuous_id)
  let μ := Measure.map f squareLaw
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hF : MetricFrostmanBallBound μ ⟨s, hs.le⟩ (72 * 2 ^ s) := by
    refine ⟨hs, by positivity, ?_⟩
    intro x r hr
    change μ (Metric.ball x r) ≤ ENNReal.ofReal ((72 * 2 ^ s) * r ^ s)
    by_cases hr₁ : r ≤ 1
    · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr₁
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
      have hn : side n ≤ 2*r := by
        change side (n+1) < r at hlo
        rw [side_succ] at hlo
        linarith
      obtain ⟨q, hcard, hdepth, hcov⟩ := preimage_ball_covered_by_nine x (n := n) hhi
      have hsub : f ⁻¹' Metric.ball x r ⊆ ⋃ v ∈ q, squareAddress w ⁻¹' wordCell v := by
        intro p hp
        have e : squareAddress w p ∈ coded ⁻¹' Metric.ball x r := by
          change coded (squareAddress w p) ∈ Metric.ball x r
          rwa [squareAddress_point]
        simpa only [mem_iUnion, mem_preimage, exists_prop] using hcov e
      have hW (v) (hv : v ∈ q) : squareLaw (squareAddress w ⁻¹' wordCell v) ≤
          ENNReal.ofReal (8 * side n ^ s) :=
        (squareWord_mass w v).trans (by simpa only [hdepth v hv] using squareWord_weight w v.1)
      rw [show μ = Measure.map f squareLaw from rfl, Measure.map_apply hf.measurable measurableSet_ball]
      calc
        _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_biUnion_finset_le _ _
        _ ≤ ∑ _v ∈ q, ENNReal.ofReal (8 * side n ^ s) := Finset.sum_le_sum hW
        _ = (q.card : ℝ≥0∞) * ENNReal.ofReal (8 * side n ^ s) := by simp
        _ ≤ 9 * ENNReal.ofReal (8 * side n ^ s) :=
          mul_le_mul' (by exact_mod_cast hcard) le_rfl
        _ = ENNReal.ofReal (72 * side n ^ s) := by
          rw [show 72 * side n ^ s = 9 * (8 * side n ^ s) by ring,
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9), ENNReal.ofReal_ofNat]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have H := Real.rpow_le_rpow (side_pos n).le hn hs.le
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at H
          linarith)
    · have h₂ : (1 : ℝ) ≤ 2 ^ s := Real.one_le_rpow (by norm_num) hs.le
      have hr' : (1 : ℝ) ≤ r ^ s := Real.one_le_rpow (le_of_not_ge hr₁) hs.le
      refine (prob_le_one (μ := μ)).trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul h₂ hr' (by norm_num) (by positivity)])
  apply pos_iff_ne_zero.mpr
  intro hz
  have hzero := hF.absolutelyContinuous_hausdorff hz
  have hmass : μ (pinnedSquareParameterFibre w) = 1 := by
    rw [show μ = Measure.map f squareLaw from rfl, Measure.map_apply hf.measurable
      (isCompact_pinnedSquareParameterFibre w).measurableSet]
    change squareLaw (f ⁻¹' range f) = 1
    simp
  exact one_ne_zero (hmass.symm.trans hzero)
end
end Kolmogorov.PointToSet
