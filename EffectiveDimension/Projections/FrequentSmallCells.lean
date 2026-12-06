/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CofinalMeasuresFromFrostman
import EffectiveDimension.Projections.ProjectionScaleConsequences

/-!
# Frequently small dyadic cells force large upper point dimension

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2),
Theorem 39 / Lemma 40: the packing analogue of Theorem 13.

If a measure `ν` on `ℝⁿ` gives, at `ν`-almost every point `y`, mass at most
`C · 2^{-t r}` to the level-`r` dyadic cell of `y` for infinitely many `r`,
then for every oracle `J`, `ν`-almost every point has upper point dimension
relative to `J` at least `t`.

The proof is Kraft plus Borel–Cantelli: at each level the set of points whose
cell has measure below `2^{-(K^J(code) + tail r)}` has measure at most
`2^{-tail r}`, and `tail r ≈ 2 log₂ (r + 2)` is summable. Hence almost every
point eventually has `K^J(code r y) ≥ -log₂ ν(cell) - O(log r)`. Combined
with the frequent small-cell hypothesis and the comparison between grid-code
complexity and precision complexity, `K^J_r(y) ≥ t r - O(log r)` frequently.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set EuclideanFrostmanDyadic
open scoped ENNReal NNReal

/-- Kraft + Borel–Cantelli for code fibres: for a summable dyadic tail, almost
every point eventually has fibre measure at least its oracle complexity weight,
padded by the tail. No measurability of the codes is needed.
Stull (arXiv:2101.11152v2), Lemma 40. -/
theorem measureFibre_ge_complexityWeight_ae {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (J : Set ℕ) (code : ℕ → Y → BitString) (tail : ℕ → ℕ)
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤) :
    ∀ᵐ y ∂μ, ∀ᶠ r in atTop,
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity J (code r y) + tail r) ≤
        μ {z | code r z = code r y} := by
  let bad : ℕ → Set Y := fun r => {y |
    μ {z | code r z = code r y} <
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity J (code r y) + tail r)}
  have mass (r : ℕ) : μ (bad r) ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
    let cells : BitString → Set Y := fun w =>
      if μ {z | code r z = w} < (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity J w + tail r) then
        {y | code r y = w} else ∅
    have hcover : bad r ⊆ ⋃ w, cells w := by
      intro y hy
      refine mem_iUnion.mpr ⟨code r y, ?_⟩
      have hy' : μ {z | code r z = code r y} <
          (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity J (code r y) + tail r) := hy
      simp only [cells, hy', ↓reduceIte]
      rfl
    have hp (w : BitString) : μ (cells w) ≤
        (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w := by
      by_cases hc : μ {z | code r z = w} <
          (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity J w + tail r)
      · rw [show cells w = {y | code r y = w} by simp only [cells, hc, ↓reduceIte],
          ← pow_add, add_comm]
        exact hc.le
      · simp [cells, hc]
    calc
      μ (bad r) ≤ μ (⋃ w, cells w) := measure_mono hcover
      _ ≤ ∑' w, μ (cells w) := measure_iUnion_le _
      _ ≤ ∑' w : BitString,
          (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w :=
        ENNReal.tsum_le_tsum hp
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
        rw [ENNReal.tsum_mul_left]
        simpa only [mul_one] using
          mul_le_mul_right (pinnedWordKraft J) ((2 : ℝ≥0∞)⁻¹ ^ tail r)
  have hfin := ae_finite_setOfPred_mem (μ := μ) (s := bad)
    ((lt_of_le_of_lt (ENNReal.tsum_le_tsum mass) htail).ne)
  filter_upwards [hfin] with y hy
  obtain ⟨R, hR⟩ := hy.bddAbove
  filter_upwards [eventually_gt_atTop R] with r hr
  refine le_of_not_gt fun hf => ?_
  have hk : r ≤ R := hR (show r ∈ {i | y ∈ bad i} from hf)
  omega

/-- Real-logarithmic form of a dyadic weight lying below a geometric mass bound. -/
private theorem complexityWeight_le_geometric_log {m : ℕ} {C s : ℝ}
    (h : (2 : ℝ≥0∞)⁻¹ ^ m ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-s))) :
    0 < C ∧ s - Real.logb 2 C ≤ (m : ℝ) := by
  have hw : (2 : ℝ≥0∞)⁻¹ ^ m = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hwpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  rw [hw] at h
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    have hnp : C * (2 : ℝ) ^ (-s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC h2pos.le
    rw [ENNReal.ofReal_of_nonpos hnp] at h
    exact (ENNReal.ofReal_pos.mpr hwpos).ne' (le_antisymm h bot_le)
  have hr : (2 : ℝ)⁻¹ ^ m ≤ C * (2 : ℝ) ^ (-s) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hl := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hwpos (by positivity)).mpr hr
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num),
    Real.logb_mul hC.ne' h2pos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hl
  refine ⟨hC, ?_⟩
  linarith only [hl]

/-- **Frequently small dyadic cells force large upper point dimension.**
If at `ν`-almost every `y` the level-`r` grid-code fibre of `y` (the half-open
dyadic cell containing `y`, see `realDyadicGrid_code_fibre_eq_cell`) has
`ν`-measure at most `C · 2^{-t r}` for infinitely many `r`, then for every
oracle `J`, `ν`-almost every `y` has upper point dimension relative to `J`
at least `t`.

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2),
Theorem 39 / Lemma 40, packing analogue of Theorem 13. The measure need not be
finite, and positivity of `C` is automatic. -/
theorem ae_upperPointDimension_ge_of_frequently_smallFibre {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ≥0) (C : ℝ)
    (hsmall : ∀ᵐ y ∂ν, ∃ᶠ r : ℕ in atTop,
      ν {z : EuclideanSpace ℝ (Fin n) |
        rationalEuclideanVectorCode n (realDyadicGrid z r) =
          rationalEuclideanVectorCode n (realDyadicGrid y r)} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)))))
    (J : Set ℕ) :
    ∀ᵐ y ∂ν, (t : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation n) J y).2 := by
  let code (r : ℕ) (y : EuclideanSpace ℝ (Fin n)) :=
    rationalEuclideanVectorCode n (realDyadicGrid y r)
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J n
  filter_upwards [hsmall, measureFibre_ge_complexityWeight_ae ν J code
    pinnedMeasureScale pinnedMeasureScale_mass] with y hy hK
  have hfreq := hy.and_eventually hK
  obtain ⟨r₀, hr₀⟩ := hfreq.exists
  have hC : 0 < C := (complexityWeight_le_geometric_log (hr₀.2.trans hr₀.1)).1
  have key : ∃ᶠ r : ℕ in atTop,
      (t : ℝ) * (r : ℝ) - (6 * Real.logb 2 ((r : ℝ) + 2) + (|c| + |Real.logb 2 C| + 2)) ≤
        (precisionComplexityNat (euclideanPresentation n) J y (dyadicRadius r) : ℝ) := by
    refine hfreq.mono fun r hr => ?_
    have hm := (complexityWeight_le_geometric_log (hr.2.trans hr.1)).2
    push_cast at hm
    have h₁ := (hc y r).2
    have h₂ := pinnedMeasureScale_log r
    change (oracleComplexity J (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) ≤
      _ at h₁
    change (t : ℝ) * (r : ℝ) - Real.logb 2 C ≤
      (oracleComplexity J (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) +
        (pinnedMeasureScale r : ℝ) at hm
    linarith only [hm, h₁, h₂, le_abs_self c, le_abs_self (Real.logb 2 C)]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  have hlt : b.toReal < (t : ℝ) := by
    simpa using (ENNReal.toReal_lt_toReal hbt ENNReal.coe_ne_top).2 hb
  rw [← ENNReal.ofReal_toReal hbt]
  exact projectionScale_upper_dimension (euclideanPresentation n) J y hlt key

/-- The dyadic side length raised to a real exponent is a geometric weight. -/
private theorem side_rpow_eq (r : ℕ) (t : ℝ) :
    side r ^ t = (2 : ℝ) ^ (-(t * (r : ℝ))) := by
  have h : side r = (2 : ℝ) ^ (-(r : ℝ)) := by
    rw [side, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [h, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Half-open dyadic cell form of
`ae_upperPointDimension_ge_of_frequently_smallFibre`: if `ν`-almost every
point lies in a level-`r` cell of measure at most `C · side r ^ t` for
infinitely many `r`, then for every oracle `J`, `ν`-almost every point has
upper point dimension relative to `J` at least `t`.

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2),
Theorem 39 / Lemma 40, packing analogue of Theorem 13. -/
theorem ae_upperPointDimension_ge_of_frequently_smallCell {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ≥0) (C : ℝ)
    (hsmall : ∀ᵐ y ∂ν, ∃ᶠ r : ℕ in atTop,
      ν (cell r (label r y)) ≤ ENNReal.ofReal (C * side r ^ (t : ℝ)))
    (J : Set ℕ) :
    ∀ᵐ y ∂ν, (t : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation n) J y).2 := by
  refine ae_upperPointDimension_ge_of_frequently_smallFibre ν t C ?_ J
  filter_upwards [hsmall] with y hy
  refine hy.mono fun r hr => ?_
  rw [realDyadicGrid_code_fibre_eq_cell n r y, ← side_rpow_eq]
  exact hr

end Kolmogorov.PointToSet
