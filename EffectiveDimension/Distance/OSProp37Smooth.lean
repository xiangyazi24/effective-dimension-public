/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Measures

/-!
# Orponen–Shmerkin, Proposition 3.7: smoothed measures on `δ`-discretised sets

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Definition 2.3, Definition 3.3 and the remark after it
(text l. 420–430, 715–722). A finite set `A ⊆ ℤ` stands for the set `δA ⊆ δℤ`. It is a `(δ, s, C)`-set
(`IsDeltaSetZ`) if `|{k ∈ A : |kδ − x| < r}| ≤ C r^s |A|` for `x ∈ ℝ` and `r ∈ [δ, 1]`; this is
Definition 2.3 with the cardinality of `δA ∩ B(x, r)` in place of its `δ`-covering number, which differs from it
by a factor at most `3`.

The measure `smoothMeasure δ A` spreads the mass `1/|A|` of each point `kδ` uniformly over the cell
`[kδ, (k+1)δ)`. For `s ≤ 1` it is `(s, 2C)`-Frostman at every scale (`smoothMeasure_ball_le`): at scales
`r ≥ δ` by the non-concentration of `A`, at scales `r < δ` because `|A| ≥ δ^{-s}/C`. This is the smoothing that
makes the hypotheses of Proposition 3.6 hold below scale `δ`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

variable {δ : ℝ}

theorem lineCell_eq_Ico (hδ : 0 < δ) (k : ℤ) : lineCell δ k = Ico (k * δ) ((k + 1) * δ) := by
  ext y
  simp only [lineCell, mem_ofPred_eq, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]

theorem volume_lineCell (hδ : 0 < δ) (k : ℤ) : volume (lineCell δ k) = ENNReal.ofReal δ := by
  rw [lineCell_eq_Ico hδ, Real.volume_Ico]; congr 1; ring

theorem disjoint_lineCell {j k : ℤ} (h : j ≠ k) : Disjoint (lineCell δ j) (lineCell δ k) := by
  rw [Set.disjoint_left]
  intro y hj hk
  exact h (hj.symm.trans hk)

theorem abs_sub_lt_of_mem_lineCell (hδ : 0 < δ) {k : ℤ} {y : ℝ} (hy : y ∈ lineCell δ k) :
    |k * δ - y| < δ := by
  rw [lineCell_eq_Ico hδ, mem_Ico] at hy
  rw [abs_lt]; constructor <;> nlinarith [hy.1, hy.2]

/-- The uniform probability measure on the cell `[kδ, (k+1)δ)`. -/
noncomputable def cellUnif (δ : ℝ) (k : ℤ) : Measure ℝ := (ENNReal.ofReal δ)⁻¹ • volume.restrict (lineCell δ k)

theorem cellUnif_apply (δ : ℝ) (k : ℤ) (S : Set ℝ) :
    cellUnif δ k S = (ENNReal.ofReal δ)⁻¹ * volume (S ∩ lineCell δ k) := by
  rw [cellUnif, Measure.smul_apply, Measure.restrict_apply' (measurableSet_lineCell δ k), smul_eq_mul]

theorem isProbabilityMeasure_cellUnif (hδ : 0 < δ) (k : ℤ) : IsProbabilityMeasure (cellUnif δ k) := by
  constructor
  rw [cellUnif_apply, univ_inter, volume_lineCell hδ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top

theorem cellUnif_le_one (hδ : 0 < δ) (k : ℤ) (S : Set ℝ) : cellUnif δ k S ≤ 1 := by
  have := isProbabilityMeasure_cellUnif hδ k; exact prob_le_one

theorem cellUnif_lineCell_self (hδ : 0 < δ) (k : ℤ) : cellUnif δ k (lineCell δ k) = 1 := by
  have := isProbabilityMeasure_cellUnif hδ k
  rw [cellUnif_apply, inter_self, volume_lineCell hδ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top

theorem cellUnif_lineCell_ne {j k : ℤ} (h : j ≠ k) : cellUnif δ k (lineCell δ j) = 0 := by
  rw [cellUnif_apply, (disjoint_lineCell h).inter_eq, measure_empty, mul_zero]

theorem cellUnif_ball_eq_zero (hδ : 0 < δ) {k : ℤ} {x r : ℝ} (h : r + δ ≤ |k * δ - x|) :
    cellUnif δ k (ball x r) = 0 := by
  rw [cellUnif_apply]
  have : ball x r ∩ lineCell δ k = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_ball, Real.dist_eq, mem_empty_iff_false, iff_false, not_and]
    intro hy hyk
    have h1 := abs_sub_lt_of_mem_lineCell hδ hyk
    have h2 : |k * δ - x| ≤ |k * δ - y| + |y - x| := abs_sub_le _ _ _
    linarith
  rw [this, measure_empty, mul_zero]

/-- The smoothed measure of `δA`: mass `1/|A|` spread uniformly over each cell `[kδ, (k+1)δ)`, `k ∈ A`. -/
noncomputable def smoothMeasure (δ : ℝ) (A : Finset ℤ) : Measure ℝ :=
  (A.card : ℝ≥0∞)⁻¹ • ∑ k ∈ A, cellUnif δ k

theorem smoothMeasure_apply (δ : ℝ) (A : Finset ℤ) (S : Set ℝ) :
    smoothMeasure δ A S = (A.card : ℝ≥0∞)⁻¹ * ∑ k ∈ A, cellUnif δ k S := by
  rw [smoothMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]

theorem isProbabilityMeasure_smoothMeasure (hδ : 0 < δ) {A : Finset ℤ} (hA : A.Nonempty) :
    IsProbabilityMeasure (smoothMeasure δ A) := by
  constructor
  rw [smoothMeasure_apply]
  rw [Finset.sum_congr rfl fun k _ => @measure_univ _ _ _ (isProbabilityMeasure_cellUnif hδ k),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hA.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem smoothMeasure_lineCell (hδ : 0 < δ) {A : Finset ℤ} {j : ℤ} (hj : j ∈ A) :
    smoothMeasure δ A (lineCell δ j) = (A.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [smoothMeasure_apply, Finset.sum_eq_single j (fun k _ hk => cellUnif_lineCell_ne (Ne.symm hk))
    (fun h => absurd hj h), cellUnif_lineCell_self hδ, mul_one]

theorem smoothMeasure_compl_null (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : Finset ℤ}
    (hA : ∀ k ∈ A, |(k : ℝ) * δ| ≤ 2) : smoothMeasure δ A (Icc (-3) 3)ᶜ = 0 := by
  rw [smoothMeasure_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk => ?_)
  rw [cellUnif_apply]
  have : (Icc (-3 : ℝ) 3)ᶜ ∩ lineCell δ k = ∅ := by
    refine subset_empty_iff.1 fun y ⟨hy, hyk⟩ => (hy ?_).elim
    have h1 := abs_sub_lt_of_mem_lineCell hδ hyk
    have h2 := hA k hk
    rw [abs_lt] at h1; rw [abs_le] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  rw [this, measure_empty, mul_zero]

/-! ### `(δ, s, C)`-sets in `δℤ` -/

/-- `δA ⊆ δℤ` is a `(δ, s, C)`-set: `|{k ∈ A : |kδ − x| < r}| ≤ C r^s |A|` for `r ∈ [δ, 1]`. -/
def IsDeltaSetZ (δ s C : ℝ) (A : Finset ℤ) : Prop :=
  A.Nonempty ∧ ∀ x r : ℝ, δ ≤ r → r ≤ 1 →
    ((A.filter fun k : ℤ => |(k : ℝ) * δ - x| < r).card : ℝ) ≤ C * r ^ s * A.card

theorem IsDeltaSetZ.one_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s C : ℝ} {A : Finset ℤ} (h : IsDeltaSetZ δ s C A) :
    1 ≤ C * δ ^ s * A.card := by
  classical
  obtain ⟨k, hk⟩ := h.1
  refine le_trans ?_ (h.2 (k * δ) δ le_rfl hδ1)
  have : k ∈ A.filter fun j : ℤ => |(j : ℝ) * δ - k * δ| < δ := by
    rw [Finset.mem_filter]; refine ⟨hk, ?_⟩; rw [sub_self, abs_zero]; exact hδ
  exact_mod_cast Finset.card_pos.2 ⟨k, this⟩

/-- **Smoothed measures are Frostman at every scale.** -/
theorem smoothMeasure_ball_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 1 ≤ C)
    {A : Finset ℤ} (hA : IsDeltaSetZ δ s C A) (x r : ℝ) (hr : 0 < r) :
    smoothMeasure δ A (ball x r) ≤ ENNReal.ofReal (2 * C * r ^ s) := by
  classical
  have := isProbabilityMeasure_smoothMeasure hδ hA.1
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.1.card_pos
  have hcardE : (A.card : ℝ≥0∞) = ENNReal.ofReal A.card := by rw [ENNReal.ofReal_natCast]
  rcases lt_or_ge 1 (2 * r) with h2r | h2r
  · -- large balls
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 / 2 : ℝ) ^ s ≤ r ^ s := Real.rpow_le_rpow (by norm_num) (by linarith) hs.le
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2) ^ s := by
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2) ^ s := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs1
    nlinarith
  rcases le_or_gt δ r with hδr | hrδ
  · -- scales `δ ≤ r ≤ 1/2`
    set F := A.filter fun k : ℤ => |(k : ℝ) * δ - x| < 2 * r
    have hsum : ∑ k ∈ A, cellUnif δ k (ball x r) ≤ F.card := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun k : ℤ => |(k : ℝ) * δ - x| < 2 * r)]
      have h0 : ∑ k ∈ A.filter (fun k : ℤ => ¬ |(k : ℝ) * δ - x| < 2 * r), cellUnif δ k (ball x r) = 0 :=
        Finset.sum_eq_zero fun k hk => cellUnif_ball_eq_zero hδ (by
          rw [Finset.mem_filter] at hk; linarith [not_lt.1 hk.2])
      rw [h0, add_zero]
      calc ∑ k ∈ F, cellUnif δ k (ball x r) ≤ ∑ _k ∈ F, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun k _ => cellUnif_le_one hδ k _
        _ = F.card := by simp
    have hF : (F.card : ℝ) ≤ C * (2 * r) ^ s * A.card := hA.2 x (2 * r) (by linarith) h2r
    have h2s : (2 : ℝ) ^ s ≤ 2 := by
      calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := Real.rpow_one 2
    rw [smoothMeasure_apply]
    calc (A.card : ℝ≥0∞)⁻¹ * ∑ k ∈ A, cellUnif δ k (ball x r) ≤ (ENNReal.ofReal A.card)⁻¹ *
          ENNReal.ofReal F.card := by
            rw [hcardE]; gcongr; rw [ENNReal.ofReal_natCast]; exact hsum
      _ = ENNReal.ofReal (F.card / A.card) := by
          rw [← ENNReal.ofReal_inv_of_pos hcard, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (2 * C * r ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hcard]
          calc (F.card : ℝ) ≤ C * (2 * r) ^ s * A.card := hF
            _ = C * 2 ^ s * r ^ s * A.card := by rw [Real.mul_rpow (by norm_num) hr.le]; ring
            _ ≤ C * 2 * r ^ s * A.card := by gcongr
            _ = 2 * C * r ^ s * A.card := by ring
  · -- scales `r < δ`
    have hsum : ∑ k ∈ A, cellUnif δ k (ball x r) ≤ (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal (2 * r) := by
      simp_rw [cellUnif_apply]
      rw [← Finset.mul_sum, ← measure_biUnion_finset]
      · gcongr
        rw [← Real.volume_ball x r]
        exact measure_mono (iUnion₂_subset fun k _ => inter_subset_left)
      · intro j _ k _ hjk
        exact (disjoint_lineCell hjk).mono inter_subset_right inter_subset_right
      · exact fun k _ => measurableSet_ball.inter (measurableSet_lineCell δ k)
    have hlow := hA.one_le hδ hδ1
    have hinv : (A.card : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (C * δ ^ s) := by
      rw [hcardE, ← ENNReal.ofReal_inv_of_pos hcard]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_iff_one_le_mul₀' hcard]; linarith
    have hrs : r * δ ^ s / δ ≤ r ^ s := by
      have h1 : r ^ (1 - s) ≤ δ ^ (1 - s) := Real.rpow_le_rpow hr.le hrδ.le (by linarith)
      have h2 : r = r ^ s * r ^ (1 - s) := by
        rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
      have h3 : δ = δ ^ s * δ ^ (1 - s) := by
        rw [← Real.rpow_add hδ, add_sub_cancel, Real.rpow_one]
      rw [div_le_iff₀ hδ]
      calc r * δ ^ s = r ^ s * r ^ (1 - s) * δ ^ s := by rw [← h2]
        _ ≤ r ^ s * δ ^ (1 - s) * δ ^ s := by gcongr
        _ = r ^ s * (δ ^ s * δ ^ (1 - s)) := by ring
        _ = r ^ s * δ := by rw [← h3]
    rw [smoothMeasure_apply]
    calc (A.card : ℝ≥0∞)⁻¹ * ∑ k ∈ A, cellUnif δ k (ball x r)
        ≤ ENNReal.ofReal (C * δ ^ s) * ((ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal (2 * r)) := by gcongr
      _ = ENNReal.ofReal (2 * C * (r * δ ^ s / δ)) := by
          rw [← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ ENNReal.ofReal (2 * C * r ^ s) := ENNReal.ofReal_le_ofReal (by gcongr)

end Kolmogorov.PointToSet
