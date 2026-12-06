/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.QuadtreePhysicalCapacity

/-! Nullity for the quadtree content agrees with Hausdorff nullity of
the coded image. Both comparisons retain all dyadic-boundary addresses. -/

namespace Kolmogorov.PointToSet.Quadtree

open Set Filter MeasureTheory FrostmanDyadic Encodable
open scoped BigOperators ENNReal NNReal Topology

private theorem capacity_preimage_singleton (d : ℝ) (hd : 0 < d) (p : PlanePoint) :
    radialWordCapacity d (coded ⁻¹' {p}) = 0 := by
  have hlim : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : Tendsto (fun n => ENNReal.ofReal (2 * side n)) atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := (2 : ℝ))).mul hlim
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp hm
  have hcost : Tendsto (fun n => 9 * (ENNReal.ofReal (2 * side n)) ^ d) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := 9) (by norm_num) hd).comp hr
  apply le_antisymm _ bot_le
  refine ge_of_tendsto hcost (Eventually.of_forall fun n => ?_)
  have hs : side n ≤ 1 := by
    unfold side
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine (radialWordCapacity_mono d (preimage_mono (fun y hy => ?_))).trans
    (radialWordCapacity_preimage_ball_le hd.le p (side_pos n) hs)
  have : y = p := by simpa using hy
  simpa [this] using side_pos n

private theorem capacity_preimage_smallSet_le (d : ℝ) (hd : 0 < d)
    (T : Set PlanePoint) (hT : Metric.ediam T ≤ (1 : ℝ≥0∞) / 4) :
    radialWordCapacity d (coded ⁻¹' T) ≤
      (9 * (4 : ℝ≥0∞) ^ d) * (⨆ _ : T.Nonempty, (Metric.ediam T) ^ d) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [radialWordCapacity_empty]
  by_cases hD : Metric.ediam T = 0
  · have hsingle : T ⊆ {p} := by
      intro y hy
      have ht := Metric.edist_le_ediam_of_mem hy hp
      rw [hD] at ht
      simpa using edist_eq_zero.mp (le_antisymm ht bot_le)
    exact (radialWordCapacity_mono d (preimage_mono hsingle)).trans
      ((capacity_preimage_singleton d hd p).trans_le bot_le)
  have hfin : Metric.ediam T ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hT
  let r := 2 * (Metric.ediam T).toReal
  have hdp : 0 < (Metric.ediam T).toReal := ENNReal.toReal_pos hD hfin
  have hr₁ : r ≤ 1 := by
    have hh := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) / 4 ≠ ⊤) hT
    norm_num at hh
    dsimp [r]
    linarith
  have hball : T ⊆ Metric.ball p r := by
    intro y hy
    have h := ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hy hp)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h
    exact Metric.mem_ball.mpr (by dsimp [r]; linarith)
  refine ((radialWordCapacity_mono d (preimage_mono hball)).trans
    (radialWordCapacity_preimage_ball_le hd.le p (by dsimp [r]; positivity) hr₁)).trans ?_
  have he : ENNReal.ofReal (2 * r) = (4 : ℝ≥0∞) * Metric.ediam T := by
    rw [show 2 * r = 4 * (Metric.ediam T).toReal by dsimp [r]; ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]
    norm_num
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hd.le, ← mul_assoc]
  exact mul_le_mul' le_rfl (le_iSup (fun _ : T.Nonempty => (Metric.ediam T)^d) ⟨p, hp⟩)

theorem radialWordCapacity_zero_of_hausdorffMeasure_image_zero
    {d : ℝ} (hd : 0 < d) (hd₂ : d ≤ 2) {A : Set Address}
    (h : Measure.hausdorffMeasure d (coded '' A) = 0) :
    radialWordCapacity d A = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simp only [bot_eq_zero, zero_add]
  let C : ℝ≥0∞ := 9 * (4 : ℝ≥0∞) ^ d
  have hC0 : C ≠ 0 := (ENNReal.mul_pos (by norm_num)
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne').ne'
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg hd.le (by norm_num)).ne
  let r : ℝ≥0∞ := (1 : ℝ≥0∞) / 4
  have hr : 0 < r := by norm_num [r]
  let I := ⨅ (T : ℕ → Set PlanePoint) (_ : coded '' A ⊆ ⋃ n, T n)
     (_ : ∀ n, Metric.ediam (T n) ≤ r), ∑' n, ⨆ _ : (T n).Nonempty, (Metric.ediam (T n)) ^ d
  have hI : I ≤ 0 := by
    rw [← h, Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hi : I < (ε : ℝ≥0∞) / C :=
    hI.trans_lt (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hCt)
  unfold I at hi
  simp only [iInf_lt_iff] at hi
  obtain ⟨T, hcov, hdiam, hsum⟩ := hi
  have hA : A ⊆ ⋃ n, coded ⁻¹' T n := by
    intro x hx
    have hmem := hcov (mem_image_of_mem coded hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i, hi⟩
  calc
    _ ≤ radialWordCapacity d (⋃ n, coded ⁻¹' T n) := radialWordCapacity_mono d hA
    _ ≤ ∑' n, radialWordCapacity d (coded ⁻¹' T n) :=
      radialWordCapacity_iUnion_le hd.le hd₂ _
    _ ≤ ∑' n, C * (⨆ _ : (T n).Nonempty, (Metric.ediam (T n)) ^ d) :=
      ENNReal.tsum_le_tsum fun n => capacity_preimage_smallSet_le d hd (T n) (hdiam n)
    _ ≤ (ε : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_left]
      exact (mul_le_mul' le_rfl hsum.le).trans_eq (by rw [mul_comm, ENNReal.div_mul_cancel hC0 hCt])

private theorem ediam_power_le_wordWeight (d : ℝ) (hd : 0 ≤ d) (w : Word) :
    (Metric.ediam (coded '' wordCell w)) ^ d ≤ (2 : ℝ≥0∞) ^ d * wordWeight d w := by
  refine (ENNReal.rpow_le_rpow (ediam_image_wordCell_le w) hd).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hd, wordWeight]
  norm_num

theorem hausdorffMeasure_image_zero_of_radialWordCapacity_zero
    {d : ℝ} (hd : 0 < d) {A : Set Address} (h : radialWordCapacity d A = 0) :
    Measure.hausdorffMeasure d (coded '' A) = 0 := by
  classical
  apply le_antisymm _ bot_le
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simp only [bot_eq_zero, zero_add]
  let C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d
  have hC0 : C ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hCt : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hd.le (by norm_num)).ne
  let b : ℝ≥0∞ := min (r ^ d) (ε : ℝ≥0∞) / C
  have hmin : 0 < min (r ^ d) (ε : ℝ≥0∞) := by
    refine lt_min ?_ (ENNReal.coe_pos.mpr hε)
    exact ENNReal.rpow_pos_of_nonneg hr hd.le
  have hb : 0 < b := ENNReal.div_pos hmin.ne' hCt
  have hx : radialWordCapacity d A < b := by rw [h]; exact hb
  unfold radialWordCapacity cellCoverCapacity at hx
  simp only [iInf_lt_iff] at hx
  obtain ⟨x, hcover, hcost⟩ := hx
  let T (w : Word) : Set PlanePoint := if x w = true then coded '' wordCell w else ∅
  have hscaled : C * (∑' w, if x w = true then wordWeight d w else 0) ≤
      min (r ^ d) (ε : ℝ≥0∞) :=
    (mul_le_mul' le_rfl hcost.le).trans_eq (by rw [mul_comm, ENNReal.div_mul_cancel hC0 hCt])
  have hdiam (w : Word) : (Metric.ediam (T w)) ^ d ≤
      C * (if x w = true then wordWeight d w else 0) := by
    by_cases H : x w = true
    · simpa [T, H] using ediam_power_le_wordWeight d hd.le w
    · simp [T, H, ENNReal.zero_rpow_of_pos hd]
  have hdsmall (w : Word) : Metric.ediam (T w) ≤ r :=
    (ENNReal.rpow_le_rpow_iff hd).mp ((hdiam w).trans ((mul_le_mul' le_rfl (ENNReal.le_tsum w)).trans
      (hscaled.trans (min_le_left _ _))))
  have hT : coded '' A ⊆ ⋃ w, T w := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hz'⟩ := by simpa only [mem_iUnion, exists_prop] using hcover hz
    exact mem_iUnion.mpr ⟨w, by simp [T, hw, mem_image_of_mem _ hz']⟩
  have hsum : (∑' w, (Metric.ediam (T w)) ^ d) ≤ (ε : ℝ≥0∞) := by
    calc
      _ ≤ ∑' w, C * (if x w = true then wordWeight d w else 0) := ENNReal.tsum_le_tsum hdiam
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact hscaled.trans (min_le_right _ _)
  let _ : Encodable Word := Encodable.ofCountable _
  let u : ℕ → Set PlanePoint := fun j => ⋃ w ∈ decode₂ Word j, T w
  refine iInf₂_le_of_le u (by rwa [iUnion_decode₂]) ?_
  refine iInf_le_of_le (fun j => ?_) ?_
  · rw [Metric.ediam_iUnion_mem_option]
    exact iSup₂_le fun w _ => hdsmall w
  · calc
      (∑' j : ℕ, ⨆ _ : (u j).Nonempty, (Metric.ediam (u j)) ^ d) = _ :=
        tsum_iUnion_decode₂ (fun T : Set PlanePoint => ⨆ _ : T.Nonempty, (Metric.ediam T) ^ d)
          (by simp) _
      _ ≤ ∑' w : Word, (Metric.ediam (T w)) ^ d := ENNReal.tsum_le_tsum fun _ => iSup_le fun _ => le_rfl
      _ ≤ _ := hsum

theorem radialWordCapacity_zero_iff {d : ℝ} (hd : 0 < d) (hd₂ : d ≤ 2)
    {A : Set Address} :
    radialWordCapacity d A = 0 ↔ Measure.hausdorffMeasure d (coded '' A) = 0 :=
  ⟨hausdorffMeasure_image_zero_of_radialWordCapacity_zero hd,
    radialWordCapacity_zero_of_hausdorffMeasure_image_zero hd hd₂⟩

end Kolmogorov.PointToSet.Quadtree

