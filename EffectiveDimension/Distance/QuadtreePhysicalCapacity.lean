/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.QuadtreePlanarCoding
import EffectiveDimension.Distance.QuadtreePrefixCapacity

/-! The symbolic capacity is comparable to physical Hausdorff covers. -/

namespace Kolmogorov.PointToSet.Quadtree

open Set Filter MeasureTheory FrostmanDyadic
open scoped BigOperators ENNReal NNReal Topology

noncomputable def wordWeight (d : ℝ) (w : Word) : ℝ≥0∞ :=
  (ENNReal.ofReal (side w.1)) ^ d

noncomputable def radialWordCapacity (d : ℝ) : Set Address → ℝ≥0∞ :=
  cellCoverCapacity wordCell (wordWeight d)

theorem wordWeight_eq (d : ℝ) (w : Word) :
    wordWeight d w = (((2 : ℝ≥0∞)⁻¹) ^ d) ^ w.1 := by
  unfold wordWeight side
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
  rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

theorem radialWordCapacity_isChoquet {d : ℝ} (hd : 0 ≤ d) (hd₂ : d ≤ 2) :
    IsChoquetCapacity (radialWordCapacity d) := by
  have hw : wordWeight d = fun w => (((2 : ℝ≥0∞)⁻¹)^d)^w.1 := funext (wordWeight_eq d)
  rw [radialWordCapacity, hw]
  refine wordCapacity_isChoquet _ ?_
    (ENNReal.rpow_le_one (by norm_num) hd)
  have h := ENNReal.rpow_le_rpow_of_exponent_ge (x := (2 : ℝ≥0∞)⁻¹) (by norm_num) hd₂
  rw [ENNReal.rpow_two] at h
  have hi : ((2 : ℝ≥0∞)⁻¹) ^ (2 : ℕ) = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]
    norm_num [pow_two]
  rwa [hi] at h

theorem radialWordCapacity_mono (d : ℝ) {A B : Set Address} (h : A ⊆ B) :
    radialWordCapacity d A ≤ radialWordCapacity d B :=
  cellCoverCapacity_mono wordCell (wordWeight d) h

theorem radialWordCapacity_empty (d : ℝ) : radialWordCapacity d ∅ = 0 := by
  apply le_antisymm _ bot_le
  simpa [radialWordCapacity] using cellCoverCapacity_le_of_cover wordCell (wordWeight d)
    (fun _ => false) (empty_subset _)

theorem radialWordCapacity_union_le (d : ℝ) (A B : Set Address) :
    radialWordCapacity d (A ∪ B) ≤ radialWordCapacity d A + radialWordCapacity d B := by
  apply le_trans (le_self_add (a := radialWordCapacity d (A ∪ B)))
  exact cellCoverCapacity_strong_subadditivity wordCell (wordWeight d) wordCell_injective
    wordCell_nested (fun i => (wordAncestors i).finite_toSet.subset fun j hj =>
      (mem_wordAncestors_iff i j).mpr hj) A B

theorem radialWordCapacity_iUnion_le {d : ℝ} (hd : 0 ≤ d) (hd₂ : d ≤ 2)
    (A : ℕ → Set Address) :
    radialWordCapacity d (⋃ i, A i) ≤ ∑' i, radialWordCapacity d (A i) := by
  let F (n : ℕ) := ⋃ i ∈ Finset.range n, A i
  have hFm : Monotone F := fun _ _ h =>
    iUnion_mono fun _ => iUnion_mono' fun hi => ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le h), Subset.rfl⟩
  have h_F : (⋃ i, A i) = ⋃ n, F n := by
    apply subset_antisymm
    · refine iUnion_subset fun n => subset_iUnion_of_subset (n + 1) ?_
      exact subset_iUnion_of_subset n (subset_iUnion_of_subset (Finset.mem_range.mpr
        (Nat.lt_succ_self _)) Subset.rfl)
    · exact iUnion_subset fun _ => iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion A i
  have hFs (n : ℕ) : radialWordCapacity d (F n) ≤
      ∑ i ∈ Finset.range n, radialWordCapacity d (A i) := by
    induction n with
    | zero => simp [F, radialWordCapacity_empty]
    | succ n ih =>
      have he : F (n + 1) = F n ∪ A n := by
        ext x
        simp only [F, mem_iUnion, exists_prop, mem_union, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, h⟩
          by_cases h' : i < n
          · exact Or.inl ⟨i, h', h⟩
          · have he : i = n := by omega
            exact Or.inr (he ▸ h)
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, hi.trans_le (Nat.le_succ _), h⟩
          · exact ⟨n, Nat.lt_succ_self _, h⟩
      rw [he, Finset.sum_range_succ]
      exact (radialWordCapacity_union_le d _ _).trans (add_le_add ih le_rfl)
  rw [h_F, (radialWordCapacity_isChoquet hd hd₂).iUnion_nat F hFm]
  exact iSup_le fun n => (hFs n).trans (ENNReal.sum_le_tsum _)

theorem radialWordCapacity_le_of_finite_cover (d : ℝ) {A : Set Address}
    (q : Finset Word) (h : A ⊆ ⋃ w ∈ q, wordCell w) :
    radialWordCapacity d A ≤ ∑ w ∈ q, wordWeight d w := by
  classical
  let x (w : Word) : Bool := decide (w ∈ q)
  have hx : A ⊆ ⋃ w, ⋃ (_ : x w = true), wordCell w := by
    intro z hz
    simpa [x] using h hz
  refine (cellCoverCapacity_le_of_cover wordCell (wordWeight d) x hx).trans_eq ?_
  calc
    (∑' w, if x w = true then wordWeight d w else 0) =
      ∑ w ∈ q, if x w = true then wordWeight d w else 0 :=
        tsum_eq_sum (s := q) (fun w hw => by simp [x, hw])
    _ = _ := Finset.sum_congr rfl (fun w hw => by simp [x, hw])

private theorem exists_dyadic_scale {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n, r ≤ side n ∧ side n ≤ 2 * r := by
  classical
  have hlim : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n, side n < r := (hlim.eventually_lt_const hr).exists
  have h0 : Nat.find hex ≠ 0 := by
    intro hn
    have H := Nat.find_spec hex
    rw [hn] at H
    exact (not_lt_of_ge hr₁) (by simpa [side] using H)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have H := Nat.find_spec hex
  rw [hn, side_succ] at H
  exact ⟨n, le_of_not_gt (Nat.find_min hex (by omega)), by linarith⟩

theorem radialWordCapacity_preimage_ball_le {d : ℝ} (hd : 0 ≤ d)
    (p : PlanePoint) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    radialWordCapacity d (coded ⁻¹' Metric.ball p r) ≤
      9 * (ENNReal.ofReal (2 * r)) ^ d := by
  obtain ⟨n, hn, hn'⟩ := exists_dyadic_scale hr hr₁
  obtain ⟨q, hcard, hq, hcov⟩ := preimage_ball_covered_by_nine p hn
  refine (radialWordCapacity_le_of_finite_cover d q hcov).trans ?_
  calc
    (∑ w ∈ q, wordWeight d w) = (q.card : ℝ≥0∞) * (ENNReal.ofReal (side n)) ^ d := by
      have he : (∑ w ∈ q, wordWeight d w) = ∑ _w ∈ q, (ENNReal.ofReal (side n)) ^ d :=
        Finset.sum_congr rfl (fun w hw => by simp [wordWeight, hq w hw])
      rw [he, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard)
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hn') hd)

end Kolmogorov.PointToSet.Quadtree

