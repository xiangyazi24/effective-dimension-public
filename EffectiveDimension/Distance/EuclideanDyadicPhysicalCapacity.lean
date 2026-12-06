/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicCapacity
import EffectiveDimension.Distance.EuclideanDyadicBallCover
import EffectiveDimension.Distance.FrostmanDyadic

/-! # Physical dyadic-cover capacity in Euclidean dimension d -/

namespace Kolmogorov.PointToSet.EuclideanDyadic

open Set Filter MeasureTheory FrostmanDyadic
open scoped BigOperators ENNReal NNReal Topology

variable {d : ℕ}

/-- The physical weight of a depth-indexed dyadic prefix at exponent q. -/
noncomputable def wordWeight (q : ℝ) (w : Word d) : ℝ≥0∞ :=
  (ENNReal.ofReal (side w.1)) ^ q

/-- Countable dyadic prefix-cover content of Euclidean addresses. -/
noncomputable def dyadicWordCapacity (q : ℝ) : Set (Address d) → ℝ≥0∞ :=
  cellCoverCapacity (wordCell (d := d)) (wordWeight q)

/-- The physical weight is an exponential function of prefix length. -/
theorem wordWeight_eq (q : ℝ) (w : Word d) :
    wordWeight q w = (((2 : ℝ≥0∞)⁻¹) ^ q) ^ w.1 := by
  unfold wordWeight side
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
  rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

/-- Dyadic prefix-cover content is Choquet throughout the Euclidean exponent range. -/
theorem dyadicWordCapacity_isChoquet (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hqD : q ≤ (d : ℝ)) :
    IsChoquetCapacity (dyadicWordCapacity (d := d) q) := by
  have hw : wordWeight (d := d) q = fun w => (((2 : ℝ≥0∞)⁻¹)^q)^w.1 :=
    funext (wordWeight_eq q)
  rw [dyadicWordCapacity, hw]
  refine wordCapacity_isChoquet hd _ ?_ (ENNReal.rpow_le_one (by norm_num) hq)
  have h := ENNReal.rpow_le_rpow_of_exponent_ge (x := (2 : ℝ≥0∞)⁻¹) (by norm_num) hqD
  rwa [ENNReal.rpow_natCast, ← ENNReal.inv_pow] at h

/-- Dyadic prefix-cover content is monotone. -/
theorem dyadicWordCapacity_mono (q : ℝ) {A B : Set (Address d)} (h : A ⊆ B) :
    dyadicWordCapacity q A ≤ dyadicWordCapacity q B :=
  cellCoverCapacity_mono wordCell (wordWeight q) h

/-- The empty set has zero dyadic prefix-cover content. -/
theorem dyadicWordCapacity_empty (q : ℝ) : dyadicWordCapacity (d := d) q ∅ = 0 := by
  apply le_antisymm _ bot_le
  simpa [dyadicWordCapacity] using cellCoverCapacity_le_of_cover wordCell (wordWeight q)
    (fun _ => false) (empty_subset _)

/-- The finite union bound for dyadic prefix-cover content. -/
theorem dyadicWordCapacity_union_le (hd : 0 < d) (q : ℝ) (A B : Set (Address d)) :
    dyadicWordCapacity q (A ∪ B) ≤ dyadicWordCapacity q A + dyadicWordCapacity q B := by
  apply le_trans (le_self_add (a := dyadicWordCapacity q (A ∪ B)))
  exact cellCoverCapacity_strong_subadditivity wordCell (wordWeight q) (wordCell_injective hd)
    wordCell_nested (fun i => (wordAncestors i).finite_toSet.subset fun j hj =>
      (mem_wordAncestors_iff hd i j).mpr hj) A B

/-- The countable union bound in the Euclidean exponent range. -/
theorem dyadicWordCapacity_iUnion_le (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hqD : q ≤ (d : ℝ))
    (A : ℕ → Set (Address d)) :
    dyadicWordCapacity q (⋃ i, A i) ≤ ∑' i, dyadicWordCapacity q (A i) := by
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
  have hFs (n : ℕ) : dyadicWordCapacity q (F n) ≤
      ∑ i ∈ Finset.range n, dyadicWordCapacity q (A i) := by
    induction n with
    | zero => simp [F, dyadicWordCapacity_empty]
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
      exact (dyadicWordCapacity_union_le hd q _ _).trans (add_le_add ih le_rfl)
  rw [h_F, (dyadicWordCapacity_isChoquet hd hq hqD).iUnion_nat F hFm]
  exact iSup_le fun n => (hFs n).trans (ENNReal.sum_le_tsum _)

/-- A finite cylinder cover bounds the address content by its total weight. -/
theorem dyadicWordCapacity_le_of_finite_cover (q : ℝ) {A : Set (Address d)}
    (S : Finset (Word d)) (h : A ⊆ ⋃ w ∈ S, wordCell w) :
    dyadicWordCapacity q A ≤ ∑ w ∈ S, wordWeight q w := by
  classical
  let x (w : Word d) : Bool := decide (w ∈ S)
  have hx : A ⊆ ⋃ w, ⋃ (_ : x w = true), wordCell w := by
    intro z hz
    simpa [x] using h hz
  refine (cellCoverCapacity_le_of_cover wordCell (wordWeight q) x hx).trans_eq ?_
  calc
    (∑' w, if x w = true then wordWeight q w else 0) =
      ∑ w ∈ S, if x w = true then wordWeight q w else 0 :=
        tsum_eq_sum (s := S) (fun w hw => by simp [x, hw])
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

/-- The pullback of a small Euclidean ball has content bounded by a constant times its radius power. -/
theorem dyadicWordCapacity_preimage_ball_le {q : ℝ} (hd : 0 ≤ q)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    dyadicWordCapacity q (coded ⁻¹' Metric.ball p r) ≤
      ((3 : ℝ≥0∞)^d) * (ENNReal.ofReal (2 * r)) ^ q := by
  obtain ⟨n, hn, hn'⟩ := exists_dyadic_scale hr hr₁
  have hs : side n = ((2 : ℝ)^n)⁻¹ := by simp [side, one_div, inv_pow]
  obtain ⟨cells, hcard, hq, hcov⟩ := preimage_ball_covered p (hn.trans_eq hs)
  refine (dyadicWordCapacity_le_of_finite_cover q cells hcov).trans ?_
  calc
    (∑ w ∈ cells, wordWeight q w) = (cells.card : ℝ≥0∞) * (ENNReal.ofReal (side n)) ^ q := by
      have he : (∑ w ∈ cells, wordWeight q w) = ∑ _w ∈ cells, (ENNReal.ofReal (side n)) ^ q :=
        Finset.sum_congr rfl (fun w hw => by simp [wordWeight, hq w hw])
      rw [he, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard)
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hn') hd)

end Kolmogorov.PointToSet.EuclideanDyadic

