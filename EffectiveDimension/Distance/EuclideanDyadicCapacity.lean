/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicPrefix
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Count

/-! Bernoulli mass supplies the lower bound for covering a whole prefix
cell. This gives the Choquet capacity on a coding space for the full
Euclidean exponent range. -/

namespace Kolmogorov.PointToSet.EuclideanDyadic

open Set MeasureTheory
open scoped ENNReal BigOperators

variable {d : ℕ}

/-- Uniform digit law on the finite alphabet of Euclidean binary addresses. -/
noncomputable def symbolLaw (d : ℕ) : Measure ((Fin d → Fin 2)) := (((2 : ℝ≥0∞)^d)⁻¹) • Measure.count

/-- The uniform alphabet law assigns mass one to the whole alphabet. -/
instance euclideanSymbolLaw_isProbability (d : ℕ) : IsProbabilityMeasure (symbolLaw d) := by
  refine ⟨?_⟩
  rw [symbolLaw, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have he : (Fintype.card (Fin d → Fin 2) : ℝ≥0∞) = (2:ℝ≥0∞)^d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  change ((2 : ℝ≥0∞)^d)⁻¹ * (Fintype.card (Fin d → Fin 2) : ℝ≥0∞) = 1
  rw [he]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- All simultaneous binary digits have the same mass under the uniform law. -/
theorem symbolLaw_singleton (i : (Fin d → Fin 2)) : symbolLaw d {i} = (((2 : ℝ≥0∞)^d)⁻¹) := by
  simp [symbolLaw, Measure.smul_apply]

/-- Product probability measure of independent uniform simultaneous binary digits. -/
noncomputable def addressLaw (d : ℕ) : Measure (Address d) :=
  Measure.infinitePi (fun _ : ℕ => symbolLaw d)

/-- The mass of a prefix cylinder is the reciprocal branching number to its depth. -/
theorem addressLaw_wordCell (w : Word d) : addressLaw d (wordCell w) = ((((2 : ℝ≥0∞)^d)⁻¹)) ^ w.1 := by
  have heq : wordCell w =
      Set.pi (↑(Finset.range w.1) : Set ℕ) (fun j => ({extend w j} : Set ((Fin d → Fin 2)))) := by
    ext x
    rw [wordCell_eq_cylinder w, PiNat.mem_cylinder_iff]
    simp only [mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
  rw [addressLaw, heq, Measure.infinitePi_pi (fun _ : ℕ => symbolLaw d) (fun _ _ => measurableSet_singleton _)]
  simp [symbolLaw_singleton]

/-- No finite cover of a prefix cylinder has smaller weight than the cylinder itself, in the permitted branching range. -/
theorem word_weight_le_sum_cover
    (hd : 0 < d) (a : ℝ≥0∞) (ha : (((2 : ℝ≥0∞)^d)⁻¹) ≤ a) (ha1 : a ≤ 1)
    (w : Word d) (cs : Finset (Word d)) (hcov : wordCell w ⊆ ⋃ j ∈ cs, wordCell j) :
    a ^ w.1 ≤ ∑ j ∈ cs, a ^ j.1 := by
  classical
  by_cases hAnc : ∃ j ∈ cs, wordCell w ⊆ wordCell j
  · obtain ⟨j, hj, hsub⟩ := hAnc
    exact (pow_le_pow_right_of_le_one' ha1 (word_length_le_of_subset hd hsub)).trans
      (Finset.single_le_sum (f := fun j => a ^ j.1) (fun _ _ => bot_le) hj)
  let ds := cs.filter fun j => wordCell j ⊆ wordCell w
  have hds : ds ⊆ cs := Finset.filter_subset _ _
  have hcov' : wordCell w ⊆ ⋃ j ∈ ds, wordCell j := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := by simpa only [mem_iUnion, exists_prop] using hcov hz
    have hnsub : ¬ wordCell w ⊆ wordCell j := fun h => hAnc ⟨j, hj, h⟩
    have hd : ¬ Disjoint (wordCell w) (wordCell j) := fun h => disjoint_left.mp h hz hzj
    have hs := (wordCell_nested w j hd).resolve_left hnsub
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hj, hs⟩, hzj⟩⟩
  let q : ℝ≥0∞ := (((2 : ℝ≥0∞)^d)⁻¹)
  have hq0 : q ≠ 0 := by simp [q]
  have hqt : q ≠ ⊤ := by simp [q]
  have hmass : q ^ w.1 ≤ ∑ j ∈ ds, q ^ j.1 := by
    calc
      q ^ w.1 = addressLaw d (wordCell w) := (addressLaw_wordCell w).symm
      _ ≤ addressLaw d (⋃ j ∈ ds, wordCell j) := measure_mono hcov'
      _ ≤ ∑ j ∈ ds, addressLaw d (wordCell j) := measure_biUnion_finset_le _ _
      _ = ∑ j ∈ ds, q ^ j.1 := Finset.sum_congr rfl fun j _ => addressLaw_wordCell j
  have hm : a ^ w.1 ≤ ∑ j ∈ ds, a ^ j.1 := by
    apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hq0) (ENNReal.pow_ne_top hqt)).mp
    calc
      q ^ w.1 * a ^ w.1 ≤ a ^ w.1 * (∑ j ∈ ds, q ^ j.1) := by
        rw [mul_comm]
        exact mul_le_mul' le_rfl hmass
      _ = ∑ j ∈ ds, a ^ w.1 * q ^ j.1 := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ ds, q ^ w.1 * a ^ j.1 := by
        apply Finset.sum_le_sum
        intro j hj
        have hsub : wordCell j ⊆ wordCell w := (Finset.mem_filter.mp hj).2
        obtain ⟨m, hm⟩ : ∃ m, j.1 = w.1 + m := Nat.exists_eq_add_of_le (word_length_le_of_subset hd hsub)
        rw [hm, pow_add, pow_add]
        calc
          a ^ w.1 * (q ^ w.1 * q ^ m) = (q ^ w.1 * a ^ w.1) * q ^ m := by ac_rfl
          _ ≤ (q ^ w.1 * a ^ w.1) * a ^ m :=
            mul_le_mul' le_rfl (pow_le_pow_left' ha m)
          _ = q ^ w.1 * (a ^ w.1 * a ^ m) := by rw [mul_assoc]
      _ = q ^ w.1 * (∑ j ∈ ds, a ^ j.1) := (Finset.mul_sum _ _ _).symm
  exact hm.trans (Finset.sum_le_sum_of_subset hds)

/-- The depth-zero prefix bounds the capacity of the whole address space. -/
theorem word_root_capacity_finite (a : ℝ≥0∞) :
    cellCoverCapacity (wordCell (d := d)) (fun w => a ^ w.1) univ ≠ ⊤ := by
  classical
  let root : Word d := ⟨0, Fin.elim0⟩
  let x (w : Word d) : Bool := decide (w = root)
  have hx : (univ : Set (Address d)) ⊆ ⋃ i, ⋃ (_ : x i = true), wordCell i := by
    intro z _
    exact mem_iUnion.mpr ⟨root, mem_iUnion.mpr ⟨by simp [x], fun i => Fin.elim0 i⟩⟩
  have hc := cellCoverCapacity_le_of_cover wordCell (fun w => a ^ w.1) x hx
  have hc' : (∑' i, if x i = true then a ^ i.1 else 0) = 1 := by
    rw [tsum_eq_single root]
    · simp [x, root]
    · intro j hj
      simp [x, hj]
  exact ne_top_of_le_ne_top (by simp) (hc.trans_eq hc')

/-- The exponential prefix-cover capacity of a positive-dimensional Euclidean address space is a Choquet capacity. -/
theorem wordCapacity_isChoquet (hd : 0 < d) (a : ℝ≥0∞) (ha : (((2 : ℝ≥0∞)^d)⁻¹) ≤ a) (ha1 : a ≤ 1) :
    IsChoquetCapacity (cellCoverCapacity (wordCell (d := d)) (fun w => a ^ w.1)) :=
  cellCoverCapacity_isChoquet_of_nested wordCell (fun w => a ^ w.1)
    wordCell_isOpen wordCell_isCompact wordCell_nonempty (wordCell_injective hd) wordCell_nested
    wordAncestors (mem_wordAncestors_iff hd) (word_weight_le_sum_cover hd a ha ha1)
    wordCell_basis (word_root_capacity_finite (d := d) a)

end Kolmogorov.PointToSet.EuclideanDyadic

