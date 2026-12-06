/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainGrid
import KolmogorovMathlib.Oracle.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Dyadic center mass from an outer measure

Stull, arXiv:2101.11152v2, Proposition 9.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal Computability

/-- Positive-scale dyadic cube indices. The first coordinate r denotes scale r+1. -/
abbrev DyadicCenterIndex (n : ℕ) := ℕ × (Fin n → ℤ)

/-- The half-open dyadic cell with a specified integer floor vector. -/
def dyadicCenterCell (n : ℕ) (j : DyadicCenterIndex n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, ⌊x i * (2 : ℝ) ^ (j.1 + 1)⌋ = j.2 i}

/-- The floor-indexed cell is the Cartesian product of the standard
half-open dyadic coordinate intervals. -/
theorem mem_dyadicCenterCell_iff (n : ℕ) (j : DyadicCenterIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ dyadicCenterCell n j ↔ ∀ i, x i ∈ Ico
      ((j.2 i : ℝ) / (2 : ℝ) ^ (j.1 + 1))
      (((j.2 i : ℝ) + 1) / (2 : ℝ) ^ (j.1 + 1)) := by
  have hpos : 0 < (2 : ℝ) ^ (j.1 + 1) := by positivity
  simp only [dyadicCenterCell, mem_ofPred_eq, Int.floor_eq_iff, mem_Ico,
    div_le_iff₀ hpos, lt_div_iff₀ hpos]

/-- Coordinates of the center as rationals, with odd numerators. -/
def dyadicCenterCoordinates (n : ℕ) (j : DyadicCenterIndex n) : Fin n → ℚ :=
  fun i ↦ (2 * (j.2 i : ℚ) + 1) / (2 : ℚ) ^ (j.1 + 2)

private theorem dyadicCenter_scale_le {r s : ℕ} (u v : ℤ)
    (h : (2 * (u : ℚ) + 1) / (2 : ℚ) ^ (r + 2) =
      (2 * (v : ℚ) + 1) / (2 : ℚ) ^ (s + 2)) : s ≤ r := by
  by_contra! hlt
  let k := s - (r + 1)
  have hk : s + 2 = (r + 2) + (k + 1) := by dsimp [k]; omega
  have hcross := (div_eq_div_iff (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))).mp h
  rw [hk, pow_add, mul_left_comm (2 * (u : ℚ) + 1)] at hcross
  rw [mul_comm (2 * (v : ℚ) + 1)] at hcross
  have heq := mul_left_cancel₀ (pow_ne_zero (r + 2) (by norm_num : (2 : ℚ) ≠ 0)) hcross
  have hz : (2 * u + 1) * (2 : ℤ) ^ (k + 1) = 2 * v + 1 := by exact_mod_cast heq
  rw [pow_succ] at hz
  have hh : ((2 * u + 1) * (2 : ℤ) ^ k) * 2 = 2 * v + 1 := by
    simpa only [mul_assoc] using hz
  omega

/-- In positive dimension the odd-numerator center coordinates determine both
the grid scale and every integer cell index. -/
theorem dyadicCenterCoordinates_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (dyadicCenterCoordinates n) := by
  rintro ⟨r,u⟩ ⟨s,v⟩ h
  let i : Fin n := ⟨0, hn⟩
  have hi := congrFun h i
  change (2 * (u i : ℚ) + 1) / (2 : ℚ) ^ (r + 2) =
    (2 * (v i : ℚ) + 1) / (2 : ℚ) ^ (s + 2) at hi
  have hrs : r = s := by
    rcases le_total r s with h₁ | h₁
    · exact le_antisymm h₁ (dyadicCenter_scale_le (u i) (v i) hi)
    · exact le_antisymm (dyadicCenter_scale_le (v i) (u i) hi.symm) h₁
  subst s
  congr
  funext j
  have hj := congrFun h j
  change (2 * (u j : ℚ) + 1) / (2 : ℚ) ^ (r + 2) =
    (2 * (v j : ℚ) + 1) / (2 : ℚ) ^ (r + 2) at hj
  have heq := (div_left_inj' (pow_ne_zero (r + 2) (by norm_num : (2 : ℚ) ≠ 0))).mp hj
  exact_mod_cast (show (u j : ℚ) = (v j : ℚ) by linarith)

/-- A positive-scale dyadic cell is Borel. -/
theorem measurableSet_dyadicCenterCell (n : ℕ) (j : DyadicCenterIndex n) :
    MeasurableSet (dyadicCenterCell n j) := by
  let f (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :=
    ⌊x i * (2 : ℝ) ^ (j.1 + 1)⌋
  have hfloor : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable' (f := (Int.floor : ℝ → ℤ)) fun (x : ℤ) => by
      simpa only [Int.preimage_floor_singleton] using
        (measurableSet_Ico (a := (x : ℝ)) (b := (x : ℝ) + 1))
  have hf : Measurable f := Measurable.of_eval fun i ↦
    hfloor.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.mul_const _)
  simpa only [dyadicCenterCell, Set.preimage, Set.mem_singleton_iff, funext_iff] using
    hf (measurableSet_singleton j.2)

private theorem restrict_le_caratheodory {X : Type*} [MeasurableSpace X]
    (μ : OuterMeasure X) (E : Set X) (hμ : ‹MeasurableSpace X› ≤ μ.caratheodory) :
    ‹MeasurableSpace X› ≤ (OuterMeasure.restrict E μ).caratheodory := by
  intro s hs
  have h := (OuterMeasure.isCaratheodory_iff μ).1 (hμ s hs)
  apply (OuterMeasure.isCaratheodory_iff _).2
  intro t
  simpa only [OuterMeasure.restrict_apply, Set.inter_comm, Set.inter_assoc, Set.inter_left_comm, Set.sdiff_eq] using h (t ∩ E)

/-- Normalized Stull mass at a positive-scale dyadic center. -/
noncomputable def dyadicCenterMass (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (j : DyadicCenterIndex n) : ℝ≥0∞ :=
  (μ (dyadicCenterCell n j ∩ E) / μ E) * ((j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 2

private theorem centerMass_row (n r : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) :
    (∑' z : Fin n → ℤ, dyadicCenterMass n μ E (r, z)) =
      ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 2 := by
  have hμ' : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) ≤
      μ.caratheodory := by simpa only [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))] using hμ
  let M := (OuterMeasure.restrict E μ).toMeasure (restrict_le_caratheodory μ E hμ')
  let S (z : Fin n → ℤ) := dyadicCenterCell n (r, z)
  have hS (z : Fin n → ℤ) : M (S z) = μ (S z ∩ E) :=
    (toMeasure_apply _ _ (measurableSet_dyadicCenterCell n _)).trans
      (OuterMeasure.restrict_apply E (S z) μ)
  have hU : (⋃ z, S z) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    exact mem_iUnion.mpr ⟨fun i ↦ ⌊x i * (2 : ℝ) ^ (r + 1)⌋, fun _ ↦ rfl⟩
  have hD : Pairwise (fun a b ↦ Disjoint (S a) (S b)) := by
    intro a b hab
    exact disjoint_left.mpr fun x ha hb ↦ hab (funext fun i ↦ (ha i).symm.trans (hb i))
  have htotal : (∑' z, μ (S z ∩ E)) = μ E := by
    simp_rw [← hS]
    rw [← measure_iUnion hD (fun z ↦ measurableSet_dyadicCenterCell n (r,z)), hU]
    simpa only [OuterMeasure.restrict_apply, Set.univ_inter] using
      (toMeasure_apply (OuterMeasure.restrict E μ)
        (restrict_le_caratheodory μ E hμ') MeasurableSet.univ)
  simp only [dyadicCenterMass, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]
  rw [show (∑' i, μ (dyadicCenterCell n (r, i) ∩ E)) = μ E from htotal,
    ENNReal.inv_mul_cancel hne hfin, one_mul]

private theorem scaleWeight_finite :
    (∑' r : ℕ, ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 2) < ⊤ := by
  let f (r : ℕ) : ℝ≥0 := ((r + 1 : ℕ) : ℝ≥0)⁻¹ ^ 2
  have hs : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
    have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
    have h' := (summable_nat_add_iff 1).2 h
    simpa only [inv_pow] using h'
  have h' : Summable f := by
    rw [← NNReal.summable_coe]
    simpa only [f, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using hs
  rw [lt_top_iff_ne_top]
  have hh := ENNReal.tsum_coe_ne_top_iff_summable.mpr h'
  convert hh using 2
  funext r
  symm
  change (((((r + 1 : ℕ) : ℝ≥0)⁻¹ ^ 2 : ℝ≥0)) : ℝ≥0∞) =
    ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 2
  rw [ENNReal.coe_pow, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]

/-- For arbitrary E of finite positive outer measure, the dyadic mass has
finite total mass and its strict rational lower cut is enumerable in one oracle.
The Carathéodory hypothesis on μ is the Borel-measurability part of metricity. -/
theorem dyadicCenterMass_finite_and_relative_lsc (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) :
    (∑' j, dyadicCenterMass n μ E j) < ⊤ ∧
      ∃ A : Set ℕ, IsLowerSemicomputableIn A
        (fun j ↦ (dyadicCenterMass n μ E j).toReal) := by
  constructor
  · rw [ENNReal.tsum_prod']
    simp_rw [centerMass_row n _ μ E hμ hne hfin]
    exact scaleWeight_finite
  · let R : DyadicCenterIndex n × ℚ → Prop :=
      fun w ↦ (w.2 : ℝ) < (dyadicCenterMass n μ E w.1).toReal
    obtain ⟨A, hA⟩ := exists_oracle_isREIn R
    exact ⟨A, hA A (TuringReducible.refl _)⟩

/-- Stull's mass on rational vectors, supported on positive-scale dyadic centers. -/
noncomputable def dyadicCenterSemimeasure (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (q : Fin n → ℚ) : ℝ≥0∞ :=
  Function.extend (dyadicCenterCoordinates n) (dyadicCenterMass n μ E) 0 q

/-- At a dyadic center, the rational-vector mass has exactly the prescribed
cell weight; distinct cells have distinct indices in positive dimension. -/
theorem dyadicCenterSemimeasure_center (n : ℕ) (hn : 0 < n)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (j : DyadicCenterIndex n) :
    dyadicCenterSemimeasure n μ E (dyadicCenterCoordinates n j) =
      dyadicCenterMass n μ E j :=
  (dyadicCenterCoordinates_injective n hn).extend_apply _ _ _

/-- Outside the dyadic-center code family the mass is zero. -/
theorem dyadicCenterSemimeasure_off_centers (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (q : Fin n → ℚ)
    (hq : q ∉ Set.range (dyadicCenterCoordinates n)) :
    dyadicCenterSemimeasure n μ E q = 0 :=
  Function.extend_apply' _ _ _ hq

/-- Stull, Proposition 9 (positive scales and full dyadic lattice).
The rational-vector mass is bounded by one at each output, has finite total
mass, and is lower semicomputable relative to a single oracle. -/
theorem dyadicCenterSemimeasure_finite_and_relative_lsc (n : ℕ) (hn : 0 < n)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) :
    (∀ q, dyadicCenterSemimeasure n μ E q ≤ 1) ∧
    (∑' q, dyadicCenterSemimeasure n μ E q) < ⊤ ∧
      ∃ A : Set ℕ, IsLowerSemicomputableIn A
        (fun q ↦ (dyadicCenterSemimeasure n μ E q).toReal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ Set.range (dyadicCenterCoordinates n)
    · obtain ⟨j, rfl⟩ := hq
      rw [dyadicCenterSemimeasure_center n hn]
      unfold dyadicCenterMass
      have hcell : μ (dyadicCenterCell n j ∩ E) ≤ μ E :=
        measure_mono Set.inter_subset_right
      have hratio : μ (dyadicCenterCell n j ∩ E) / μ E ≤ 1 := by
        calc
          _ ≤ μ E / μ E := ENNReal.div_le_div_right hcell _
          _ = 1 := ENNReal.div_self hne hfin
      have hscale : (((j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2 ≤ 1 := by
        have hr : (1 : ℝ≥0∞) ≤ ((j.1 + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos j.1
        exact pow_le_one₀ (by positivity) (by simpa only [inv_one] using ENNReal.inv_le_inv.mpr hr)
      simpa only [mul_one] using mul_le_mul' hratio hscale
    · rw [dyadicCenterSemimeasure_off_centers n μ E q hq]
      exact zero_le
  · unfold dyadicCenterSemimeasure
    rw [tsum_extend_zero (dyadicCenterCoordinates_injective n hn)]
    exact (dyadicCenterMass_finite_and_relative_lsc n μ E hμ hne hfin).1
  · let R : (Fin n → ℚ) × ℚ → Prop :=
      fun w ↦ (w.2 : ℝ) < (dyadicCenterSemimeasure n μ E w.1).toReal
    obtain ⟨A, hA⟩ := exists_oracle_isREIn R
    exact ⟨A, hA A (TuringReducible.refl _)⟩

end Kolmogorov.PointToSet
