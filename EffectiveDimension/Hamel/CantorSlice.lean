/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.SparseBinaryCovers
import EffectiveDimension.Distance.MetricFrostmanBallBound
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.MonotoneComplexity.BinaryInterval
import KolmogorovMathlib.MonotoneComplexity.CylinderMass
import KolmogorovMathlib.MonotoneComplexity.Omega.NullRealCantor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace Kolmogorov.PointToSet

/-- Free digits selected by floor increments; Lutz–Qi–Yu (2024), Theorem 1. -/
def hamelCantorMask (s : ℝ) : Set ℕ :=
  {i | ⌊s * (i : ℝ)⌋ < ⌊s * ((i + 1 : ℕ) : ℝ)⌋}

/-- The free-digit binary set; Lutz–Qi–Yu (2024), Theorem 1. -/
def hamelCantorSet (s : ℝ) : Set ℝ := binaryImage (hamelCantorMask s)

/-- Containment in the unit interval; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorSet_subset_Icc (s : ℝ) :
    hamelCantorSet s ⊆ Set.Icc (0 : ℝ) 1 := binaryImage_subset_Icc _

/-- The free-digit indicator equals the integer increment; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMask_indicator {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : ℕ) :
    (if i ∈ hamelCantorMask s then (1 : ℤ) else 0) =
      ⌊s * ((i + 1 : ℕ) : ℝ)⌋ - ⌊s * (i : ℝ)⌋ := by
  have hlo : ⌊s * (i : ℝ)⌋ ≤ ⌊s * ((i + 1 : ℕ) : ℝ)⌋ := by
    apply Int.floor_mono
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith only [hs0]
  have hhi : ⌊s * ((i + 1 : ℕ) : ℝ)⌋ ≤ ⌊s * (i : ℝ)⌋ + 1 := by
    calc
      _ ≤ ⌊s * (i : ℝ) + 1⌋ := by
        apply Int.floor_mono
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith only [hs1]
      _ = _ := Int.floor_add_one _
  by_cases hi : i ∈ hamelCantorMask s
  · simp only [ite_eq_left hi]; change ⌊s * (i : ℝ)⌋ < ⌊s * ((i + 1 : ℕ) : ℝ)⌋ at hi; omega
  · simp only [ite_eq_right hi]; change ¬⌊s * (i : ℝ)⌋ < ⌊s * ((i + 1 : ℕ) : ℝ)⌋ at hi; omega

/-- Each integer increment is zero or one; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMask_increment {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : ℕ) :
    ⌊s * ((i + 1 : ℕ) : ℝ)⌋ - ⌊s * (i : ℝ)⌋ = 0 ∨
      ⌊s * ((i + 1 : ℕ) : ℝ)⌋ - ⌊s * (i : ℝ)⌋ = 1 := by
  rw [← hamelCantorMask_indicator hs0 hs1 i]
  split_ifs <;> simp

/-- The floor increments telescope; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorFloor_telescoping (s : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (⌊s * ((i + 1 : ℕ) : ℝ)⌋ - ⌊s * (i : ℝ)⌋)) =
      ⌊s * (n : ℝ)⌋ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; omega

/-- The count as an integer floor; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMask_count_int {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    (((Finset.range n).filter (fun i => i ∈ hamelCantorMask s)).card : ℤ) =
      ⌊s * (n : ℝ)⌋ := by
  rw [Finset.natCast_card_filter]
  simp_rw [hamelCantorMask_indicator hs0 hs1]
  exact hamelCantorFloor_telescoping s n

/-- The count uses the natural part of Int.floor; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMask_count_toNat {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ((Finset.range n).filter (fun i => i ∈ hamelCantorMask s)).card =
      (Int.floor (s * (n : ℝ))).toNat := by
  simpa only [Int.toNat_natCast] using congrArg Int.toNat (hamelCantorMask_count_int hs0 hs1 n)

/-- Exactly the natural floor counts retained digits; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMask_count {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ((Finset.range n).filter (fun i => i ∈ hamelCantorMask s)).card =
      ⌊s * (n : ℝ)⌋₊ := by
  simpa only [Int.floor_toNat] using hamelCantorMask_count_toNat hs0 hs1 n

/-- The exact-count closed level cover; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorSet_level_cover {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∃ N : ℕ, N ≤ 2 ^ ⌊s * (n : ℝ)⌋₊ ∧ ∃ U : Fin N → Set ℝ,
      (∀ j, ∃ a : ℝ, U j = Set.Icc a (a + (2 : ℝ)⁻¹ ^ n)) ∧
      (hamelCantorSet s ⊆ ⋃ j, U j) ∧
      ∀ j, Metric.ediam (U j) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  simpa only [hamelCantorSet, hamelCantorMask_count hs0 hs1 n] using
    binaryImage_level_cover (hamelCantorMask s) n

private def suppressed (s : ℝ) (b : ℕ → Bool) : ℕ → Bool :=
  fun i => if i ∈ hamelCantorMask s then b i else false
private def digitEvent (s : ℝ) (n : ℕ) (b : ℕ → Bool) : Set (ℕ → Bool) :=
  Set.pi (((Finset.range n).filter (fun i => i ∈ hamelCantorMask s)) : Set ℕ)
    (fun i => {b i})

private theorem fairBooleanMeasure_singleton (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false
      ⟨(1 / 2 : NNReal), by norm_num, by norm_num⟩ {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hhalf : ((1 / 2 : NNReal) : ℝ≥0∞) = 2⁻¹ := by
    rw [show ((1 / 2 : NNReal) : ℝ≥0∞) = (1 : ℝ≥0∞) / 2 from
      ENNReal.coe_div (by norm_num), div_eq_mul_inv, one_mul]
  cases b
  · have hcoe : unitInterval.toNNReal
        (unitInterval.symm ⟨(1 / 2 : NNReal), by norm_num, by norm_num⟩) = 1 / 2 := by
      ext; rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) rfl, hcoe, hhalf]
  · have hcoe : unitInterval.toNNReal
        ⟨(1 / 2 : NNReal), by norm_num, by norm_num⟩ = 1 / 2 := rfl
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton _) rfl (by simp), hcoe, hhalf]

/-- Fixing finitely many binary digits gives mass two to the negative number of digits. -/
theorem uniformMeasure_finiteCoordinates (S : Finset ℕ) (b : ℕ → Bool) :
    Kolmogorov.uniformMeasure (Set.pi (S : Set ℕ) (fun i => {b i})) =
      (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  unfold Kolmogorov.uniformMeasure Kolmogorov.bernoulliMeasure
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [fairBooleanMeasure_singleton, Finset.prod_const]

private theorem digitEvent_mass {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (b : ℕ → Bool) :
    Kolmogorov.uniformMeasure (digitEvent s n b) = (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ := by
  rw [digitEvent, uniformMeasure_finiteCoordinates, hamelCantorMask_count hs0 hs1]

/-- The fair product measure pushed through digit suppression; Lutz–Qi–Yu (2024), Theorem 1. -/
def hamelCantorMeasure (s : ℝ) : Measure ℝ :=
  Kolmogorov.uniformMeasure.map (fun b => binaryReal (suppressed s b))

/-- The retained-digit measure is a probability measure: each retained digit is fair, and `s`
controls the retained-digit density, not a digit bias. Lutz–Qi–Yu (2024), Theorem 1. -/
instance hamelCantorMeasure_isProbabilityMeasure (s : ℝ) : IsProbabilityMeasure (hamelCantorMeasure s) := by
  unfold hamelCantorMeasure; infer_instance

/-- The retained-digit measure has total mass one; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMeasure_univ (s : ℝ) : hamelCantorMeasure s Set.univ = 1 := measure_univ

/-- The Cantor set carries total mass one; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMeasure_set (s : ℝ) :
    hamelCantorMeasure s (hamelCantorSet s) = 1 := by
  change
    (Measure.map
      (fun b : ℕ → Bool =>
        binaryReal (fun i => if i ∈ hamelCantorMask s then b i else false))
      Kolmogorov.uniformMeasure) (binaryImage (hamelCantorMask s)) = 1
  rw [Measure.map_apply
    (continuous_binaryReal_suppressed (hamelCantorMask s)).measurable
    (isCompact_binaryImage (hamelCantorMask s)).isClosed.measurableSet]
  have hpre :
      (fun b : ℕ → Bool =>
        binaryReal (fun i => if i ∈ hamelCantorMask s then b i else false)) ⁻¹'
        binaryImage (hamelCantorMask s) = Set.univ := by
    ext b
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact ⟨b, rfl⟩
  rw [hpre]
  exact measure_univ

private theorem uniformMeasure_trueTail (N : ℕ) :
    Kolmogorov.uniformMeasure {b : ℕ → Bool | ∀ i, N ≤ i → b i = true} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  intro k; simp only [ENNReal.coe_one, one_mul]
  calc
    _ ≤ Kolmogorov.uniformMeasure
        (Set.pi (Finset.Ico N (N + k) : Set ℕ) (fun _ => {true})) := by
      apply measure_mono; intro b hb i hi; exact hb i (Finset.mem_Ico.mp hi).1
    _ = _ := by rw [uniformMeasure_finiteCoordinates]; simp

private theorem ae_canonical_suppressed (s : ℝ) :
    ∀ᵐ b ∂Kolmogorov.uniformMeasure, HasCanonicalBinaryExpansion (suppressed s b) := by
  have hcan : ∀ᵐ b ∂Kolmogorov.uniformMeasure, HasCanonicalBinaryExpansion b := by
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ N : ℕ, {b : ℕ → Bool | ∀ i, N ≤ i → b i = true}) ?_
      (measure_iUnion_null uniformMeasure_trueTail)
    intro b hb
    change ¬ (∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ b i = false) at hb
    push Not at hb
    obtain ⟨N, hN⟩ := hb
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    intro i hi; cases hbi : b i
    · exact False.elim (hN i hi hbi)
    · rfl
  filter_upwards [hcan] with b hb
  intro N; obtain ⟨i, hi, hbi⟩ := hb N
  exact ⟨i, hi, by simp [suppressed, hbi]⟩

private theorem digitEvent_prefix {s : ℝ} {n : ℕ} {b c : ℕ → Bool}
    (h : c ∈ digitEvent s n b) :
    binaryPrefix (suppressed s c) n = binaryPrefix (suppressed s b) n := by
  apply List.ext_getElem
  · simp [binaryPrefix]
  · intro i hi hj
    have hin : i < n := by simpa [binaryPrefix] using hi
    by_cases hiM : i ∈ hamelCantorMask s
    · have hb := h i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hiM⟩)
      simp [binaryPrefix, suppressed, hiM, show c i = b i from hb]
    · simp [binaryPrefix, suppressed, hiM]

private theorem hamelCantorMeasure_le_of_common_prefix {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S)
    (hprefix : ∀ u v, HasCanonicalBinaryExpansion (suppressed s u) →
      HasCanonicalBinaryExpansion (suppressed s v) →
      binaryReal (suppressed s u) ∈ S → binaryReal (suppressed s v) ∈ S →
      binaryPrefix (suppressed s u) n = binaryPrefix (suppressed s v) n) :
    hamelCantorMeasure s S ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ := by
  change
    (Measure.map
      (fun b : ℕ → Bool =>
        binaryReal (fun i => if i ∈ hamelCantorMask s then b i else false))
      Kolmogorov.uniformMeasure) S ≤
        (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊
  rw [Measure.map_apply
    (continuous_binaryReal_suppressed (hamelCantorMask s)).measurable hS]
  by_cases hex : ∃ b, HasCanonicalBinaryExpansion (suppressed s b) ∧ binaryReal (suppressed s b) ∈ S
  · obtain ⟨b, hb, hbx⟩ := hex
    calc
      _ ≤ Kolmogorov.uniformMeasure (digitEvent s n b) := by
        apply measure_mono_ae
        filter_upwards [ae_canonical_suppressed s] with u hu
        intro hux i hi
        obtain ⟨hin, hiM⟩ := Finset.mem_filter.mp hi
        have hin' := Finset.mem_range.mp hin
        have he := congrArg (fun l : List Bool => l[i]?) (hprefix u b hu hb hux hbx)
        change u i = b i
        simpa only [binaryPrefix, List.getElem?_map, List.getElem?_range hin',
          Option.map_some, Option.some.injEq, suppressed, ite_eq_left hiM] using he
      _ = _ := digitEvent_mass hs0 hs1 n b
  · calc
      _ ≤ Kolmogorov.uniformMeasure (∅ : Set (ℕ → Bool)) := by
        apply measure_mono_ae
        filter_upwards [ae_canonical_suppressed s] with b hb
        intro hbx; exact False.elim (hex ⟨b, hb, hbx⟩)
      _ ≤ _ := by simp

private theorem hamelCantorMeasure_singleton {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (x : ℝ) :
    hamelCantorMeasure s {x} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  intro k; simp only [ENNReal.coe_one, one_mul]
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / s)
  have hk : k ≤ ⌊s * (n : ℝ)⌋₊ := Nat.le_floor ((div_lt_iff₀' hs0).mp hn).le
  refine (hamelCantorMeasure_le_of_common_prefix hs0.le hs1 n {x}
    (measurableSet_singleton x) ?_).trans (pow_le_pow_right_of_le_one' (by norm_num) hk)
  intro u v hu hv hux hvx
  have he : binaryReal (suppressed s u) = binaryReal (suppressed s v) := hux.trans hvx.symm
  rw [← binaryGridCodeToPrefix_eq_prefix _ hu n, ← binaryGridCodeToPrefix_eq_prefix _ hv n, he]

private def dyadicCell (n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)

private theorem realDyadicFloor_eq_of_mem_cell {x : ℝ} (n : ℕ) (j : ℤ)
    (hx : x ∈ dyadicCell n j) : realDyadicFloor x n = (j : ℚ) / (2 : ℚ) ^ n := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlo : (j : ℝ) ≤ x * (2 : ℝ) ^ n := by
    simpa [inv_pow, mul_assoc, hp.ne'] using mul_le_mul_of_nonneg_right hx.1 hp.le
  have hhi : x * (2 : ℝ) ^ n < (j : ℝ) + 1 := by
    simpa [inv_pow, mul_assoc, hp.ne'] using mul_lt_mul_of_pos_right hx.2 hp
  have hf : ⌊x * (2 : ℝ) ^ n⌋ = j := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  simp only [realDyadicFloor, hf]

private theorem hamelCantorMeasure_dyadic_Ico {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (j : ℤ) :
    hamelCantorMeasure s (dyadicCell n j) ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ := by
  apply hamelCantorMeasure_le_of_common_prefix hs0 hs1 n _ measurableSet_Ico
  intro u v hu hv hux hvx
  have hq : Kolmogorov.bitsValue (binaryPrefix (suppressed s u) n) =
      Kolmogorov.bitsValue (binaryPrefix (suppressed s v) n) := by
    rw [← binaryReal_realDyadicFloor _ hu n, ← binaryReal_realDyadicFloor _ hv n,
      realDyadicFloor_eq_of_mem_cell n j hux, realDyadicFloor_eq_of_mem_cell n j hvx]
  have hc : binaryPrefixToGridCode (binaryPrefix (suppressed s u) n) =
      binaryPrefixToGridCode (binaryPrefix (suppressed s v) n) := by
    unfold binaryPrefixToGridCode; rw [hq]
  have hdu := binaryGridCodeToPrefix_value (binaryPrefix (suppressed s u) n)
  have hdv := binaryGridCodeToPrefix_value (binaryPrefix (suppressed s v) n)
  simp only [binaryPrefix_length] at hdu hdv
  rw [← hdu, ← hdv, hc]

private theorem hamelCantorMeasure_dyadic_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (j : ℤ) :
    hamelCantorMeasure s (Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n)
      (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)) ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ := by
  rcases hs0.eq_or_lt with hzero | hpos
  · subst s
    simpa using (prob_le_one (μ := hamelCantorMeasure 0)
      (s := Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)))
  · have hsub : Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) ⊆
        dyadicCell n j ∪ {((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n} := by
      intro x hx; rcases hx.2.lt_or_eq with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr h
    calc
      _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ + 0 :=
        add_le_add (hamelCantorMeasure_dyadic_Ico hpos.le hs1 n j)
          (hamelCantorMeasure_singleton hpos hs1 _).le
      _ = _ := add_zero _

/-- A real cylinder fixes exactly the retained digits below its level; Lutz–Qi–Yu (2024), Theorem 1. -/
def hamelCantorCylinder (s : ℝ) (n : ℕ) (b : ℕ → Bool) : Set ℝ :=
  (fun c => binaryReal (suppressed s c)) '' digitEvent s n b

/-- Each real cylinder has the exact fair-product mass; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMeasure_cylinder {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (b : ℕ → Bool) :
    hamelCantorMeasure s (hamelCantorCylinder s n b) = (2 : ℝ≥0∞)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ := by
  apply le_antisymm
  · have hsub : hamelCantorCylinder s n b ⊆
        binaryClosedInterval (binaryPrefix (suppressed s b) n) := by
      rintro x ⟨c, hc, rfl⟩
      have hx := Kolmogorov.cantorReal_mem_binaryClosedInterval (suppressed s c) n
      rw [← binaryReal_eq_cantorReal, ← binaryPrefix_eq_cantorPrefix, digitEvent_prefix hc] at hx
      exact hx
    refine (measure_mono hsub).trans ?_
    simpa only [binaryClosedInterval_eq_Icc, binaryPrefix_length,
      Int.cast_natCast, div_eq_mul_inv, inv_pow] using
      hamelCantorMeasure_dyadic_Icc hs0 hs1 n
        ((Kolmogorov.devBitsToNat (binaryPrefix (suppressed s b) n)) : ℤ)
  · rw [← digitEvent_mass hs0 hs1 n b]
    exact Measure.le_map_apply_image (μ := Kolmogorov.uniformMeasure)
      (continuous_binaryReal_suppressed (hamelCantorMask s)).measurable.aemeasurable (digitEvent s n b)

private theorem dyadic_floor_mass_le (s : ℝ) (n : ℕ) :
    (2 : ℝ)⁻¹ ^ ⌊s * (n : ℝ)⌋₊ ≤ 2 * ((2 : ℝ)⁻¹ ^ n) ^ s := by
  have hf : s * (n : ℝ) - 1 ≤ (⌊s * (n : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (s * (n : ℝ))]
  calc
    _ = (2 : ℝ)⁻¹ ^ (⌊s * (n : ℝ)⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ)⁻¹ ^ (s * (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hf
    _ = _ := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), Real.rpow_one,
        mul_comm s (n : ℝ), Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
      ring

private theorem interval_mass_of_dyadic_mass {μ : Measure ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hcell : ∀ n : ℕ, ∀ j : ℤ, μ (Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n)
      (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ⌊s * (n : ℝ)⌋₊))
    {a b : ℝ} (hab : a < b) (hlen : b - a < 1) :
    μ (Set.Icc a b) ≤ ENNReal.ofReal (6 * (b - a) ^ s) := by
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < b - a by linarith) hlen.le
    (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  let j : ℤ := ⌊a / δ⌋
  let U : ℤ → Set ℝ := fun k => Set.Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  let w : ℝ := (2 : ℝ)⁻¹ ^ ⌊s * ((n + 1 : ℕ) : ℝ)⌋₊
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlen' : b - a ≤ 2 * δ := by
    have hp : (2 : ℝ)⁻¹ ^ n = 2 * δ := by dsimp [δ]; rw [pow_succ]; ring
    exact hnhi.trans_eq hp
  have hjlo : (j : ℝ) * δ ≤ a := (le_div_iff₀ hδ).mp (Int.floor_le (a / δ))
  have hjhi : a < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a / δ))
  have hcover : Set.Icc a b ⊆ U j ∪ (U (j + 1) ∪ U (j + 2)) := by
    intro x ⟨hxa, hxb⟩
    by_cases h₁ : x ≤ ((j : ℝ) + 1) * δ
    · exact Or.inl ⟨hjlo.trans hxa, h₁⟩
    · by_cases h₂ : x ≤ ((j : ℝ) + 2) * δ
      · refine Or.inr (Or.inl ?_)
        change (((j + 1 : ℤ) : ℝ) * δ ≤ x ∧ x ≤ ((((j + 1 : ℤ) : ℝ) + 1) * δ))
        push_cast; constructor <;> nlinarith
      · refine Or.inr (Or.inr ?_)
        change (((j + 2 : ℤ) : ℝ) * δ ≤ x ∧ x ≤ ((((j + 2 : ℤ) : ℝ) + 1) * δ))
        push_cast; constructor <;> nlinarith
  have hU (k : ℤ) : μ (U k) ≤ ENNReal.ofReal w := hcell (n + 1) k
  have hwp : w ≤ 2 * δ ^ s := dyadic_floor_mass_le s (n + 1)
  have hδp : δ ^ s ≤ (b - a) ^ s := Real.rpow_le_rpow hδ.le hnlo.le hs
  calc
    _ ≤ μ (U j ∪ (U (j + 1) ∪ U (j + 2))) := measure_mono hcover
    _ ≤ μ (U j) + (μ (U (j + 1)) + μ (U (j + 2))) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal w + (ENNReal.ofReal w + ENNReal.ofReal w) :=
      add_le_add (hU j) (add_le_add (hU (j + 1)) (hU (j + 2)))
    _ = ENNReal.ofReal (3 * w) := by
      rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_add hw (add_nonneg hw hw)]
      congr 1; ring
    _ ≤ ENNReal.ofReal (6 * (b - a) ^ s) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Every closed interval of length below one satisfies the mass bound; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMeasure_Icc {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hab : a ≤ b) (hlen : b - a < 1) :
    hamelCantorMeasure s (Set.Icc a b) ≤ ENNReal.ofReal (6 * (b - a) ^ s) := by
  rcases hs0.eq_or_lt with hzero | hpos
  · subst s
    exact (prob_le_one (μ := hamelCantorMeasure 0) (s := Set.Icc a b)).trans (by norm_num)
  · rcases hab.eq_or_lt with rfl | hab'
    · simpa [Real.zero_rpow hpos.ne'] using (hamelCantorMeasure_singleton hpos hs1 a).le
    · apply interval_mass_of_dyadic_mass hpos.le ?_ hab' hlen
      intro n j
      rw [ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa using hamelCantorMeasure_dyadic_Icc hpos.le hs1 n j

/-- Every subset of a short interval obeys the same mass bound; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem hamelCantorMeasure_interval {s a b : ℝ} {I : Set ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hab : a ≤ b) (hlen : b - a < 1) (hI : I ⊆ Set.Icc a b) :
    hamelCantorMeasure s I ≤ ENNReal.ofReal (6 * (b - a) ^ s) :=
  (measure_mono hI).trans (hamelCantorMeasure_Icc hs0 hs1 hab hlen)

private theorem frostman_of_interval_mass {μ : Measure ℝ} (hμ : μ Set.univ = 1)
    {s : ℝ} (hs : 0 < s)
    (hinterval : ∀ a b : ℝ, a < b → b - a < 1 →
      μ (Set.Icc a b) ≤ ENNReal.ofReal (6 * (b - a) ^ s)) :
    MetricFrostmanBallBound μ ⟨s, hs.le⟩ (6 * (2 : ℝ) ^ s) := by
  refine ⟨hs, by positivity, ?_⟩
  intro x r hr
  change μ (Metric.ball x r) ≤ ENNReal.ofReal ((6 * (2 : ℝ) ^ s) * r ^ s)
  have heq : (6 * (2 : ℝ) ^ s) * r ^ s = 6 * (2 * r) ^ s := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]; ring
  rw [heq]
  by_cases hsmall : 2 * r < 1
  · have he : (x + r) - (x - r) = 2 * r := by ring
    calc
      _ ≤ μ (Set.Icc (x - r) (x + r)) :=
        measure_mono (by rw [Real.ball_eq_Ioo]; exact Set.Ioo_subset_Icc_self)
      _ ≤ ENNReal.ofReal (6 * ((x + r) - (x - r)) ^ s) :=
        hinterval _ _ (by linarith) (by linarith)
      _ = _ := by rw [he]
  · have hp : (1 : ℝ) ≤ (2 * r) ^ s := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hsmall) hs.le
    calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hμ
      _ = ENNReal.ofReal (1 : ℝ) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The mass-distribution lower bound for the free-digit set; Lutz–Qi–Yu (2024), Theorem 1. -/
theorem le_dimH_hamelCantorSet {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal s ≤ dimH (hamelCantorSet s) := by
  rcases hs0.eq_or_lt with hzero | hpos
  · subst s; simp
  · have hF := frostman_of_interval_mass (measure_univ (μ := hamelCantorMeasure s)) hpos
      (fun a b hab hlen => hamelCantorMeasure_Icc hpos.le hs1 hab.le hlen)
    rw [ENNReal.ofReal_eq_coe_nnreal hpos.le]
    apply le_of_not_gt
    intro hdim
    have hz := hF.measure_zero_of_dimH_lt hdim
    rw [hamelCantorMeasure_set] at hz
    exact one_ne_zero hz

end Kolmogorov.PointToSet
