/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWChartGroups

/-! # Measure tools for the Orponen–Shmerkin–Wang bootstrap (Lemma 2.8)

Generic steps of the proof of OSW, arXiv:2209.00348v1, Lemma 2.8, kept separate from the geometry:

* `sum_measure_inter_le_of_overlap`: bounded overlap of finitely many sets on `S` bounds the sum of their masses
  on `S` by the overlap times `ν S`;
* `exists_slab_split`: a set whose slabs `{k w ≤ f < (k+1) w}` all carry less than a quarter of its mass has two
  pieces, each with at least a quarter of the mass, whose `f`-values are `w` apart (the dispersed case);
* `exists_level_ge`: countable pigeonhole over dyadic levels;
* `exists_finite_piece`: finite pigeonhole;
* `exists_section_ge`: Fubini for a probability measure in the second factor;
* `label_unitCell`, `cell_subset_ball`: dyadic cells of `[0,1)²`;
* `exists_cells_of_outer`: a set of positive outer `μ`-measure meets the cells of a `(δ, s, C')`-set when `μ` has the
  cell bound `μ(Q) ≤ C' 2^{-ms}` (OSW use the discrete Frostman lemma [9, Prop. A.1]; here a pigeonhole on the cell
  masses). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

section overlap

variable {α ι : Type*} [MeasurableSpace α]

open Classical in
/-- Bounded overlap on `S`: `Σᵢ ν(Aᵢ ∩ S) ≤ M ν(S)` when every point of `S` lies in at most `M` of the `Aᵢ`. -/
theorem sum_measure_inter_le_of_overlap (ν : Measure α) (I : Finset ι) (A : ι → Set α)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) {S : Set α} (hS : MeasurableSet S) (M : ℕ)
    (hover : ∀ y ∈ S, (I.filter fun i => y ∈ A i).card ≤ M) :
    ∑ i ∈ I, ν (A i ∩ S) ≤ (M : ℝ≥0∞) * ν S := by
  classical
  have hsum : ∑ i ∈ I, ν (A i ∩ S) = ∫⁻ y, ∑ i ∈ I, (A i ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) y ∂ν := by
    rw [lintegral_finsetSum]
    · exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one ((hA i hi).inter hS)).symm
    · exact fun i hi => measurable_const.indicator ((hA i hi).inter hS)
  rw [hsum, ← lintegral_indicator_const hS]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    have : ∑ i ∈ I, (A i ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) y = ((I.filter fun i => y ∈ A i).card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : y ∈ A i
      · rw [indicator_of_mem (show y ∈ A i ∩ S from ⟨h, hy⟩)]; simp [h]
      · rw [indicator_of_notMem (fun h' => h h'.1)]; simp [h]
    rw [this]; exact Nat.cast_le.2 (hover y hy)
  · rw [indicator_of_notMem hy]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hy h.2) _)

end overlap

section slab

variable {α : Type*} [MeasurableSpace α]

/-- **Slab split.** If `S` lives in `{0 ≤ f < 1}` and every slab `{k w ≤ f < (k+1) w}` of `S` carries less than a
quarter of `ν S`, then `S` has two measurable pieces with at least a quarter of `ν S` each and `f`-values at least
`w` apart. -/
theorem exists_slab_split (ν : Measure α) [IsFiniteMeasure ν] {S : Set α} (hS : MeasurableSet S) {f : α → ℝ}
    (hf : Measurable f) {w : ℝ} (hw : 0 < w) (hf0 : ∀ y ∈ S, 0 ≤ f y) (hf1 : ∀ y ∈ S, f y < 1)
    (hslab : ∀ k : ℕ, 4 * ν.real (S ∩ f ⁻¹' Ico (k * w) ((k + 1) * w)) < ν.real S) :
    ∃ S₁ S₂ : Set α, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ S₁ ⊆ S ∧ S₂ ⊆ S ∧
      ν.real S ≤ 4 * ν.real S₁ ∧ ν.real S ≤ 4 * ν.real S₂ ∧ ∀ y₁ ∈ S₁, ∀ y₂ ∈ S₂, w ≤ f y₂ - f y₁ := by
  classical
  let F : ℕ → ℝ := fun k => ν.real (S ∩ f ⁻¹' Iio (k * w))
  have hFm : ∀ k : ℕ, MeasurableSet (S ∩ f ⁻¹' Iio (k * w)) := fun k => hS.inter (hf measurableSet_Iio)
  have hF0 : F 0 = 0 := by
    simp only [F, Nat.cast_zero, zero_mul]
    have : S ∩ f ⁻¹' Iio 0 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and,
        not_lt]; exact hf0 y
    rw [this, measureReal_empty]
  have hpos : 0 < ν.real S := by
    exact lt_of_le_of_lt (mul_nonneg (by norm_num) measureReal_nonneg) (hslab 0)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / w)
  have hFK : F K = ν.real S := by
    have : S ∩ f ⁻¹' Iio (K * w) = S := by
      refine inter_eq_left.2 fun y hy => ?_
      have h1 : 1 ≤ (K : ℝ) * w := by rw [div_lt_iff₀ hw] at hK; linarith
      exact lt_of_lt_of_le (hf1 y hy) h1
    simp only [F, this]
  have hex : ∃ k, ν.real S ≤ 4 * F k := ⟨K, by rw [hFK]; linarith⟩
  set k₀ := Nat.find hex with hk₀
  have hk₀s : ν.real S ≤ 4 * F k₀ := Nat.find_spec hex
  have hk₀0 : k₀ ≠ 0 := by
    intro h; rw [h, hF0] at hk₀s; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀0
  have hFj : 4 * F j < ν.real S := by
    have := Nat.find_min hex (show j < k₀ by omega); push Not at this; exact this
  -- slab decomposition
  have hsplit : ∀ k : ℕ, F (k + 1) = F k + ν.real (S ∩ f ⁻¹' Ico (k * w) ((k + 1) * w)) := by
    intro k
    simp only [F]
    have e : S ∩ f ⁻¹' Iio (((k + 1 : ℕ) : ℝ) * w) =
        (S ∩ f ⁻¹' Iio (k * w)) ∪ (S ∩ f ⁻¹' Ico (k * w) ((k + 1) * w)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ico, mem_union, Nat.cast_succ]
      constructor
      · rintro ⟨hy, h⟩
        by_cases h' : f y < k * w
        · exact Or.inl ⟨hy, h'⟩
        · exact Or.inr ⟨hy, not_lt.1 h', h⟩
      · rintro (⟨hy, h⟩ | ⟨hy, -, h⟩)
        · exact ⟨hy, h.trans_le (by nlinarith)⟩
        · exact ⟨hy, h⟩
    rw [e, measureReal_union _ (hS.inter (hf measurableSet_Ico))]
    rw [Set.disjoint_left]
    rintro y ⟨-, h1⟩ ⟨-, h2, -⟩
    exact absurd h2 (not_le.2 h1)
  set S₁ := S ∩ f ⁻¹' Iio (k₀ * w)
  set S₂ := S ∩ f ⁻¹' Ici ((k₀ + 1) * w)
  have hS₂m : MeasurableSet S₂ := hS.inter (hf measurableSet_Ici)
  refine ⟨S₁, S₂, hFm k₀, hS₂m, inter_subset_left, inter_subset_left, hk₀s, ?_, ?_⟩
  · have hcompl : ν.real S = F (k₀ + 1) + ν.real S₂ := by
      have e : S = (S ∩ f ⁻¹' Iio (((k₀ + 1 : ℕ) : ℝ) * w)) ∪ S₂ := by
        ext y; simp only [S₂, mem_inter_iff, mem_preimage, mem_Iio, mem_Ici, mem_union, Nat.cast_succ]
        constructor
        · intro hy
          by_cases h : f y < (k₀ + 1) * w
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, not_lt.1 h⟩
        · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
      conv_lhs => rw [e]
      rw [measureReal_union _ hS₂m]
      rw [Set.disjoint_left]
      rintro y ⟨-, h1⟩ ⟨-, h2⟩
      simp only [mem_preimage, mem_Iio, Nat.cast_succ] at h1
      simp only [mem_preimage, mem_Ici] at h2
      linarith
    have h1 := hsplit k₀
    have h2 := hsplit j
    rw [show j + 1 = k₀ from hj.symm] at h2
    have h3 := hslab k₀
    have h4 := hslab j
    linarith
  · intro y₁ hy₁ y₂ hy₂
    have h1 : f y₁ < k₀ * w := hy₁.2
    have h2 : (k₀ + 1) * w ≤ f y₂ := hy₂.2
    linarith

end slab

section pigeon

variable {α : Type*} [MeasurableSpace α]

/-- **Countable pigeonhole over levels.** If `μ(A) ≥ ε`, `A ⊆ ⋃_{n ≥ n₀} Hₙ` and `Σ_{n≥n₀} aₙ < ε`, then some
`n ≥ n₀` has `μ(Hₙ) ≥ aₙ`. -/
theorem exists_level_ge (μ : Measure α) {A : Set α} (H : ℕ → Set α) {n₀ : ℕ} {ε : ℝ≥0∞}
    (hA : ε ≤ μ A) (hsub : A ⊆ ⋃ n, ⋃ (_ : n₀ ≤ n), H n) (a : ℕ → ℝ≥0∞)
    (ha : ∑' n, (if n₀ ≤ n then a n else 0) < ε) : ∃ n, n₀ ≤ n ∧ a n ≤ μ (H n) := by
  by_contra hcon
  push Not at hcon
  have h1 : μ A ≤ ∑' n, (if n₀ ≤ n then a n else 0) := by
    calc μ A ≤ μ (⋃ n, ⋃ (_ : n₀ ≤ n), H n) := measure_mono hsub
      _ ≤ ∑' n, μ (⋃ (_ : n₀ ≤ n), H n) := measure_iUnion_le _
      _ ≤ ∑' n, (if n₀ ≤ n then a n else 0) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          by_cases h : n₀ ≤ n
          · simp only [h, ↓reduceIte]
            exact (measure_mono (iUnion_subset fun _ => subset_rfl)).trans (hcon n h).le
          · simp only [h, ↓reduceIte]
            simp
  exact absurd (hA.trans h1) (not_le.2 ha)

/-- **Finite pigeonhole.** If `A ⊆ ⋃_{j < J} Rⱼ` with `J ≥ 1`, some `j < J` has `μ(A) ≤ J μ(A ∩ Rⱼ)`. -/
theorem exists_finite_piece (μ : Measure α) {A : Set α} {J : ℕ} (hJ : 0 < J) (R : ℕ → Set α)
    (hsub : A ⊆ ⋃ j ∈ Finset.range J, R j) : ∃ j < J, μ A ≤ J * μ (A ∩ R j) := by
  by_contra hcon
  push Not at hcon
  have h1 : μ A ≤ ∑ j ∈ Finset.range J, μ (A ∩ R j) := by
    calc μ A ≤ μ (⋃ j ∈ Finset.range J, A ∩ R j) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hsub hx)
          exact mem_iUnion₂.2 ⟨j, hj, hx, hxj⟩
      _ ≤ _ := measure_biUnion_finset_le _ _
  have h2 : ∑ j ∈ Finset.range J, μ (A ∩ R j) < ∑ _j ∈ Finset.range J, μ A / J := by
    refine ENNReal.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hJ⟩ fun j hj => ?_
    have := hcon j (Finset.mem_range.1 hj)
    rw [ENNReal.lt_div_iff_mul_lt (by simp [hJ.ne']) (by simp), mul_comm]; exact this
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.mul_div_cancel (by simp [hJ.ne']) (by simp)] at h2
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

/-- **Fubini.** For a probability measure `ν` and measurable `E`, some `y` has `μ(E^y) ≥ (μ × ν)(E)`. -/
theorem exists_section_ge {β : Type*} [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] {E : Set (α × β)} (hE : MeasurableSet E) :
    ∃ y, μ.prod ν E ≤ μ ((fun x => (x, y)) ⁻¹' E) := by
  have hint : ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' E) ∂ν ≠ ∞ := by
    rw [← Measure.prod_apply_symm hE]; exact measure_ne_top _ _
  obtain ⟨y, hy⟩ := exists_lintegral_le hint
  exact ⟨y, by rw [Measure.prod_apply_symm hE]; exact hy⟩

end pigeon


section cells

/-- The level-`n` cell of a point of `[0,1)²` is a cell of `[0,1)²`. -/
theorem label_unitCell (n : ℕ) {z : PlanePoint} (hz : z ∈ oswUnitSq) : OSUnitCell n (FrostmanDyadic.label n z) := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  have hδ := FrostmanDyadic.side_pos n
  have hN : FrostmanDyadic.side n * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have key : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 ≤ ⌊u / FrostmanDyadic.side n⌋ ∧
      ⌊u / FrostmanDyadic.side n⌋ < (2 : ℤ) ^ n := by
    intro u hu0 hu1
    have e : u / FrostmanDyadic.side n = u * 2 ^ n := by
      rw [div_eq_iff hδ.ne', mul_assoc, mul_comm ((2 : ℝ) ^ n), hN, mul_one]
    refine ⟨Int.floor_nonneg.2 (div_nonneg hu0 hδ.le), Int.floor_lt.2 ?_⟩
    rw [e]; push_cast
    have : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  exact ⟨(key _ h0 h1).1, (key _ h0 h1).2, (key _ h2 h3).1, (key _ h2 h3).2⟩

/-- A dyadic cell lies in the ball of radius `3·2⁻ⁿ` about any of its points. -/
theorem cell_subset_ball {n : ℕ} {a : FrostmanDyadic.Index} {z : PlanePoint} (hz : z ∈ FrostmanDyadic.cell n a) :
    FrostmanDyadic.cell n a ⊆ Metric.ball z (3 * FrostmanDyadic.side n) := by
  intro y hy
  have h := Metric.edist_le_ediam_of_mem hy hz
  have h2 := h.trans (FrostmanDyadic.ediam_cell_le n a)
  rw [Metric.mem_ball, ← ENNReal.ofReal_lt_ofReal_iff (by have := FrostmanDyadic.side_pos n; positivity),
    ← edist_dist]
  exact h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by have := FrostmanDyadic.side_pos n; positivity)).2
    (by have := FrostmanDyadic.side_pos n; linarith))

/-- The ball Frostman bound gives the cell bound `μ(Q) ≤ 3ˢ C 2^{-ms}`. -/
theorem measure_cell_le {μ : Measure PlanePoint} {s C : ℝ}
    (hμ : ∀ z r, 0 < r → μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ s)) (m : ℕ) (Q : FrostmanDyadic.Index) :
    μ (FrostmanDyadic.cell m Q) ≤ ENNReal.ofReal (3 ^ s * C * FrostmanDyadic.side m ^ s) := by
  rcases (FrostmanDyadic.cell m Q).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, measure_empty]; exact zero_le
  have hδ := FrostmanDyadic.side_pos m
  refine (measure_mono (cell_subset_ball hz)).trans ((hμ z _ (by positivity)).trans (le_of_eq ?_))
  rw [Real.mul_rpow (by norm_num) hδ.le]; ring_nf

open Classical in
/-- **Point cells from outer measure.** If `μ` has the cell bound `μ(Q) ≤ C' 2^{-ms}` (`m ≤ n`) and `Z ⊆ [0,1)²` has
outer measure at least `a`, then the level-`n` cells meeting `Z` contain a `(2⁻ⁿ, s, 4C'J/a)`-set, where
`2·4ⁿ ≤ a 2^J`. -/
theorem exists_cells_of_outer (μ : Measure PlanePoint) [IsProbabilityMeasure μ] {n J : ℕ} {s C' a : ℝ}
    (hs : 0 ≤ s) (hC' : 0 ≤ C') (ha : 0 < a) (hJ : 2 * 4 ^ n ≤ a * 2 ^ J)
    (hcell : ∀ m ≤ n, ∀ Q, μ (FrostmanDyadic.cell m Q) ≤ ENNReal.ofReal (C' * FrostmanDyadic.side m ^ s))
    {Z : Set PlanePoint} (hZ : Z ⊆ oswUnitSq) (hZa : ENNReal.ofReal a ≤ μ Z) :
    ∃ P : Finset (ℤ × ℤ), (∀ p ∈ P, OSUnitCell n p ∧ (FrostmanDyadic.cell n p ∩ Z).Nonempty) ∧
      IsDyadicNonconcentrated n s (4 * C' * J / a) P := by
  classical
  set U : Finset (ℤ × ℤ) := (Finset.Ico 0 ((2 : ℤ) ^ n)) ×ˢ (Finset.Ico 0 ((2 : ℤ) ^ n)) with hUdef
  set U' := U.filter fun p => (FrostmanDyadic.cell n p ∩ Z).Nonempty with hU'def
  let mass : ℤ × ℤ → ℝ := fun p => μ.real (FrostmanDyadic.cell n p)
  have hm0 : ∀ p, 0 ≤ mass p := fun p => measureReal_nonneg
  have hm1 : ∀ p, mass p ≤ 1 := fun p => measureReal_le_one
  have haZ : a ≤ μ.real Z := by
    rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hZa
  have ha1 : a ≤ 1 := haZ.trans measureReal_le_one
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, pow_zero, mul_one] at hJ
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      linarith
    · exact h
  -- the cells meeting `Z` carry its mass
  have hcover : a ≤ ∑ p ∈ U', mass p := by
    refine haZ.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
    intro z hz
    refine mem_iUnion₂.2 ⟨FrostmanDyadic.label n z, ?_, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := label_unitCell n (hZ hz)
    rw [hU'def, Finset.mem_filter, hUdef, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, z, rfl, hz⟩
  -- the class of a cell
  have hex : ∀ p, ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < mass p ∨ J ≤ j := fun p => ⟨J, Or.inr le_rfl⟩
  let cl : ℤ × ℤ → ℕ := fun p => Nat.find (hex p)
  have hcl_le : ∀ p, cl p ≤ J := fun p => Nat.find_min' (hex p) (Or.inr le_rfl)
  have hcl_upper : ∀ p, mass p ≤ (1 / 2 : ℝ) ^ cl p := by
    intro p
    rcases Nat.eq_zero_or_pos (cl p) with h | h
    · rw [h, pow_zero]; exact hm1 p
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have := Nat.find_min (hex p) (show j < cl p by omega)
      push Not at this
      rw [hj]; exact this.1
  have hcl_lower : ∀ p, cl p < J → (1 / 2 : ℝ) ^ (cl p + 1) < mass p := by
    intro p hp
    rcases Nat.find_spec (hex p) with h | h
    · exact h
    · exact absurd h (not_le.2 hp)
  -- the small cells
  have hsmall : ∑ p ∈ U'.filter (fun p => cl p = J), mass p ≤ a / 2 := by
    calc _ ≤ ∑ _p ∈ U'.filter (fun p => cl p = J), (1 / 2 : ℝ) ^ J :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2 ▸ hcl_upper p
      _ ≤ (4 : ℝ) ^ n * (1 / 2) ^ J := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((U'.filter (fun p => cl p = J)).card : ℝ) ≤ 4 ^ n := by
            have h1 : (U'.filter (fun p => cl p = J)).card ≤ U.card :=
              (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
            have h2 : U.card = 4 ^ n := by
              rw [hUdef, Finset.card_product, Int.card_Ico, sub_zero]
              have : ((2 : ℤ) ^ n).toNat = 2 ^ n := by
                rw [show ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
              rw [this, ← mul_pow]; norm_num
            have := Nat.cast_le (α := ℝ) |>.2 (h2 ▸ h1)
            push_cast at this; exact this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ a / 2 := by
          have h2J : (0 : ℝ) < 2 ^ J := by positivity
          rw [one_div_pow, mul_one_div, div_le_iff₀ h2J]
          linarith
  -- fibres
  have hfib : ∑ p ∈ U', mass p = ∑ j ∈ Finset.range (J + 1), ∑ p ∈ U'.filter (fun p => cl p = j), mass p :=
    (Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hcl_le p))) _).symm
  rw [Finset.sum_range_succ] at hfib
  have hbig : a / 2 ≤ ∑ j ∈ Finset.range J, ∑ p ∈ U'.filter (fun p => cl p = j), mass p := by linarith
  obtain ⟨j, hjJ, hjmass⟩ : ∃ j ∈ Finset.range J,
      a / (2 * J) ≤ ∑ p ∈ U'.filter (fun p => cl p = j), mass p := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hJ0.ne') hcon
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
    have e : (J : ℝ) * (a / (2 * J)) = a / 2 := by field_simp
    linarith
  have hjJ' : j < J := Finset.mem_range.1 hjJ
  set P := U'.filter (fun p => cl p = j) with hPdef
  have hPU : ∀ p ∈ P, p ∈ U' := fun p hp => (Finset.mem_filter.1 hp).1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hPpos : 0 < ∑ p ∈ P, mass p := lt_of_lt_of_le (by positivity) hjmass
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hPpos; exact lt_irrefl _ hPpos
  have hPcard : a / (2 * J) ≤ P.card * (1 / 2 : ℝ) ^ j := by
    refine hjmass.trans ?_
    calc ∑ p ∈ P, mass p ≤ ∑ _p ∈ P, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2 ▸ hcl_upper p
      _ = P.card * (1 / 2 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨P, fun p hp => ?_, hPne, hs, by positivity, fun m hm Q => ?_⟩
  · obtain ⟨hpU, hpZ⟩ := Finset.mem_filter.1 (hPU p hp)
    rw [hUdef, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hpU
    exact ⟨⟨hpU.1.1, hpU.1.2, hpU.2.1, hpU.2.2⟩, hpZ⟩
  -- descendants
  set D := dyadicDescendants m n P Q
  have hDsum : ∑ p ∈ D, mass p ≤ C' * FrostmanDyadic.side m ^ s := by
    have hdisj : PairwiseDisjoint (↑D : Set (ℤ × ℤ)) (FrostmanDyadic.cell n) :=
      fun p _ q _ hpq => dyadicPointCell_disjoint n hpq
    rw [← measureReal_biUnion_finset hdisj (fun p _ => FrostmanDyadic.measurableSet_cell n p)]
    have hsub : (⋃ p ∈ D, FrostmanDyadic.cell n p) ⊆ FrostmanDyadic.cell m Q := by
      refine iUnion₂_subset fun p hp => ?_
      have h := dyadicPointCell_subset_ancestor m n hm p
      rw [(Finset.mem_filter.1 hp).2] at h
      exact h
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by have := FrostmanDyadic.side_pos m; positivity) (hcell m hm Q)
  have hDlow : (D.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ ∑ p ∈ D, mass p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP : p ∈ P := (Finset.mem_filter.1 hp).1
    have hcl : cl p = j := (Finset.mem_filter.1 hpP).2
    have := hcl_lower p (hcl ▸ hjJ')
    rw [hcl] at this; exact this.le
  have h2j : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
  have hsm := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s
  -- `|D| ≤ 2^{j+1} C' δ_m^s` and `2^j ≤ 2J|P|/a`
  have e1 : (D.card : ℝ) ≤ C' * FrostmanDyadic.side m ^ s * 2 ^ (j + 1) := by
    have := hDlow.trans hDsum
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at this
    exact this
  have e2 : (2 : ℝ) ^ j ≤ 2 * J * P.card / a := by
    rw [one_div_pow, mul_one_div] at hPcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hPcard
    rw [le_div_iff₀ ha]
    linarith
  calc (D.card : ℝ) ≤ C' * FrostmanDyadic.side m ^ s * 2 ^ (j + 1) := e1
    _ = 2 * (C' * FrostmanDyadic.side m ^ s) * 2 ^ j := by ring
    _ ≤ 2 * (C' * FrostmanDyadic.side m ^ s) * (2 * J * P.card / a) := by gcongr
    _ = 4 * C' * J / a * FrostmanDyadic.side m ^ s * P.card := by ring

end cells

end Kolmogorov.PointToSet
