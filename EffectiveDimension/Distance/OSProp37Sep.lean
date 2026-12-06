/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Rescale

/-!
# Orponen–Shmerkin, Proposition 3.7: separating the supports

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 3.7 (text l. 866–884). Points of
`PlanePoint × PlanePoint` are pairs `(x, z)` with `x = (a₂, b₂)`, `z = (a₁, b₁)`; the measure is
`Ω = (μ₂ × ν₂) × (μ₁ × ν₁)`. If `Ω(E) ≥ m` and `μ₁` is `(s, M)`-Frostman with `M(2ℓ)^s ≤ m/2`, then the pairs
with `|a₁ − a₂| < 2ℓ` carry at most `m/2`, and a pigeonhole over the intervals `I_j = [−3 + jℓ, −3 + (j+1)ℓ)`
gives `j` with `Ω(E ∩ {a₁ ∈ I_j, |a₁ − a₂| ≥ 2ℓ}) ≥ mℓ/16`. On that set `a₂ ∉ 3I_j`. Restricting `μ₁` to `I_j`
and `μ₂` to the complement of `3I_j`, and normalising, gives `os37_separate`.

This replaces the paper's Cauchy–Schwarz over `I` by the cruder bound `Ω(|a₁ − a₂| < 2ℓ) ≤ sup_x μ₁(B(x, 2ℓ))`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

theorem measurable_ofLp_zero : Measurable fun z : PlanePoint => z.ofLp 0 := by fun_prop

theorem measurable_ofLp_one : Measurable fun z : PlanePoint => z.ofLp 1 := by fun_prop

theorem preimage_pt2_fst (A : Set ℝ) :
    (fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' {z | z.ofLp 0 ∈ A} = A ×ˢ univ := by
  ext p; simp

theorem prodPlane_fst_mem (μ ν : Measure ℝ) [IsProbabilityMeasure ν] [SFinite μ] {A : Set ℝ}
    (hA : MeasurableSet A) : prodPlane μ ν {z | z.ofLp 0 ∈ A} = μ A := by
  have hm : MeasurableSet {z : PlanePoint | z.ofLp 0 ∈ A} := measurable_ofLp_zero hA
  rw [prodPlane_apply μ ν hm, preimage_pt2_fst, Measure.prod_prod, measure_univ,
    mul_one]

theorem prodPlane_smul (c : ℝ≥0∞) (μ ν : Measure ℝ) [SFinite ν] :
    prodPlane (c • μ) ν = c • prodPlane μ ν := by
  unfold prodPlane
  rw [Measure.prod_smul_left, Measure.map_smul _ measurable_pt2.aemeasurable]

theorem prodPlane_restrict (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] {A : Set ℝ} (hA : MeasurableSet A) :
    prodPlane (μ.restrict A) ν = (prodPlane μ ν).restrict {z | z.ofLp 0 ∈ A} := by
  have hm : MeasurableSet {z : PlanePoint | z.ofLp 0 ∈ A} := measurable_ofLp_zero hA
  unfold prodPlane
  rw [Measure.restrict_map measurable_pt2 hm, preimage_pt2_fst,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- The normalised restriction `μ|_A / μ(A)`. -/
noncomputable def normRestrict (μ : Measure ℝ) (A : Set ℝ) : Measure ℝ := (μ A)⁻¹ • μ.restrict A

theorem isProbabilityMeasure_normRestrict (μ : Measure ℝ) [IsFiniteMeasure μ] {A : Set ℝ}
    (hA : μ A ≠ 0) : IsProbabilityMeasure (normRestrict μ A) := by
  constructor
  rw [normRestrict, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hA (measure_ne_top _ _)

theorem normRestrict_ball_le {μ : Measure ℝ} {A : Set ℝ} {s M m : ℝ} (hm : 0 < m)
    (hA : ENNReal.ofReal m ≤ μ A) (hμ : ∀ x r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (M * r ^ s))
    (x r : ℝ) (hr : 0 < r) : normRestrict μ A (ball x r) ≤ ENNReal.ofReal (M / m * r ^ s) := by
  rw [normRestrict, Measure.smul_apply, smul_eq_mul]
  calc (μ A)⁻¹ * μ.restrict A (ball x r) ≤ (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (M * r ^ s) := by
        gcongr
        exact (Measure.restrict_le_self _).trans (hμ x r hr)
    _ = ENNReal.ofReal (M / m * r ^ s) := by
        rw [← ENNReal.ofReal_inv_of_pos hm]
        rcases le_or_gt 0 (M * r ^ s) with h | h
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        · rw [ENNReal.ofReal_of_nonpos h.le, mul_zero, ENNReal.ofReal_of_nonpos]
          have : M / m * r ^ s = (M * r ^ s) / m := by ring
          rw [this]; exact div_nonpos_of_nonpos_of_nonneg h.le hm.le

theorem normRestrict_compl_null (μ : Measure ℝ) {A B : Set ℝ} (hAB : A ⊆ B) (hB : MeasurableSet B) :
    normRestrict μ A Bᶜ = 0 := by
  rw [normRestrict, Measure.smul_apply, Measure.restrict_apply hB.compl, smul_eq_mul]
  rw [inter_comm, ← sdiff_eq, sdiff_eq_empty.2 hAB, measure_empty, mul_zero]

/-- **Separation** (OS, proof of Proposition 3.7, the pigeonhole over `I`). -/
theorem os37_separate {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {s M ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hm : 0 < m) (hμ₁I : μ₁ (Icc (-3) 3)ᶜ = 0) (hμ₂I : μ₂ (Icc (-3) 3)ᶜ = 0)
    (hμ₁ : ∀ x r : ℝ, 0 < r → μ₁ (ball x r) ≤ ENNReal.ofReal (M * r ^ s)) (hsmall : M * (2 * ℓ) ^ s ≤ m / 2)
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E)
    (hEm : ENNReal.ofReal m ≤ ((prodPlane μ₂ ν₂).prod (prodPlane μ₁ ν₁)) E) :
    ∃ I K : Set ℝ, MeasurableSet I ∧ MeasurableSet K ∧ I ⊆ Icc (-3) 3 ∧ K ⊆ Icc (-3) 3 ∧
      (∀ a ∈ I, ∀ b ∈ K, ℓ ≤ |a - b|) ∧ ENNReal.ofReal (m * ℓ / 16) ≤ μ₁ I ∧
      ENNReal.ofReal (m * ℓ / 16) ≤ μ₂ K ∧
      ENNReal.ofReal (m * ℓ / 16) ≤
        ((prodPlane (normRestrict μ₂ K) ν₂).prod (prodPlane (normRestrict μ₁ I) ν₁)) E := by
  classical
  set ρ₁ := prodPlane μ₁ ν₁
  set ρ₂ := prodPlane μ₂ ν₂
  set Ω := ρ₂.prod ρ₁
  set J : ℕ := ⌊6 / ℓ⌋₊ + 1
  have hJ : (J : ℝ) ≤ 7 / ℓ := by
    have h1 : (⌊6 / ℓ⌋₊ : ℝ) ≤ 6 / ℓ := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    simp only [J, Nat.cast_add, Nat.cast_one]
    calc (⌊6 / ℓ⌋₊ : ℝ) + 1 ≤ 6 / ℓ + 1 / ℓ := by linarith
      _ = 7 / ℓ := by ring
  set Ico_j : ℕ → Set ℝ := fun j => Ico (-3 + j * ℓ) (-3 + (j + 1) * ℓ)
  set Ioo_j : ℕ → Set ℝ := fun j => Ioo (-3 + ((j : ℝ) - 1) * ℓ) (-3 + (j + 2) * ℓ)
  set D : Set (PlanePoint × PlanePoint) := {p | 2 * ℓ ≤ |p.2.ofLp 0 - p.1.ofLp 0|}
  have hf2 : Measurable fun p : PlanePoint × PlanePoint => p.2.ofLp 0 := measurable_ofLp_zero.comp measurable_snd
  have hf1 : Measurable fun p : PlanePoint × PlanePoint => p.1.ofLp 0 := measurable_ofLp_zero.comp measurable_fst
  have hD : MeasurableSet D := measurableSet_le measurable_const (hf2.sub hf1).abs
  set Z : ℕ → Set (PlanePoint × PlanePoint) := fun j => {p | p.2.ofLp 0 ∈ Ico_j j}
  have hZ : ∀ j, MeasurableSet (Z j) := fun j => hf2 measurableSet_Ico
  set N2 : Set (PlanePoint × PlanePoint) := {p | p.2.ofLp 0 ∈ (Icc (-3 : ℝ) 3)ᶜ}
  set N1 : Set (PlanePoint × PlanePoint) := {p | p.1.ofLp 0 ∈ (Icc (-3 : ℝ) 3)ᶜ}
  have hN2 : Ω N2 = 0 := by
    have : N2 = univ ×ˢ {z : PlanePoint | z.ofLp 0 ∈ (Icc (-3 : ℝ) 3)ᶜ} := by ext p; simp [N2]
    rw [this, Measure.prod_prod, prodPlane_fst_mem _ _ measurableSet_Icc.compl, hμ₁I, mul_zero]
  have hN1 : Ω N1 = 0 := by
    have : N1 = {z : PlanePoint | z.ofLp 0 ∈ (Icc (-3 : ℝ) 3)ᶜ} ×ˢ univ := by ext p; simp [N1]
    rw [this, Measure.prod_prod, prodPlane_fst_mem _ _ measurableSet_Icc.compl, hμ₂I, zero_mul]
  -- the near pairs
  have h1 : Ω Dᶜ ≤ ENNReal.ofReal (M * (2 * ℓ) ^ s) := by
    rw [Measure.prod_apply hD.compl]
    calc ∫⁻ x, ρ₁ (Prod.mk x ⁻¹' Dᶜ) ∂ρ₂ ≤ ∫⁻ _, ENNReal.ofReal (M * (2 * ℓ) ^ s) ∂ρ₂ := by
          refine lintegral_mono fun x => ?_
          have e : Prod.mk x ⁻¹' Dᶜ = {z : PlanePoint | z.ofLp 0 ∈ ball (x.ofLp 0) (2 * ℓ)} := by
            ext z; simp [D, Real.dist_eq]
          rw [e, prodPlane_fst_mem _ _ measurableSet_ball]
          exact hμ₁ _ _ (by positivity)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have h4 : ENNReal.ofReal (m / 2) ≤ Ω (E ∩ D) := by
    have hle : Ω E ≤ Ω (E ∩ D) + Ω Dᶜ :=
      (measure_mono fun p hp => by
        by_cases hpD : p ∈ D
        · exact Or.inl ⟨hp, hpD⟩
        · exact Or.inr hpD).trans (measure_union_le _ _)
    have h' : ENNReal.ofReal (m / 2) + ENNReal.ofReal (m / 2) ≤ Ω (E ∩ D) + ENNReal.ofReal (m / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact hEm.trans (hle.trans (by gcongr; exact h1.trans (ENNReal.ofReal_le_ofReal hsmall)))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h'
  have h5 : Ω (E ∩ D) ≤ ∑ j ∈ Finset.range J, Ω (E ∩ D ∩ Z j) := by
    have hsub : E ∩ D ⊆ (⋃ j ∈ Finset.range J, E ∩ D ∩ Z j) ∪ N2 := by
      intro p hp
      by_cases hz : p.2.ofLp 0 ∈ Icc (-3 : ℝ) 3
      · left
        set y := (p.2.ofLp 0 + 3) / ℓ
        have hy0 : 0 ≤ y := div_nonneg (by linarith [hz.1]) hℓ.le
        refine mem_iUnion₂.2 ⟨⌊y⌋₊, ?_, hp, ?_⟩
        · rw [Finset.mem_range]
          have : ⌊y⌋₊ ≤ ⌊6 / ℓ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hz.2]) hℓ.le)
          omega
        · have hf1 := Nat.floor_le hy0
          have hf2 := Nat.lt_floor_add_one y
          have e1 : (⌊y⌋₊ : ℝ) * ℓ ≤ p.2.ofLp 0 + 3 := by
            have := mul_le_mul_of_nonneg_right hf1 hℓ.le
            rwa [div_mul_cancel₀ _ hℓ.ne'] at this
          have e2 : p.2.ofLp 0 + 3 < ((⌊y⌋₊ : ℝ) + 1) * ℓ := by
            have := mul_lt_mul_of_pos_right hf2 hℓ
            rwa [div_mul_cancel₀ _ hℓ.ne'] at this
          exact ⟨by linarith, by linarith⟩
      · exact Or.inr hz
    calc Ω (E ∩ D) ≤ Ω ((⋃ j ∈ Finset.range J, E ∩ D ∩ Z j) ∪ N2) := measure_mono hsub
      _ ≤ Ω (⋃ j ∈ Finset.range J, E ∩ D ∩ Z j) + Ω N2 := measure_union_le _ _
      _ ≤ _ := by rw [hN2, add_zero]; exact measure_biUnion_finset_le _ _
  obtain ⟨j, hjJ, hj⟩ : ∃ j ∈ Finset.range J, ENNReal.ofReal (m * ℓ / 16) ≤ Ω (E ∩ D ∩ Z j) := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ j ∈ Finset.range J, Ω (E ∩ D ∩ Z j) ≤ ∑ _j ∈ Finset.range J, ENNReal.ofReal (m * ℓ / 16) :=
      Finset.sum_le_sum fun j hj => (hcon j hj).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
    have hlt : (J : ℝ) * (m * ℓ / 16) < m / 2 := by
      calc (J : ℝ) * (m * ℓ / 16) ≤ 7 / ℓ * (m * ℓ / 16) := by gcongr
        _ = 7 * m / 16 := by field_simp
        _ < m / 2 := by linarith
    have := h4.trans (h5.trans hsum)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
  set I := Ico_j j ∩ Icc (-3 : ℝ) 3
  set K := (Ioo_j j)ᶜ ∩ Icc (-3 : ℝ) 3
  have hI : MeasurableSet I := measurableSet_Ico.inter measurableSet_Icc
  have hK : MeasurableSet K := measurableSet_Ioo.compl.inter measurableSet_Icc
  -- the good pairs over `I_j` are far from `3 I_j`
  have hsubK : E ∩ D ∩ Z j ⊆ {p | p.1.ofLp 0 ∈ (Ioo_j j)ᶜ} := by
    rintro p ⟨⟨-, hpD⟩, hpZ⟩ hp1
    simp only [D, mem_ofPred_eq] at hpD
    simp only [Z, Ico_j, mem_ofPred_eq, mem_Ico] at hpZ
    simp only [Ioo_j, mem_Ioo] at hp1
    rw [le_abs] at hpD
    rcases hpD with h | h <;> nlinarith
  have hsub2 : E ∩ D ∩ Z j ⊆ (E ∩ ({x : PlanePoint | x.ofLp 0 ∈ K} ×ˢ {z : PlanePoint | z.ofLp 0 ∈ I})) ∪
      (N1 ∪ N2) := by
    intro p hp
    by_cases h1 : p.1.ofLp 0 ∈ Icc (-3 : ℝ) 3
    · by_cases h2 : p.2.ofLp 0 ∈ Icc (-3 : ℝ) 3
      · exact Or.inl ⟨hp.1.1, ⟨hsubK hp, h1⟩, ⟨hp.2, h2⟩⟩
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  have hmass : Ω (E ∩ D ∩ Z j) ≤ Ω (E ∩ ({x : PlanePoint | x.ofLp 0 ∈ K} ×ˢ {z : PlanePoint | z.ofLp 0 ∈ I})) :=
    calc Ω (E ∩ D ∩ Z j) ≤ Ω (E ∩ ({x : PlanePoint | x.ofLp 0 ∈ K} ×ˢ {z : PlanePoint | z.ofLp 0 ∈ I}) ∪
          (N1 ∪ N2)) := measure_mono hsub2
      _ ≤ _ := by
          refine (measure_union_le _ _).trans ?_
          rw [measure_union_null hN1 hN2, add_zero]
  have hrect : Ω ({x : PlanePoint | x.ofLp 0 ∈ K} ×ˢ {z : PlanePoint | z.ofLp 0 ∈ I}) = μ₂ K * μ₁ I := by
    rw [Measure.prod_prod, prodPlane_fst_mem _ _ hK, prodPlane_fst_mem _ _ hI]
  have hμI : ENNReal.ofReal (m * ℓ / 16) ≤ μ₁ I := by
    refine hj.trans (hmass.trans ((measure_mono inter_subset_right).trans ?_))
    rw [hrect]
    exact mul_le_of_le_one_left' prob_le_one
  have hμK : ENNReal.ofReal (m * ℓ / 16) ≤ μ₂ K := by
    refine hj.trans (hmass.trans ((measure_mono inter_subset_right).trans ?_))
    rw [hrect]
    exact mul_le_of_le_one_right' prob_le_one
  refine ⟨I, K, hI, hK, inter_subset_right, inter_subset_right, ?_, hμI, hμK, ?_⟩
  · rintro a ⟨⟨ha1, ha2⟩, -⟩ b ⟨hb, -⟩
    simp only [Ioo_j, mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hb
    rw [le_abs]
    rcases hb with hb | hb
    · left; nlinarith
    · right; nlinarith
  · -- unfold the normalisations
    have e : (prodPlane (normRestrict μ₂ K) ν₂).prod (prodPlane (normRestrict μ₁ I) ν₁) =
        ((μ₂ K)⁻¹ * (μ₁ I)⁻¹) • Ω.restrict
          ({x : PlanePoint | x.ofLp 0 ∈ K} ×ˢ {z : PlanePoint | z.ofLp 0 ∈ I}) := by
      rw [normRestrict, normRestrict, prodPlane_smul, prodPlane_smul, prodPlane_restrict _ _ hK,
        prodPlane_restrict _ _ hI, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
        smul_smul]
    rw [e, Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul]
    have h1 : 1 ≤ (μ₂ K)⁻¹ * (μ₁ I)⁻¹ :=
      one_le_mul_of_one_le_of_one_le (ENNReal.one_le_inv.2 prob_le_one) (ENNReal.one_le_inv.2 prob_le_one)
    exact (hj.trans hmass).trans (le_mul_of_one_le_left zero_le h1)

end Kolmogorov.PointToSet
