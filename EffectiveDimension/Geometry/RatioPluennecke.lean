/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RatioChain

/-!
# Upper bound for sums of dilates by sum–product elements

Repaired tail of O'Regan–Shmerkin–Wang (arXiv:2511.21656), Proposition 4.1. Let
`K ⊆ [λ₀, 1]`, `s > 0`, and suppose `|A + swA| ≤ γ|A|` for every `w ∈ K`. Fix `w* ∈ K`. Every
`y ∈ K^P` is `w*^P π` with `π` a product of ratios `w/w*`, and `|A ± πA| ≤ α|A|` with `α` depending
only on `γ/(sλ₀)` and `P` (`RatioChain`). Writing each `x ∈ M·K^P − M·K^P` as a signed sum of such
products, Plünnecke–Ruzsa with base `A` bounds `|x₁A + ⋯ + x_mA|` by a constant times `|A|`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- The ratio constant `L = 288 γ² / (s λ₀)`. -/
noncomputable def ratioConst (γ s lam : ℝ) : ℝ := 288 * γ ^ 2 / (s * lam)

/-- The expansion constant for `A ± πA`, `π` a product of `P` ratios. -/
noncomputable def dilConst (γ s lam : ℝ) (P : ℕ) : ℝ :=
  (1 + 82944 * ratioConst γ s lam ^ 2) * (288 * ratioConst γ s lam) ^ P * ratioConst γ s lam

theorem vol_nonneg (U : Set ℝ) : 0 ≤ vol U := ENNReal.toReal_nonneg

theorem isCompact_fintype_sum {ι : Type*} [Fintype ι] {Y : ι → Set ℝ} (hY : ∀ i, IsCompact (Y i)) :
    IsCompact (∑ i, Y i) := by
  classical
  have : ∀ s : Finset ι, IsCompact (∑ i ∈ s, Y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hY a).add ih
  exact this _

variable {ℓ : ℝ} {A : Set ℝ}

/-- Plünnecke–Ruzsa for Lebesgue measure over any finite index type. -/
theorem vol_sum_fintype_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hne : A.Nonempty) (hth : IsThick ℓ A)
    {ι : Type*} [Fintype ι] (Y : ι → Set ℝ) (hY : ∀ i, IsCompact (Y i)) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i, vol (A + Y i) ≤ α * vol A) :
    vol (∑ i, Y i) ≤ 6 * (Fintype.card ι + 1) * (12 * Fintype.card ι * α) ^ Fintype.card ι *
      vol A := by
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp Y]
  exact volume_sum_le hℓ hA hne hth (fun k => Y (e.symm k)) (fun k => hY _) hα (fun k => h _)

theorem ratioConst_nonneg {γ s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) : 0 ≤ ratioConst γ s lam := by
  unfold ratioConst; have := mul_pos hs hlam; positivity

section Ratios

variable (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (hne : A.Nonempty)
  {K : Set ℝ} {lam s γ ws : ℝ} (hlam : 0 < lam) (hK : K ⊆ Icc lam 1) (hws : ws ∈ K) (hs : 0 < s)
  (hγ : ∀ w ∈ K, vol (A + (s * w) • A) ≤ γ * vol A)
include hℓ hA hth hne hlam hK hws hs hγ

theorem vol_sub_ratio_le {w : ℝ} (hw : w ∈ K) :
    vol (A - (w / ws) • A) ≤ ratioConst γ s lam * vol A := by
  have hA0 := vol_pos_of_thick hℓ hA hth hne
  have hws0 : lam ≤ ws := (hK hws).1
  have hx : 0 < s * ws := mul_pos hs (hlam.trans_le hws0)
  have h := vol_ratio_le hℓ hA hth (x' := s * w) hx
  rw [mul_div_mul_left w ws hs.ne'] at h
  set V := vol (A - (w / ws) • A)
  set a := vol A
  have hV : 0 ≤ V := vol_nonneg _
  have h1 := hγ ws hws
  have h2 := hγ w hw
  have h3 : 288 * (vol (A + (s * ws) • A) * vol (A + (s * w) • A)) ≤ 288 * ((γ * a) * (γ * a)) := by
    gcongr
    all_goals exact (vol_nonneg _).trans h1
  have h4 : V * (s * ws) ≤ 288 * γ ^ 2 * a := by
    have : (V * (s * ws)) * a ≤ (288 * γ ^ 2 * a) * a := by nlinarith
    exact le_of_mul_le_mul_right this hA0
  have h5 : V * (s * lam) ≤ 288 * γ ^ 2 * a :=
    (mul_le_mul_of_nonneg_left (by gcongr) hV).trans h4
  rw [ratioConst, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hs hlam)]
  linarith

/-- `|A ± πA| ≤ α|A|` for `π` a product of `P` ratios `w/w*`, `w ∈ K`. -/
theorem vol_add_sub_prod_le {P : ℕ} (g : Fin P → ℝ) (hg : ∀ k, g k ∈ K) :
    vol (A - (∏ k, g k / ws) • A) ≤ dilConst γ s lam P * vol A ∧
      vol (A + (∏ k, g k / ws) • A) ≤ dilConst γ s lam P * vol A := by
  have hA0 := vol_pos_of_thick hℓ hA hth hne
  have hL := ratioConst_nonneg (γ := γ) hs hlam
  set L := ratioConst γ s lam
  set a := vol A
  have hws0 : 0 < ws := hlam.trans_le (hK hws).1
  have h0 : vol (A - A) ≤ L * a := by
    have := vol_sub_ratio_le hℓ hA hth hne hlam hK hws hs hγ hws
    rwa [div_self hws0.ne', one_smul] at this
  set π := ∏ k, g k / ws
  have hm : vol (A - π • A) ≤ (288 * L) ^ P * L * a :=
    vol_sub_prod_le hℓ hA hth hne h0 (fun k => g k / ws)
      (fun k => div_pos (hlam.trans_le (hK (hg k)).1) hws0)
      (fun k => vol_sub_ratio_le hℓ hA hth hne hlam hK hws hs hγ (hg k))
  have hα0 : 0 ≤ (288 * L) ^ P * L := by positivity
  have hAA : vol (A + A) ≤ 288 * L ^ 2 * a := by
    have h1 := vol_add_self_le hℓ hA hth
    have h2 : vol (A - A) ^ 2 ≤ (L * a) ^ 2 := pow_le_pow_left₀ (vol_nonneg _) h0 2
    have : vol (A + A) * a ≤ (288 * L ^ 2 * a) * a := by nlinarith
    exact le_of_mul_le_mul_right this hA0
  have hp : vol (A + π • A) ≤ 82944 * L ^ 2 * ((288 * L) ^ P * L) * a := by
    have h1 := vol_add_dil_le hℓ hA hth π
    have h2 : 288 * (vol (A + A) * vol (A - π • A)) ≤
        288 * ((288 * L ^ 2 * a) * ((288 * L) ^ P * L * a)) := by
      gcongr
    have : vol (A + π • A) * a ≤ (82944 * L ^ 2 * ((288 * L) ^ P * L) * a) * a := by nlinarith
    exact le_of_mul_le_mul_right this hA0
  have hD : dilConst γ s lam P = (1 + 82944 * L ^ 2) * ((288 * L) ^ P * L) := by
    simp only [dilConst, L]; ring
  have hX : 0 ≤ 82944 * L ^ 2 * ((288 * L) ^ P * L) * a := by positivity
  have hY : 0 ≤ (288 * L) ^ P * L * a := by positivity
  rw [hD]
  constructor
  · nlinarith
  · nlinarith

end Ratios

/-- Representation of an element of `M·K^P − M·K^P`. -/
theorem exists_repr_of_mem_sdiff {K : Set ℝ} {M P : ℕ} {x : ℝ} (hx : x ∈ M • K ^ P - M • K ^ P) :
    ∃ F : Fin 2 → Fin M → Fin P → ℝ, (∀ b a k, F b a k ∈ K) ∧
      x = ∑ a, ∏ k, F 0 a k - ∑ a, ∏ k, F 1 a k := by
  obtain ⟨u, hu, u', hu', rfl⟩ := hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_nsmul_iff_sum.1 hu
  obtain ⟨f', hf', rfl⟩ := Set.mem_nsmul_iff_sum.1 hu'
  choose g hg hgp using fun a => Set.mem_pow_iff_prod.1 (hf a)
  choose g' hg' hgp' using fun a => Set.mem_pow_iff_prod.1 (hf' a)
  refine ⟨![g, g'], ?_, ?_⟩
  · intro b a k
    fin_cases b
    · exact hg a k
    · exact hg' a k
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hgp, hgp']

/-- The signs `+1, −1`. -/
def sgn2 : Fin 2 → ℝ := ![1, -1]

variable {ℓ : ℝ} {A : Set ℝ}

/-- **Sums of dilates.** Under `|A + swA| ≤ γ|A|` for all `w ∈ K ⊆ [λ₀, 1]`, every choice of
`x₁, …, x_m ∈ M·K^P − M·K^P` has `|x₁A + ⋯ + x_mA| ≤ 6(k+1)(12kα)^k |A|`, `k = 2mM`,
`α = dilConst γ s λ₀ P`. -/
theorem vol_sum_dil_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (hne : A.Nonempty)
    {K : Set ℝ} {lam s γ : ℝ} (hlam : 0 < lam) (hK : K ⊆ Icc lam 1) (hKne : K.Nonempty)
    (hs : 0 < s) (hγ : ∀ w ∈ K, vol (A + (s * w) • A) ≤ γ * vol A) {m M P : ℕ}
    (x : Fin m → ℝ) (hx : ∀ j, x j ∈ M • K ^ P - M • K ^ P) :
    vol (∑ j, x j • A) ≤ 6 * ((m * (2 * M) : ℕ) + 1) *
      (12 * (m * (2 * M) : ℕ) * dilConst γ s lam P) ^ (m * (2 * M)) * vol A := by
  obtain ⟨ws, hws⟩ := hKne
  have hws0 : 0 < ws := hlam.trans_le (hK hws).1
  have hws1 : ws ≤ 1 := (hK hws).2
  choose F hF hxF using fun j => exists_repr_of_mem_sdiff (hx j)
  let ι := Fin m × Fin 2 × Fin M
  let d : ι → ℝ := fun i => sgn2 i.2.1 * ∏ k, F i.1 i.2.1 i.2.2 k / ws
  let S : Set ℝ := ∑ i : ι, d i • A
  have hScpt : IsCompact S := isCompact_fintype_sum fun i => isCompact_smul_set hA _
  -- the sum of dilates lies in `ws^P • S`
  have hsub : ∑ j, x j • A ⊆ ws ^ P • S := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := (Set.mem_fintype_sum _ _).1 hz
    choose a ha hae using fun j => (Set.mem_smul_set).1 (he j)
    refine (Set.mem_smul_set).2 ⟨∑ i : ι, d i * a i.1, ?_, ?_⟩
    · exact (Set.mem_fintype_sum _ _).2 ⟨fun i => d i * a i.1,
        fun i => Set.smul_mem_smul_set (ha i.1), rfl⟩
    · have hq : ∀ j b c, ∏ k, F j b c k / ws = (∏ k, F j b c k) / ws ^ P := by
        intro j b c
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hwP : ws ^ P ≠ 0 := pow_ne_zero _ hws0.ne'
      rw [← Finset.sum_congr rfl fun j _ => hae j]
      simp only [d, ι, hq, Fintype.sum_prod_type, Fin.sum_univ_two, sgn2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxF j, sub_mul, Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;> field_simp
  have hle : vol (∑ j, x j • A) ≤ vol S := by
    calc vol (∑ j, x j • A) ≤ vol (ws ^ P • S) :=
          ENNReal.toReal_mono ((isCompact_smul_set hScpt _).measure_lt_top.ne) (measure_mono hsub)
      _ = ws ^ P * vol S := by rw [vol_smul, abs_of_pos (pow_pos hws0 P)]
      _ ≤ 1 * vol S := by gcongr; exacts [pow_le_one₀ hws0.le hws1]
      _ = vol S := one_mul _
  have hα : 0 ≤ dilConst γ s lam P := by
    have := ratioConst_nonneg (γ := γ) hs hlam
    unfold dilConst; positivity
  have hY : ∀ i, vol (A + d i • A) ≤ dilConst γ s lam P * vol A := by
    rintro ⟨j, b, c⟩
    obtain ⟨hm, hp⟩ := vol_add_sub_prod_le hℓ hA hth hne hlam hK hws hs hγ (F j b c)
      (fun k => hF j b c k)
    fin_cases b
    · simpa [d, sgn2] using hp
    · have e : sgn2 1 * ∏ k, F j 1 c k / ws = -(∏ k, F j 1 c k / ws) := by simp [sgn2]
      show vol (A + (sgn2 1 * ∏ k, F j 1 c k / ws) • A) ≤ _
      rw [e, neg_smul_set, ← sub_eq_add_neg]
      exact hm
  have hP := vol_sum_fintype_le hℓ hA hne hth (fun i => d i • A)
    (fun i => isCompact_smul_set hA _) hα hY
  have hcard : Fintype.card ι = m * (2 * M) := by simp [ι, Fintype.card_prod]
  rw [hcard] at hP
  exact hle.trans hP

end Kolmogorov.PointToSet
