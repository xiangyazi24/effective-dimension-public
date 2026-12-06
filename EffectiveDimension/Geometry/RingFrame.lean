/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RingLocalize

/-!
# Choosing the rescaling frame in Theorem 1.2

Repaired proof of O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 1.2. Given a
heavy ball `B(x₀, r₀)` (`exists_heavy_ball`) and `|A + xA| ≤ γ|A|` for every `x ∈ K`, choose an
affine frame `T y = σ(y − p)/R` with `r₀ ≤ R ≤ 3r₀` such that `T⁻¹[λ₀, 1]` keeps a quarter of the
mass of the ball, and `|A + σ(y − p)A| ≤ γ'|A|` for `y ∈ K ∩ T⁻¹[λ₀, 1]`.

* If `x₀ ≤ 2r₀`: `p = 0`, `R = 3r₀`, and `σ(y − p) = y ∈ K` directly.
* If `x₀ > 2r₀`: `p = x₀`, `R = r₀`, `σ` picks the heavier half of the ball, and
  `σ(y − x₀)` is `y + (−x₀)` or `x₀ + (−y)`, with `x₀, y > r₀`. Corollary 2.3 and the Ruzsa
  triangle inequality bound `|A − yA|` by `82944 γ³/y |A|`, and Plünnecke over
  `{A, uA, vA}` bounds the shifted dilate.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {ℓ : ℝ} {A : Set ℝ}

/-- `|A + A|` and `|A − yA|` from `|A + yA|`. -/
theorem vol_add_self_and_sub_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A)
    (hne : A.Nonempty) {γ y : ℝ} (hy : 0 < y) (h : vol (A + y • A) ≤ γ * vol A) :
    vol (A + A) ≤ 288 * γ ^ 2 / y * vol A ∧ vol (A - y • A) ≤ 82944 * γ ^ 3 / y * vol A := by
  have ha := vol_pos_of_thick hℓ hA hth hne
  set a := vol A
  have hyA := isCompact_smul_set hA y
  have hAA : vol (A + A) ≤ 288 * γ ^ 2 / y * a := by
    have h1 := volume_add_self_mul_le hℓ hA hyA hth
    have hfin := ((hyA.add hA).measure_lt_top (μ := volume)).ne
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hfin)) h1
    have h3 : vol (A + A) * (y * a) ≤ 288 * vol (y • A + A) ^ 2 := by
      have e : vol (y • A) = y * a := by rw [vol_smul, abs_of_pos hy]
      have e' : (volume (y • A)).toReal = y * a := e
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h2
      rw [e'] at h2; exact h2
    rw [add_comm (y • A)] at h3
    have h4 : vol (A + y • A) ^ 2 ≤ (γ * a) ^ 2 := pow_le_pow_left₀ (vol_nonneg _) h 2
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    have : vol (A + A) * y * a ≤ (288 * γ ^ 2 * a) * a := by nlinarith
    nlinarith [le_of_mul_le_mul_right this ha]
  refine ⟨hAA, ?_⟩
  have hR := vol_ruzsa hℓ hA hA.neg hyA hth.neg
  have e1 : A - -A = A + A := sub_neg_eq_add _ _
  have e2 : -A - y • A = -(A + y • A) := by rw [sub_eq_add_neg, neg_add]
  rw [e1, e2, vol_neg, vol_neg] at hR
  have hp : 288 * (vol (A + A) * vol (A + y • A)) ≤ 288 * ((288 * γ ^ 2 / y * a) * (γ * a)) := by
    gcongr
  have : vol (A - y • A) * a ≤ (82944 * γ ^ 3 / y * a) * a := by
    have e : 288 * ((288 * γ ^ 2 / y * a) * (γ * a)) = (82944 * γ ^ 3 / y * a) * a := by ring
    linarith
  exact le_of_mul_le_mul_right this ha

/-- **Shift.** If `|A + A|`, `|A + uA|`, `|A + vA| ≤ α|A|` then `|A + (u+v)A| ≤ 24(36α)³|A|`. -/
theorem vol_add_shift_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (hne : A.Nonempty)
    {α u v : ℝ} (hα : 0 ≤ α) (h0 : vol (A + A) ≤ α * vol A) (hu : vol (A + u • A) ≤ α * vol A)
    (hv : vol (A + v • A) ≤ α * vol A) :
    vol (A + (u + v) • A) ≤ 24 * (36 * α) ^ 3 * vol A := by
  set Y : Fin 3 → Set ℝ := ![A, u • A, v • A]
  have hY : ∀ i, IsCompact (Y i) := by
    intro i; fin_cases i
    · exact hA
    · exact isCompact_smul_set hA u
    · exact isCompact_smul_set hA v
  have hbound : ∀ i, (volume (A + Y i)).toReal ≤ α * (volume A).toReal := by
    intro i; fin_cases i
    · exact h0
    · exact hu
    · exact hv
  have hP := volume_sum_le hℓ hA hne hth Y hY hα hbound
  have hsub : A + (u + v) • A ⊆ ∑ i, Y i := by
    rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [Fin.sum_univ_three]
    refine ⟨a + u * b, Set.add_mem_add ha (Set.smul_mem_smul_set hb), v * b,
      Set.smul_mem_smul_set hb, ?_⟩
    simp only [smul_eq_mul]; ring
  have hc : IsCompact (∑ i, Y i) := isCompact_fintype_sum hY
  calc vol (A + (u + v) • A) ≤ vol (∑ i, Y i) :=
        ENNReal.toReal_mono hc.measure_lt_top.ne (measure_mono hsub)
    _ ≤ 6 * ((3 : ℕ) + 1) * (12 * (3 : ℕ) * α) ^ 3 * vol A := hP
    _ = 24 * (36 * α) ^ 3 * vol A := by norm_num

/-- The shifted expansion constant. -/
noncomputable def shiftConst (γ r₀ : ℝ) : ℝ := 24 * (36 * (82944 * γ ^ 3 / r₀)) ^ 3

theorem le_shiftConst {γ r₀ : ℝ} (hγ : 1 ≤ γ) (hr₀ : 0 < r₀) (hr₂ : r₀ ≤ 2) :
    γ ≤ 82944 * γ ^ 3 / r₀ ∧ 82944 * γ ^ 3 / r₀ ≤ shiftConst γ r₀ := by
  have h3 : γ ≤ γ ^ 3 := by
    calc γ = γ ^ 1 := (pow_one γ).symm
      _ ≤ γ ^ 3 := pow_le_pow_right₀ hγ (by norm_num)
  have hα : 41472 * γ ^ 3 ≤ 82944 * γ ^ 3 / r₀ := by
    rw [le_div_iff₀ hr₀]; nlinarith [pow_pos (by linarith : (0:ℝ) < γ) 3]
  have hg3 : 1 ≤ γ ^ 3 := one_le_pow₀ hγ
  refine ⟨by linarith, ?_⟩
  set α := 82944 * γ ^ 3 / r₀
  have h1 : 1 ≤ α := by linarith
  unfold shiftConst
  have : α ≤ α ^ 3 := by
    calc α = α ^ 1 := (pow_one α).symm
      _ ≤ α ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  rw [show 24 * (36 * α) ^ 3 = 1119744 * α ^ 3 by ring]
  nlinarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}

/-- **Frame.** -/
theorem exists_frame (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (hne : A.Nonempty)
    (hK01 : K ⊆ Icc 0 1) (hμK : μ Kᶜ = 0) {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hγ : ∀ x ∈ K, vol (A + x • A) ≤ γ * vol A) {x₀ r₀ β lam : ℝ} (hx₀ : x₀ ∈ K) (hr₀ : 0 < r₀)
    (hr₂ : r₀ ≤ 2) (hβ : 0 < β) (hlam : 0 < lam) (hlam3 : lam ≤ 1 / 3)
    (hlamβ : (3 * lam) ^ β ≤ 1 / 8)
    (hmax : ∀ y ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 →
      μ.real (ball y ρ) ≤ 2 * μ.real (ball x₀ r₀) * (ρ / r₀) ^ β) :
    ∃ σ p R : ℝ, (σ = 1 ∨ σ = -1) ∧ r₀ ≤ R ∧ R ≤ 3 * r₀ ∧
      μ.real (ball x₀ r₀) / 4 ≤ μ.real (affMap σ p R ⁻¹' Icc lam 1) ∧
      ∀ y ∈ K, y ∈ affMap σ p R ⁻¹' Icc lam 1 →
        vol (A + (R * affMap σ p R y) • A) ≤ shiftConst γ r₀ * vol A := by
  set m₀ := μ.real (ball x₀ r₀)
  have hm₀ : 0 ≤ m₀ := measureReal_nonneg
  obtain ⟨hγα, hαS⟩ := le_shiftConst hγ1 hr₀ hr₂
  have hKc : μ.real Kᶜ = 0 := by simp [measureReal_def, hμK]
  have hsmall : ∀ y ∈ K, ∀ t : ℝ, 0 < t → t ≤ 3 * lam * r₀ → μ.real (ball y t) ≤ m₀ / 4 := by
    intro y hy t ht htl
    have ht2 : t ≤ 2 := htl.trans (by nlinarith)
    refine (hmax y hy t ht ht2).trans ?_
    have h1 : (t / r₀) ^ β ≤ (3 * lam) ^ β :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hr₀]; linarith) hβ.le
    nlinarith
  rcases le_or_gt x₀ (2 * r₀) with hcase | hcase
  · -- base point `0`, scale `3r₀`
    refine ⟨1, 0, 3 * r₀, Or.inl rfl, by linarith, le_rfl, ?_, ?_⟩
    · set I := affMap 1 0 (3 * r₀) ⁻¹' Icc lam 1
      have hI : ∀ y, y ∈ I ↔ 3 * r₀ * lam ≤ y ∧ y ≤ 3 * r₀ := by
        intro y
        simp only [I, mem_preimage, affMap, mem_Icc, one_mul, sub_zero]
        rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul, mul_comm]
      have hsub : ball x₀ r₀ ⊆ I ∪ (K ∩ Ico 0 (3 * r₀ * lam)) ∪ Kᶜ := by
        intro y hy
        by_cases hyK : y ∈ K
        · have hy0 := (hK01 hyK).1
          rw [mem_ball, Real.dist_eq, abs_lt] at hy
          rcases lt_or_ge y (3 * r₀ * lam) with h | h
          · exact Or.inl (Or.inr ⟨hyK, hy0, h⟩)
          · exact Or.inl (Or.inl ((hI y).2 ⟨h, by linarith⟩))
        · exact Or.inr hyK
      have hsm : μ.real (K ∩ Ico 0 (3 * r₀ * lam)) ≤ m₀ / 4 := by
        rcases (K ∩ Ico 0 (3 * r₀ * lam)).eq_empty_or_nonempty with he | ⟨y', hy'K, hy'0, hy'1⟩
        · rw [he, measureReal_empty]; positivity
        · have hlr : 0 < 3 * r₀ * lam := by positivity
          refine (measureReal_mono (fun z hz => ?_)).trans
            (hsmall y' hy'K (3 * r₀ * lam) hlr (by linarith))
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hz.2.1, hz.2.2]
      have h1 := measureReal_mono (μ := μ) hsub
      have h2 := measureReal_union_le (μ := μ) (I ∪ (K ∩ Ico 0 (3 * r₀ * lam))) Kᶜ
      have h3 := measureReal_union_le (μ := μ) I (K ∩ Ico 0 (3 * r₀ * lam))
      linarith
    · intro y hy _
      have e : 3 * r₀ * affMap 1 0 (3 * r₀) y = y := by
        unfold affMap; rw [sub_zero]; field_simp
      rw [e]
      exact (hγ y hy).trans (by gcongr; linarith)
  · -- base point `x₀`, scale `r₀`, heavier half
    have hx₀r : r₀ < x₀ := by linarith
    have hhalf : m₀ ≤ μ.real (ball x₀ r₀ ∩ Ici x₀) + μ.real (ball x₀ r₀ ∩ Iic x₀) := by
      refine (measureReal_mono (fun y hy => ?_)).trans (measureReal_union_le _ _)
      rcases le_total x₀ y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hgood : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        m₀ / 2 ≤ μ.real (ball x₀ r₀ ∩ {y | 0 ≤ σ * (y - x₀)}) →
        ∃ σ p R : ℝ, (σ = 1 ∨ σ = -1) ∧ r₀ ≤ R ∧ R ≤ 3 * r₀ ∧
          m₀ / 4 ≤ μ.real (affMap σ p R ⁻¹' Icc lam 1) ∧
          ∀ y ∈ K, y ∈ affMap σ p R ⁻¹' Icc lam 1 →
            vol (A + (R * affMap σ p R y) • A) ≤ shiftConst γ r₀ * vol A := by
      intro σ hσ hH
      have hσ1 : |σ| = 1 := abs_sign hσ
      refine ⟨σ, x₀, r₀, hσ, le_rfl, by linarith, ?_, ?_⟩
      · set I := affMap σ x₀ r₀ ⁻¹' Icc lam 1
        have hsub : ball x₀ r₀ ∩ {y | 0 ≤ σ * (y - x₀)} ⊆ I ∪ ball x₀ (3 * lam * r₀) := by
          rintro y ⟨hy, hyσ⟩
          rw [mem_ball, Real.dist_eq] at hy
          have habs : |σ * (y - x₀)| = |y - x₀| := by rw [abs_mul, hσ1, one_mul]
          rcases le_or_gt (lam * r₀) (σ * (y - x₀)) with h | h
          · refine Or.inl ⟨?_, ?_⟩
            · show lam ≤ σ * (y - x₀) / r₀
              rw [le_div_iff₀ hr₀]; linarith
            · show σ * (y - x₀) / r₀ ≤ 1
              rw [div_le_iff₀ hr₀]
              have := le_abs_self (σ * (y - x₀)); rw [habs] at this; linarith
          · refine Or.inr ?_
            rw [mem_ball, Real.dist_eq, ← habs, abs_of_nonneg hyσ]
            nlinarith
        have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
        have h2 := hsmall x₀ hx₀ (3 * lam * r₀) (by positivity) le_rfl
        linarith
      · intro y hyK hyI
        have hyI' : lam ≤ σ * (y - x₀) / r₀ ∧ σ * (y - x₀) / r₀ ≤ 1 := hyI
        have e : r₀ * affMap σ x₀ r₀ y = σ * (y - x₀) := by
          unfold affMap; field_simp
        rw [e]
        have hyx : |y - x₀| ≤ r₀ := by
          have := hyI'.2
          rw [div_le_iff₀ hr₀, one_mul] at this
          have hn : 0 ≤ σ * (y - x₀) :=
            le_trans (by positivity) ((le_div_iff₀ hr₀).1 hyI'.1)
          rw [← one_mul |y - x₀|, ← hσ1, ← abs_mul, abs_of_nonneg hn]; exact this
        have hy0 : r₀ < y := by
          have := neg_abs_le (y - x₀); linarith
        set α := 82944 * γ ^ 3 / r₀
        have hα0 : 0 ≤ α := by positivity
        -- bounds at the points `x₀` and `y`
        have hb : ∀ z ∈ K, r₀ < z → vol (A + A) ≤ α * vol A ∧ vol (A + z • A) ≤ α * vol A ∧
            vol (A + (-z) • A) ≤ α * vol A := by
          intro z hz hzr
          have hz0 : 0 < z := hr₀.trans hzr
          obtain ⟨h1, h2⟩ := vol_add_self_and_sub_le hℓ hA hth hne hz0 (hγ z hz)
          have ha := vol_nonneg A
          refine ⟨h1.trans ?_, (hγ z hz).trans (mul_le_mul_of_nonneg_right hγα ha), ?_⟩
          · refine mul_le_mul_of_nonneg_right ?_ ha
            calc 288 * γ ^ 2 / z ≤ 288 * γ ^ 2 / r₀ := by gcongr
              _ ≤ α := by
                show 288 * γ ^ 2 / r₀ ≤ 82944 * γ ^ 3 / r₀
                apply div_le_div_of_nonneg_right _ hr₀.le
                have : γ ^ 2 ≤ γ ^ 3 := pow_le_pow_right₀ hγ1 (by norm_num)
                nlinarith
          · rw [neg_smul_set, ← sub_eq_add_neg]
            refine h2.trans (mul_le_mul_of_nonneg_right ?_ ha)
            exact div_le_div_of_nonneg_left (by positivity) hr₀ hzr.le
        obtain ⟨hAA, hx₀p, hx₀n⟩ := hb x₀ hx₀ hx₀r
        obtain ⟨-, hyp, hyn⟩ := hb y hyK hy0
        rcases hσ with rfl | rfl
        · have e2 : 1 * (y - x₀) = y + -x₀ := by ring
          rw [e2]
          exact (vol_add_shift_le hℓ hA hth hne hα0 hAA hyp hx₀n).trans le_rfl
        · have e2 : -1 * (y - x₀) = x₀ + -y := by ring
          rw [e2]
          exact (vol_add_shift_le hℓ hA hth hne hα0 hAA hx₀p hyn).trans le_rfl
    by_cases hp : m₀ / 2 ≤ μ.real (ball x₀ r₀ ∩ Ici x₀)
    · refine hgood 1 (Or.inl rfl) (hp.trans (le_of_eq ?_))
      congr 1; ext y; simp
    · refine hgood (-1) (Or.inr rfl) ?_
      have : m₀ / 2 ≤ μ.real (ball x₀ r₀ ∩ Iic x₀) := by linarith
      refine this.trans (le_of_eq ?_)
      congr 1; ext y; simp

end Kolmogorov.PointToSet
