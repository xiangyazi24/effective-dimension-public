/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLemma28

/-! # Orponen–Shmerkin Proposition 3.6: thin tubes from tube bounds

Orponen–Shmerkin, arXiv:2301.10199v5, Proposition 3.6 (text l. 742–766): `(t, δ^{-ε}, 1 − δ^ε)`-thin tubes for
`(μ₁, μ₂)` and `(μ₂, μ₁)`, with `(s, δ^{-ε})`-Frostman measures at distance `≥ δ^ε`, give
`(σ, δ^{-Lε}, 1 − Lδ^ε)`-thin tubes in both orders, for every `σ < s`. The proof iterates OSW Lemma 2.8
(`osw_lemma_28_quant`) `⌈(σ − t)/η⌉` times. Supports are normalised to `[0,1)²` (`OSWPairSetting`).

* `OSWPairSetting.symm`;
* `os_prop_36_poly`: the iteration with a general constant `C`: `(σ, B (CK/ε)^L, 1 − 5^k ε)`;
* `os_prop_36`: the δ-form. The proof gives `δ₀` depending on `ε` as well;
* `oswThin_one_of_tube_bound`: tube bounds `ν(T) ≤ K r^t` for every `r > 0` give `(t, K, 1)`-thin tubes. The source
  assumes the bound only for `r ∈ [δ, 1]`, which does not give thin tubes. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- Tube bounds at every scale give `(t, K, 1)`-thin tubes (with `G` everything). -/
theorem oswThin_one_of_tube_bound {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t K : ℝ} (hν : ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν (pinLineTube x e r) ≤ ENNReal.ofReal (K * r ^ t)) : OSWThin μ ν t K 1 := by
  refine ⟨univ, MeasurableSet.univ, by rw [measure_univ, ENNReal.ofReal_one], fun x e he r hr => ?_⟩
  exact (measure_mono inter_subset_left).trans (hν x e he r hr)

/-- **OS Proposition 3.6, polynomial form.** For `0 < t`, `0 < σ < s ≤ 1` there are `k`, `B ≥ 1`, `L ≥ 0` such that
`(t, K, 1 − ε)`-thin tubes in both orders, with `5^k ε ≤ 1/10`, give `(σ, B (CK/ε)^L, 1 − 5^k ε)`-thin tubes in both
orders. -/
theorem os_prop_36_poly {t s σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (hσs : σ < s) (hs1 : s ≤ 1) :
    ∃ k : ℕ, ∃ B L : ℝ, 1 ≤ B ∧ 0 ≤ L ∧ ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν] (X Y : Set PlanePoint) (C K ε : ℝ), OSWPairSetting μ ν X Y s C → 1 ≤ K →
      0 < ε → 5 ^ k * ε ≤ 1 / 10 → OSWThin μ ν t K (1 - ε) → OSWThin ν μ t K (1 - ε) →
      OSWThin μ ν σ (B * (C * K / ε) ^ L) (1 - 5 ^ k * ε) ∧
        OSWThin ν μ σ (B * (C * K / ε) ^ L) (1 - 5 ^ k * ε) := by
  obtain ⟨η, hη, A, B, hA, hB, hL28⟩ := osw_lemma_28_quant (lt_min ht hσ) (min_le_right t σ) hσs hs1
  have hP : ∀ j : ℕ, ∃ Bj Lj : ℝ, 1 ≤ Bj ∧ 0 ≤ Lj ∧ ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν] (X Y : Set PlanePoint) (C K ε : ℝ), OSWPairSetting μ ν X Y s C → 1 ≤ K →
      0 < ε → 5 ^ j * ε ≤ 1 / 10 → OSWThin μ ν t K (1 - ε) → OSWThin ν μ t K (1 - ε) →
      OSWThin μ ν (min (t + j * η) σ) (Bj * (C * K / ε) ^ Lj) (1 - 5 ^ j * ε) ∧
        OSWThin ν μ (min (t + j * η) σ) (Bj * (C * K / ε) ^ Lj) (1 - 5 ^ j * ε) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, 1, le_rfl, zero_le_one, ?_⟩
      intro μ ν _ _ X Y C K ε hS hK hε hε10 h₁ h₂
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul, Real.rpow_one] at hε10 ⊢
      have hKX : K ≤ C * K / ε := by
        rw [le_div_iff₀ hε]; have := hS.one_le_C; nlinarith
      have he0 : 0 ≤ min t σ := le_min ht.le hσ.le
      exact ⟨(h₁.mono_t hK he0 (min_le_left _ _)).mono_K hKX, (h₂.mono_t hK he0 (min_le_left _ _)).mono_K hKX⟩
    | succ j ih =>
      obtain ⟨Bj, Lj, hBj, hLj, hj⟩ := ih
      have hBA : 1 ≤ Bj ^ A := Real.one_le_rpow hBj hA
      refine ⟨B * Bj ^ A, A * (Lj + 1), one_le_mul_of_one_le_of_one_le hB hBA, by positivity, ?_⟩
      intro μ ν _ _ X Y C K ε hS hK hε hε10 h₁ h₂
      have h5 : (5 : ℝ) ^ j * ε ≤ 5 ^ (j + 1) * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) hε.le
      have hε10' : (5 : ℝ) ^ j * ε ≤ 1 / 10 := h5.trans hε10
      obtain ⟨g₁, g₂⟩ := hj μ ν X Y C K ε hS hK hε hε10' h₁ h₂
      have hC := hS.one_le_C
      have hε1 : ε ≤ 1 := by
        have : ε ≤ 5 ^ j * ε := le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
        linarith
      set X₀ := C * K / ε with hX₀def
      have hCX : C / ε ≤ X₀ := by
        rw [hX₀def]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hK) hε.le
      have hX₀ : 1 ≤ X₀ := by
        rw [hX₀def, le_div_iff₀ hε]; nlinarith
      set e := min (t + j * η) σ with hedef
      have he0 : min t σ ≤ e := min_le_min (by have : (0 : ℝ) ≤ j * η := by positivity
                                               linarith) le_rfl
      have he1 : e ≤ σ := min_le_right _ _
      set K' := Bj * X₀ ^ Lj with hK'def
      have hXL : 1 ≤ X₀ ^ Lj := Real.one_le_rpow hX₀ hLj
      have hK' : 1 ≤ K' := one_le_mul_of_one_le_of_one_le hBj hXL
      have hε' : 0 < (5 : ℝ) ^ j * ε := by positivity
      have o₁ := hL28 e he0 he1 μ ν X Y C K' (5 ^ j * ε) hS hK' hε' hε10' g₁ g₂
      have o₂ := hL28 e he0 he1 ν μ Y X C K' (5 ^ j * ε) hS.symm hK' hε' hε10' g₂ g₁
      -- the constant
      have hbase : C * K' / (5 ^ j * ε) ≤ Bj * X₀ ^ (Lj + 1) := by
        have h1 : C * K' / (5 ^ j * ε) ≤ C * K' / ε :=
          div_le_div_of_nonneg_left (by positivity) hε (le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num)))
        have h2 : C * K' / ε = K' * (C / ε) := by ring
        have h3 : Bj * X₀ ^ (Lj + 1) = K' * X₀ := by
          rw [Real.rpow_add_one (by linarith), hK'def]; ring
        rw [h3]
        calc C * K' / (5 ^ j * ε) ≤ K' * (C / ε) := h2 ▸ h1
          _ ≤ K' * X₀ := mul_le_mul_of_nonneg_left hCX (by linarith)
      have hbound : B * (C * K' / (5 ^ j * ε)) ^ A ≤ B * Bj ^ A * X₀ ^ (A * (Lj + 1)) := by
        have h1 : (C * K' / (5 ^ j * ε)) ^ A ≤ (Bj * X₀ ^ (Lj + 1)) ^ A :=
          Real.rpow_le_rpow (by positivity) hbase hA
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by linarith), mul_comm (Lj + 1)] at h1
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
      have hfin1 : 1 ≤ B * Bj ^ A * X₀ ^ (A * (Lj + 1)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hBA)
          (Real.one_le_rpow hX₀ (by positivity))
      have hexp : min (t + ((j + 1 : ℕ) : ℝ) * η) σ ≤ e + η := by
        push_cast
        calc min (t + (j + 1) * η) σ ≤ min (t + j * η + η) (σ + η) := min_le_min (by linarith) (by linarith)
          _ = e + η := min_add_add_right _ _ _
      have hexp0 : 0 ≤ min (t + ((j + 1 : ℕ) : ℝ) * η) σ := le_min (by positivity) hσ.le
      have hc : 1 - 5 * (5 ^ j * ε) = 1 - 5 ^ (j + 1) * ε := by ring
      rw [hc] at o₁ o₂
      exact ⟨(o₁.mono_K hbound).mono_t hfin1 hexp0 hexp, (o₂.mono_K hbound).mono_t hfin1 hexp0 hexp⟩
  set k := ⌈(σ - t) / η⌉₊
  obtain ⟨Bk, Lk, hBk, hLk, hk⟩ := hP k
  have hmin : min (t + k * η) σ = σ := by
    refine min_eq_right ?_
    have : (σ - t) / η ≤ k := Nat.le_ceil _
    rw [div_le_iff₀ hη] at this; linarith
  refine ⟨k, Bk, Lk, hBk, hLk, fun μ ν _ _ X Y C K ε hS hK hε hε10 h₁ h₂ => ?_⟩
  have := hk μ ν X Y C K ε hS hK hε hε10 h₁ h₂
  rwa [hmin] at this

/-- **OS Proposition 3.6.** For `0 < t`, `0 < σ < s ≤ 1` there is `L ≥ 1` such that for every `ε > 0` and all small
`δ`: if `μ, ν` are `(s, δ^{-ε})`-Frostman probability measures on `[0,1)²` at distance `≥ δ^ε` with
`(t, δ^{-ε}, 1 − δ^ε)`-thin tubes in both orders, then they have `(σ, δ^{-Lε}, 1 − Lδ^ε)`-thin tubes in both
orders. -/
theorem os_prop_36 {t s σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (hσs : σ < s) (hs1 : s ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X Y : Set PlanePoint),
      OSWPairSetting μ ν X Y s (δ ^ (-ε)) →
      OSWThin μ ν t (δ ^ (-ε)) (1 - δ ^ ε) → OSWThin ν μ t (δ ^ (-ε)) (1 - δ ^ ε) →
      OSWThin μ ν σ (δ ^ (-(L * ε))) (1 - L * δ ^ ε) ∧ OSWThin ν μ σ (δ ^ (-(L * ε))) (1 - L * δ ^ ε) := by
  obtain ⟨k, B, L', hB, hL', hpoly⟩ := os_prop_36_poly ht hσ hσs hs1
  set L := max (3 * L' + 1) (5 ^ k : ℝ)
  have hL1 : 1 ≤ L := le_trans (by linarith) (le_max_left _ _)
  refine ⟨L, hL1, fun ε hε => ?_⟩
  set m : ℝ := min (1 / B) (1 / (10 * 5 ^ k))
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hm1 : m < 1 := lt_of_le_of_lt (min_le_right _ _) (by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ 5 ^ k := one_le_pow₀ (by norm_num)
    linarith)
  refine ⟨m ^ (1 / ε), Real.rpow_pos_of_pos hm0 _, fun δ hδ hδ₀ μ ν _ _ X Y hS h₁ h₂ => ?_⟩
  have hδm : δ ^ ε ≤ m := by
    calc δ ^ ε ≤ (m ^ (1 / ε)) ^ ε := Real.rpow_le_rpow hδ.le hδ₀ hε.le
      _ = m := by rw [← Real.rpow_mul hm0.le, one_div_mul_cancel hε.ne', Real.rpow_one]
  have hδ1 : δ ≤ 1 := by
    have : m ^ (1 / ε) ≤ 1 := Real.rpow_le_one hm0.le hm1.le (by positivity)
    linarith
  have hde0 : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ _
  have hdB : δ ^ ε ≤ 1 / B := hδm.trans (min_le_left _ _)
  have hd10 : δ ^ ε ≤ 1 / (10 * 5 ^ k) := hδm.trans (min_le_right _ _)
  have hK : 1 ≤ δ ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have h5 : (5 : ℝ) ^ k * δ ^ ε ≤ 1 / 10 := by
    rw [le_div_iff₀ (by positivity)] at hd10
    rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨o₁, o₂⟩ := hpoly μ ν X Y (δ ^ (-ε)) (δ ^ (-ε)) (δ ^ ε) hS hK hde0 h5 h₁ h₂
  -- the constant
  have hX : δ ^ (-ε) * δ ^ (-ε) / δ ^ ε = δ ^ (-(3 * ε)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
  have hBd : B ≤ δ ^ (-ε) := by
    rw [Real.rpow_neg hδ.le, le_inv_comm₀ (by linarith) hde0, ← one_div]; exact hdB
  have hKb : B * (δ ^ (-ε) * δ ^ (-ε) / δ ^ ε) ^ L' ≤ δ ^ (-(L * ε)) := by
    rw [hX, ← Real.rpow_mul hδ.le]
    calc B * δ ^ (-(3 * ε) * L') ≤ δ ^ (-ε) * δ ^ (-(3 * ε) * L') :=
          mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = δ ^ (-((3 * L' + 1) * ε)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (-(L * ε)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by
          have := le_max_left (3 * L' + 1) ((5 : ℝ) ^ k)
          nlinarith)
  have hc : 1 - L * δ ^ ε ≤ 1 - 5 ^ k * δ ^ ε := by
    have := le_max_right (3 * L' + 1) ((5 : ℝ) ^ k)
    nlinarith
  exact ⟨(o₁.mono_K hKb).mono_c hc, (o₂.mono_K hKb).mono_c hc⟩

end Kolmogorov.PointToSet
