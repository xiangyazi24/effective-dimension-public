/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Numeric
import EffectiveDimension.Geometry.OSWThm27Unif

/-! # OSW Lemma 2.8, quantitative

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Lemma 2.8: for `0 < σ₀ ≤ σ < σ₁ < s ≤ 1` there is `η > 0` such
that `(σ, K, 1 − ε)`-thin tubes for `(μ, ν)` and `(ν, μ)` give `(σ + η, K', 1 − 5ε)`-thin tubes for `(μ, ν)`,
where `μ, ν` are `(s, C)`-Frostman probability measures on `[0,1)²` at distance `≥ 1/C`. Here the constant is
explicit and polynomial: `K' = B (C K / ε)^A` with `η, A, B` depending only on `σ₀, σ₁, s`. This is the form
Orponen–Shmerkin (arXiv:2301.10199, Prop. 3.6) apply with `C = δ^{-ε}`.

* `osw_l28_at`: the argument at fixed parameters (`a = δ^η`, `b = δ^{σ+3η}`, `w = δ^{ε₁/2}`, threshold
  `2M 4^{n₀} δ^{σ+η}`), given a level `n₀` beyond which the numerical conditions hold;
* `exists_level_n₀`, `nat_le_c0`, `side_rpow_neg_eta`: choosing `n₀` with `4^{n₀}` polynomial;
* `osw_lemma_28_quant`: the lemma. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

theorem side_le_one' (n : ℕ) : FrostmanDyadic.side n ≤ 1 := by
  unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- **OSW Lemma 2.8 at fixed parameters.** -/
theorem osw_l28_at {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K ε ε₁ η : ℝ} (hS : OSWPairSetting μ ν X Y s C) (hK : 1 ≤ K)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) (hs1 : s ≤ 1) (hε₁ : ε₁ ≤ 1 / 2)
    (hη0 : 0 < η) (hηA : 7 * η ≤ ε₁ / 2) (hηB : 9 * η ≤ ε₁ / 2 * (s - σ))
    (hηC : 4 * η ≤ s - σ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hthm : ∀ n ≥ n₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell n p) → IsDyadicNonconcentrated n s (FrostmanDyadic.side n ^ (-ε₁)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T.2 ∧ osNear n 6 (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc n σ (FrostmanDyadic.side n ^ (-ε₁)) (Tf p)) →
      FrostmanDyadic.side n ^ (-(2 * σ + ε₁)) ≤ ((P.biUnion Tf).card : ℝ))
    (hmas : ∀ n ≥ n₀, 2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ FrostmanDyadic.side n ^ (-η))
    (htail : 2 * ((1 / 2 : ℝ) ^ η) ^ n₀ / (1 - (1 / 2 : ℝ) ^ η) < ε)
    (h₁ : OSWThin μ ν σ K (1 - ε)) (h₂ : OSWThin ν μ σ K (1 - ε)) :
    OSWThin μ ν (σ + η) (4 * (2 * oswOverlap C * 4 ^ n₀)) (1 - 5 * ε) := by
  obtain ⟨G, hG, hGm⟩ := exists_good hS hε0.le h₁ h₂
  have hM1 := one_le_oswOverlap hS.one_le_C
  set M : ℝ := (oswOverlap C : ℝ)
  set K₁ : ℝ := 2 * M * 4 ^ n₀ with hK₁def
  have h4n : (1 : ℝ) ≤ 4 ^ n₀ := one_le_pow₀ (by norm_num)
  have hK₁M : 2 * M ≤ K₁ := le_mul_of_one_le_right (by linarith) h4n
  have hK₁ : 1 ≤ K₁ := by linarith
  refine thin_of_heavy_small hS hG hGm hε0.le (by linarith) hK₁ (by linarith) (by linarith) ?_
  by_contra hcon
  push Not at hcon
  have hlow : ∀ n < n₀, 1 < K₁ * FrostmanDyadic.side n ^ (σ + η) := by
    intro n hn
    have hd0 := FrostmanDyadic.side_pos n
    have h2 : FrostmanDyadic.side n ^ (2 : ℝ) ≤ FrostmanDyadic.side n ^ (σ + η) :=
      Real.rpow_le_rpow_of_exponent_ge hd0 (side_le_one' n) (by linarith)
    have e2 : FrostmanDyadic.side n ^ (2 : ℝ) * 4 ^ n = 1 := by
      rw [Real.rpow_two, show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        ← mul_pow, osSide_mul_two_pow, one_pow]
    have h4 : (4 : ℝ) ^ n₀ ≥ 4 ^ n * 4 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hn
    have : 1 < K₁ * FrostmanDyadic.side n ^ (2 : ℝ) := by
      have e : K₁ * FrostmanDyadic.side n ^ (2 : ℝ) = 2 * M * (4 ^ n₀ * FrostmanDyadic.side n ^ (2 : ℝ)) := by
        rw [hK₁def]; ring
      have h5 : 4 ≤ 4 ^ n₀ * FrostmanDyadic.side n ^ (2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd0.le (2 : ℝ))
        nlinarith
      rw [e]; nlinarith
    exact this.trans_le (mul_le_mul_of_nonneg_left h2 (by linarith))
  have htail' : ∑' n, (if n₀ ≤ n then ENNReal.ofReal (2 * FrostmanDyadic.side n ^ η) else 0) <
      ENNReal.ofReal ε := by
    rw [tsum_tail_le hη0 n₀]; exact (ENNReal.ofReal_lt_ofReal_iff hε0).2 htail
  obtain ⟨n, hn, hheavy⟩ := exists_heavy_level hG.meas hε0.le hGm
    (fun n => K₁ * FrostmanDyadic.side n ^ (σ + η)) hcon hlow htail'
  -- the level `n` contradicts `heavy_level_small`
  set δ := FrostmanDyadic.side n with hδdef
  have Hn : OSWNum δ η C K n :=
    ⟨FrostmanDyadic.side_pos n, side_le_one' n, hη0, hS.one_le_C, hK, hn₀.trans hn, hmas n hn⟩
  have hδ0 := Hn.δ0
  have hK0 : 0 < K := by linarith
  have hsmall := heavy_level_small hS hG hK0 hσ0 hσs (n := n) (Jd := 3 * n) (Jc := n)
    (h := K₁ * δ ^ (σ + η)) (b := δ ^ (σ + 3 * η)) (w := δ ^ (ε₁ / 2)) (a := δ ^ η)
    (E := δ ^ (-ε₁)) (ε := ε₁)
    (num_hn Hn (by linarith)) (by have := Hn.pos_of (σ + η); positivity) (Hn.pos_of _) (Hn.pos_of _)
    (num_hw Hn (by linarith)) (Real.rpow_le_one hδ0.le Hn.δ1 (by linarith))
    (num_hMb hδ0 Hn.δ1 hη0.le (by linarith) hK₁M)
    (num_hD Hn (by linarith) (by linarith)) (num_hJd Hn (by linarith))
    (num_hEd Hn hs1 (by linarith)) (hthm n hn)
    (num_hdisp Hn (by linarith) (by linarith))
    (by have := Hn.n1; omega)
    (by
      have h2 : (2 : ℝ) ^ n * (64 * δ) = 64 := by rw [hδdef, mul_left_comm, mul_comm _ (FrostmanDyadic.side n), osSide_mul_two_pow, mul_one]
      rw [h2]
      have : δ ^ (ε₁ / 2) ≤ 1 := Real.rpow_le_one hδ0.le Hn.δ1 (by linarith)
      linarith)
    (num_hball Hn hs1 (by linarith))
    (num_hconc Hn hσs hs1 (by linarith))
  have e : oswGH ν G n (K₁ * δ ^ (σ + η)) = G ∩ oswHeavySet ν G n (K₁ * FrostmanDyadic.side n ^ (σ + η)) := rfl
  rw [e] at hsmall
  exact absurd (hheavy.trans_lt hsmall) (lt_irrefl _)

/-! ### Choosing the level `n₀` -/

/-- `2^{-nη}`-scale in terms of `r = (2^{η/4})ⁿ`: `δ^{-η} = r⁴`. -/
theorem side_rpow_neg_eta (n : ℕ) (η : ℝ) :
    FrostmanDyadic.side n ^ (-η) = (((2 : ℝ) ^ (η / 4)) ^ n) ^ 4 := by
  have e1 : FrostmanDyadic.side n = ((2 : ℝ) ^ (n : ℝ))⁻¹ := by
    rw [Real.rpow_natCast, FrostmanDyadic.side, one_div, inv_pow]
  rw [e1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_mul (by norm_num),
    ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (η / 4)) (n * 4), ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; ring

/-- `n ≤ c₀ (2^{η/4})ⁿ` with `c₀ = 4/(η log 2)` (from `y ≤ eʸ`). -/
theorem nat_le_c0 {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (n : ℝ) ≤ 4 / (η * Real.log 2) * ((2 : ℝ) ^ (η / 4)) ^ n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ((2 : ℝ) ^ (η / 4)) ^ n = Real.exp (n * η * Real.log 2 / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  rw [e]
  have h := Real.add_one_le_exp (n * η * Real.log 2 / 4)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- A level `m` beyond which `(2^{η/4})ⁿ ≥ R`, with `4^m ≤ 4 (2R)^{8/η}`. -/
theorem exists_level_n₀ {η : ℝ} (hη : 0 < η) {R : ℝ} (hR : 1 < R) :
    ∃ m : ℕ, (∀ n ≥ m, R ≤ ((2 : ℝ) ^ (η / 4)) ^ n) ∧ (4 : ℝ) ^ m ≤ 4 * (2 * R) ^ (8 / η) := by
  obtain ⟨j, hj1, hj2⟩ := exists_two_pow_window hR
  set m := ⌈4 * j / η⌉₊
  have hmj : 4 * (j : ℝ) / η ≤ m := Nat.le_ceil _
  have hmj' : (m : ℝ) < 4 * j / η + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m, fun n hn => ?_, ?_⟩
  · refine hj1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (j : ℝ) ≤ η / 4 * m := by
      rw [div_le_iff₀ hη] at hmj; nlinarith
    nlinarith
  · have e4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_natCast]
    have hle : (2 : ℝ) ^ (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (2 + 8 * (j : ℝ) / η) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : 2 * (4 * (j : ℝ) / η) = 8 * j / η := by ring
        linarith)
    have e2 : (2 : ℝ) ^ (2 + 8 * (j : ℝ) / η) = 4 * ((2 : ℝ) ^ j) ^ (8 / η) := by
      rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num)]
      norm_num; congr 1; ring
    rw [e4]
    refine hle.trans (e2 ▸ ?_)
    gcongr

/-! ### The lemma -/

private theorem mass_bound_of_level {η C K ε : ℝ} (hη0 : 0 < η)
    (hε0 : 0 < ε) {n : ℕ}
    (hr : 2 ^ 40 * C ^ 2 * K ^ 2 * (4 / (η * Real.log 2)) ^ 2 +
      2 / (ε * (1 - (1 / 2 : ℝ) ^ η)) + 1 ≤ ((2 : ℝ) ^ (η / 4)) ^ n)
    (hR₀ : 1 < 2 ^ 40 * C ^ 2 * K ^ 2 * (4 / (η * Real.log 2)) ^ 2 +
      2 / (ε * (1 - (1 / 2 : ℝ) ^ η)) + 1)
    (h1q : 0 < 1 - (1 / 2 : ℝ) ^ η) :
    2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ FrostmanDyadic.side n ^ (-η) := by
  set c₀ := 4 / (η * Real.log 2)
  set q := (1 / 2 : ℝ) ^ η
  rw [side_rpow_neg_eta]
  set r := ((2 : ℝ) ^ (η / 4)) ^ n
  have hrR := hr
  have hr1 : 1 ≤ r := by linarith
  have hn' := nat_le_c0 hη0 n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ : 0 ≤ 2 ^ 40 * C ^ 2 * K ^ 2 := by positivity
  have h1 : (n : ℝ) ^ 2 ≤ c₀ ^ 2 * r ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hn0 hn' 2
  have h2 : 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 ≤ r := by
    have : 0 < 2 / (ε * (1 - q)) := by positivity
    linarith
  calc 2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ 2 ^ 40 * C ^ 2 * K ^ 2 * (c₀ ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hQ
    _ = (2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2) * r ^ 2 := by ring
    _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) hr1 3]

private theorem tail_bound_of_level {η C K ε c₀ : ℝ} {n₀ : ℕ}
    (hε0 : 0 < ε) (h1q : 0 < 1 - (1 / 2 : ℝ) ^ η)
    (hr : 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 +
      2 / (ε * (1 - (1 / 2 : ℝ) ^ η)) + 1 ≤ ((2 : ℝ) ^ (η / 4)) ^ n₀)
    (hR₀ : 1 < 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 +
      2 / (ε * (1 - (1 / 2 : ℝ) ^ η)) + 1) :
    2 * ((1 / 2 : ℝ) ^ η) ^ n₀ / (1 - (1 / 2 : ℝ) ^ η) < ε := by
  set q := (1 / 2 : ℝ) ^ η
  have e : q ^ n₀ = ((((2 : ℝ) ^ (η / 4)) ^ n₀) ^ 4)⁻¹ := by
    rw [← side_rpow_neg_eta, Real.rpow_neg (FrostmanDyadic.side_pos n₀).le, inv_inv, side_rpow_eq_pow]
  rw [e]
  set r := ((2 : ℝ) ^ (η / 4)) ^ n₀
  have hrR := hr
  have hr1 : 1 ≤ r := by linarith
  have hr4 : r ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) hr1 3]
  have hbig : 2 / (ε * (1 - q)) < r ^ 4 := by
    have : 0 ≤ 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 := by positivity
    linarith
  rw [div_lt_iff₀ (by positivity)] at hbig
  rw [div_lt_iff₀ h1q, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith

private theorem polynomial_overlap_bound {η C K ε c₀ q : ℝ} {m N₀ : ℕ}
    (hη0 : 0 < η) (hC : 1 ≤ C) (hK : 1 ≤ K) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 10) (h1q : 0 < 1 - q)
    (hm4 : (4 : ℝ) ^ m ≤ 4 * (2 * (2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 +
      2 / (ε * (1 - q)) + 1)) ^ (8 / η)) :
    4 * (2 * (oswOverlap C : ℝ) * 4 ^ (m + N₀ + 1)) ≤
      9360 * 4 ^ (N₀ + 2) * (2 * (2 ^ 40 * c₀ ^ 2 + 2 / (1 - q) + 1)) ^ (8 / η) *
        (C * K / ε) ^ (16 / η + 1) := by
  set R₀ := 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 + 2 / (ε * (1 - q)) + 1 with hR₀def
  set B₀ := 2 ^ 40 * c₀ ^ 2 + 2 / (1 - q) + 1
  set n₀ := m + N₀ + 1 with hn₀def
  have hR₀ : 1 < R₀ := by
    have : 0 ≤ 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 := by positivity
    have : 0 < 2 / (ε * (1 - q)) := by positivity
    linarith
  have hB₀ : 0 < B₀ := by positivity
  set X₀ := C * K / ε with hX₀def
  have hCK : 1 ≤ C * K := one_le_mul_of_one_le_of_one_le hC hK
  have hCX : C * K ≤ X₀ := by rw [hX₀def, le_div_iff₀ hε0]; nlinarith
  have hX₀ : 1 ≤ X₀ := hCK.trans hCX
  have hCX' : C ≤ X₀ := le_trans (le_mul_of_one_le_right (by linarith) hK) hCX
  have hiε : 1 / ε ≤ X₀ := by
    rw [hX₀def, div_le_div_iff_of_pos_right hε0]; exact hCK
  have hX2 : X₀ ≤ X₀ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hX₀
  have hR₀B : R₀ ≤ B₀ * X₀ ^ 2 := by
    have e1 : 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 ≤ 2 ^ 40 * c₀ ^ 2 * X₀ ^ 2 := by
      have : (C * K) ^ 2 ≤ X₀ ^ 2 := pow_le_pow_left₀ (by linarith) hCX 2
      have hc : 0 ≤ 2 ^ 40 * c₀ ^ 2 := by positivity
      calc 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 = 2 ^ 40 * c₀ ^ 2 * (C * K) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hc
    have e2 : 2 / (ε * (1 - q)) ≤ 2 / (1 - q) * X₀ ^ 2 := by
      have : 2 / (ε * (1 - q)) = 2 / (1 - q) * (1 / ε) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left (hiε.trans hX2) (by positivity)
    have e3 : (1 : ℝ) ≤ X₀ ^ 2 := one_le_pow₀ hX₀
    calc R₀ ≤ 2 ^ 40 * c₀ ^ 2 * X₀ ^ 2 + 2 / (1 - q) * X₀ ^ 2 + X₀ ^ 2 := by rw [hR₀def]; linarith
      _ = B₀ * X₀ ^ 2 := by ring
  have hM := oswOverlap_le hC
  have h4 : (4 : ℝ) ^ n₀ ≤ 4 ^ (N₀ + 1) * (4 * (2 * R₀) ^ (8 / η)) := by
    rw [hn₀def, add_assoc, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hm4 (by positivity)
  have hRp : (2 * R₀) ^ (8 / η) ≤ (2 * B₀) ^ (8 / η) * X₀ ^ (16 / η) := by
    calc (2 * R₀) ^ (8 / η) ≤ (2 * B₀ * X₀ ^ 2) ^ (8 / η) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ = (2 * B₀) ^ (8 / η) * X₀ ^ (16 / η) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast X₀ 2,
            ← Real.rpow_mul (by linarith)]
          congr 2; push_cast; ring
  have hXA : X₀ ^ (16 / η + 1) = X₀ ^ (16 / η) * X₀ := Real.rpow_add_one (by linarith) _
  rw [hXA]
  have hP0 : 0 ≤ (2 * B₀) ^ (8 / η) := by positivity
  have hP1 : 0 ≤ X₀ ^ (16 / η) := by positivity
  have hM0 : (0 : ℝ) ≤ oswOverlap C := Nat.cast_nonneg _
  calc 4 * (2 * (oswOverlap C : ℝ) * 4 ^ n₀) ≤ 4 * (2 * (1170 * C) * (4 ^ (N₀ + 1) * (4 * ((2 * B₀) ^ (8 / η) *
        X₀ ^ (16 / η))))) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = 9360 * (4 ^ (N₀ + 1) * 4) * (2 * B₀) ^ (8 / η) * (X₀ ^ (16 / η) * C) := by ring
    _ ≤ 9360 * 4 ^ (N₀ + 2) * (2 * B₀) ^ (8 / η) * (X₀ ^ (16 / η) * X₀) := by
        rw [← pow_succ]; gcongr


/-- **OSW Lemma 2.8, quantitative.** For `0 < σ₀ ≤ σ₁ < s ≤ 1` there are `η > 0` and `A, B` such that for every
`σ ∈ [σ₀, σ₁]`, `(s, C)`-Frostman probability measures `μ, ν` on `[0,1)²` at distance `≥ 1/C`, `K ≥ 1` and
`0 < ε ≤ 1/10`: `(σ, K, 1 − ε)`-thin tubes for `(μ, ν)` and `(ν, μ)` give `(σ + η, B (CK/ε)^A, 1 − 5ε)`-thin
tubes for `(μ, ν)`. -/
theorem osw_lemma_28_quant {σ₀ σ₁ s : ℝ} (h0 : 0 < σ₀) (h01 : σ₀ ≤ σ₁) (h1s : σ₁ < s) (hs1 : s ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ →
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (X Y : Set PlanePoint) (C K ε : ℝ), OSWPairSetting μ ν X Y s C → 1 ≤ K → 0 < ε → ε ≤ 1 / 10 →
        OSWThin μ ν σ K (1 - ε) → OSWThin ν μ σ K (1 - ε) →
        OSWThin μ ν (σ + η) (B * (C * K / ε) ^ A) (1 - 5 * ε) := by
  obtain ⟨ε₀, hε₀, hthm⟩ := osw_thm_27_unif h0 h01 (by linarith) h1s (by linarith)
  obtain ⟨N₀, hN₀⟩ := hthm 6
  set ε₁ := min ε₀ (1 / 2)
  have hε₁0 : 0 < ε₁ := lt_min hε₀ (by norm_num)
  have hε₁h : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁0' : ε₁ ≤ ε₀ := min_le_left _ _
  set η := ε₁ * (s - σ₁) / 40 with hηdef
  have hsσ : 0 < s - σ₁ := by linarith
  have hsσ1 : s - σ₁ ≤ 1 := by linarith
  have hη0 : 0 < η := by positivity
  have hηε : ε₁ * (s - σ₁) ≤ ε₁ := mul_le_of_le_one_right hε₁0.le hsσ1
  set c₀ := 4 / (η * Real.log 2)
  set q := (1 / 2 : ℝ) ^ η
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη0
  have hq0 : 0 ≤ q := by positivity
  have h1q : 0 < 1 - q := by linarith
  set B₀ := 2 ^ 40 * c₀ ^ 2 + 2 / (1 - q) + 1
  have hB₀ : 0 < B₀ := by positivity
  have hB₀1 : 1 ≤ B₀ := by
    have : 0 ≤ 2 ^ 40 * c₀ ^ 2 + 2 / (1 - q) := by positivity
    linarith
  have hB1 : 1 ≤ 9360 * 4 ^ (N₀ + 2) * (2 * B₀) ^ (8 / η) := by
    have h1 : (1 : ℝ) ≤ (2 * B₀) ^ (8 / η) := Real.one_le_rpow (by linarith) (by positivity)
    have h2 : (1 : ℝ) ≤ 4 ^ (N₀ + 2) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 9360 * 4 ^ (N₀ + 2) := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h3 h1 zero_le_one (by positivity)
  refine ⟨η, hη0, 16 / η + 1, 9360 * 4 ^ (N₀ + 2) * (2 * B₀) ^ (8 / η), by positivity, hB1, ?_⟩
  intro σ hσ0 hσ1 μ ν _ _ X Y C K ε hS hK hε0 hε h₁ h₂
  have hC := hS.one_le_C
  set R₀ := 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 + 2 / (ε * (1 - q)) + 1 with hR₀def
  have hR₀ : 1 < R₀ := by
    have : 0 ≤ 2 ^ 40 * C ^ 2 * K ^ 2 * c₀ ^ 2 := by positivity
    have : 0 < 2 / (ε * (1 - q)) := by positivity
    linarith
  obtain ⟨m, hm, hm4⟩ := exists_level_n₀ hη0 hR₀
  set n₀ := m + N₀ + 1 with hn₀def
  have hr : ∀ n ≥ n₀, R₀ ≤ ((2 : ℝ) ^ (η / 4)) ^ n := fun n hn => hm n (by omega)
  -- the hypotheses of `osw_l28_at`
  have hthm' : ∀ n ≥ n₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell n p) → IsDyadicNonconcentrated n s (FrostmanDyadic.side n ^ (-ε₁)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T.2 ∧ osNear n 6 (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc n σ (FrostmanDyadic.side n ^ (-ε₁)) (Tf p)) →
      FrostmanDyadic.side n ^ (-(2 * σ + ε₁)) ≤ ((P.biUnion Tf).card : ℝ) := by
    intro n hn P Tf hP hnc hT hch
    have hle : FrostmanDyadic.side n ^ (-ε₁) ≤ FrostmanDyadic.side n ^ (-ε₀) := side_rpow_neg_le n hε₁0'
    refine (side_rpow_neg_le n (by linarith : 2 * σ + ε₁ ≤ 2 * σ + ε₀)).trans ?_
    exact hN₀ σ hσ0 hσ1 n (by omega) P Tf hP (hnc.mono_const hle) hT fun p hp => (hch p hp).mono_const hle
  have hmas : ∀ n ≥ n₀, 2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ FrostmanDyadic.side n ^ (-η) :=
    fun n hn => mass_bound_of_level hη0 hε0 (hr n hn) hR₀ h1q
  have htail : 2 * q ^ n₀ / (1 - q) < ε :=
    tail_bound_of_level (C := C) (K := K) (c₀ := c₀) hε0 h1q (hr n₀ le_rfl) hR₀
  have key := osw_l28_at hS hK hε0 hε (by linarith) (by linarith) hs1 hε₁h hη0
    (by rw [hηdef]; linarith) (by
      rw [hηdef]
      have : ε₁ * (s - σ₁) ≤ ε₁ * (s - σ) := mul_le_mul_of_nonneg_left (by linarith) hε₁0.le
      linarith)
    (by
      rw [hηdef]
      have : ε₁ * (s - σ₁) ≤ 1 / 2 * (s - σ₁) := mul_le_mul_of_nonneg_right hε₁h hsσ.le
      linarith)
    (by omega : 1 ≤ n₀) hthm' hmas htail h₁ h₂
  refine key.mono_K ?_
  exact polynomial_overlap_bound (N₀ := N₀) hη0 hC hK hε0 hε h1q hm4

end Kolmogorov.PointToSet
