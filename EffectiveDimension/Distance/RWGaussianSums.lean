/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Finite sums of Gaussian samples

Elementary bounds for the Ren–Wang high–low inequality (arXiv:2308.08819v3, proof of Proposition 2.6, the count
"through each `ξ ∉ B` at most `S` many `θ`"):

* `sum_rpow_natAbs_le`: `Σ_{j ∈ J} r^{|j|} ≤ 2/(1-r)` for a finite `J ⊆ ℤ`.
* `sum_exp_neg_sq_int_le`: `Σ_{j ∈ J} e^{-j²} ≤ 4` (`J ⊆ ℤ` finite).
* `card_floor_fibre_le`: at most `1/|h| + 1` of the points `x + k h` (`k ∈ K ⊆ ℤ`) share an integer part.
* `sum_exp_sample_le`: `Σ_{k ∈ K} e^{-(x + k h)²/4} ≤ 20 (1 + 1/|h|)`.
* `direction_sum_le`: for slopes `a = k δ` with `|a| ≤ 1` and `ξ ∈ ℝ²`,
  `min(1, ρ²|ξ|²) Σ_a e^{-(ξ₀ + a ξ₁)²/4} ≤ 20 + 70 ρ/δ` when `δ ≤ 1`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem sum_pow_le_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) :
    ∑ m ∈ S, r ^ m ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum S fun _ _ => pow_nonneg hr0 _

theorem sum_rpow_natAbs_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : Finset ℤ) :
    ∑ j ∈ J, r ^ j.natAbs ≤ 2 * (1 - r)⁻¹ := by
  rw [← sum_filter_add_sum_filter_not J (fun j => 0 ≤ j)]
  have h1 : ∑ j ∈ J.filter (fun j => 0 ≤ j), r ^ j.natAbs ≤ (1 - r)⁻¹ := by
    rw [← sum_image (g := Int.natAbs) (fun x hx y hy hxy => by
      have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega)]
    exact sum_pow_le_geom hr0 hr1 _
  have h2 : ∑ j ∈ J.filter (fun j => ¬ 0 ≤ j), r ^ j.natAbs ≤ (1 - r)⁻¹ := by
    rw [← sum_image (g := Int.natAbs) (fun x hx y hy hxy => by
      have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega)]
    exact sum_pow_le_geom hr0 hr1 _
  linarith

theorem exp_neg_sq_le_pow_natAbs (c : ℝ) (hc : 0 ≤ c) (j : ℤ) :
    Real.exp (-(c * (j : ℝ) ^ 2)) ≤ Real.exp (-c) ^ j.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : ((j.natAbs : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    rcases le_or_gt |(j : ℝ)| 1 with h | h
    · have hj : j = 0 ∨ j = 1 ∨ j = -1 := by
        have : |j| ≤ 1 := by exact_mod_cast h
        rw [abs_le] at this; omega
      rcases hj with rfl | rfl | rfl <;> norm_num
    · nlinarith [sq_abs (j : ℝ)]
  nlinarith

theorem sum_exp_neg_mul_sq_int_le {c : ℝ} (hc : 0 < c) (J : Finset ℤ) :
    ∑ j ∈ J, Real.exp (-(c * (j : ℝ) ^ 2)) ≤ 2 * (1 - Real.exp (-c))⁻¹ :=
  (sum_le_sum fun j _ => exp_neg_sq_le_pow_natAbs c hc.le j).trans
    (sum_rpow_natAbs_le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) J)

theorem sum_exp_neg_sq_int_le (J : Finset ℤ) : ∑ j ∈ J, Real.exp (-((j : ℝ) ^ 2)) ≤ 4 := by
  have h := sum_exp_neg_mul_sq_int_le one_pos J
  simp only [one_mul] at h
  refine h.trans ?_
  have : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ (by linarith)]
  linarith

/-- Points `x + k h` with distinct integers `k` in one unit interval: at most `1/|h| + 1`. -/
theorem card_floor_fibre_le {x h : ℝ} (hh : h ≠ 0) (K : Finset ℤ) (j : ℤ) :
    ((K.filter (fun k : ℤ => ⌊x + (k : ℝ) * h⌋ = j)).card : ℝ) ≤ 1 / |h| + 1 := by
  set F := K.filter (fun k : ℤ => ⌊x + (k : ℝ) * h⌋ = j)
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, card_empty, Nat.cast_zero]; positivity
  have hah : 0 < |h| := abs_pos.mpr hh
  -- all points lie in `[j, j+1)`
  have hin : ∀ k ∈ F, (j : ℝ) ≤ x + (k : ℝ) * h ∧ x + (k : ℝ) * h < j + 1 := by
    intro k hk
    have := (mem_filter.mp hk).2
    rw [← this]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  set k₀ := F.min' hF
  have hk₀ := F.min'_mem hF
  have hle : ∀ k ∈ F, k₀ ≤ k := fun k hk => F.min'_le k hk
  have hdist : ∀ k ∈ F, ((k - k₀ : ℤ) : ℝ) * |h| < 1 := by
    intro k hk
    obtain ⟨a1, a2⟩ := hin k hk
    obtain ⟨b1, b2⟩ := hin k₀ hk₀
    have hkk : (0 : ℝ) ≤ ((k - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr (hle k hk)
    have e : ((k - k₀ : ℤ) : ℝ) * |h| = |(k : ℝ) * h - k₀ * h| := by
      rw [← sub_mul, abs_mul, ← Int.cast_sub, abs_of_nonneg hkk]
    rw [e, abs_lt]; constructor <;> linarith
  set N := ⌊1 / |h|⌋₊
  have hmap : ∀ k ∈ F, (k - k₀).toNat ∈ range (N + 1) := by
    intro k hk
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 := hdist k hk
    have h2 : (0 : ℤ) ≤ k - k₀ := sub_nonneg.mpr (hle k hk)
    have e : (((k - k₀).toNat : ℕ) : ℝ) = ((k - k₀ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
    rw [e, le_div_iff₀ hah]; linarith
  have hinj : Set.InjOn (fun k => (k - k₀).toNat) F := by
    intro a ha b hb hab
    have h1 : (0 : ℤ) ≤ a - k₀ := sub_nonneg.mpr (hle a ha)
    have h2 : (0 : ℤ) ≤ b - k₀ := sub_nonneg.mpr (hle b hb)
    simp only at hab
    omega
  have hc : F.card ≤ N + 1 := by
    have := card_le_card_of_injOn _ hmap hinj
    rwa [card_range] at this
  calc (F.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ 1 / |h| + 1 := by gcongr; exact Nat.floor_le (by positivity)

theorem exp_sample_le_floor (y : ℝ) :
    Real.exp (-(y ^ 2 / 4)) ≤ Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((⌊y⌋ : ℤ) : ℝ) ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  set j : ℝ := ((⌊y⌋ : ℤ) : ℝ)
  have h3 : (j - y) ^ 2 ≤ 1 := by nlinarith
  have h4 : j ^ 2 ≤ 2 * y ^ 2 + 2 * (j - y) ^ 2 := by nlinarith [sq_nonneg (y - (j - y))]
  linarith

/-- **Gaussian sample sums.** -/
theorem sum_exp_sample_le (x : ℝ) {h : ℝ} (hh : h ≠ 0) (K : Finset ℤ) :
    ∑ k ∈ K, Real.exp (-((x + (k : ℝ) * h) ^ 2 / 4)) ≤ 40 * (1 + 1 / |h|) := by
  classical
  set g : ℤ → ℤ := fun k => ⌊x + (k : ℝ) * h⌋
  calc ∑ k ∈ K, Real.exp (-((x + (k : ℝ) * h) ^ 2 / 4))
      ≤ ∑ k ∈ K, Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((g k : ℤ) : ℝ) ^ 2)) :=
        sum_le_sum fun k _ => exp_sample_le_floor _
    _ = ∑ j ∈ K.image g, ∑ k ∈ K.filter (fun k => g k = j),
          Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((j : ℤ) : ℝ) ^ 2)) := by
        rw [sum_image' (fun k => Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((g k : ℤ) : ℝ) ^ 2)))]
        intro j _
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hk).2]
    _ = ∑ j ∈ K.image g, ((K.filter (fun k => g k = j)).card : ℝ) *
          (Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((j : ℤ) : ℝ) ^ 2))) := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ K.image g, (1 / |h| + 1) *
          (Real.exp (1 / 4) * Real.exp (-((1 / 8) * ((j : ℤ) : ℝ) ^ 2))) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (card_floor_fibre_le hh K j) (by positivity)
    _ = (1 / |h| + 1) * Real.exp (1 / 4) *
          ∑ j ∈ K.image g, Real.exp (-((1 / 8) * ((j : ℤ) : ℝ) ^ 2)) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ (1 / |h| + 1) * 2 * (2 * (1 - Real.exp (-(1 / 8)))⁻¹) := by
        have he : Real.exp (1 / 4) ≤ 2 := by
          calc Real.exp (1 / 4) ≤ Real.exp (Real.log 2) :=
                Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
            _ = 2 := Real.exp_log (by norm_num)
        gcongr
        exact sum_exp_neg_mul_sq_int_le (by norm_num) _
    _ ≤ 40 * (1 + 1 / |h|) := by
        have h8 : Real.exp (-(1 / 8)) ≤ 8 / 9 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
        have : (1 - Real.exp (-(1 / 8)))⁻¹ ≤ 9 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith [show 0 ≤ 1 / |h| from by positivity]

theorem one_sub_exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) : (1 - Real.exp (-u)) ^ 2 ≤ u := by
  have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have h2 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
  have h0 : 0 ≤ 1 - Real.exp (-u) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu); linarith
  nlinarith

theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  abs_le_of_sq_le_sq' h hb |>.2

theorem mul_exp_neg_sq_le (x : ℝ) : |x| * Real.exp (-(x ^ 2 / 16)) ≤ 2 := by
  have h := Real.add_one_le_exp (x ^ 2 / 16)
  have hx : |x| ≤ 2 * (x ^ 2 / 16 + 1) := by
    nlinarith [sq_abs x, sq_nonneg (|x| / 4 - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem card_le_of_abs_mul_le {δ : ℝ} (hδ : 0 < δ) (K : Finset ℤ) (hK : ∀ k ∈ K, |(k : ℝ) * δ| ≤ 1) :
    (K.card : ℝ) ≤ 2 / δ + 1 := by
  set N := ⌊1 / δ⌋₊
  have hsub : K ⊆ Icc (-(N : ℤ)) N := by
    intro k hk
    have h := hK k hk
    rw [abs_mul, abs_of_pos hδ, ← le_div_iff₀ hδ] at h
    have : |k| ≤ (N : ℤ) := by
      have h2 : ((|k| : ℤ) : ℝ) ≤ 1 / δ := by rw [Int.cast_abs]; exact h
      have h3 : (|k|).toNat ≤ N := Nat.le_floor (by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg k)]; exact h2)
      omega
    rw [mem_Icc]; constructor <;> [linarith [neg_abs_le k]; linarith [le_abs_self k]]
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this] at hc
  have hN : (N : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  calc (K.card : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hc
    _ ≤ 2 / δ + 1 := by
        have : 2 * (N : ℝ) ≤ 2 / δ := by rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring]; linarith
        linarith

/-- **Direction sums.** For slopes `kδ` with `|kδ| ≤ 1`, every frequency `ξ` lies in the essential support of at most
`O(1 + ρ/δ)` of the line spectra once the low frequencies are damped by `1 - e^{-ρ²|ξ|²}`. -/
theorem direction_sum_le {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (K : Finset ℤ)
    (hK : ∀ k ∈ K, |(k : ℝ) * δ| ≤ 1) (ξ₀ ξ₁ : ℝ) :
    (1 - Real.exp (-(ρ ^ 2 * (ξ₀ ^ 2 + ξ₁ ^ 2)))) *
        ∑ k ∈ K, Real.exp (-((ξ₀ + (k : ℝ) * δ * ξ₁) ^ 2 / 4)) ≤ 40 + 120 * (ρ / δ) := by
  set u := ρ ^ 2 * (ξ₀ ^ 2 + ξ₁ ^ 2) with hu
  have hu0 : 0 ≤ u := by positivity
  set F := 1 - Real.exp (-u)
  have hF0 : 0 ≤ F := by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0); simp only [F]; linarith
  have hF1 : F ≤ 1 := by simp only [F]; linarith [Real.exp_pos (-u)]
  have hFsq := one_sub_exp_neg_sq_le hu0
  have hS0 : 0 ≤ ∑ k ∈ K, Real.exp (-((ξ₀ + (k : ℝ) * δ * ξ₁) ^ 2 / 4)) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hρδ : 0 ≤ ρ / δ := by positivity
  by_cases hA : ξ₀ ^ 2 ≤ 8 * ξ₁ ^ 2
  · rcases eq_or_ne ξ₁ 0 with h0 | h0
    · have hξ0 : ξ₀ = 0 := by rw [h0] at hA; nlinarith
      have : F = 0 := by simp [F, hu, h0, hξ0]
      rw [this, zero_mul]; positivity
    have hh : δ * ξ₁ ≠ 0 := mul_ne_zero hδ.ne' h0
    have hsum := sum_exp_sample_le ξ₀ hh K
    simp only [mul_assoc] at hsum ⊢
    have hFx : F ≤ 3 * ρ * |ξ₁| := by
      apply le_of_sq_le_sq_nonneg (by positivity)
      calc F ^ 2 ≤ u := hFsq
        _ ≤ (3 * ρ * |ξ₁|) ^ 2 := by rw [hu, mul_pow, mul_pow, sq_abs]; nlinarith [sq_nonneg ρ]
    have habs : |δ * ξ₁| = δ * |ξ₁| := by rw [abs_mul, abs_of_pos hδ]
    rw [habs] at hsum
    have hξ1 : 0 < |ξ₁| := abs_pos.mpr h0
    calc F * _ ≤ F * (40 * (1 + 1 / (δ * |ξ₁|))) := mul_le_mul_of_nonneg_left hsum hF0
      _ = 40 * F + 40 * (F / (δ * |ξ₁|)) := by ring
      _ ≤ 40 * 1 + 40 * (3 * (ρ / δ)) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          calc F ≤ 3 * ρ * |ξ₁| := hFx
            _ = 3 * (ρ / δ) * (δ * |ξ₁|) := by field_simp
      _ = 40 + 120 * (ρ / δ) := by ring
  · push Not at hA
    have hterm : ∀ k ∈ K, Real.exp (-((ξ₀ + (k : ℝ) * δ * ξ₁) ^ 2 / 4)) ≤
        Real.exp (-(ξ₀ ^ 2 / 16)) := by
      intro k hk
      apply Real.exp_le_exp.mpr
      set z := (k : ℝ) * δ * ξ₁
      have hz : z ^ 2 ≤ ξ₁ ^ 2 := by
        have hkd : ((k : ℝ) * δ) ^ 2 ≤ 1 := by
          have h := hK k hk
          have := abs_nonneg ((k : ℝ) * δ)
          nlinarith [sq_abs ((k : ℝ) * δ)]
        have e : z ^ 2 = ((k : ℝ) * δ) ^ 2 * ξ₁ ^ 2 := by simp only [z]; ring
        rw [e]; nlinarith [sq_nonneg ξ₁]
      have hz2 : z ^ 2 < ξ₀ ^ 2 / 4 := by nlinarith [sq_nonneg z]
      have hzabs : |z| < |ξ₀| / 2 :=
        abs_lt_of_sq_lt_sq (by rw [div_pow, sq_abs]; linarith) (by positivity)
      have : ξ₀ ^ 2 / 4 ≤ (ξ₀ + z) ^ 2 := by
        have h1 : |ξ₀| / 2 ≤ |ξ₀ + z| := by
          have := abs_sub_abs_le_abs_sub ξ₀ (-z)
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, sq_abs, sq_abs] at h2
        linarith
      linarith
    have hcard := card_le_of_abs_mul_le hδ K hK
    have hFx : F ≤ 2 * ρ * |ξ₀| := by
      apply le_of_sq_le_sq_nonneg (by positivity)
      calc F ^ 2 ≤ u := hFsq
        _ ≤ (2 * ρ * |ξ₀|) ^ 2 := by
          rw [hu, mul_pow, mul_pow, sq_abs]; nlinarith [sq_nonneg ρ, sq_nonneg ξ₁]
    have hE := mul_exp_neg_sq_le ξ₀
    calc F * _ ≤ F * (K.card * Real.exp (-(ξ₀ ^ 2 / 16))) := by
          gcongr
          calc _ ≤ ∑ _k ∈ K, Real.exp (-(ξ₀ ^ 2 / 16)) := sum_le_sum hterm
            _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * ρ * |ξ₀|) * ((2 / δ + 1) * Real.exp (-(ξ₀ ^ 2 / 16))) := by
          gcongr
      _ = 2 * ρ * (2 / δ + 1) * (|ξ₀| * Real.exp (-(ξ₀ ^ 2 / 16))) := by ring
      _ ≤ 2 * ρ * (2 / δ + 1) * 2 := by gcongr
      _ ≤ 40 + 120 * (ρ / δ) := by
          have : ρ ≤ ρ / δ := by rw [le_div_iff₀ hδ]; nlinarith
          have e : 2 * ρ * (2 / δ + 1) * 2 = 8 * (ρ / δ) + 4 * ρ := by field_simp; ring
          rw [e]; linarith

end

end Kolmogorov.PointToSet
