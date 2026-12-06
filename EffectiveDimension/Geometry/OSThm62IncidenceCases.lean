/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1
import EffectiveDimension.Geometry.OSInductionScales
import EffectiveDimension.Geometry.OSSmallSubset
import EffectiveDimension.Geometry.OSElementaryIncidence

/-!
# Orponen–Shmerkin, Theorem 6.2: tools

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §6 (text l. 1407–1510).

* `osTube_intercept_bounds`: a tube meeting a square of `[0,1)²` has intercept index in
  `(-2ⁿ - 3, 2ⁿ⁺¹ + 3)`.
* `card_tubes_union_le`: at most `2^{2n+4}` such tubes.
* `card_tubes_root_le`: they lie in at most `10` level-`0` cells, so Lemma 2.7
  (`exists_small_nonconc_subset`) gives `(δ, s)`-subsets of size `≲ δ^{-s}`.
* `os_equalize_tubes`: the first reduction in the proof of Theorem 6.2 (via Lemma 2.7): all `T(p)`
  can be replaced by `(δ, s, 40 C²)`-subsets of one common size `M ≥ δ^{-s} / (2C)`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A tube meeting a square of `[0,1)²` has intercept index in `(-2ⁿ - 3, 2ⁿ⁺¹ + 3)`. -/
theorem osTube_intercept_bounds {n : ℕ} {p T : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T)
    (h : osMeets n p T) : -2 ^ n - 3 < T.2 ∧ T.2 < 2 ^ (n + 1) + 3 := by
  have hnear := osMeets_near hp hT h
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hT1, hT2⟩ := hT
  set D : ℤ := 2 ^ n with hD
  have hD0 : 0 < D := by positivity
  rw [abs_lt] at hnear
  obtain ⟨hl, hr⟩ := hnear
  have hprod : |T.1 * p.1| ≤ D * D := by
    rw [abs_mul]
    have : |T.1| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have : |p.1| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
  rw [abs_le] at hprod
  constructor
  · have : (-D - 3) * D < T.2 * D := by nlinarith
    exact lt_of_mul_lt_mul_right this hD0.le
  · have : T.2 * D < (2 ^ (n + 1) + 3) * D := by
      rw [pow_succ]; nlinarith
    exact lt_of_mul_lt_mul_right this hD0.le

/-- At most `2^{2n+4}` tubes meet squares of `[0,1)²`. -/
theorem card_tubes_union_le {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, ∃ p, OSUnitCell n p ∧ OSSlopeOK n T ∧ osMeets n p T) :
    S.card ≤ 2 ^ (2 * n + 4) := by
  have hsub : S ⊆ Ico (-(2 : ℤ) ^ n) (2 ^ n) ×ˢ Ico (-(2 : ℤ) ^ n - 2) (2 ^ (n + 1) + 3) := by
    intro T hT
    obtain ⟨p, hp, hTs, hm⟩ := hS T hT
    obtain ⟨h1, h2⟩ := osTube_intercept_bounds hp hTs hm
    obtain ⟨h3, h4⟩ := hTs
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨h3, h4⟩, mem_Ico.mpr ⟨by omega, h2⟩⟩
  have := card_le_card hsub
  rw [card_product, Int.card_Ico, Int.card_Ico] at this
  have e1 : ((2 : ℤ) ^ n - -2 ^ n).toNat = 2 * 2 ^ n := by
    rw [show (2 : ℤ) ^ n - -2 ^ n = ((2 * 2 ^ n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have e2 : ((2 : ℤ) ^ (n + 1) + 3 - (-2 ^ n - 2)).toNat = 3 * 2 ^ n + 5 := by
    rw [show (2 : ℤ) ^ (n + 1) + 3 - (-2 ^ n - 2) = ((3 * 2 ^ n + 5 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  rw [e1, e2] at this
  refine this.trans ?_
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : 2 ^ (2 * n + 4) = 16 * 2 ^ n * 2 ^ n := by
    rw [show 2 * n + 4 = n + n + 4 by omega, pow_add, pow_add]; ring
  rw [this]
  nlinarith

/-- Tubes meeting squares of `[0,1)²` lie in at most `10` level-`0` cells (for `n ≥ 2`). -/
theorem card_tubes_root_le {n : ℕ} (hn : 2 ≤ n) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, ∃ p, OSUnitCell n p ∧ OSSlopeOK n T ∧ osMeets n p T) :
    (S.image (osAnc 0 n)).card ≤ 10 := by
  have hD4 : (4 : ℤ) ≤ 2 ^ n := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hsub : S.image (osAnc 0 n) ⊆ Icc (-1 : ℤ) 0 ×ˢ Icc (-2 : ℤ) 2 := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    obtain ⟨p, hp, hTs, hm⟩ := hS T hT
    obtain ⟨h1, h2⟩ := osTube_intercept_bounds hp hTs hm
    obtain ⟨h3, h4⟩ := hTs
    rw [osAnc_eq, Nat.sub_zero]
    have hD0 : (0 : ℤ) < 2 ^ n := by positivity
    have hp1 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · rw [Int.le_ediv_iff_mul_le hD0]; linarith
    · have := (Int.ediv_lt_iff_lt_mul hD0).mpr (show T.1 < (0 + 1) * 2 ^ n by linarith)
      omega
    · rw [Int.le_ediv_iff_mul_le hD0]; linarith
    · have := (Int.ediv_lt_iff_lt_mul hD0).mpr (show T.2 < (2 + 1) * 2 ^ n by linarith)
      omega
  have := card_le_card hsub
  rw [card_product, Int.card_Icc, Int.card_Icc] at this
  simpa using this

/-- **Equal sizes** (first reduction in the proof of Theorem 6.2, via Lemma 2.7). -/
theorem os_equalize_tubes {n : ℕ} (hn : 2 ≤ n) {s C : ℝ} (hC : 1 ≤ C) {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p)) :
    ∃ M : ℕ, 0 < M ∧ 1 ≤ 2 * C * FrostmanDyadic.side n ^ s * M ∧
      ∃ Tp : ℤ × ℤ → Finset (ℤ × ℤ), ∀ p ∈ P, Tp p ⊆ Tf p ∧ (Tp p).card = M ∧
        IsDyadicNonconcentrated n s (40 * C ^ 2) (Tp p) := by
  classical
  set δs := FrostmanDyadic.side n ^ s with hδs
  have hδs0 : 0 < δs := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
  set M : ℕ := ⌈1 / (2 * C * δs)⌉₊ with hMdef
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMlow : 1 ≤ 2 * C * δs * M := by
    have := Nat.le_ceil (1 / (2 * C * δs))
    rw [← hMdef] at this
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hMup : (M : ℝ) < 1 / (2 * C * δs) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨M, hM0, hMlow, ?_⟩
  have hK : ∀ p ∈ P, ∃ F ⊆ Tf p, F.card = M ∧ IsDyadicNonconcentrated n s (40 * C ^ 2) F := by
    intro p hp
    obtain ⟨K, hKsub, hKnc, hKup, hKlow⟩ := exists_small_nonconc_subset (hTnc p hp)
    have hroot : ((Tf p).image (osAnc 0 n)).card ≤ 10 :=
      card_tubes_root_le hn fun T hT' => ⟨p, hP p hp, hT p hp T hT'⟩
    have hKup' : (K.card : ℝ) * δs ≤ 10 := hKup.trans (by exact_mod_cast hroot)
    have hMK : M ≤ K.card := by
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hr : (K.card : ℝ) ≤ 20 * C * M := by
      have h1 : (K.card : ℝ) * δs ≤ 10 * (2 * C * δs * M) := by linarith
      have h2 : (K.card : ℝ) * δs ≤ (20 * C * M) * δs := by linarith
      exact le_of_mul_le_mul_right h2 hδs0
    obtain ⟨F, hFK, hFM, hFnc⟩ := exists_trim hKnc hM0 hMK hr
    exact ⟨F, hFK.trans hKsub, hFM, hFnc.mono_const (by nlinarith)⟩
  choose! Tp hTp using hK
  exact ⟨Tp, hTp⟩

/-- **The second alternative, at scale `Δ`** ((6.3) and (6.5)). With `x = M_Δ Δ^s` and `a = Δ^s`:
either `x ≤ Λ^b` and the alternative `|T_Δ| > Λ^{b+28} Δ^{-2s}` of Theorem A.1 is used directly, or
`x > Λ^b` and Corollary 2.14 at scale `Δ` gains `x^{1-θ} ≥ Λ^{b(1-θ)} ≥ Λ^{60}`. Either way
`|T_Δ| ≥ Λ^{28} M_Δ Δ^{-s}`. -/
theorem os62_case2 {Λ m a θ MΔ TΔ P2 : ℝ} {b : ℕ} (hΛ : 2 ^ 20 ≤ Λ) (hm : m ≤ Λ) (hm1 : 1 ≤ m)
    (ha : 0 < a) (hθ1 : θ < 1) (hb : 60 ≤ (b : ℝ) * (1 - θ)) (hMΔ : 0 < MΔ)
    (hA : Λ ^ (b + 28) < TΔ * a ^ 2)
    (hCor : min (MΔ * P2 / 2) (MΔ ^ 2 / (21600 * m * Λ ^ 6 * (Λ ^ 7 * MΔ * a) ^ θ)) ≤ TΔ)
    (hP2 : Λ ^ 34 ≤ P2 * a) :
    Λ ^ 28 * MΔ ≤ TΔ * a := by
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set x := MΔ * a with hx
  have hx0 : 0 < x := by positivity
  rcases le_or_gt x (Λ ^ b) with hxB | hxB
  · -- `x ≤ Λ^b`
    have : Λ ^ 28 * MΔ * a ^ 2 ≤ TΔ * a ^ 2 * a := by
      calc Λ ^ 28 * MΔ * a ^ 2 = Λ ^ 28 * x * a := by rw [hx]; ring
        _ ≤ Λ ^ 28 * Λ ^ b * a := by gcongr
        _ = Λ ^ (b + 28) * a := by ring
        _ ≤ TΔ * a ^ 2 * a := by gcongr
    have h2 : 0 < a ^ 2 := by positivity
    nlinarith
  · -- `x > Λ^b`: Corollary 2.14
    have hfirst : Λ ^ 28 * MΔ ≤ MΔ * P2 / 2 * a := by
      have : 2 * Λ ^ 28 ≤ P2 * a := by
        calc 2 * Λ ^ 28 ≤ Λ ^ 6 * Λ ^ 28 := by
              gcongr; calc (2 : ℝ) ≤ Λ := by linarith
                _ ≤ Λ ^ 6 := le_self_pow₀ hΛ1 (by norm_num)
          _ = Λ ^ 34 := by ring
          _ ≤ P2 * a := hP2
      nlinarith
    have hxθ : x = x ^ θ * x ^ (1 - θ) := by
      rw [← Real.rpow_add hx0]; simp
    have hB : Λ ^ 60 ≤ x ^ (1 - θ) := by
      have h1 : (Λ ^ b) ^ (1 - θ) ≤ x ^ (1 - θ) :=
        Real.rpow_le_rpow (by positivity) hxB.le (by linarith)
      have h2 : (Λ ^ b) ^ (1 - θ) = Λ ^ ((b : ℝ) * (1 - θ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]
      have h3 : Λ ^ (60 : ℝ) ≤ Λ ^ ((b : ℝ) * (1 - θ)) := Real.rpow_le_rpow_of_exponent_le hΛ1 hb
      have h4 : Λ ^ (60 : ℝ) = Λ ^ 60 := by norm_cast
      calc Λ ^ 60 = Λ ^ (60 : ℝ) := h4.symm
        _ ≤ Λ ^ ((b : ℝ) * (1 - θ)) := h3
        _ = (Λ ^ b) ^ (1 - θ) := h2.symm
        _ ≤ x ^ (1 - θ) := h1
    have hL7 : (Λ ^ 7) ^ θ ≤ Λ ^ 7 := by
      have := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hΛ1 : 1 ≤ Λ ^ 7) hθ1.le
      simpa using this
    have hsecond : Λ ^ 28 * MΔ ≤ MΔ ^ 2 / (21600 * m * Λ ^ 6 * (Λ ^ 7 * MΔ * a) ^ θ) * a := by
      have hxθ0 : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
      have hL7θ : 0 < (Λ ^ 7) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
      have hsplit : (Λ ^ 7 * MΔ * a) ^ θ = (Λ ^ 7) ^ θ * x ^ θ := by
        rw [mul_assoc, Real.mul_rpow (by positivity) hx0.le]
      rw [hsplit]
      have hm0 : 0 < m := by linarith
      have hden : 0 < 21600 * m * Λ ^ 6 * ((Λ ^ 7) ^ θ * x ^ θ) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hc : 21600 * m ≤ Λ ^ 2 := by
        calc 21600 * m ≤ Λ * Λ := mul_le_mul (by linarith) hm hm0.le hΛ0.le
          _ = Λ ^ 2 := by ring
      have e : MΔ ^ 2 * a = x ^ (1 - θ) * (MΔ * x ^ θ) := by
        calc MΔ ^ 2 * a = MΔ * x := by rw [hx]; ring
          _ = MΔ * (x ^ θ * x ^ (1 - θ)) := by rw [← hxθ]
          _ = x ^ (1 - θ) * (MΔ * x ^ θ) := by ring
      rw [e]
      have hMx : 0 < MΔ * x ^ θ := by positivity
      calc Λ ^ 28 * MΔ * (21600 * m * Λ ^ 6 * ((Λ ^ 7) ^ θ * x ^ θ))
          = Λ ^ 28 * (21600 * m) * Λ ^ 6 * (Λ ^ 7) ^ θ * (MΔ * x ^ θ) := by ring
        _ ≤ Λ ^ 28 * Λ ^ 2 * Λ ^ 6 * Λ ^ 7 * (MΔ * x ^ θ) := by gcongr
        _ = Λ ^ 43 * (MΔ * x ^ θ) := by ring
        _ ≤ Λ ^ 60 * (MΔ * x ^ θ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ1 (by norm_num)) hMx.le
        _ ≤ x ^ (1 - θ) * (MΔ * x ^ θ) := by gcongr
    have hmin : Λ ^ 28 * MΔ ≤ min (MΔ * P2 / 2) (MΔ ^ 2 / (21600 * m * Λ ^ 6 * (Λ ^ 7 * MΔ * a) ^ θ)) * a := by
      rcases min_cases (MΔ * P2 / 2) (MΔ ^ 2 / (21600 * m * Λ ^ 6 * (Λ ^ 7 * MΔ * a) ^ θ)) with h | h
      · rw [h.1]; exact hfirst
      · rw [h.1]; exact hsecond
    exact hmin.trans (mul_le_mul_of_nonneg_right hCor ha.le)

end

end Kolmogorov.PointToSet
