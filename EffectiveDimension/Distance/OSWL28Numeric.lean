/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Level

/-! # OSW Lemma 2.8: the numerical conditions at a small scale

The hypotheses of `heavy_level_small` with the parameters of OSW (proof of Lemma 2.8):
`a = δ^η`, `b = δ^{σ+3η}`, `w = δ^κ`, `E = δ^{-ε}`, `J_d = 3n`, `J_c = n`, at a level `n` where
`2^{40} C² K² n² ≤ δ^{-η}` (`OSWNum`). Each condition reduces to `const ≤ δ^{-γ}` with `γ ≥ η`.

* `oswOverlap_le`, `one_le_oswOverlap`: `1 ≤ M ≤ 1170 C`;
* `OSWNum.ge`: `2^{40} C² K² n² ≤ δ^{-γ}` for `γ ≥ η`;
* `num_hn`, `num_hw`, `num_hJd`, `num_hEd`, `num_hD`, `num_hdisp`, `num_hball`, `num_hconc`, `num_hMb`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

theorem oswOverlap_le {C : ℝ} (hC : 1 ≤ C) : (oswOverlap C : ℝ) ≤ 1170 * C := by
  unfold oswOverlap
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 18 * (64 * C + 1))
  linarith

theorem one_le_oswOverlap {C : ℝ} (hC : 1 ≤ C) : (1 : ℝ) ≤ oswOverlap C := by
  rw [Nat.one_le_cast]; unfold oswOverlap; exact Nat.floor_pos.2 (by nlinarith)

theorem rpow_eq_mul_of_eq {δ : ℝ} (hδ : 0 < δ) {x y z : ℝ} (h : x = y + z) : δ ^ x = δ ^ y * δ ^ z := by
  rw [h, Real.rpow_add hδ]

theorem rpow_pow_eq' {δ : ℝ} (hδ : 0 ≤ δ) (η : ℝ) (k : ℕ) : (δ ^ η) ^ k = δ ^ (k * η) := by
  rw [← Real.rpow_mul_natCast hδ, mul_comm]

/-- The standing numerical assumption at level `n`, `δ = 2⁻ⁿ`. -/
structure OSWNum (δ η C K : ℝ) (n : ℕ) : Prop where
  δ0 : 0 < δ
  δ1 : δ ≤ 1
  η0 : 0 < η
  C1 : 1 ≤ C
  K1 : 1 ≤ K
  n1 : 1 ≤ n
  mas : 2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ δ ^ (-η)

namespace OSWNum

variable {δ η C K : ℝ} {n : ℕ}

theorem ge (H : OSWNum δ η C K n) {γ : ℝ} (h : η ≤ γ) : 2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ≤ δ ^ (-γ) :=
  H.mas.trans (Real.rpow_le_rpow_of_exponent_ge H.δ0 H.δ1 (by linarith))

theorem pos_of (H : OSWNum δ η C K n) (γ : ℝ) : 0 < δ ^ γ := Real.rpow_pos_of_pos H.δ0 γ

/-- `C K² n ≤ C² K² n²` and `1 ≤ C K² n²`. -/
theorem poly (H : OSWNum δ η C K n) :
    1 ≤ C * K ^ 2 * (n : ℝ) ^ 2 ∧ C * K ^ 2 * (n : ℝ) ≤ C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 ∧
      C * K ^ 2 * (n : ℝ) ^ 2 ≤ C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.n1
  have hC := H.C1
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ H.K1
  have hn2 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  have h1 : 1 ≤ C * K ^ 2 := one_le_mul_of_one_le_of_one_le hC hK2
  refine ⟨one_le_mul_of_one_le_of_one_le h1 hn2, ?_, ?_⟩
  · have : (n : ℝ) ≤ n ^ 2 := by nlinarith
    calc C * K ^ 2 * (n : ℝ) ≤ C * K ^ 2 * n ^ 2 := by gcongr
      _ ≤ C * K ^ 2 * n ^ 2 * C := le_mul_of_one_le_right (by positivity) hC
      _ = _ := by ring
  · calc C * K ^ 2 * (n : ℝ) ^ 2 ≤ C * K ^ 2 * n ^ 2 * C := le_mul_of_one_le_right (by positivity) hC
      _ = _ := by ring

end OSWNum

variable {δ η C K : ℝ} {n : ℕ}

theorem num_hn (H : OSWNum δ η C K n) (hη1 : η ≤ 1) : 32 * δ ≤ 1 / C := by
  have h := H.ge hη1
  rw [Real.rpow_neg_one] at h
  obtain ⟨p1, -, p3⟩ := H.poly
  have hC := H.C1
  have h32 : 32 * C ≤ δ⁻¹ := by nlinarith
  have := mul_le_mul_of_nonneg_right h32 H.δ0.le
  rw [inv_mul_cancel₀ H.δ0.ne'] at this
  rw [le_div_iff₀ (by linarith)]; linarith

theorem num_hw (H : OSWNum δ η C K n) {κ : ℝ} (hκ : η ≤ 1 - κ) : 32 * δ ≤ δ ^ κ := by
  have h := H.ge hκ
  obtain ⟨p1, -, p3⟩ := H.poly
  have h32 : 32 ≤ δ ^ (-(1 - κ)) := by nlinarith
  rw [rpow_eq_mul_of_eq H.δ0 (show κ = 1 + -(1 - κ) by ring), Real.rpow_one]
  nlinarith [H.δ0]

theorem num_hJd (H : OSWNum (FrostmanDyadic.side n) η C K n) (hη : η ≤ 1 - η) :
    2 * (4 : ℝ) ^ n ≤ FrostmanDyadic.side n ^ η / 2 * 2 ^ (3 * n) := by
  set δ := FrostmanDyadic.side n
  have h := H.ge hη
  obtain ⟨p1, -, p3⟩ := H.poly
  have h4 : 4 ≤ δ ^ (-(1 - η)) := by nlinarith
  have ht : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have e4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e8 : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm]
  rw [rpow_eq_mul_of_eq H.δ0 (show η = 1 + -(1 - η) by ring), Real.rpow_one, e4, e8]
  set t := (2 : ℝ) ^ n
  have ht0 : 0 < t := by positivity
  have : δ * δ ^ (-(1 - η)) / 2 * t ^ 3 = δ ^ (-(1 - η)) * t ^ 2 / 2 * (δ * t) := by ring
  rw [this, ht, mul_one]
  nlinarith [sq_nonneg t]

theorem num_hEd (H : OSWNum δ η C K n) {s ε : ℝ} (hs1 : s ≤ 1) (hε : η ≤ ε - η) :
    4 * (3 ^ s * C) * ((3 * n : ℕ) : ℝ) / (δ ^ η / 2) ≤ δ ^ (-ε) := by
  have h := H.ge hε
  obtain ⟨p1, p2, p3⟩ := H.poly
  have h3 : (3 : ℝ) ^ s ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs1
  have h30 : 0 ≤ (3 : ℝ) ^ s := by positivity
  have hC := H.C1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : 24 * (3 ^ s * C) * n ≤ δ ^ (-(ε - η)) := by
    have : 24 * (3 ^ s * C) * n ≤ 72 * (C * K ^ 2 * n) := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ H.K1
      have hCn : (0 : ℝ) ≤ C * n := by have : (0:ℝ) ≤ C := by linarith
                                       positivity
      have e1 : C * n ≤ C * K ^ 2 * n := by
        have := mul_le_mul_of_nonneg_left hK2 hCn; nlinarith
      have e2 : 24 * (3 ^ s * C) * n = 24 * 3 ^ s * (C * n) := by ring
      have e3 : 24 * 3 ^ s * (C * n) ≤ 24 * 3 * (C * n) := by gcongr
      nlinarith
    nlinarith
  have ha := H.pos_of η
  rw [rpow_eq_mul_of_eq H.δ0 (show -ε = -(ε - η) + -η by ring), Real.rpow_neg H.δ0.le η]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have : δ ^ (-(ε - η)) * (δ ^ η)⁻¹ * (δ ^ η / 2) = δ ^ (-(ε - η)) / 2 := by field_simp
  rw [this]; linarith

theorem num_hD (H : OSWNum δ η C K n) {σ ε : ℝ} (hσ1 : σ ≤ 1) (hε : η ≤ ε - 4 * η) :
    2 * (2 * oswOverlap C * K ^ 2 * 96 ^ σ * δ ^ σ / (δ ^ (σ + 3 * η) * δ ^ η)) ≤ δ ^ (-ε) := by
  have h := H.ge hε
  obtain ⟨p1, p2, p3⟩ := H.poly
  have hM := oswOverlap_le H.C1
  have hM1 := one_le_oswOverlap H.C1
  have h96 : (96 : ℝ) ^ σ ≤ 96 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 96) hσ1
  have h960 : 0 ≤ (96 : ℝ) ^ σ := by positivity
  set g := δ ^ (-(ε - 4 * η))
  set M : ℝ := (oswOverlap C : ℝ)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ H.K1
  have hc : 4 * M * K ^ 2 * 96 ^ σ ≤ g := by
    have hC0 : 0 ≤ C := by linarith [H.C1]
    have e1 : 4 * M * K ^ 2 * 96 ^ σ ≤ 4 * (1170 * C) * K ^ 2 * 96 := by gcongr
    have e2 : C * K ^ 2 ≤ C * K ^ 2 * (n : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast H.n1))
    nlinarith
  have ha : 0 < δ ^ η := H.pos_of η
  have hp : 0 < δ ^ σ := H.pos_of σ
  have hb : δ ^ (σ + 3 * η) = δ ^ σ * (δ ^ η) ^ 3 := by
    rw [rpow_pow_eq' H.δ0.le, ← Real.rpow_add H.δ0]; push_cast; ring_nf
  have hE : δ ^ (-ε) = g / (δ ^ η) ^ 4 := by
    rw [eq_div_iff (by positivity), rpow_pow_eq' H.δ0.le, ← Real.rpow_add H.δ0]; push_cast; congr 1; ring
  rw [hb, hE, show 2 * (2 * M * K ^ 2 * 96 ^ σ * δ ^ σ / (δ ^ σ * (δ ^ η) ^ 3 * δ ^ η)) =
      4 * M * K ^ 2 * 96 ^ σ / (δ ^ η) ^ 4 by field_simp; ring]
  exact div_le_div_of_nonneg_right hc (by positivity)

theorem num_hdisp (H : OSWNum δ η C K n) {σ ε κ : ℝ} (hκ : 0 ≤ κ) (hε : η ≤ ε - 6 * η - κ) :
    18 * (64 / δ ^ κ + 1) < δ ^ (-(2 * σ + ε)) * (δ ^ (σ + 3 * η) / 4) ^ 2 := by
  have h := H.ge hε
  obtain ⟨p1, p2, p3⟩ := H.poly
  set g := δ ^ (-(ε - 6 * η - κ))
  have hg : 18720 < g := by nlinarith
  set v := δ ^ (-κ)
  have hv1 : 1 ≤ v := Real.one_le_rpow_of_pos_of_le_one_of_nonpos H.δ0 H.δ1 (by linarith)
  have hw : δ ^ κ = v⁻¹ := by simp only [v]; rw [Real.rpow_neg H.δ0.le, inv_inv]
  have e : δ ^ (-(2 * σ + ε)) * (δ ^ (σ + 3 * η) / 4) ^ 2 = g * v / 16 := by
    have e1 : δ ^ (-(2 * σ + ε)) * (δ ^ (σ + 3 * η) * δ ^ (σ + 3 * η)) = g * v := by
      rw [← Real.rpow_add H.δ0, ← Real.rpow_add H.δ0, ← Real.rpow_add H.δ0]; congr 1; ring
    rw [← e1]; ring
  rw [e, hw, div_inv_eq_mul]
  nlinarith

theorem num_hball (H : OSWNum δ η C K n) {σ s : ℝ} (hs1 : s ≤ 1) (hγ : η ≤ s - σ - 3 * η) :
    C * (64 * δ) ^ s ≤ δ ^ (σ + 3 * η) / 8 := by
  have h := H.ge hγ
  obtain ⟨p1, p2, p3⟩ := H.poly
  have hC := H.C1
  set g := δ ^ (-(s - σ - 3 * η))
  have hg : 512 * C ≤ g := by nlinarith
  have h64 : (64 : ℝ) ^ s ≤ 64 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hs1
  have hds := H.pos_of s
  rw [Real.mul_rpow (by norm_num) H.δ0.le,
    rpow_eq_mul_of_eq H.δ0 (show σ + 3 * η = s + -(s - σ - 3 * η) by ring)]
  have : C * (64 ^ s * δ ^ s) ≤ C * (64 * δ ^ s) := by gcongr
  nlinarith

theorem num_hMb {M K₁ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 2 * M ≤ K₁) :
    M * δ ^ (σ + 3 * η) ≤ K₁ * δ ^ (σ + η) * (δ ^ η / 2) := by
  have ha1 : δ ^ η ≤ 1 := Real.rpow_le_one hδ0.le hδ1 hη
  have ha0 : 0 < δ ^ η := Real.rpow_pos_of_pos hδ0 η
  have hp0 : 0 < δ ^ (σ + η) := Real.rpow_pos_of_pos hδ0 _
  rw [rpow_eq_mul_of_eq hδ0 (show σ + 3 * η = (σ + η) + η + η by ring), Real.rpow_add hδ0]
  have h1 : M * (δ ^ (σ + η) * δ ^ η * δ ^ η) ≤ M * (δ ^ (σ + η) * δ ^ η) := by
    have := mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ δ ^ (σ + η) * δ ^ η)
    rw [mul_one] at this; exact mul_le_mul_of_nonneg_left this hM
  have h2 : M * (δ ^ (σ + η) * δ ^ η) ≤ K₁ * δ ^ (σ + η) * (δ ^ η / 2) := by
    have := mul_le_mul_of_nonneg_right hK₁ (by positivity : 0 ≤ δ ^ (σ + η) * δ ^ η)
    nlinarith
  linarith

theorem num_hconc (H : OSWNum δ η C K n) {σ s κ : ℝ} (hσs : σ ≤ s) (hs1 : s ≤ 1)
    (hγ : η ≤ κ * (s - σ) - 8 * η) :
    ((n : ℕ) : ℝ) * (12 * 2 ^ s * 1536 ^ σ * C * K * δ ^ σ * (8 * δ ^ κ) ^ (s - σ) /
      (δ ^ (σ + 3 * η) / 4 / (2 * (n : ℝ)))) <
      δ ^ η * δ ^ (σ + 3 * η) / (16 * oswOverlap C * K * (8 * δ) ^ σ) * (δ ^ η / 2) := by
  have h := H.ge hγ
  obtain ⟨p1, p2, p3⟩ := H.poly
  have hC := H.C1
  have hK := H.K1
  have hM := oswOverlap_le H.C1
  have hM1 := one_le_oswOverlap H.C1
  set M : ℝ := (oswOverlap C : ℝ)
  set g := δ ^ (-(κ * (s - σ) - 8 * η))
  have ha : 0 < δ ^ η := H.pos_of η
  have hp : 0 < δ ^ σ := H.pos_of σ
  set a := δ ^ η
  set p := δ ^ σ
  have hg : 0 < g := H.pos_of _
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.n1
  have hb : δ ^ (σ + 3 * η) = p * a ^ 3 := by
    rw [rpow_pow_eq' H.δ0.le, ← Real.rpow_add H.δ0]; push_cast; ring_nf
  have hW : (δ ^ κ) ^ (s - σ) = a ^ 8 / g := by
    rw [← Real.rpow_mul H.δ0.le, rpow_pow_eq' H.δ0.le, eq_div_iff hg.ne', ← Real.rpow_add H.δ0]
    push_cast; congr 1; ring
  rw [hb, Real.mul_rpow (by norm_num) (Real.rpow_nonneg H.δ0.le κ), hW, Real.mul_rpow (by norm_num) H.δ0.le]
  set Z := 2 ^ s * 1536 ^ σ * (8 : ℝ) ^ (s - σ) * C * K
  have e1 : (n : ℝ) * (12 * 2 ^ s * 1536 ^ σ * C * K * p * (8 ^ (s - σ) * (a ^ 8 / g)) /
      (p * a ^ 3 / 4 / (2 * n))) = 96 * n ^ 2 * Z * a ^ 5 / g := by
    simp only [Z]; field_simp; ring
  have e2 : a * (p * a ^ 3) / (16 * M * K * (8 ^ σ * p)) * (a / 2) = a ^ 5 / (32 * M * K * 8 ^ σ) := by
    field_simp; ring
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  rw [e1, e2, div_lt_div_iff₀ hg (by positivity)]
  have h2s : (2 : ℝ) ^ s ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
  have h1536 : (1536 : ℝ) ^ σ ≤ 1536 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1536) (hσs.trans hs1)
  have h8 : (8 : ℝ) ^ (s - σ) * 8 ^ σ ≤ 8 := by
    rw [← Real.rpow_add (by norm_num), sub_add_cancel]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hs1
  have hZ : Z * 8 ^ σ ≤ 2 * 1536 * 8 * C * K := by
    have : Z * 8 ^ σ = 2 ^ s * 1536 ^ σ * (8 ^ (s - σ) * 8 ^ σ) * C * K := by simp only [Z]; ring
    rw [this]; gcongr
  have hkey : 96 * n ^ 2 * Z * (32 * M * K * 8 ^ σ) < g := by
    have : 96 * n ^ 2 * Z * (32 * M * K * 8 ^ σ) = 96 * 32 * (n ^ 2 * M * K) * (Z * 8 ^ σ) := by ring
    rw [this]
    have h0 : 0 ≤ (n : ℝ) ^ 2 * M * K := by positivity
    have : 96 * 32 * ((n : ℝ) ^ 2 * M * K) * (Z * 8 ^ σ) ≤
        96 * 32 * ((n : ℝ) ^ 2 * (1170 * C) * K) * (2 * 1536 * 8 * C * K) := by gcongr
    have hfin : 96 * 32 * ((n : ℝ) ^ 2 * (1170 * C) * K) * (2 * 1536 * 8 * C * K) <
        2 ^ 40 * C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 := by
      have hpos : 0 < C ^ 2 * K ^ 2 * (n : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have ha5 : 0 < a ^ 5 := by positivity
  nlinarith

end Kolmogorov.PointToSet
