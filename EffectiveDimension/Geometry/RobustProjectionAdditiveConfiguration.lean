/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionCells51
import EffectiveDimension.Geometry.RobustProjectionTransfer
import EffectiveDimension.Geometry.RobustProjectionCoords

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: the additive configuration

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. Given three
`ρ`-separated directions `t₁, t₂, t₃ ∈ [−1,1]` and a cell set `P₃` whose projections in these directions
have measure `≤ T` and whose projected measures in directions `t₁, t₂` have bounded energy, we apply
Lemma 2.7 to `U = λ₁ p_{t₁}` and then to `V = λ₂ p_{t₂}` (`p_{t₃} = U + V`), pass to cell indices and apply
Balog–Szemerédi–Gowers. The output is a pair of index sets `A' ⊆ S₁`, `B' ⊆ S₂` (the line pieces of
Lemma 2.7, with their Lebesgue non-concentration) and a set `F` of squares whose indices lie in
`A' × B'`, with all sizes comparable to `N = T/δ` up to a single loss factor `Ξ` and with
`|A' + B'|⁵ N ≤ Ξ⁶⁰ |A'|² |B'|² |F|`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-! ### The coefficients of the three-direction coordinates -/

/-- The coefficient vector of `coordU t₁ t₂ t₃ = λ₁ p_{t₁}`. -/
noncomputable def coordC (t₁ t₂ t₃ : ℝ) : ℝ × ℝ := (coordLam t₁ t₂ t₃, coordLam t₁ t₂ t₃ * t₁)

theorem coordU_eq_linForm (t₁ t₂ t₃ : ℝ) : coordU t₁ t₂ t₃ = linForm (coordC t₁ t₂ t₃) := rfl

theorem linForm_coordC (t₁ t₂ t₃ : ℝ) (z : ℝ × ℝ) :
    linForm (coordC t₁ t₂ t₃) z = coordLam t₁ t₂ t₃ * bourgainProj t₁ z := by
  simp only [linForm, coordC, bourgainProj]; ring

theorem coordC_add {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) :
    coordC t₁ t₂ t₃ + coordC t₂ t₁ t₃ = (1, t₃) := by
  have h1 : t₁ - t₂ ≠ 0 := sub_ne_zero.2 h12
  have h2 : t₂ - t₁ ≠ 0 := sub_ne_zero.2 h12.symm
  ext
  · simp only [coordC, coordLam, Prod.fst_add]; field_simp; ring
  · simp only [coordC, coordLam, Prod.snd_add]; field_simp; ring

theorem linForm_one (t : ℝ) : linForm ((1 : ℝ), t) = bourgainProj t := (bourgainProj_eq_linForm t).symm

theorem formDet_coordC (t₁ t₂ t₃ : ℝ) :
    formDet (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃) =
      coordLam t₁ t₂ t₃ * coordLam t₂ t₁ t₃ * (t₂ - t₁) := by
  simp only [formDet, coordC]; ring

section Bounds

variable {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1)
  (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1) (h12 : ρ ≤ |t₂ - t₁|)
  (h23 : ρ ≤ |t₃ - t₂|)
include hρ ht₁ ht₂ ht₃ h12 h23

theorem abs_coordLam_bounds : ρ / 2 ≤ |coordLam t₁ t₂ t₃| ∧ |coordLam t₁ t₂ t₃| ≤ 2 / ρ := by
  have a12 : |t₁ - t₂| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have a32 : |t₃ - t₂| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht₃.1, ht₃.2, ht₂.1, ht₂.2]
  have b12 : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have hpos : 0 < |t₁ - t₂| := hρ.trans_le b12
  rw [coordLam, abs_div]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_div_iff₀ hpos hρ]; nlinarith

theorem formWidth_coordC_le : formWidth (coordC t₁ t₂ t₃) ≤ 4 / ρ := by
  obtain ⟨-, hu⟩ := abs_coordLam_bounds hρ ht₁ ht₂ ht₃ h12 h23
  have ht : |t₁| ≤ 1 := abs_le.2 ⟨ht₁.1, ht₁.2⟩
  simp only [formWidth, coordC, abs_mul]
  have h0 := abs_nonneg (coordLam t₁ t₂ t₃)
  have : |coordLam t₁ t₂ t₃| * |t₁| ≤ |coordLam t₁ t₂ t₃| := by nlinarith
  have : 2 / ρ + 2 / ρ = 4 / ρ := by ring
  linarith

end Bounds

theorem rpow_neg_le_two_div {ρ a s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : ρ / 2 ≤ a) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) : a ^ (-s) ≤ 2 / ρ := by
  have h2 : 0 < ρ / 2 := by positivity
  calc a ^ (-s) ≤ (ρ / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos h2 ha (by linarith)
    _ = (2 / ρ) ^ s := by
        rw [Real.rpow_neg h2.le, ← Real.inv_rpow h2.le, inv_div]
    _ ≤ (2 / ρ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by rw [le_div_iff₀ hρ]; linarith) hs1
    _ = 2 / ρ := Real.rpow_one _

theorem volume_linForm_smul_image (a : ℝ) (c : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    volume (linForm (a • c) '' X) = ENNReal.ofReal |a| * volume (linForm c '' X) := by
  have : linForm (a • c) '' X = a • (linForm c '' X) := by
    rw [← image_smul, image_image]
    congr 1; funext z
    simp only [linForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, Measure.addHaar_smul, Module.finrank_self, pow_one]

theorem projVol_mono {Q P : Finset (ℤ × ℤ)} (h : Q ⊆ P) (t : ℝ) : projVol δ Q t ≤ projVol δ P t :=
  ENNReal.toReal_mono (volume_proj_lt_top δ P t).ne
    (measure_mono (image_mono (cellUnion2_mono h)))

/-- The cells of a projected cell set: `|S| ≤ 2 N_δ(λ p_t(E)) ≤ 24 T / (ρ δ)`. -/
theorem deltaCount_coord_le (hδ : 0 < δ) {ρ a t T : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : ρ / 2 ≤ |a|) (ha' : |a| ≤ 2 / ρ) (Q : Finset (ℤ × ℤ)) (hT : projVol δ Q t ≤ T) :
    (deltaCount δ (linForm (a, a * t) '' cellUnion2 δ Q) : ℝ) ≤ 12 / ρ * (T / δ) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, abs_zero] at ha; linarith
  have h := deltaCount_linForm_le hδ (a, a * t) ha0 Q
  have e : (a, a * t) = a • ((1 : ℝ), t) := by simp [Prod.smul_mk]
  have hvol : (volume (linForm (a, a * t) '' cellUnion2 δ Q)).toReal = |a| * projVol δ Q t := by
    rw [e, volume_linForm_smul_image, linForm_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (abs_nonneg a)]; rfl
  rw [hvol] at h
  simp only at h
  set n := (deltaCount δ (linForm (a, a * t) '' cellUnion2 δ Q) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hpv : 0 ≤ projVol δ Q t := ENNReal.toReal_nonneg
  have hT0 : 0 ≤ T := hpv.trans hT
  have hapos : 0 < |a| := abs_pos.2 ha0
  have key : δ * n ≤ 12 / ρ * T := by
    have h12 : 6 * T ≤ 12 / ρ * T := by
      have : 6 ≤ 12 / ρ := by rw [le_div_iff₀ hρ]; linarith
      nlinarith
    rcases le_total |a| 1 with h1 | h1
    · rw [min_eq_left h1] at h
      have : |a| * (δ * n) ≤ |a| * (6 * T) := by nlinarith
      have := le_of_mul_le_mul_left this hapos
      linarith
    · rw [min_eq_right h1] at h
      have : 6 * (|a| * projVol δ Q t) ≤ 6 * (2 / ρ * T) := by gcongr
      have e : 6 * (2 / ρ * T) = 12 / ρ * T := by ring
      linarith
  rw [mul_div_assoc', le_div_iff₀ hδ]
  linarith

/-- The arithmetic of the configuration: all sizes against `N`, with one loss factor. -/
theorem robustProjection_additiveConfiguration_arith {N u J Γ fr K a b a' b' f σ s₁ s₂ : ℝ} (hN : 0 < N) (hu : 1 ≤ u) (hJ : 1 ≤ J)
    (hΓ : 1 ≤ Γ) (hfr0 : 0 ≤ fr) (hfr : fr ≤ 801 * u ^ 5) (hK : 1 ≤ K)
    (hKb : K ≤ 576 * u ^ 2 * (16 * J ^ 2 * Γ * fr ^ 2))
    (hD1 : N ^ 2 ≤ 16 * J ^ 2 * Γ * fr ^ 2 * (a * b))
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ s₁) (hs₁ : s₁ ≤ 24 * u * N) (hb : b ≤ s₂)
    (hs₂ : s₂ ≤ 24 * u * N) (ha'0 : 0 ≤ a') (hb'0 : 0 ≤ b') (hf0 : 0 ≤ f) (hσ0 : 0 ≤ σ)
    (h1 : a ≤ 6 * K * a') (h2 : b ≤ 4 * K * b') (h3 : a * b ≤ 24 * K ^ 2 * f)
    (h4 : σ * (a * b) ≤ 12288 * K ^ 5 * (300 * u ^ 2 * N) ^ 3) :
    s₁ ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) * N ∧ s₂ ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) * N ∧
      s₁ ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) ^ 4 * a' ∧ s₂ ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) ^ 4 * b' ∧
      N ^ 2 ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) ^ 4 * f ∧
      σ ^ 5 * N ≤ (10 ^ 10 * J ^ 2 * Γ * u ^ 12) ^ 60 * (a' ^ 2 * b' ^ 2 * f) := by
  set Ξ := 10 ^ 10 * J ^ 2 * Γ * u ^ 12 with hΞdef
  set G1 := 16 * J ^ 2 * Γ * fr ^ 2 with hG1def
  have hu0 : 0 ≤ u := by linarith
  have hu12 : u ^ 10 ≤ u ^ 12 := pow_le_pow_right₀ hu (by norm_num)
  have hJ2 : 1 ≤ J ^ 2 := one_le_pow₀ hJ
  have hJΓ : 1 ≤ J ^ 2 * Γ := one_le_mul_of_one_le_of_one_le hJ2 hΓ
  have hu1 : 1 ≤ u ^ 12 := one_le_pow₀ hu
  have hΞ1 : 10 ^ 10 ≤ Ξ := by
    have : 1 ≤ J ^ 2 * Γ * u ^ 12 := one_le_mul_of_one_le_of_one_le hJΓ hu1
    rw [hΞdef]; nlinarith
  have hΞ0 : 0 < Ξ := by linarith
  have h24 : (24 : ℝ) ≤ Ξ := by linarith
  have hΞ1' : 1 ≤ Ξ := by linarith
  have hfr2 : fr ^ 2 ≤ 801 ^ 2 * u ^ 10 := by
    calc fr ^ 2 ≤ (801 * u ^ 5) ^ 2 := pow_le_pow_left₀ hfr0 hfr 2
      _ = 801 ^ 2 * u ^ 10 := by ring
  have hJΓ0 : 0 ≤ J ^ 2 * Γ := by linarith
  have hG1' : G1 ≤ 16 * 801 ^ 2 * (J ^ 2 * Γ) * u ^ 10 := by
    rw [hG1def]
    calc 16 * J ^ 2 * Γ * fr ^ 2 = 16 * (J ^ 2 * Γ) * fr ^ 2 := by ring
      _ ≤ 16 * (J ^ 2 * Γ) * (801 ^ 2 * u ^ 10) := by gcongr
      _ = _ := by ring
  have hG0 : 0 ≤ G1 := by positivity
  have hW : 576 * u ^ 2 * G1 ≤ Ξ := by
    calc 576 * u ^ 2 * G1 ≤ 576 * u ^ 2 * (16 * 801 ^ 2 * (J ^ 2 * Γ) * u ^ 10) := by gcongr
      _ = 576 * 16 * 801 ^ 2 * (J ^ 2 * Γ * u ^ 12) := by ring
      _ ≤ 10 ^ 10 * (J ^ 2 * Γ * u ^ 12) := by
          gcongr; norm_num
      _ = Ξ := by rw [hΞdef]; ring
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hG1Ξ : G1 ≤ Ξ := by nlinarith
  have hKΞ : K ≤ Ξ := hKb.trans hW
  have h24u : 24 * u ≤ Ξ := by
    have : u ≤ u ^ 12 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 12 := pow_le_pow_right₀ hu (by norm_num)
    have h2 : u ^ 12 ≤ J ^ 2 * Γ * u ^ 12 := le_mul_of_one_le_left (by positivity) hJΓ
    calc 24 * u ≤ 10 ^ 10 * (J ^ 2 * Γ * u ^ 12) := by
          have : (0:ℝ) ≤ J ^ 2 * Γ * u ^ 12 := by positivity
          nlinarith
      _ = Ξ := by rw [hΞdef]; ring
  -- (O1)
  have o1 : s₁ ≤ Ξ * N := hs₁.trans (by gcongr)
  have o2 : s₂ ≤ Ξ * N := hs₂.trans (by gcongr)
  -- `N ≤ 24 u G1 a` and `N ≤ 24 u G1 b`
  have hNa : N ≤ 24 * u * G1 * a := by
    have hb' : b ≤ 24 * u * N := hb.trans hs₂
    have : N * N ≤ (24 * u * G1 * a) * N := by
      calc N * N = N ^ 2 := by ring
        _ ≤ G1 * (a * b) := hD1
        _ = (G1 * a) * b := by ring
        _ ≤ (G1 * a) * (24 * u * N) := mul_le_mul_of_nonneg_left hb' (mul_nonneg hG0 ha0)
        _ = (24 * u * G1 * a) * N := by ring
    exact le_of_mul_le_mul_right this hN
  have hNb : N ≤ 24 * u * G1 * b := by
    have ha' : a ≤ 24 * u * N := ha.trans hs₁
    have : N * N ≤ (24 * u * G1 * b) * N := by
      calc N * N = N ^ 2 := by ring
        _ ≤ G1 * (a * b) := hD1
        _ = (G1 * b) * a := by ring
        _ ≤ (G1 * b) * (24 * u * N) := mul_le_mul_of_nonneg_left ha' (mul_nonneg hG0 hb0)
        _ = (24 * u * G1 * b) * N := by ring
    exact le_of_mul_le_mul_right this hN
  have hK0 : 0 ≤ K := by linarith
  have hΞsq : 6 ≤ Ξ ^ 2 := by
    calc (6:ℝ) ≤ 24 * 1 := by norm_num
      _ ≤ Ξ * Ξ := mul_le_mul h24 hΞ1' (by norm_num) hΞ0.le
      _ = Ξ ^ 2 := by ring
  have hΞ2 : Ξ * 6 ≤ Ξ ^ 3 := by
    calc Ξ * 6 ≤ Ξ * Ξ ^ 2 := by gcongr
      _ = Ξ ^ 3 := by ring
  have o3 : s₁ ≤ Ξ ^ 4 * a' := by
    calc s₁ ≤ 24 * u * N := hs₁
      _ ≤ 24 * u * (24 * u * G1 * a) := by gcongr
      _ = (576 * u ^ 2 * G1) * a := by ring
      _ ≤ Ξ * (6 * K * a') := by gcongr
      _ ≤ Ξ * (6 * Ξ * a') := by gcongr
      _ = (Ξ * 6) * Ξ * a' := by ring
      _ ≤ Ξ ^ 3 * Ξ * a' := by gcongr
      _ = Ξ ^ 4 * a' := by ring
  have o4 : s₂ ≤ Ξ ^ 4 * b' := by
    calc s₂ ≤ 24 * u * N := hs₂
      _ ≤ 24 * u * (24 * u * G1 * b) := by gcongr
      _ = (576 * u ^ 2 * G1) * b := by ring
      _ ≤ Ξ * (4 * K * b') := by gcongr
      _ ≤ Ξ * (6 * Ξ * b') := by gcongr; linarith
      _ = (Ξ * 6) * Ξ * b' := by ring
      _ ≤ Ξ ^ 3 * Ξ * b' := by gcongr
      _ = Ξ ^ 4 * b' := by ring
  have o5 : N ^ 2 ≤ Ξ ^ 4 * f := by
    calc N ^ 2 ≤ G1 * (a * b) := hD1
      _ ≤ Ξ * (24 * K ^ 2 * f) := by gcongr
      _ ≤ Ξ * (24 * Ξ ^ 2 * f) := by gcongr
      _ = (Ξ * 24) * Ξ ^ 2 * f := by ring
      _ ≤ (Ξ * Ξ) * Ξ ^ 2 * f := by gcongr
      _ = Ξ ^ 4 * f := by ring
  refine ⟨o1, o2, o3, o4, o5, ?_⟩
  -- (O6)
  set X := a * b with hXdef
  set W := a' ^ 2 * b' ^ 2 * f with hWdef
  have hX0 : 0 ≤ X := mul_nonneg ha0 hb0
  have hW0 : 0 ≤ W := by positivity
  have hXab : X ≤ 24 * K ^ 2 * (a' * b') := by
    calc X = a * b := rfl
      _ ≤ (6 * K * a') * (4 * K * b') := mul_le_mul h1 h2 hb0 (by positivity)
      _ = 24 * K ^ 2 * (a' * b') := by ring
  have hX3 : X ^ 3 ≤ 13824 * K ^ 6 * W := by
    calc X ^ 3 = X ^ 2 * X := by ring
      _ ≤ (24 * K ^ 2 * (a' * b')) ^ 2 * (24 * K ^ 2 * f) := by
          gcongr
      _ = 13824 * K ^ 6 * W := by rw [hWdef]; ring
  set Z := 12288 * K ^ 5 * (300 * u ^ 2 * N) ^ 3 with hZdef
  have hσX5 : (σ * X) ^ 5 ≤ Z ^ 5 := pow_le_pow_left₀ (mul_nonneg hσ0 hX0) h4 5
  have hN16 : N ^ 16 ≤ G1 ^ 8 * X ^ 8 := by
    calc N ^ 16 = (N ^ 2) ^ 8 := by ring
      _ ≤ (G1 * X) ^ 8 := pow_le_pow_left₀ (by positivity) hD1 8
      _ = G1 ^ 8 * X ^ 8 := by ring
  have key : σ ^ 5 * N * N ^ 16 ≤
      (12288 ^ 5 * 300 ^ 15 * 13824 * G1 ^ 8 * K ^ 31 * u ^ 30 * W) * N ^ 16 := by
    calc σ ^ 5 * N * N ^ 16 ≤ σ ^ 5 * N * (G1 ^ 8 * X ^ 8) := by gcongr
      _ = G1 ^ 8 * N * ((σ * X) ^ 5 * X ^ 3) := by ring
      _ ≤ G1 ^ 8 * N * (Z ^ 5 * (13824 * K ^ 6 * W)) := by gcongr
      _ = (12288 ^ 5 * 300 ^ 15 * 13824 * G1 ^ 8 * K ^ 31 * u ^ 30 * W) * N ^ 16 := by
          rw [hZdef]; ring
  have hmain := le_of_mul_le_mul_right key (by positivity)
  have hu30 : u ^ 30 ≤ Ξ ^ 3 := by
    have : u ^ 12 ≤ Ξ := by
      have h2 : u ^ 12 ≤ J ^ 2 * Γ * u ^ 12 := le_mul_of_one_le_left (by positivity) hJΓ
      calc u ^ 12 ≤ J ^ 2 * Γ * u ^ 12 := h2
        _ ≤ 10 ^ 10 * (J ^ 2 * Γ * u ^ 12) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = Ξ := by rw [hΞdef]; ring
    calc u ^ 30 ≤ u ^ 36 := pow_le_pow_right₀ hu (by norm_num)
      _ = (u ^ 12) ^ 3 := by ring
      _ ≤ Ξ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
  have hC : (12288 : ℝ) ^ 5 * 300 ^ 15 * 13824 ≤ Ξ ^ 7 := by
    calc (12288 : ℝ) ^ 5 * 300 ^ 15 * 13824 ≤ (10 ^ 10) ^ 7 := by norm_num
      _ ≤ Ξ ^ 7 := pow_le_pow_left₀ (by norm_num) hΞ1 7
  calc σ ^ 5 * N ≤ 12288 ^ 5 * 300 ^ 15 * 13824 * G1 ^ 8 * K ^ 31 * u ^ 30 * W := hmain
    _ ≤ Ξ ^ 7 * Ξ ^ 8 * Ξ ^ 31 * Ξ ^ 3 * W := by
        gcongr
    _ = Ξ ^ 49 * W := by ring
    _ ≤ Ξ ^ 60 * W := by gcongr; norm_num

/-- The single loss factor of the configuration. -/
noncomputable def robustProjectionAdditiveLoss (δ R ρ Γ : ℝ) : ℝ :=
  10 ^ 10 * (bandCount δ (4 * R / ρ) : ℝ) ^ 2 * Γ * (1 / ρ) ^ 12

theorem deltaCount_coordC_le (hδ : 0 < δ) {ρ t₁ t₂ t₃ T : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) (Q : Finset (ℤ × ℤ)) (hT : projVol δ Q t₁ ≤ T) :
    (deltaCount δ (linForm (coordC t₁ t₂ t₃) '' cellUnion2 δ Q) : ℝ) ≤ 12 / ρ * (T / δ) := by
  obtain ⟨hl, hu⟩ := abs_coordLam_bounds hρ ht₁ ht₂ ht₃ h12 h23
  exact deltaCount_coord_le hδ hρ hρ1 hl hu Q hT

theorem abs_bourgainProj_le {t R : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {z : ℝ × ℝ}
    (hz : |z.1| ≤ R ∧ |z.2| ≤ R) : |bourgainProj t z| ≤ 2 * R := by
  have h1 : |t| ≤ 1 := abs_le.2 ⟨ht.1, ht.2⟩
  have h2 : |t * z.2| ≤ R := by
    rw [abs_mul]; nlinarith [abs_nonneg z.2, abs_nonneg t]
  calc |bourgainProj t z| = |z.1 + t * z.2| := rfl
    _ ≤ |z.1| + |t * z.2| := abs_add_le _ _
    _ ≤ 2 * R := by linarith [hz.1]

theorem metricEnergy_coordC_le {ρ t₁ t₂ t₃ s E : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) (hs : 0 < s) (hs1 : s ≤ 1)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hE : metricEnergy (μ.map (bourgainProj t₁)) s ≤ ENNReal.ofReal E) :
    metricEnergy (μ.map (linForm (coordC t₁ t₂ t₃))) s ≤ ENNReal.ofReal (2 / ρ * E) := by
  obtain ⟨hl, hu⟩ := abs_coordLam_bounds hρ ht₁ ht₂ ht₃ h12 h23
  set a := coordLam t₁ t₂ t₃
  have ha0 : a ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hapos : 0 < |a| := abs_pos.2 ha0
  have hmap : μ.map (linForm (coordC t₁ t₂ t₃)) = (μ.map (bourgainProj t₁)).map (fun x => a * x) := by
    rw [Measure.map_map (measurable_const_mul a) (continuous_bourgainProj t₁).measurable]
    congr 1; funext z; exact linForm_coordC t₁ t₂ t₃ z
  rw [hmap]
  refine (metricEnergy_map_mul_le _ ha0 hs.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos hapos, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact rpow_neg_le_two_div hρ hρ1 hl hs.le hs1

theorem fibreRad_coordC_le {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) :
    ρ ^ 3 / 4 ≤ |formDet (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃)| ∧
      fibreRad (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃) ≤ 400 * (1 / ρ) ^ 5 := by
  have h21 : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  obtain ⟨l1, -⟩ := abs_coordLam_bounds hρ ht₁ ht₂ ht₃ h12 h23
  obtain ⟨l2, -⟩ := abs_coordLam_bounds hρ ht₂ ht₁ ht₃ h21 h13
  have w1 := formWidth_coordC_le hρ ht₁ ht₂ ht₃ h12 h23
  have w2 := formWidth_coordC_le hρ ht₂ ht₁ ht₃ h21 h13
  have hD : ρ ^ 3 / 4 ≤ |formDet (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃)| := by
    rw [formDet_coordC, abs_mul, abs_mul]
    have : ρ / 2 * (ρ / 2) * ρ ≤ |coordLam t₁ t₂ t₃| * |coordLam t₂ t₁ t₃| * |t₂ - t₁| := by
      gcongr
    calc ρ ^ 3 / 4 = ρ / 2 * (ρ / 2) * ρ := by ring
      _ ≤ _ := this
  refine ⟨hD, ?_⟩
  have hDpos : 0 < ρ ^ 3 / 4 := by positivity
  have hw1 : 0 ≤ formWidth (coordC t₁ t₂ t₃) := formWidth_nonneg _
  have hw2 : 0 ≤ formWidth (coordC t₂ t₁ t₃) := formWidth_nonneg _
  have e5 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hw1' : formWidth (coordC t₁ t₂ t₃) + 1 ≤ 5 * (1 / ρ) := by
    have : 4 / ρ = 4 * (1 / ρ) := by ring
    linarith
  have hw2' : formWidth (coordC t₂ t₁ t₃) + 1 ≤ 5 * (1 / ρ) := by
    have : 4 / ρ = 4 * (1 / ρ) := by ring
    linarith
  unfold fibreRad
  calc 4 * (formWidth (coordC t₁ t₂ t₃) + 1) * (formWidth (coordC t₂ t₁ t₃) + 1) /
        |formDet (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃)|
      ≤ 4 * (5 * (1 / ρ)) * (5 * (1 / ρ)) / (ρ ^ 3 / 4) := by
        apply div_le_div₀ (by positivity) _ hDpos hD
        gcongr
    _ = 400 * (1 / ρ) ^ 5 := by field_simp; ring

theorem sumSlack_coordC_le {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) :
    (((2 * sumSlack (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃) + 1 : ℤ)) : ℝ) ≤ 25 * (1 / ρ) := by
  have h21 : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have w1 := formWidth_coordC_le hρ ht₁ ht₂ ht₃ h12 h23
  have w2 := formWidth_coordC_le hρ ht₂ ht₁ ht₃ h21 h13
  have hc := Int.ceil_lt_add_one (formWidth (coordC t₁ t₂ t₃) + formWidth (coordC t₂ t₁ t₃) + 2)
  have e5 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have : 4 / ρ = 4 * (1 / ρ) := by ring
  unfold sumSlack
  push_cast
  linarith

/-- **The additive configuration** of Proposition 5.2. -/
theorem exists_additive_configuration (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1)
    (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1) (h12 : ρ ≤ |t₂ - t₁|) (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {P₃ : Finset (ℤ × ℤ)} (hP₃ : P₃.Nonempty)
    {R : ℝ} (hR : ∀ z ∈ cellUnion2 δ P₃, |z.1| ≤ R ∧ |z.2| ≤ R)
    {E₁ E₂ : ℝ} (hE₁0 : 0 < E₁) (hE₂0 : 0 < E₂)
    (hE₁ : metricEnergy ((cellMeasure δ P₃).map (bourgainProj t₁)) s ≤ ENNReal.ofReal E₁)
    (hE₂ : metricEnergy ((cellMeasure δ P₃).map (bourgainProj t₂)) s ≤ ENNReal.ofReal E₂)
    {T : ℝ} (hT0 : 0 < T) (hT₁ : projVol δ P₃ t₁ ≤ T) (hT₂ : projVol δ P₃ t₂ ≤ T)
    (hT₃ : projVol δ P₃ t₃ ≤ T) {Γ : ℝ} (hΓ1 : 1 ≤ Γ) (hΓ : (T / δ) ^ 2 ≤ Γ * P₃.card) :
    ∃ S₁ S₂ A' B' : Finset ℤ, ∃ Q F : Finset (ℤ × ℤ),
      F ⊆ meetCells δ (linForm (coordC t₁ t₂ t₃)) S₁ P₃ ∧
      F ⊆ meetCells δ (linForm (coordC t₂ t₁ t₃)) S₂ Q ∧
      (∀ a ∈ F, meetIdx δ (linForm (coordC t₁ t₂ t₃)) S₁ a ∈ A' ∧
        meetIdx δ (linForm (coordC t₂ t₁ t₃)) S₂ a ∈ B') ∧
      A' ⊆ S₁ ∧ B' ⊆ S₂ ∧
      (∀ y ∈ cellUnion δ S₁, ∀ r : ℝ, δ / 2 ≤ r → volume (cellUnion δ S₁ ∩ ball y r) ≤
        ENNReal.ofReal (8 * bandCount δ (4 * R / ρ) * goodBallConst s (2 / ρ * E₁) *
          5 ^ (s / 2) * r ^ (s / 2)) * volume (cellUnion δ S₁)) ∧
      (∀ y ∈ cellUnion δ S₂, ∀ r : ℝ, δ / 2 ≤ r → volume (cellUnion δ S₂ ∩ ball y r) ≤
        ENNReal.ofReal (8 * bandCount δ (4 * R / ρ) *
          goodBallConst s (2 / ρ * (16 * (bandCount δ (4 * R / ρ) : ℝ) ^ 2 * E₂)) *
          5 ^ (s / 2) * r ^ (s / 2)) * volume (cellUnion δ S₂)) ∧
      (S₁.card : ℝ) ≤ robustProjectionAdditiveLoss δ R ρ Γ * (T / δ) ∧ (S₂.card : ℝ) ≤ robustProjectionAdditiveLoss δ R ρ Γ * (T / δ) ∧
      (S₁.card : ℝ) ≤ robustProjectionAdditiveLoss δ R ρ Γ ^ 4 * A'.card ∧
      (S₂.card : ℝ) ≤ robustProjectionAdditiveLoss δ R ρ Γ ^ 4 * B'.card ∧
      (T / δ) ^ 2 ≤ robustProjectionAdditiveLoss δ R ρ Γ ^ 4 * F.card ∧
      ((A' + B').card : ℝ) ^ 5 * (T / δ) ≤
        robustProjectionAdditiveLoss δ R ρ Γ ^ 60 * ((A'.card : ℝ) ^ 2 * B'.card ^ 2 * F.card) := by
  classical
  set cU := coordC t₁ t₂ t₃ with hcU
  set cV := coordC t₂ t₁ t₃ with hcV
  set J := bandCount δ (4 * R / ρ) with hJ
  set N := T / δ with hN
  have hN0 : 0 < N := div_pos hT0 hδ
  have h21 : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have hne12 : t₁ ≠ t₂ := by
    intro h; rw [h, sub_self, abs_zero] at h12; linarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast this
  have hu : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  -- the radius bound
  have hR0 : 0 ≤ R := by
    obtain ⟨a, ha⟩ := hP₃
    have := hR _ (mem_cellUnion2.2 ⟨a, ha, corner2_mem hδ.le a⟩)
    exact (abs_nonneg _).trans this.1
  have hRform : ∀ {t₁' t₂' t₃' : ℝ}, t₁' ∈ Icc (-1 : ℝ) 1 → t₂' ∈ Icc (-1 : ℝ) 1 →
      t₃' ∈ Icc (-1 : ℝ) 1 → ρ ≤ |t₂' - t₁'| → ρ ≤ |t₃' - t₂'| →
      ∀ Q ⊆ P₃, ∀ z ∈ cellUnion2 δ Q, |linForm (coordC t₁' t₂' t₃') z| ≤ 4 * R / ρ := by
    intro t₁' t₂' t₃' h1 h2 h3 h12' h23' Q hQ z hz
    obtain ⟨-, hu'⟩ := abs_coordLam_bounds hρ h1 h2 h3 h12' h23'
    rw [linForm_coordC, abs_mul]
    have hb := abs_bourgainProj_le h1 (hR z (cellUnion2_mono hQ hz))
    calc |coordLam t₁' t₂' t₃'| * |bourgainProj t₁' z| ≤ 2 / ρ * (2 * R) := by gcongr
      _ = 4 * R / ρ := by ring
  -- first application of Lemma 2.7
  have := isProbabilityMeasure_cellMeasure' hδ hP₃
  have hEU := metricEnergy_coordC_le hρ hρ1 ht₁ ht₂ ht₃ h12 h23 hs hs1 _ hE₁
  obtain ⟨S₁, -, hS₁c, hP₃c, hnc₁⟩ := exists_line_piece hδ hP₃ cU hs (by positivity) hEU
    (hRform ht₁ ht₂ ht₃ h12 h23 P₃ subset_rfl)
  set P₃' := meetCells δ (linForm cU) S₁ P₃ with hP₃'
  have hP₃pos : (0 : ℝ) < P₃.card := by exact_mod_cast hP₃.card_pos
  have hP₃'pos : (0 : ℝ) < P₃'.card := by
    by_contra h; push Not at h
    have : (4 * J : ℝ) * P₃'.card ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hP₃'ne : P₃'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hP₃'pos)
  have hP₃'sub : P₃' ⊆ P₃ := meetCells_subset _ _ _ _
  -- second application
  have := isProbabilityMeasure_cellMeasure' hδ hP₃'ne
  have hE₂' : metricEnergy ((cellMeasure δ P₃').map (bourgainProj t₂)) s ≤
      ENNReal.ofReal (16 * (J : ℝ) ^ 2 * E₂) := by
    refine (metricEnergy_map_cellMeasure_le hδ hP₃'sub hP₃'ne t₂ s).trans ?_
    have hr : ENNReal.ofReal (P₃.card / P₃'.card) ≤ ENNReal.ofReal (4 * J) := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hP₃'pos]; exact hP₃c
    calc ENNReal.ofReal (P₃.card / P₃'.card) ^ 2 *
          metricEnergy ((cellMeasure δ P₃).map (bourgainProj t₂)) s
        ≤ ENNReal.ofReal (4 * J) ^ 2 * ENNReal.ofReal E₂ := by gcongr
      _ = ENNReal.ofReal (16 * (J : ℝ) ^ 2 * E₂) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hEV := metricEnergy_coordC_le hρ hρ1 ht₂ ht₁ ht₃ h21 h13 hs hs1 _ hE₂'
  obtain ⟨S₂, -, hS₂c, hP₃'c, hnc₂⟩ := exists_line_piece hδ hP₃'ne cV hs (by positivity) hEV
    (hRform ht₂ ht₁ ht₃ h21 h13 P₃' hP₃'sub)
  set P' := meetCells δ (linForm cV) S₂ P₃' with hP'
  have hP'pos : (0 : ℝ) < P'.card := by
    by_contra h; push Not at h
    have : (4 * J : ℝ) * P'.card ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hP'sub : P' ⊆ P₃' := meetCells_subset _ _ _ _
  have hTU : P' ⊆ meetCells δ (linForm cU) S₁ P₃ := hP'sub
  have hTV : P' ⊆ meetCells δ (linForm cV) S₂ P₃' := subset_rfl
  -- cell counts
  have hS₁N : (S₁.card : ℝ) ≤ 24 * (1 / ρ) * N := by
    have := deltaCount_coordC_le hδ hρ hρ1 ht₁ ht₂ ht₃ h12 h23 P₃ hT₁
    calc (S₁.card : ℝ) ≤ 2 * deltaCount δ (linForm cU '' cellUnion2 δ P₃) := hS₁c
      _ ≤ 2 * (12 / ρ * N) := by gcongr
      _ = 24 * (1 / ρ) * N := by ring
  have hS₂N : (S₂.card : ℝ) ≤ 24 * (1 / ρ) * N := by
    have := deltaCount_coordC_le hδ hρ hρ1 ht₂ ht₁ ht₃ h21 h13 P₃'
      ((projVol_mono hP₃'sub t₂).trans hT₂)
    calc (S₂.card : ℝ) ≤ 2 * deltaCount δ (linForm cV '' cellUnion2 δ P₃') := hS₂c
      _ ≤ 2 * (12 / ρ * N) := by gcongr
      _ = 24 * (1 / ρ) * N := by ring
  -- the index map
  have hDet := fibreRad_coordC_le hρ hρ1 ht₁ ht₂ ht₃ h12 h13 h23
  have hD : formDet cU cV ≠ 0 := by
    intro h; rw [h, abs_zero] at hDet; have : 0 < ρ ^ 3 / 4 := by positivity
    linarith [hDet.1]
  set fr := 2 * fibreRad cU cV + 1 with hfr
  have hfr0 : 0 ≤ fibreRad cU cV := by
    unfold fibreRad; have := formWidth_nonneg cU; have := formWidth_nonneg cV; positivity
  have hfrb : fr ≤ 801 * (1 / ρ) ^ 5 := by
    have : 1 ≤ (1 / ρ) ^ 5 := one_le_pow₀ hu
    rw [hfr]; linarith [hDet.2]
  have hfib := card_le_fibre_mul hδ hD hTU hTV
  set A := idxA δ cU cV S₁ S₂ P'
  set B := idxB δ cU cV S₁ S₂ P'
  have hGAB : ((P'.image (pairIdx δ cU cV S₁ S₂)).card : ℝ) ≤ A.card * B.card := by
    have := Finset.card_le_card (pairIdx_subset_product (δ := δ) (cU := cU) (cV := cV)
      (S₁ := S₁) (S₂ := S₂) P')
    rw [Finset.card_product] at this
    exact_mod_cast this
  have hAS : (A.card : ℝ) ≤ S₁.card := by exact_mod_cast Finset.card_le_card (idxA_subset hTU)
  have hBS : (B.card : ℝ) ≤ S₂.card := by exact_mod_cast Finset.card_le_card (idxB_subset hTV)
  have hP3P' : (P₃.card : ℝ) ≤ 16 * J ^ 2 * P'.card := by nlinarith
  set K := (24 * (1 / ρ) * N) ^ 2 * fr ^ 2 / P'.card with hKdef
  have hKP : K * P'.card = (24 * (1 / ρ) * N) ^ 2 * fr ^ 2 := by
    rw [hKdef]; field_simp
  have hAB : (A.card : ℝ) * B.card ≤ (24 * (1 / ρ) * N) ^ 2 := by
    rw [sq]; exact mul_le_mul (hAS.trans hS₁N) (hBS.trans hS₂N) (Nat.cast_nonneg _)
      (by positivity)
  have hfr1 : 1 ≤ fr := by rw [hfr]; linarith
  have hGK : (A.card : ℝ) * B.card ≤ K * (P'.image (pairIdx δ cU cV S₁ S₂)).card := by
    have h1 : (24 * (1 / ρ) * N) ^ 2 * P'.card ≤
        (24 * (1 / ρ) * N) ^ 2 * (fr ^ 2 * (P'.image (pairIdx δ cU cV S₁ S₂)).card) := by
      gcongr
    have h2 : (A.card : ℝ) * B.card * P'.card ≤
        K * (P'.image (pairIdx δ cU cV S₁ S₂)).card * P'.card := by
      calc (A.card : ℝ) * B.card * P'.card ≤ (24 * (1 / ρ) * N) ^ 2 * P'.card := by gcongr
        _ ≤ (24 * (1 / ρ) * N) ^ 2 * (fr ^ 2 * (P'.image (pairIdx δ cU cV S₁ S₂)).card) := h1
        _ = K * P'.card * (P'.image (pairIdx δ cU cV S₁ S₂)).card := by rw [hKP]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hP'pos
  have hK1 : 1 ≤ K := by
    have : 1 * (P'.card : ℝ) ≤ K * P'.card := by
      rw [hKP, one_mul]
      calc (P'.card : ℝ) ≤ fr ^ 2 * (P'.image (pairIdx δ cU cV S₁ S₂)).card := hfib
        _ ≤ fr ^ 2 * (A.card * B.card) := by gcongr
        _ ≤ fr ^ 2 * (24 * (1 / ρ) * N) ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hP'pos
  have hKb : K ≤ 576 * (1 / ρ) ^ 2 * (16 * (J : ℝ) ^ 2 * Γ * fr ^ 2) := by
    have h : K * P'.card ≤ 576 * (1 / ρ) ^ 2 * (16 * (J : ℝ) ^ 2 * Γ * fr ^ 2) * P'.card := by
      rw [hKP]
      have hN2 : N ^ 2 ≤ Γ * (16 * J ^ 2 * P'.card) :=
        hΓ.trans (mul_le_mul_of_nonneg_left hP3P' (by linarith))
      calc (24 * (1 / ρ) * N) ^ 2 * fr ^ 2 = 576 * (1 / ρ) ^ 2 * fr ^ 2 * N ^ 2 := by ring
        _ ≤ 576 * (1 / ρ) ^ 2 * fr ^ 2 * (Γ * (16 * J ^ 2 * P'.card)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h hP'pos
  have hD1 : N ^ 2 ≤ 16 * (J : ℝ) ^ 2 * Γ * fr ^ 2 * (A.card * B.card) := by
    calc N ^ 2 ≤ Γ * P₃.card := hΓ
      _ ≤ Γ * (16 * J ^ 2 * P'.card) := by gcongr
      _ ≤ Γ * (16 * J ^ 2 * (fr ^ 2 * (P'.image (pairIdx δ cU cV S₁ S₂)).card)) := by gcongr
      _ ≤ Γ * (16 * J ^ 2 * (fr ^ 2 * (A.card * B.card))) := by gcongr
      _ = _ := by ring
  -- BSG
  obtain ⟨A', hA', B', hB', b1, b2, b3, b4⟩ := exists_bsg_cells hδ hTU hTV hK1 hGK
  set F := P'.filter fun a => pairIdx δ cU cV S₁ S₂ a ∈ A' ×ˢ B'
  have hsumN : (deltaCount δ (linForm (cU + cV) '' cellUnion2 δ P') : ℝ) ≤ 12 * (1 / ρ) * N := by
    rw [hcU, hcV, coordC_add hne12]
    have h := deltaCount_coord_le hδ hρ hρ1 (a := 1) (t := t₃) (by rw [abs_one]; linarith)
      (by rw [abs_one, le_div_iff₀ hρ]; linarith) P'
      ((projVol_mono (hP'sub.trans hP₃'sub) t₃).trans hT₃)
    simp only [one_mul] at h
    calc _ ≤ 12 / ρ * N := h
      _ = 12 * (1 / ρ) * N := by ring
  have hslack := sumSlack_coordC_le hρ hρ1 ht₁ ht₂ ht₃ h12 h13 h23
  have b4' : ((A' + B').card : ℝ) * (A.card * B.card) ≤
      12288 * K ^ 5 * (300 * (1 / ρ) ^ 2 * N) ^ 3 := by
    have hnn : (0 : ℝ) ≤ ((2 * sumSlack cU cV + 1 : ℤ) : ℝ) *
        (deltaCount δ (linForm (cU + cV) '' cellUnion2 δ P') : ℝ) := by
      have := sumSlack_nonneg cU cV
      have : (0 : ℝ) ≤ ((2 * sumSlack cU cV + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
      positivity
    refine b4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn ?_ 3) (by positivity))
    calc ((2 * sumSlack cU cV + 1 : ℤ) : ℝ) * (deltaCount δ (linForm (cU + cV) '' cellUnion2 δ P') : ℝ)
        ≤ 25 * (1 / ρ) * (12 * (1 / ρ) * N) := by
          apply mul_le_mul hslack hsumN (Nat.cast_nonneg _) (by positivity)
      _ = 300 * (1 / ρ) ^ 2 * N := by ring
  have hA'B' : A'.card ≤ A.card := Finset.card_le_card hA'
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := robustProjection_additiveConfiguration_arith hN0 hu hJ1 hΓ1 (by linarith) hfrb hK1 hKb hD1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAS hS₁N hBS hS₂N (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg F.card) (Nat.cast_nonneg _) b1 b2 b3 b4'
  have hΞ : robustProjectionAdditiveLoss δ R ρ Γ = 10 ^ 10 * (J : ℝ) ^ 2 * Γ * (1 / ρ) ^ 12 := rfl
  refine ⟨S₁, S₂, A', B', P₃', F, ?_, ?_, ?_, hA'.trans (idxA_subset hTU),
    hB'.trans (idxB_subset hTV), hnc₁, hnc₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans hTU
  · exact (Finset.filter_subset _ _).trans hTV
  · intro a ha
    have := (Finset.mem_filter.1 ha).2
    exact Finset.mem_product.1 this
  · rw [hΞ]; exact o1
  · rw [hΞ]; exact o2
  · rw [hΞ]; exact o3
  · rw [hΞ]; exact o4
  · rw [hΞ]; exact o5
  · rw [hΞ]; exact o6

end Kolmogorov.PointToSet
