/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceScale
import EffectiveDimension.Distance.CholakTheoremFour

/-!
# Theorem 3, repaired

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3 (§4) is false as
printed (`cholak_theorem3_origin_counterexample`). The repaired
statement adds the hypothesis `6δ/ε < dim^A(y)` on the pin, next to the
printed `6δ/ε < dim^{A,y}(e_{y,x})`. The proof applies the one-scale
trichotomy `theorem3_scale` at the parent precision `q = ⌊εr/3⌋`, in a
coordinate chart where the two boxes around `x` and `y` are separated.
The first alternative contradicts `δ < ε/3`, the second the lower slope of
`y`, and the third the lower slope of the direction.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-- Theorem 3 with the repaired loss budget: the printed hypotheses, plus
`6δ/ε < dim^A(y)` for the pin. -/
def Theorem3Repaired (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ) : Prop :=
  x ≠ y → 0 < δ → δ < 1 → 0 < ε → ε < 1 →
  ENNReal.ofReal (6 * (δ : ℝ) / (ε : ℝ)) <
    (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle y)) (pinnedRadialDirection y x)).1 →
  ENNReal.ofReal (6 * (δ : ℝ) / (ε : ℝ)) <
    (staticPointDimensions (euclideanPresentation 2) A y).1 →
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r → RetainsPointAt A y x δ r →
    ∀ s : ℕ, MixedHalfAt A y x (dist x y) ε r s

theorem realDyadicGrid_coord_le (x : PlanePoint) (t : ℕ) (k : Fin 2) :
    |((realDyadicGrid x t k : ℚ) : ℝ) - x k| ≤ 1 / 2 ^ t := by
  obtain ⟨h1, h2⟩ := realDyadicFloor_error (x k) t
  rw [dyadicRadius_eq] at h2
  rw [abs_sub_comm]
  change |(x k : ℝ) - (realDyadicFloor (x k) t : ℚ)| ≤ _
  rw [abs_of_nonneg h1]
  exact h2.le

theorem exists_two_div_pow_le {w : ℝ} (hw : 0 < w) : ∃ N : ℕ, 2 / (2 : ℝ) ^ N ≤ w := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < w / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, ?_⟩
  rw [div_pow, one_pow] at hN
  have : (2 : ℝ) / 2 ^ N = 2 * (1 / 2 ^ N) := by ring
  rw [this]
  linarith

theorem two_div_pow_anti {N n : ℕ} (h : N ≤ n) : 2 / (2 : ℝ) ^ n ≤ 2 / 2 ^ N :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

/-- Boxes in a chart: a coordinate `i` along which `x` and `y` are
separated, rational boxes around both, and the separation constants. -/
theorem exists_chart_boxes (x y : PlanePoint) (hxy : x ≠ y) :
    ∃ (i : Fin 2) (a₀ b₀ : Q2) (w : ℚ) (lam R : ℝ) (N : ℕ), 0 < lam ∧
      (∀ x' y' : Q2, BoxOK a₀ w x' → BoxOK b₀ w y' →
        lam ≤ |((x' i : ℚ) : ℝ) - (y' i : ℚ)| ∧ ∀ k, |((x' k : ℚ) : ℝ) - (y' k : ℚ)| ≤ R) ∧
      (∀ y₁ y₂ : Q2, BoxOK b₀ w y₁ → BoxOK b₀ w y₂ →
        ∀ k, |((y₁ k : ℚ) : ℝ) - (y₂ k : ℚ)| ≤ R) ∧
      lam ≤ |x i - y i| ∧ |x (oth i) - y (oth i)| ≤ R ∧
      ∀ r, N ≤ r → BoxOK a₀ w (realDyadicGrid x r) ∧ BoxOK b₀ w (trueCentre y r) := by
  -- the separated coordinate
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, |x (oth i) - y (oth i)| ≤ |x i - y i| := by
    rcases le_total |x 1 - y 1| |x 0 - y 0| with h | h
    · exact ⟨0, by simpa [oth] using h⟩
    · exact ⟨1, by simpa [oth] using h⟩
  have hD : 0 < |x i - y i| := by
    by_contra hle
    rw [not_lt] at hle
    apply hxy
    ext k
    have h0 : |x i - y i| = 0 := le_antisymm hle (abs_nonneg _)
    have h1 : |x (oth i) - y (oth i)| = 0 := le_antisymm (hi.trans hle) (abs_nonneg _)
    have hk : k = i ∨ k = oth i := by fin_cases i <;> fin_cases k <;> simp [oth]
    rcases hk with rfl | rfl
    · exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · exact sub_eq_zero.mp (abs_eq_zero.mp h1)
  set D := |x i - y i| with hDdef
  obtain ⟨w, hw0, hwD⟩ : ∃ w : ℚ, 0 < (w : ℝ) ∧ (w : ℝ) ≤ D / 8 := by
    obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (show D / 16 < D / 8 by linarith)
    exact ⟨w, by linarith, hw2.le⟩
  obtain ⟨N₀, hN₀⟩ := exists_two_div_pow_le (show (0 : ℝ) < w / 2 by positivity)
  have hcx : ∀ k, |((realDyadicGrid x N₀ k : ℚ) : ℝ) - x k| ≤ w / 2 := fun k =>
    (realDyadicGrid_coord_le x N₀ k).trans (by
      have : (1 : ℝ) / 2 ^ N₀ ≤ 2 / 2 ^ N₀ :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith)
  have hcy : ∀ k, |((realDyadicGrid y N₀ k : ℚ) : ℝ) - y k| ≤ w / 2 := fun k =>
    (realDyadicGrid_coord_le y N₀ k).trans (by
      have : (1 : ℝ) / 2 ^ N₀ ≤ 2 / 2 ^ N₀ :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith)
  -- box membership in real terms
  have hboxR : ∀ (c : Q2) (g : Q2), BoxOK c w g ↔ ∀ k, |((g k : ℚ) : ℝ) - (c k : ℚ)| ≤ w := by
    intro c g
    rw [boxOK_iff]
    refine forall_congr' fun k => ?_
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have hnear : ∀ (c : Q2) (p : PlanePoint) (g : Q2),
      (∀ k, |((c k : ℚ) : ℝ) - p k| ≤ w / 2) → BoxOK c w g →
        ∀ k, |((g k : ℚ) : ℝ) - p k| ≤ 3 * w / 2 := by
    intro c p g hc hg k
    have h1 := ((hboxR c g).mp hg) k
    have h2 := hc k
    calc |((g k : ℚ) : ℝ) - p k|
        = |(((g k : ℚ) : ℝ) - (c k : ℚ)) + (((c k : ℚ) : ℝ) - p k)| := by ring_nf
      _ ≤ |((g k : ℚ) : ℝ) - (c k : ℚ)| + |((c k : ℚ) : ℝ) - p k| := abs_add_le _ _
      _ ≤ 3 * w / 2 := by linarith
  refine ⟨i, realDyadicGrid x N₀, realDyadicGrid y N₀, w, D / 2, 2 * D, N₀ + 1, by positivity,
    ?_, ?_, by linarith, by linarith, ?_⟩
  · intro x' y' hx' hy'
    have h1 := hnear _ x x' hcx hx'
    have h2 := hnear _ y y' hcy hy'
    have hsplit : ∀ k, |((x' k : ℚ) : ℝ) - (y' k : ℚ) - (x k - y k)| ≤ 3 * w := by
      intro k
      calc |((x' k : ℚ) : ℝ) - (y' k : ℚ) - (x k - y k)|
          = |(((x' k : ℚ) : ℝ) - x k) - (((y' k : ℚ) : ℝ) - y k)| := by ring_nf
        _ ≤ |((x' k : ℚ) : ℝ) - x k| + |((y' k : ℚ) : ℝ) - y k| := abs_sub _ _
        _ ≤ 3 * w := by linarith [h1 k, h2 k]
    refine ⟨?_, fun k => ?_⟩
    · have h := hsplit i
      have := abs_sub_abs_le_abs_sub (((x' i : ℚ) : ℝ) - (y' i : ℚ)) (x i - y i)
      have := abs_sub_abs_le_abs_sub (x i - y i) (((x' i : ℚ) : ℝ) - (y' i : ℚ))
      rw [abs_sub_comm (x i - y i)] at this
      linarith
    · have h := hsplit k
      have h3 := abs_sub_abs_le_abs_sub (((x' k : ℚ) : ℝ) - (y' k : ℚ)) (x k - y k)
      have hk : |x k - y k| ≤ D := by
        have : k = i ∨ k = oth i := by fin_cases i <;> fin_cases k <;> simp [oth]
        rcases this with rfl | rfl
        · exact le_rfl
        · exact hi
      linarith
  · intro y₁ y₂ h₁ h₂ k
    have a1 := hnear _ y y₁ hcy h₁ k
    have a2 := hnear _ y y₂ hcy h₂ k
    calc |((y₁ k : ℚ) : ℝ) - (y₂ k : ℚ)|
        = |(((y₁ k : ℚ) : ℝ) - y k) - (((y₂ k : ℚ) : ℝ) - y k)| := by ring_nf
      _ ≤ |((y₁ k : ℚ) : ℝ) - y k| + |((y₂ k : ℚ) : ℝ) - y k| := abs_sub _ _
      _ ≤ 2 * D := by linarith
  · intro r hr
    have hr' : 2 / (2 : ℝ) ^ r ≤ w / 2 := (two_div_pow_anti (by omega)).trans hN₀
    have h1r : (1 : ℝ) / 2 ^ r ≤ 2 / 2 ^ r :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    constructor
    · rw [hboxR]
      intro k
      have a1 := realDyadicGrid_coord_le x r k
      have a2 := hcx k
      calc |((realDyadicGrid x r k : ℚ) : ℝ) - (realDyadicGrid x N₀ k : ℚ)|
          = |(((realDyadicGrid x r k : ℚ) : ℝ) - x k) -
              (((realDyadicGrid x N₀ k : ℚ) : ℝ) - x k)| := by ring_nf
        _ ≤ _ := abs_sub _ _
        _ ≤ w := by linarith
    · rw [hboxR]
      intro k
      have a1 := (trueCentre_close y r k).le
      have a2 := hcy k
      calc |((trueCentre y r k : ℚ) : ℝ) - (realDyadicGrid y N₀ k : ℚ)|
          = |(((trueCentre y r k : ℚ) : ℝ) - y k) -
              (((realDyadicGrid y N₀ k : ℚ) : ℝ) - y k)| := by ring_nf
        _ ≤ _ := abs_sub _ _
        _ ≤ w := by linarith

/-- Theorem 3 of Cholak et al., repaired: for every oracle, pair of points
and pair of rational parameters. -/
theorem cholak_theorem3_repaired (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ) :
    Theorem3Repaired A x y δ ε := by
  intro hxy hδ hδ1 hε hε1 hdimE hdimY
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1R : (ε : ℝ) < 1 := by exact_mod_cast hε1
  -- the lower slope
  have hdim2 : (staticPointDimensions (euclideanPresentation 2) A y).1 ≤ 2 := by
    have h1 := euclidean_lower_relative_dimension_le_upper 2 A y
    have h2 := euclidean_upper_relative_dimension_le_ambient 2 A y
    exact h1.trans (by exact_mod_cast h2)
  obtain ⟨γ₁, hγ₁0, hγ₁lo, hγ₁hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdimE
  obtain ⟨γ₂, hγ₂0, hγ₂lo, hγ₂hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdimY
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min γ₁ γ₂ := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact le_min hγ₁0 hγ₂0
  have hγE : ENNReal.ofReal γ < (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle y)) (pinnedRadialDirection y x)).1 :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by rw [hγ]; exact min_le_left _ _)) hγ₁hi
  have hγY : ENNReal.ofReal γ < (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by rw [hγ]; exact min_le_right _ _)) hγ₂hi
  have hγlt2 : γ < 2 := by
    have h : ENNReal.ofReal γ < ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_ofNat]; exact hγY.trans_le hdim2
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h
  have h6γ : 6 * (δ : ℝ) / ε < γ := by
    rw [hγ]
    exact lt_min (ENNReal.ofReal_lt_ofReal_iff'.mp hγ₁lo).1
      (ENNReal.ofReal_lt_ofReal_iff'.mp hγ₂lo).1
  have hγε : 6 * (δ : ℝ) < γ * ε := (div_lt_iff₀ hεR).mp h6γ
  have h3δε : 3 * (δ : ℝ) < ε := by nlinarith
  obtain ⟨N₁, hN₁⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hγY
  obtain ⟨N₂, hN₂⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
    (oracleJoin A (pointOracle y)) (pinnedRadialDirection y x) hγE
  -- the chart and the one-scale trichotomy
  obtain ⟨i, a₀, b₀, w, lam, R, N₀, hlam, hAB, hBB, hxi, hxo, hbox⟩ :=
    exists_chart_boxes x y hxy
  obtain ⟨c, C, hC0, hscale⟩ :=
    theorem3_scale A x y δ ε hδ.le hε.le i a₀ w b₀ w hlam hAB hBB hxi hxo
  obtain ⟨Nq, hNq⟩ := exists_two_div_pow_le hlam
  obtain ⟨B, hB⟩ := self_conditional_bounded A
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℝ, κ = 2 * (ε : ℝ) / 3 - 2 * δ := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ : ℝ, κ = γ * ε / 3 - 2 * δ := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; linarith
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; linarith
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound (C + 4) (κ₁ / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_logarithmic_precision_bound (C + γ * (c + 3))
    (κ₂ / 2) (by positivity)
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ, Nb = 2 + c + Nq + N₁ + N₂ := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ := exists_nat_ge
    ((3 * (Nb + 2)) / (ε : ℝ) + B / ε + N₀ + 1)
  refine ⟨max R₁ (max R₂ R₃), fun r hr hret s => ?_⟩
  have hr1 : R₁ ≤ r := le_of_max_le_left hr
  have hr2 : R₂ ≤ r := le_of_max_le_left (le_of_max_le_right hr)
  have hr3 : R₃ ≤ r := le_of_max_le_right (le_of_max_le_right hr)
  have hr3R : (3 * (Nb + 2)) / (ε : ℝ) + B / ε + N₀ + 1 ≤ r :=
    hR₃.trans (by exact_mod_cast hr3)
  have hp1 : 0 ≤ (3 * (Nb + 2)) / (ε : ℝ) := by positivity
  have hp3 : 0 ≤ (B : ℝ) / ε := by positivity
  have hN₀0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hrN : (3 * (Nb + 2) : ℝ) ≤ ε * r := by
    have h : (3 * (Nb + 2)) / (ε : ℝ) ≤ r := by linarith
    rw [div_le_iff₀ hεR] at h
    linarith
  have hrB : (B : ℝ) ≤ ε * r := by
    have h : (B : ℝ) / ε ≤ r := by linarith
    rw [div_le_iff₀ hεR] at h
    linarith
  have hrN₀ : N₀ ≤ r := by
    have : (N₀ : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hrpos : (0 : ℝ) < r := by linarith
  by_cases hsr : s ≤ r
  · by_contra hnot
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊(ε : ℝ) * r / 3⌋₊ := ⟨_, rfl⟩
    have hεr0 : 0 ≤ (ε : ℝ) * r / 3 := by positivity
    have hqle : (q : ℝ) ≤ (ε : ℝ) * r / 3 := hq ▸ Nat.floor_le hεr0
    have hqgt : (ε : ℝ) * r / 3 - 1 < q := hq ▸ Nat.sub_one_lt_floor _
    have hNbq : Nb + 1 ≤ q := by
      have : (Nb : ℝ) + 1 < q := by linarith
      have : Nb + 1 < q := by exact_mod_cast this
      omega
    have hq2 : 2 ≤ q := by omega
    have hcq : c ≤ q := by omega
    have hqr : q < r := by
      have : (ε : ℝ) * r < r := mul_lt_of_lt_one_left hrpos hε1R
      have : (q : ℝ) < r := by linarith
      exact_mod_cast this
    have hlamq : 2 / (2 : ℝ) ^ q ≤ lam := (two_div_pow_anti (by omega)).trans hNq
    have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    obtain ⟨hbx, hby⟩ := hbox r hrN₀
    rcases hscale r s q hsr hq2 hcq hqr hlamq hbx hby hret hnot with h | h | h
    · have hb := hR₁ r hr1
      have hpos : 0 < κ₁ * r := mul_pos hκ₁0 hrpos
      rw [hκ₁] at hb hpos
      linarith
    · have hN : N₁ ≤ q - 2 := by omega
      have hlow := hN₁ (q - 2) hN
      rw [Nat.cast_sub hq2] at hlow
      push_cast at hlow
      have key : γ * ((ε : ℝ) * r / 3 - 3) ≤ γ * ((q : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0
      have hb := hR₂ r hr2
      have hpos : 0 < κ₂ * r := mul_pos hκ₂0 hrpos
      have hγL : 0 ≤ γ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hγ0 hL0
      have hγc : 0 ≤ γ * c := mul_nonneg hγ0 (Nat.cast_nonneg c)
      have hγcL := mul_nonneg hγc hL0
      rw [hκ₂] at hb hpos
      linarith
    · have hN : N₂ ≤ q - c := by omega
      have hlow := hN₂ (q - c) hN
      rw [Nat.cast_sub hcq] at hlow
      have key : γ * ((ε : ℝ) * r / 3 - 1 - c) ≤ γ * ((q : ℝ) - c) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0
      have hb := hR₂ r hr2
      have hpos : 0 < κ₂ * r := mul_pos hκ₂0 hrpos
      have hγL : 0 ≤ γ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hγ0 hL0
      have hγc : 0 ≤ γ * c := mul_nonneg hγ0 (Nat.cast_nonneg c)
      have hγcL := mul_nonneg hγc hL0
      rw [hκ₂] at hb hpos
      linarith
  · rw [not_le] at hsr
    unfold MixedHalfAt
    have h1 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r s : ℝ) ≤ B := by
      exact_mod_cast hB x r s hsr.le
    have h2 : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        (oracleJoin A (pointOracle y)) (euclideanOne (dist x y)) (euclideanOne (dist x y))
          r s : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- The repaired Theorem 3 implies the printed statement whenever the
pin itself has lower dimension above `6δ/ε`. -/
theorem cholak_theorem3_of_pin_dimension (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ)
    (hpin : ENNReal.ofReal (6 * (δ : ℝ) / (ε : ℝ)) <
      (staticPointDimensions (euclideanPresentation 2) A y).1) :
    Theorem3 A x y δ ε := fun hxy hδ hδ1 hε hε1 hdim =>
  cholak_theorem3_repaired A x y δ ε hxy hδ hδ1 hε hε1 hdim hpin

end

end Kolmogorov.PointToSet.Cholak
