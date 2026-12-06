/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullTheorem13
import EffectiveDimension.Projections.LineIncidencePrecision

/-!
# Truncated information profiles for lines

Cholak et al., arXiv:2509.05211v2, Lemma 10. Rounding the effective slope
on a finite mesh keeps the cutoff independent of the horizon and the line.
-/

namespace Kolmogorov.PointToSet.Cholak

open Filter

private theorem line_gain_at_slope (A : Set ℕ) (x : PlanePoint) (j : ℕ)
    {σ q δ C : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : 0 < q) (hqσ : q ≤ σ)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hx : ∀ᶠ m : ℕ in atTop, σ * m ≤ (oracleComplexity A (planeGridCode x m) : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : PlanePoint,
      |x 0| < 2 ^ j → |x 1| < 2 ^ j → |ℓ 0| ≤ 1 → |ℓ 1| < 2 ^ j →
      x 1 = ℓ 0 * x 0 + ℓ 1 →
      (∀ m : ℕ, m ≤ n → (q + δ) * m - C * Real.logb 2 ((n : ℝ) + 2) ≤
        (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ)) →
      (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode x n) : ℝ) +
        ((σ + q) / 2 - 2 * δ) * n ≤ (oracleComplexity A (planeGridCode ℓ n) : ℝ) := by
  obtain ⟨θ, hθ, -, c, hc, N, hN⟩ := lineIncidence_grid_gain_bounded A renWangIncidence
    q σ δ hq (hqσ.trans hσ1) hσ (by linarith) hδ j
  obtain ⟨M, hM⟩ := eventually_atTop.mp hx
  obtain ⟨U, hU⟩ := eventually_log_add_le C 0 (δ * θ) hC (mul_pos hδ hθ)
  obtain ⟨V, hV⟩ := eventually_log_add_le c 0 δ hc hδ
  have hmin : renWangExponent q σ = (σ + q) / 2 := by
    unfold renWangExponent
    rw [min_eq_left (by linarith : (q + σ) / 2 ≤ 1), min_eq_right (by linarith)]
    ring
  apply eventually_atTop.mpr
  refine ⟨N + ⌈(M : ℝ) / θ⌉₊ + U + V, ?_⟩
  intro n hn ℓ hx0 hx1 hℓ0 hℓ1 hi hprof
  have hMn : (M : ℝ) ≤ θ * n := by
    have hceil : (⌈(M : ℝ) / θ⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(M : ℝ) / θ⌉₊ ≤ n)
    have h := (div_le_iff₀ hθ).mp ((Nat.le_ceil _).trans hceil)
    linarith
  have gain := hN n (by omega) x ℓ hx0 hx1 hℓ0 hℓ1 hi
    (fun m hm _ => hM m (by exact_mod_cast hMn.trans hm)) (by
      intro m hm hmn
      have h := hU n (by omega)
      have hmul := mul_le_mul_of_nonneg_left hm hδ.le
      linarith only [hprof m hmn, h, hmul])
  rw [hmin] at gain
  linarith only [gain, hV n (by omega)]

/-- Cholak et al., Lemma 10 in bounded slope/intercept grid coordinates.
The truncated conditional profile is simultaneous in all moving lines. -/
theorem cholak_lemma10_line_grid (A : Set ℕ) (x : PlanePoint) (j : ℕ)
    {σ a C ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ha : 0 < a) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : ∀ᶠ m : ℕ in atTop, σ * m ≤ (oracleComplexity A (planeGridCode x m) : ℝ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, a * n ≤ t → t ≤ n → ∀ ℓ : PlanePoint,
      |x 0| < 2 ^ j → |x 1| < 2 ^ j → |ℓ 0| ≤ 1 → |ℓ 1| < 2 ^ j →
      x 1 = ℓ 0 * x 0 + ℓ 1 →
      (∀ m : ℕ, m ≤ n → σ * (min m t : ℕ) - C * Real.logb 2 ((n : ℝ) + 2) ≤
        (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ)) →
      (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode x n) : ℝ) +
        σ * ((n : ℝ) + t) / 2 - ε * n ≤ (oracleComplexity A (planeGridCode ℓ n) : ℝ) := by
  let δ := min (σ * a / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : 4 * δ ≤ σ * a := by linarith [min_le_left (σ * a / 4) (ε / 4)]
  have hδε : 4 * δ ≤ ε := by linarith [min_le_right (σ * a / 4) (ε / 4)]
  let K := ⌈σ / δ⌉₊
  let q (i : Fin (K + 1)) := ((i.val : ℝ) - 1) * δ
  have hall (i : Fin (K + 1)) : ∀ᶠ n : ℕ in atTop, ∀ (_ : 0 < q i) (_ : q i ≤ σ)
      (ℓ : PlanePoint), |x 0| < 2 ^ j → |x 1| < 2 ^ j → |ℓ 0| ≤ 1 → |ℓ 1| < 2 ^ j →
      x 1 = ℓ 0 * x 0 + ℓ 1 →
      (∀ m : ℕ, m ≤ n → (q i + δ) * m - C * Real.logb 2 ((n : ℝ) + 2) ≤
        (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ)) →
      (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode x n) : ℝ) +
        ((σ + q i) / 2 - 2 * δ) * n ≤ (oracleComplexity A (planeGridCode ℓ n) : ℝ) := by
    by_cases hp : 0 < q i ∧ q i ≤ σ
    · filter_upwards [line_gain_at_slope A x j hσ hσ1 hp.1 hp.2 hδ hC hx] with n hn
      exact fun _ _ => hn
    · exact Eventually.of_forall fun _ h1 h2 => (hp ⟨h1, h2⟩).elim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr hall)
  refine ⟨N + 1, ?_⟩
  intro n hn t hat htn ℓ hx0 hx1 hℓ0 hℓ1 hi ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  let slope : ℝ := σ * t / n
  have hslopen : slope * n = σ * t := div_mul_cancel₀ _ hn0.ne'
  have hslopea : σ * a ≤ slope := (le_div_iff₀ hn0).mpr (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hat hσ.le)
  have hslopeσ : slope ≤ σ := (div_le_iff₀ hn0).mpr (mul_le_mul_of_nonneg_left htn' hσ.le)
  let k := ⌊slope / δ⌋₊
  have hklo : (k : ℝ) ≤ slope / δ := Nat.floor_le (div_nonneg (by linarith [mul_pos hσ ha]) hδ.le)
  have hkhi : slope / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : k ≤ K := by
    exact_mod_cast hklo.trans ((div_le_div_of_nonneg_right hslopeσ hδ.le).trans (Nat.le_ceil _))
  let i : Fin (K + 1) := ⟨k, by omega⟩
  have hq : q i = ((k : ℝ) - 1) * δ := rfl
  have hqlo : q i + δ ≤ slope := by
    rw [hq]; linarith only [(le_div_iff₀ hδ).mp hklo]
  have hqhi : slope < q i + 2 * δ := by
    rw [hq]; linarith only [(div_lt_iff₀ hδ).mp hkhi]
  have hg := hN n (by omega) i (by linarith : 0 < q i) (by linarith : q i ≤ σ)
    ℓ hx0 hx1 hℓ0 hℓ1 hi (by
      intro m hmn
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hprod := mul_le_mul_of_nonneg_right hqlo hm
      have hlin : slope * (m : ℝ) ≤ σ * (min m t : ℕ) := by
        rcases le_total m t with h | h
        · rw [min_eq_left h]; exact mul_le_mul_of_nonneg_right hslopeσ hm
        · rw [min_eq_right h, ← hslopen]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (by linarith [mul_pos hσ ha])
      linarith only [ht m hmn, hprod, hlin])
  have hround := mul_le_mul_of_nonneg_right hqhi.le hn0.le
  have herror := mul_le_mul_of_nonneg_right hδε hn0.le
  nlinarith only [hg, hround, hslopen, herror, mul_nonneg hδ.le hn0.le]

end Kolmogorov.PointToSet.Cholak
